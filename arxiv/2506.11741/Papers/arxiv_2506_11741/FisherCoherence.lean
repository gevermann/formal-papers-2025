module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin K. Edmondson, "Quantum Resource
   Complementarity in Finite-Dimensional Systems", arXiv:2506.11741 (v1),
   https://arxiv.org/abs/2506.11741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Fisher Information and the Coherence Resource Coordinate

This module formalizes the quantum Fisher information $F_Q(\rho, H)$, its symmetric logarithmic
derivative (SLD) variational characterization, convexity, pure-state variance identity, unitary
covariance, continuity on the positive semidefinite cone, maximal pure-state Fisher information,
and the normalized coherence resource coordinate $q_3(\rho, H) = F_Q(\rho, H) / F_Q^{\max}(H)$
from Edmondson (arXiv:2506.11741v1).

## Main declarations

- `Papers.arxiv_2506_11741.quantumFisherInfo`: spectral formula for $F_Q(\rho, H)$ on
  finite-dimensional Hermitian matrices, with nonnegativity and orthonormal-eigenbasis invariance
  (`quantumFisherInfo_nonneg`, `quantumFisherInfo_eq_sum_of_orthonormalBasis`).
- `Papers.arxiv_2506_11741.sldOperator`: symmetric logarithmic derivative $L$ solving
  $\frac{1}{2}(\rho L + L\rho) = i(\rho H - H\rho)$, with Hermiticity (`isHermitian_sldOperator`),
  the SLD variational bound and attainment (`sld_variational_le`, `sld_variational_eq`), and
  convexity (`convexOn_quantumFisherInfo`, `quantumFisherInfo_sum_smul_le`).
- `Papers.arxiv_2506_11741.pureStateVariance` and `quantumFisherInfo_pure`: pure-state
  identity $F_Q(\ket{\psi}\bra{\psi}, H) = 4\,\mathrm{Var}_\psi(H)$ for unit vectors $\psi$,
  unitary covariance (`quantumFisherInfo_conj_unitary`,
  `quantumFisherInfo_conj_unitary_of_commute`), and continuity on positive semidefinite matrices
  (`continuousOn_quantumFisherInfo`).
- `Papers.arxiv_2506_11741.maxQuantumFisherInfo` and `q3Coherence`: maximal quantum Fisher
  information $F_Q^{\max}(H) = (\lambda_{\max}(H) - \lambda_{\min}(H))^2$ and normalized
  coherence coordinate $q_3(\rho, H) \in [0, 1]$ with vanishing on the maximally mixed state,
  commuting-unitary invariance, convexity, and continuity.

## Source correspondence

`QRC_Finite_Dimensional_Case.tex`:
- Section 2 (`\label{S2}`, Eq. `\eqref{q3}`) and Appendix A.3:
  `quantumFisherInfo`, `quantumFisherInfo_pure`, `maxQuantumFisherInfo`,
  `maxQuantumFisherInfo_eq_sq_spread`, `q3Coherence`.
- Section 3 and Section 4 (`\label{S4}`, Corollaries `\ref{C1}`, `\ref{C2}`):
  `q3Coherence_nonneg`, `q3Coherence_le_one`, `q3Coherence_inv_card_smul_one`,
  `convexOn_q3Coherence`, `continuousOn_q3Coherence`.
- Section 5 (`\label{S5}`, Theorem `\ref{T2}`):
  `quantumFisherInfo_conj_unitary`, `quantumFisherInfo_conj_unitary_of_commute`,
  `q3Coherence_conj_unitary_of_commute`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2506_11741

section Helpers

private lemma continuousAt_sum {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ι) {f : ι → X → Y} {x : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_add_posDef {d : Type*} [Finite d] {A B : Matrix d d ℂ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  cases nonempty_fintype d
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx ↦ ?_⟩
  simp only [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg x) (hB.dotProduct_mulVec_pos hx)

variable {d : Type*} [Fintype d] [DecidableEq d]

private def fisherWeight (x y : ℝ) : ℝ :=
  if x + y = 0 then 0 else (x - y) ^ 2 / (x + y)

private lemma fisherWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ fisherWeight x y := by
  unfold fisherWeight
  split_ifs
  · exact le_rfl
  · positivity

private lemma fisherWeight_sub_pert_nonneg {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hε : 0 < ε) :
    0 ≤ fisherWeight x y - (x - y) ^ 2 / (x + y + 2 * ε) := by
  unfold fisherWeight
  split_ifs with hxy
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · have hpos1 : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    have hpos2 : 0 < x + y + 2 * ε := by linarith
    rw [sub_nonneg, div_le_div_iff₀ hpos2 hpos1]
    nlinarith [sq_nonneg (x - y)]

private lemma fisherWeight_sub_pert_le {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) :
    fisherWeight x y - (x - y) ^ 2 / (x + y + 2 * ε) ≤ 2 * ε := by
  unfold fisherWeight
  split_ifs with hxy
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
    linarith
  · have hpos1 : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    have hpos2 : 0 < x + y + 2 * ε := by linarith
    rw [div_sub_div _ _ hpos1.ne' hpos2.ne', div_le_iff₀ (mul_pos hpos1 hpos2)]
    have h1 : (x - y) ^ 2 ≤ (x + y) * (x + y + 2 * ε) := by
      nlinarith [mul_nonneg hx hy, mul_pos hε hpos1]
    nlinarith

private lemma inner_toEuclideanLin_eigenvectorBasis {A : Matrix d d ℂ} (hA : A.IsHermitian)
    (X : Matrix d d ℂ) (i j : d) :
    ⟪hA.eigenvectorBasis i, X.toEuclideanLin (hA.eigenvectorBasis j)⟫_ℂ =
      ((hA.eigenvectorUnitary : Matrix d d ℂ)ᴴ * X *
        (hA.eigenvectorUnitary : Matrix d d ℂ)) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hic : (hA.eigenvectorUnitary : Matrix d d ℂ)ᴴ i c =
      star ((hA.eigenvectorBasis i).ofLp c) := rfl
  have hrj : (hA.eigenvectorUnitary : Matrix d d ℂ) r j =
      (hA.eigenvectorBasis j).ofLp r := rfl
  have hstar : (star ((hA.eigenvectorBasis i).ofLp)) c =
      star ((hA.eigenvectorBasis i).ofLp c) := rfl
  rw [hic, hrj, hstar]
  ring

private lemma inner_toEuclideanLin_conj_eigenvectorBasis {A : Matrix d d ℂ}
    (hA : A.IsHermitian) (M : Matrix d d ℂ) (i j : d) :
    ⟪hA.eigenvectorBasis i,
      ((hA.eigenvectorUnitary : Matrix d d ℂ) * M *
        (hA.eigenvectorUnitary : Matrix d d ℂ)ᴴ).toEuclideanLin
        (hA.eigenvectorBasis j)⟫_ℂ = M i j := by
  rw [inner_toEuclideanLin_eigenvectorBasis]
  obtain ⟨U, hU⟩ : ∃ U : Matrix d d ℂ, U = hA.eigenvectorUnitary := ⟨_, rfl⟩
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [← hU]
  calc (Uᴴ * (U * M * Uᴴ) * U) i j
      = ((Uᴴ * U) * M * (Uᴴ * U)) i j := by simp only [Matrix.mul_assoc]
    _ = M i j := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

private lemma isHermitian_of_toEuclideanLin_orthonormalBasis {ρ : Matrix d d ℂ}
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (lam : d → ℝ)
    (h : ∀ i, ρ.toEuclideanLin (b i) = (lam i : ℂ) • b i) : ρ.IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  intro x y
  conv_lhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
  conv_rhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp only [map_sum, map_smul, h, smul_smul, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconj : star (lam i : ℂ) = (lam i : ℂ) := Complex.conj_ofReal (lam i)
  simp only [map_mul, ← RCLike.star_def, hconj]
  ring

private lemma eigenvalue_eq_of_inner_ne_zero {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian)
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (lam : d → ℝ)
    (h : ∀ i, ρ.toEuclideanLin (b i) = (lam i : ℂ) • b i) {i k : d}
    (hik : ⟪b k, hρ.eigenvectorBasis i⟫_ℂ ≠ 0) :
    hρ.eigenvalues i = lam k := by
  have h1 : ⟪b k, ρ.toEuclideanLin (hρ.eigenvectorBasis i)⟫_ℂ =
      (hρ.eigenvalues i : ℂ) * ⟪b k, hρ.eigenvectorBasis i⟫_ℂ := by
    rw [hρ.toEuclideanLin_eigenvectorBasis i, inner_smul_right, RCLike.ofReal_eq_complex_ofReal]
  have h2 : ⟪b k, ρ.toEuclideanLin (hρ.eigenvectorBasis i)⟫_ℂ =
      (lam k : ℂ) * ⟪b k, hρ.eigenvectorBasis i⟫_ℂ := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hρ (b k) (hρ.eigenvectorBasis i),
      h k, inner_smul_left, Complex.conj_ofReal]
  exact Complex.ofReal_injective (mul_right_cancel₀ hik (h1.symm.trans h2))

private lemma sum_real_mul_sq_norm_linear_eq {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian)
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (lam : d → ℝ)
    (h : ∀ i, ρ.toEuclideanLin (b i) = (lam i : ℂ) • b i)
    (f : ℝ → ℝ) (φ : EuclideanSpace ℂ d →ₗ[ℂ] ℂ) :
    ∑ i : d, f (hρ.eigenvalues i) * ‖φ (hρ.eigenvectorBasis i)‖ ^ 2 =
      ∑ k : d, f (lam k) * ‖φ (b k)‖ ^ 2 := by
  set u := hρ.eigenvectorBasis
  set μ := hρ.eigenvalues
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hexp : ∀ i : d, φ (u i) = ∑ k : d, ⟪b k, u i⟫_ℂ * φ (b k) := fun i ↦ by
    conv_lhs => rw [← b.sum_repr' (u i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hf : ∀ i k : d, (f (μ i) : ℂ) * ⟪b k, u i⟫_ℂ = (f (lam k) : ℂ) * ⟪b k, u i⟫_ℂ := by
    intro i k
    by_cases hik : ⟪b k, u i⟫_ℂ = 0
    · simp [hik]
    · exact congrArg (fun x : ℝ ↦ (f x : ℂ) * ⟪b k, u i⟫_ℂ)
        (eigenvalue_eq_of_inner_ne_zero hρ b lam h hik)
  have horth_sum : ∀ k k' : d, ∑ i : d, ⟪b k, u i⟫_ℂ * ⟪u i, b k'⟫_ℂ =
      if k = k' then 1 else 0 :=
    fun k k' ↦ (u.sum_inner_mul_inner (b k) (b k')).trans (b.inner_eq_ite k k')
  have hC : (∑ i : d, ((f (μ i) * ‖φ (u i)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ k : d, ((f (lam k) * ‖φ (b k)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_mul, hnorm, hexp, RCLike.star_def, map_sum, map_mul, inner_conj_symm]
    calc ∑ i : d, (f (μ i) : ℂ) *
          ((∑ k : d, ⟪b k, u i⟫_ℂ * φ (b k)) * (∑ k' : d, ⟪u i, b k'⟫_ℂ * star (φ (b k'))))
        = ∑ i : d, ∑ k : d, ∑ k' : d,
            ((f (lam k) : ℂ) * φ (b k) * star (φ (b k'))) *
              (⟪b k, u i⟫_ℂ * ⟪u i, b k'⟫_ℂ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
          have h1 : (f (μ i) : ℂ) * (⟪b k, u i⟫_ℂ * φ (b k) * (⟪u i, b k'⟫_ℂ * star (φ (b k')))) =
              ((f (μ i) : ℂ) * ⟪b k, u i⟫_ℂ) * φ (b k) * star (φ (b k')) * ⟪u i, b k'⟫_ℂ := by ring
          rw [h1, hf i k]
          ring
      _ = ∑ k : d, ∑ k' : d, ((f (lam k) : ℂ) * φ (b k) * star (φ (b k'))) *
            (∑ i : d, ⟪b k, u i⟫_ℂ * ⟪u i, b k'⟫_ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k' _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k : d, (f (lam k) : ℂ) * (φ (b k) * star (φ (b k))) := by
          simp_rw [horth_sum]
          simp [mul_assoc]
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum] using hC)

private lemma sum_weight_mul_sq_norm_inner_eq_of_orthonormalBasis {ρ H : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (lam : d → ℝ)
    (h : ∀ i, ρ.toEuclideanLin (b i) = (lam i : ℂ) • b i) (w : ℝ → ℝ → ℝ) :
    ∑ i : d, ∑ j : d, w (hρ.eigenvalues i) (hρ.eigenvalues j) *
        ‖⟪hρ.eigenvectorBasis i, H.toEuclideanLin (hρ.eigenvectorBasis j)⟫_ℂ‖ ^ 2 =
      ∑ i : d, ∑ j : d, w (lam i) (lam j) *
        ‖⟪b i, H.toEuclideanLin (b j)⟫_ℂ‖ ^ 2 := by
  set u := hρ.eigenvectorBasis
  set μ := hρ.eigenvalues
  have step1 : ∀ j : d,
      ∑ i : d, w (μ i) (μ j) * ‖⟪u i, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 =
        ∑ k : d, w (lam k) (μ j) * ‖⟪b k, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 := fun j ↦ by
    let φ : EuclideanSpace ℂ d →ₗ[ℂ] ℂ := (innerSL ℂ (H.toEuclideanLin (u j))).toLinearMap
    have hφ : ∀ x : EuclideanSpace ℂ d, ‖φ x‖ = ‖⟪x, H.toEuclideanLin (u j)⟫_ℂ‖ := fun x ↦ by
      rw [← norm_inner_symm]
      rfl
    simpa only [hφ] using sum_real_mul_sq_norm_linear_eq hρ b lam h (fun x ↦ w x (μ j)) φ
  calc ∑ i : d, ∑ j : d, w (μ i) (μ j) * ‖⟪u i, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2
      = ∑ j : d, ∑ i : d, w (μ i) (μ j) * ‖⟪u i, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 :=
        Finset.sum_comm
    _ = ∑ j : d, ∑ k : d, w (lam k) (μ j) * ‖⟪b k, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ step1 j
    _ = ∑ k : d, ∑ j : d, w (lam k) (μ j) * ‖⟪b k, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 :=
        Finset.sum_comm
    _ = ∑ k : d, ∑ l : d, w (lam k) (lam l) * ‖⟪b k, H.toEuclideanLin (b l)⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ sum_real_mul_sq_norm_linear_eq hρ b lam h
          (fun y ↦ w (lam k) y) ((innerSL ℂ (b k)).toLinearMap.comp H.toEuclideanLin)

end Helpers

/-! ### Quantum Fisher Information: Definition, Basis Independence, and SLD Variational Formula -/

section QuantumFisherInfo

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The quantum Fisher information $F_Q(\rho, H)$ of a state $\rho$ with respect to an observable
$H$, defined via the spectral decomposition of $\rho$ when $\rho$ is Hermitian and $0$ otherwise. -/
def quantumFisherInfo (ρ H : Matrix d d ℂ) : ℝ := by
  classical
  exact if hρ : ρ.IsHermitian then
    2 * ∑ i : d, ∑ j : d,
      (if hρ.eigenvalues i + hρ.eigenvalues j = 0 then 0
       else (hρ.eigenvalues i - hρ.eigenvalues j) ^ 2 /
         (hρ.eigenvalues i + hρ.eigenvalues j)) *
        ‖⟪hρ.eigenvectorBasis i, H.toEuclideanLin (hρ.eigenvectorBasis j)⟫_ℂ‖ ^ 2
  else 0

theorem quantumFisherInfo_of_isHermitian {ρ H : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    quantumFisherInfo ρ H =
      2 * ∑ i : d, ∑ j : d,
        (if hρ.eigenvalues i + hρ.eigenvalues j = 0 then 0
         else (hρ.eigenvalues i - hρ.eigenvalues j) ^ 2 /
           (hρ.eigenvalues i + hρ.eigenvalues j)) *
          ‖⟪hρ.eigenvectorBasis i, H.toEuclideanLin (hρ.eigenvectorBasis j)⟫_ℂ‖ ^ 2 := by
  classical
  exact dite_eq_left hρ

theorem quantumFisherInfo_of_not_isHermitian {ρ H : Matrix d d ℂ} (hρ : ¬ ρ.IsHermitian) :
    quantumFisherInfo ρ H = 0 := by
  classical
  exact dite_eq_right hρ

/-- The quantum Fisher information $F_Q(\rho, H)$ is nonnegative for every positive semidefinite
matrix $\rho$. -/
theorem quantumFisherInfo_nonneg {ρ H : Matrix d d ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ quantumFisherInfo ρ H := by
  rw [quantumFisherInfo_of_isHermitian hρ.isHermitian]
  refine mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (fisherWeight_nonneg (hρ.eigenvalues_nonneg i) (hρ.eigenvalues_nonneg j))
    (sq_nonneg _)

/-- Basis independence of quantum Fisher information: for any orthonormal basis `b` of
eigenvectors of $\rho$ with real eigenvalues `lam`, $F_Q(\rho, H)$ is given by the same
spectral double sum in `b`. -/
theorem quantumFisherInfo_eq_sum_of_orthonormalBasis {ρ H : Matrix d d ℂ}
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (lam : d → ℝ)
    (h : ∀ i, ρ.toEuclideanLin (b i) = (lam i : ℂ) • b i) :
    quantumFisherInfo ρ H =
      2 * ∑ i : d, ∑ j : d,
        (if lam i + lam j = 0 then 0
         else (lam i - lam j) ^ 2 / (lam i + lam j)) *
          ‖⟪b i, H.toEuclideanLin (b j)⟫_ℂ‖ ^ 2 := by
  have hρ : ρ.IsHermitian := isHermitian_of_toEuclideanLin_orthonormalBasis b lam h
  rw [quantumFisherInfo_of_isHermitian hρ]
  exact congrArg (2 * ·)
    (sum_weight_mul_sq_norm_inner_eq_of_orthonormalBasis hρ b lam h fisherWeight)

/-- The symmetric logarithmic derivative (SLD) operator $L$ of $\rho$ with respect to $H$,
defined in the eigenbasis of $\rho$ and vanishing off the Hermitian locus. -/
def sldOperator (ρ H : Matrix d d ℂ) : Matrix d d ℂ := by
  classical
  exact if hρ : ρ.IsHermitian then
    (hρ.eigenvectorUnitary : Matrix d d ℂ) *
      (Matrix.of fun i j ↦
        if hρ.eigenvalues i + hρ.eigenvalues j = 0 then 0
        else (2 : ℂ) * Complex.I * ((hρ.eigenvalues i - hρ.eigenvalues j : ℝ) : ℂ) /
          ((hρ.eigenvalues i + hρ.eigenvalues j : ℝ) : ℂ) *
          ⟪hρ.eigenvectorBasis i, H.toEuclideanLin (hρ.eigenvectorBasis j)⟫_ℂ) *
      (hρ.eigenvectorUnitary : Matrix d d ℂ)ᴴ
  else 0

theorem sldOperator_of_isHermitian {ρ H : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    sldOperator ρ H =
      (hρ.eigenvectorUnitary : Matrix d d ℂ) *
        (Matrix.of fun i j ↦
          if hρ.eigenvalues i + hρ.eigenvalues j = 0 then 0
          else (2 : ℂ) * Complex.I * ((hρ.eigenvalues i - hρ.eigenvalues j : ℝ) : ℂ) /
            ((hρ.eigenvalues i + hρ.eigenvalues j : ℝ) : ℂ) *
            ⟪hρ.eigenvectorBasis i, H.toEuclideanLin (hρ.eigenvectorBasis j)⟫_ℂ) *
        (hρ.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
  classical
  exact dite_eq_left hρ

theorem sldOperator_of_not_isHermitian {ρ H : Matrix d d ℂ} (hρ : ¬ ρ.IsHermitian) :
    sldOperator ρ H = 0 := by
  classical
  exact dite_eq_right hρ

/-- The SLD operator `sldOperator ρ H` is Hermitian whenever `H` is Hermitian. -/
theorem isHermitian_sldOperator {ρ H : Matrix d d ℂ} (hH : H.IsHermitian) :
    (sldOperator ρ H).IsHermitian := by
  by_cases hρ : ρ.IsHermitian
  · rw [sldOperator_of_isHermitian hρ]
    set M : Matrix d d ℂ := Matrix.of fun i j ↦
      if hρ.eigenvalues i + hρ.eigenvalues j = 0 then 0
      else (2 : ℂ) * Complex.I * ((hρ.eigenvalues i - hρ.eigenvalues j : ℝ) : ℂ) /
        ((hρ.eigenvalues i + hρ.eigenvalues j : ℝ) : ℂ) *
        ⟪hρ.eigenvectorBasis i, H.toEuclideanLin (hρ.eigenvectorBasis j)⟫_ℂ
    have hM : M.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, M, Matrix.of_apply]
      rw [add_comm (hρ.eigenvalues j) (hρ.eigenvalues i)]
      split_ifs with h0
      · simp
      · have hHji : star ⟪hρ.eigenvectorBasis j,
            H.toEuclideanLin (hρ.eigenvectorBasis i)⟫_ℂ =
            ⟪hρ.eigenvectorBasis i, H.toEuclideanLin (hρ.eigenvectorBasis j)⟫_ℂ := by
          rw [RCLike.star_def, inner_conj_symm,
            Matrix.isSymmetric_toEuclideanLin_iff.mpr hH]
        simp only [star_mul, star_div₀, RCLike.star_def, Complex.conj_ofNat, Complex.conj_I,
          Complex.conj_ofReal, hHji]
        push_cast
        ring
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hM.eq, Matrix.mul_assoc]
  · rw [sldOperator_of_not_isHermitian hρ]
    exact Matrix.isHermitian_zero

private lemma sld_variational_identity {ρ H L : Matrix d d ℂ} (hρ : ρ.PosSemidef)
    (hL : L.IsHermitian) :
    2 * RCLike.re (Complex.I • (ρ * H - H * ρ) * L).trace - RCLike.re (ρ * L * L).trace =
      quantumFisherInfo ρ H -
        ∑ i : d, ∑ j : d,
          ((hρ.isHermitian.eigenvalues i + hρ.isHermitian.eigenvalues j) / 2) *
            ‖⟪hρ.isHermitian.eigenvectorBasis i,
                L.toEuclideanLin (hρ.isHermitian.eigenvectorBasis j)⟫_ℂ -
              (if hρ.isHermitian.eigenvalues i + hρ.isHermitian.eigenvalues j = 0 then 0
               else (2 : ℂ) * Complex.I *
                 ((hρ.isHermitian.eigenvalues i - hρ.isHermitian.eigenvalues j : ℝ) : ℂ) /
                 ((hρ.isHermitian.eigenvalues i + hρ.isHermitian.eigenvalues j : ℝ) : ℂ) *
                 ⟪hρ.isHermitian.eigenvectorBasis i,
                   H.toEuclideanLin (hρ.isHermitian.eigenvectorBasis j)⟫_ℂ)‖ ^ 2 := by
  have hρH : ρ.IsHermitian := hρ.isHermitian
  obtain ⟨U, hU⟩ : ∃ U : Matrix d d ℂ, U = hρH.eigenvectorUnitary := ⟨_, rfl⟩
  set lam := hρH.eigenvalues
  set b := hρH.eigenvectorBasis
  obtain ⟨Htilde, hHtilde⟩ : ∃ Htilde : Matrix d d ℂ, Htilde = Uᴴ * H * U := ⟨_, rfl⟩
  obtain ⟨Ltilde, hLtilde⟩ : ∃ Ltilde : Matrix d d ℂ, Ltilde = Uᴴ * L * U := ⟨_, rfl⟩
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hρH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hρH.eigenvectorUnitary
  have hUU'_mul : ∀ A : Matrix d d ℂ, U * (Uᴴ * A) = A := fun A ↦ by
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hspec : ρ = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ := by
    have hs := hρH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, ← hU] at hs
  have hH_entry : ∀ i j : d, Htilde i j = ⟪b i, H.toEuclideanLin (b j)⟫_ℂ := fun i j ↦ by
    rw [hHtilde, hU]
    exact (inner_toEuclideanLin_eigenvectorBasis hρH H i j).symm
  have hL_entry : ∀ i j : d, Ltilde i j = ⟪b i, L.toEuclideanLin (b j)⟫_ℂ := fun i j ↦ by
    rw [hLtilde, hU]
    exact (inner_toEuclideanLin_eigenvectorBasis hρH L i j).symm
  have hL_herm : ∀ i j : d, Ltilde j i = star (Ltilde i j) := fun i j ↦ by
    have hLt : Ltilde.IsHermitian := by
      rw [hLtilde]
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hL.eq, Matrix.mul_assoc]
    exact (congr_fun₂ hLt j i).symm.trans (Matrix.conjTranspose_apply Ltilde i j)
  have htr1 : (Complex.I • (ρ * H - H * ρ) * L).trace =
      ∑ i : d, ∑ j : d, Complex.I * ((lam i - lam j : ℝ) : ℂ) * Htilde i j * star (Ltilde i j) := by
    have hconj : Complex.I • (ρ * H - H * ρ) * L =
        U * (Complex.I • (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Htilde -
          Htilde * Matrix.diagonal (fun i ↦ (lam i : ℂ))) * Ltilde) * Uᴴ := by
      rw [hHtilde, hLtilde]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc, hUU'_mul, hUU', Matrix.mul_one]
      rw [← Matrix.mul_assoc U _ (Uᴴ * (H * L)), ← Matrix.mul_assoc (U * _) Uᴴ (H * L),
        ← Matrix.mul_assoc U _ (Uᴴ * L), ← Matrix.mul_assoc (U * _) Uᴴ L, ← hspec]
    rw [hconj, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, smul_eq_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hL_herm i j]
    push_cast
    ring
  have htr2 : RCLike.re (ρ * L * L).trace =
      ∑ i : d, ∑ j : d, ((lam i + lam j) / 2) * ‖Ltilde i j‖ ^ 2 := by
    have hconj : ρ * L * L =
        U * (Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Ltilde * Ltilde) * Uᴴ := by
      rw [hLtilde]
      simp only [Matrix.mul_assoc, hUU'_mul, hUU', Matrix.mul_one]
      rw [← Matrix.mul_assoc U _ (Uᴴ * (L * L)), ← Matrix.mul_assoc (U * _) Uᴴ (L * L), ← hspec]
    have hsum : (ρ * L * L).trace =
        ∑ i : d, ∑ j : d, (lam i : ℂ) * (Ltilde i j * star (Ltilde i j)) := by
      rw [hconj, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hL_herm i j]
      ring
    have hnorm : ∀ i j : d, (lam i : ℂ) * (Ltilde i j * star (Ltilde i j)) =
        ((lam i * ‖Ltilde i j‖ ^ 2 : ℝ) : ℂ) := fun i j ↦ by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    simp_rw [hsum, hnorm, map_sum, RCLike.re_to_complex, Complex.ofReal_re]
    have hsym : ∑ i : d, ∑ j : d, lam i * ‖Ltilde i j‖ ^ 2 =
        ∑ i : d, ∑ j : d, lam j * ‖Ltilde i j‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hL_herm j i, norm_star]
    have hsplit : ∀ i j : d, ((lam i + lam j) / 2) * ‖Ltilde i j‖ ^ 2 =
        (1 / 2 : ℝ) * (lam i * ‖Ltilde i j‖ ^ 2) + (1 / 2 : ℝ) * (lam j * ‖Ltilde i j‖ ^ 2) :=
      fun i j ↦ by ring
    have h1 : (∑ i : d, ∑ j : d, (1 / 2 : ℝ) * (lam i * ‖Ltilde i j‖ ^ 2)) =
        (1 / 2 : ℝ) * ∑ i : d, ∑ j : d, lam i * ‖Ltilde i j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 : (∑ i : d, ∑ j : d, (1 / 2 : ℝ) * (lam j * ‖Ltilde i j‖ ^ 2)) =
        (1 / 2 : ℝ) * ∑ i : d, ∑ j : d, lam j * ‖Ltilde i j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [h1, h2, ← hsym]
    ring
  rw [htr1, htr2, quantumFisherInfo_of_isHermitian hρH]
  simp_rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hH_entry i j, ← hL_entry i j]
  have hnorm_sq : ∀ z w : ℂ, ‖z - w‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * RCLike.re (w * star z) + ‖w‖ ^ 2 := fun z w ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, RCLike.re_to_complex]
    ring
  split_ifs with h0
  · have hi0 : lam i = 0 := by linarith [hρ.eigenvalues_nonneg i, hρ.eigenvalues_nonneg j]
    have hj0 : lam j = 0 := by linarith [hρ.eigenvalues_nonneg i, hρ.eigenvalues_nonneg j]
    simp [hi0, hj0]
  · set c : ℂ := (2 : ℂ) * Complex.I * ((lam i - lam j : ℝ) : ℂ) / ((lam i + lam j : ℝ) : ℂ) *
      Htilde i j
    have hc_mul : ((lam i + lam j) / 2 : ℝ) * (2 * RCLike.re (c * star (Ltilde i j))) =
        2 * RCLike.re (Complex.I * ((lam i - lam j : ℝ) : ℂ) * Htilde i j * star (Ltilde i j)) := by
      have hre : ∀ (r : ℝ) (z : ℂ), r * RCLike.re z = RCLike.re ((r : ℂ) * z) := fun r z ↦ by
        simp
      rw [← mul_assoc, mul_comm ((lam i + lam j) / 2) 2, hre, hre]
      congr 1
      have h0C : ((lam i : ℂ) + (lam j : ℂ)) ≠ 0 := by exact_mod_cast h0
      simp only [c]
      push_cast
      field_simp [h0C]
    have hc_norm : ((lam i + lam j) / 2 : ℝ) * ‖c‖ ^ 2 =
        2 * ((lam i - lam j) ^ 2 / (lam i + lam j) * ‖Htilde i j‖ ^ 2) := by
      simp only [c, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hpos : 0 < lam i + lam j :=
        lt_of_le_of_ne (add_nonneg (hρ.eigenvalues_nonneg i) (hρ.eigenvalues_nonneg j))
          (Ne.symm h0)
      rw [h2, abs_of_pos hpos, ← sq_abs (lam i - lam j)]
      field_simp [hpos.ne']
    rw [hnorm_sq (Ltilde i j) c]
    linarith

/-- **SLD variational inequality**: for any positive semidefinite state $\rho$, matrix $H$, and
Hermitian observable $L$, $2\,\mathrm{Re}\,\mathrm{Tr}(i(\rho H - H\rho)L) -
\mathrm{Re}\,\mathrm{Tr}(\rho L^2) \le F_Q(\rho, H)$. -/
theorem sld_variational_le {ρ H L : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hL : L.IsHermitian) :
    2 * RCLike.re (Complex.I • (ρ * H - H * ρ) * L).trace - RCLike.re (ρ * L * L).trace ≤
      quantumFisherInfo ρ H := by
  rw [sld_variational_identity hρ hL, sub_le_self_iff]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (div_nonneg (add_nonneg (hρ.eigenvalues_nonneg i) (hρ.eigenvalues_nonneg j))
    zero_le_two) (sq_nonneg _)

/-- **SLD variational equality**: equality holds in the SLD variational formula at
$L = \mathrm{sldOperator}(\rho, H)$. -/
theorem sld_variational_eq {ρ H : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hH : H.IsHermitian) :
    2 * RCLike.re (Complex.I • (ρ * H - H * ρ) * sldOperator ρ H).trace -
      RCLike.re (ρ * sldOperator ρ H * sldOperator ρ H).trace = quantumFisherInfo ρ H := by
  rw [sld_variational_identity hρ (isHermitian_sldOperator hH)]
  refine sub_eq_self.mpr (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
  rw [sldOperator_of_isHermitian hρ.isHermitian,
    inner_toEuclideanLin_conj_eigenvectorBasis hρ.isHermitian _ i j, Matrix.of_apply]
  simp

end QuantumFisherInfo

/-! ### Convexity of Quantum Fisher Information -/

section Convexity

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- For every Hermitian observable $H$, the map $\rho \mapsto F_Q(\rho, H)$ is convex on the
cone of positive semidefinite matrices. -/
theorem convexOn_quantumFisherInfo {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ConvexOn ℝ {ρ : Matrix d d ℂ | ρ.PosSemidef} (fun ρ ↦ quantumFisherInfo ρ H) := by
  refine ⟨fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb _ ↦ (hρ₁.smul ha).add (hρ₂.smul hb), ?_⟩
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb _
  set ρ := a • ρ₁ + b • ρ₂
  have hρ : ρ.PosSemidef := (hρ₁.smul ha).add (hρ₂.smul hb)
  set L := sldOperator ρ H
  have hL : L.IsHermitian := isHermitian_sldOperator hH
  let Φ : Matrix d d ℂ → ℝ := fun σ ↦
    2 * RCLike.re (Complex.I • (σ * H - H * σ) * L).trace - RCLike.re (σ * L * L).trace
  have hΦ_lin : Φ (a • ρ₁ + b • ρ₂) = a * Φ ρ₁ + b * Φ ρ₂ := by
    have h1 : Complex.I • ((a • ρ₁ + b • ρ₂) * H - H * (a • ρ₁ + b • ρ₂)) * L =
        a • (Complex.I • (ρ₁ * H - H * ρ₁) * L) +
          b • (Complex.I • (ρ₂ * H - H * ρ₂) * L) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_sub, smul_add, smul_comm Complex.I a, smul_comm Complex.I b]
      abel
    have h2 : (a • ρ₁ + b • ρ₂) * L * L = a • (ρ₁ * L * L) + b • (ρ₂ * L * L) := by
      simp only [Matrix.add_mul, Matrix.smul_mul]
    simp only [Φ, h1, h2, Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.smul_re]
    ring
  calc quantumFisherInfo (a • ρ₁ + b • ρ₂) H
      = Φ (a • ρ₁ + b • ρ₂) := (sld_variational_eq hρ hH).symm
    _ = a * Φ ρ₁ + b * Φ ρ₂ := hΦ_lin
    _ ≤ a * quantumFisherInfo ρ₁ H + b * quantumFisherInfo ρ₂ H :=
        add_le_add (mul_le_mul_of_nonneg_left (sld_variational_le hρ₁ hL) ha)
          (mul_le_mul_of_nonneg_left (sld_variational_le hρ₂ hL) hb)

/-- Jensen inequality for quantum Fisher information under finite convex mixtures of positive
semidefinite matrices. -/
theorem quantumFisherInfo_sum_smul_le {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    {ρ : ι → Matrix d d ℂ} {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hp0 : ∀ k ∈ s, 0 ≤ p k) (hp1 : ∑ k ∈ s, p k = 1)
    (hρ : ∀ k ∈ s, (ρ k).PosSemidef) :
    quantumFisherInfo (∑ k ∈ s, p k • ρ k) H ≤ ∑ k ∈ s, p k * quantumFisherInfo (ρ k) H :=
  (convexOn_quantumFisherInfo hH).map_sum_le hp0 hp1 hρ

end Convexity

/-! ### Pure-State Variance Identity and Unitary Covariance -/

section PureAndUnitary

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The quantum variance $\mathrm{Var}_\psi(H) = \langle\psi, H^2\psi\rangle -
\langle\psi, H\psi\rangle^2$ of an observable $H$ in a state vector $\psi$. -/
def pureStateVariance (H : Matrix d d ℂ) (ψ : EuclideanSpace ℂ d) : ℝ :=
  RCLike.re ⟪ψ, (H * H).toEuclideanLin ψ⟫_ℂ - (RCLike.re ⟪ψ, H.toEuclideanLin ψ⟫_ℂ) ^ 2

theorem pureStateVariance_def (H : Matrix d d ℂ) (ψ : EuclideanSpace ℂ d) :
    pureStateVariance H ψ =
      RCLike.re ⟪ψ, (H * H).toEuclideanLin ψ⟫_ℂ -
        (RCLike.re ⟪ψ, H.toEuclideanLin ψ⟫_ℂ) ^ 2 :=
  rfl

/-- For a unit vector $\psi \in \mathbb{C}^d$ and Hermitian $H$, the quantum Fisher information of
the pure state $\ket{\psi}\bra{\psi}$ equals $4\,\mathrm{Var}_\psi(H)$. -/
theorem quantumFisherInfo_pure {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ d} (hψ : ‖ψ‖ = 1) :
    quantumFisherInfo (Matrix.of fun i j ↦ ψ.ofLp i * star (ψ.ofLp j)) H =
      4 * pureStateVariance H ψ := by
  have hd : Nonempty d := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ψ = 0 := Subsingleton.elim _ _
    simp [h0] at hψ
  obtain ⟨i₀⟩ := hd
  set ρψ : Matrix d d ℂ := Matrix.of fun i j ↦ ψ.ofLp i * star (ψ.ofLp j)
  have horth : Orthonormal ℂ (({i₀} : Set d).domRestrict (fun _ ↦ ψ)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    have hij : (⟨i, hi⟩ : ({i₀} : Set d)) = ⟨j, hj⟩ := Subtype.ext (hi.trans hj.symm)
    simp [hij, inner_self_eq_norm_sq_to_K, hψ]
  obtain ⟨b, hb⟩ :=
    horth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  have hbi₀ : b i₀ = ψ := hb i₀ (Set.mem_singleton i₀)
  have hmulVec : ∀ x : EuclideanSpace ℂ d, ρψ.toEuclideanLin x = ⟪ψ, x⟫_ℂ • ψ := fun x ↦ by
    ext r
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ρψ, Matrix.of_apply,
      PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ψ.ofLp r * star (ψ.ofLp j) * x.ofLp j = x.ofLp j * star (ψ.ofLp j) * ψ.ofLp r
    ring
  let lam : d → ℝ := fun k ↦ if k = i₀ then 1 else 0
  have heig : ∀ k : d, ρψ.toEuclideanLin (b k) = (lam k : ℂ) • b k := fun k ↦ by
    rw [hmulVec (b k), ← hbi₀, b.inner_eq_ite]
    by_cases hk : k = i₀
    · subst hk
      simp [lam]
    · simp [lam, hk, Ne.symm hk]
  rw [quantumFisherInfo_eq_sum_of_orthonormalBasis b lam heig]
  have hwt : ∀ k l : d,
      (if lam k + lam l = 0 then (0 : ℝ)
       else (lam k - lam l) ^ 2 / (lam k + lam l)) *
        ‖⟪b k, H.toEuclideanLin (b l)⟫_ℂ‖ ^ 2 =
      (if k = i₀ ∧ l ≠ i₀ then ‖⟪ψ, H.toEuclideanLin (b l)⟫_ℂ‖ ^ 2
       else if k ≠ i₀ ∧ l = i₀ then ‖⟪b k, H.toEuclideanLin ψ⟫_ℂ‖ ^ 2 else 0) := by
    intro k l
    by_cases hk : k = i₀ <;> by_cases hl : l = i₀
    · subst hk hl
      simp [lam]
    · subst hk
      simp [lam, hl, hbi₀]
    · subst hl
      simp [lam, hk, hbi₀]
    · simp [lam, hk, hl]
  simp_rw [hwt]
  have hsymm : ∀ k : d, ‖⟪b k, H.toEuclideanLin ψ⟫_ℂ‖ = ‖⟪ψ, H.toEuclideanLin (b k)⟫_ℂ‖ :=
    fun k ↦ by rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hH (b k) ψ, norm_inner_symm]
  have hsplit : ∑ k : d, ∑ l : d,
      (if k = i₀ ∧ l ≠ i₀ then ‖⟪ψ, H.toEuclideanLin (b l)⟫_ℂ‖ ^ 2
       else if k ≠ i₀ ∧ l = i₀ then ‖⟪b k, H.toEuclideanLin ψ⟫_ℂ‖ ^ 2 else 0) =
      2 * ∑ l ∈ Finset.univ.erase i₀, ‖⟪ψ, H.toEuclideanLin (b l)⟫_ℂ‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrow0 : (∑ l : d, if i₀ = i₀ ∧ l ≠ i₀ then ‖⟪ψ, H.toEuclideanLin (b l)⟫_ℂ‖ ^ 2
        else if i₀ ≠ i₀ ∧ l = i₀ then ‖⟪b i₀, H.toEuclideanLin ψ⟫_ℂ‖ ^ 2 else 0) =
        ∑ l ∈ Finset.univ.erase i₀, ‖⟪ψ, H.toEuclideanLin (b l)⟫_ℂ‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : (if i₀ = i₀ ∧ i₀ ≠ i₀ then ‖⟪ψ, H.toEuclideanLin (b i₀)⟫_ℂ‖ ^ 2
          else if i₀ ≠ i₀ ∧ i₀ = i₀ then ‖⟪b i₀, H.toEuclideanLin ψ⟫_ℂ‖ ^ 2 else (0 : ℝ)) = 0 := by
        simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : l ≠ i₀ := (Finset.mem_erase.mp hl).1
      simp [hl']
    have hrows : ∑ k ∈ Finset.univ.erase i₀, ∑ l : d,
        (if k = i₀ ∧ l ≠ i₀ then ‖⟪ψ, H.toEuclideanLin (b l)⟫_ℂ‖ ^ 2
         else if k ≠ i₀ ∧ l = i₀ then ‖⟪b k, H.toEuclideanLin ψ⟫_ℂ‖ ^ 2 else 0) =
        ∑ k ∈ Finset.univ.erase i₀, ‖⟪ψ, H.toEuclideanLin (b k)⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp [hk', hsymm k]
    rw [hrow0, hrows, two_mul]
  have hparseval : ∑ l : d, ‖⟪b l, H.toEuclideanLin ψ⟫_ℂ‖ ^ 2 =
      RCLike.re ⟪ψ, (H * H).toEuclideanLin ψ⟫_ℂ := by
    rw [b.sum_sq_norm_inner_right (H.toEuclideanLin ψ)]
    have hinner : ⟪H.toEuclideanLin ψ, H.toEuclideanLin ψ⟫_ℂ =
        ⟪ψ, (H * H).toEuclideanLin ψ⟫_ℂ := by
      rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hH ψ (H.toEuclideanLin ψ)]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [← hinner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hparseval' : ∑ l ∈ Finset.univ.erase i₀, ‖⟪ψ, H.toEuclideanLin (b l)⟫_ℂ‖ ^ 2 =
      pureStateVariance H ψ := by
    have hsymm : ∀ l : d, ‖⟪ψ, H.toEuclideanLin (b l)⟫_ℂ‖ = ‖⟪b l, H.toEuclideanLin ψ⟫_ℂ‖ :=
      fun l ↦ by rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hH ψ (b l), norm_inner_symm]
    simp_rw [hsymm]
    have hadd := Finset.add_sum_erase Finset.univ
      (fun l ↦ ‖⟪b l, H.toEuclideanLin ψ⟫_ℂ‖ ^ 2) (Finset.mem_univ i₀)
    rw [hparseval, hbi₀] at hadd
    have him : (⟪ψ, H.toEuclideanLin ψ⟫_ℂ).im = 0 := by
      have hconj : star ⟪H.toEuclideanLin ψ, ψ⟫_ℂ = ⟪ψ, H.toEuclideanLin ψ⟫_ℂ :=
        inner_conj_symm _ _
      rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hH ψ ψ, RCLike.star_def,
        Complex.ext_iff, Complex.conj_im] at hconj
      linarith [hconj.2]
    have hnorm_re : ‖⟪ψ, H.toEuclideanLin ψ⟫_ℂ‖ ^ 2 =
        (RCLike.re ⟪ψ, H.toEuclideanLin ψ⟫_ℂ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, mul_zero, add_zero, sq]
      rfl
    rw [hnorm_re] at hadd
    rw [pureStateVariance_def]
    linarith
  rw [hsplit, hparseval']
  ring

/-- **Unitary covariance of quantum Fisher information**:
$F_Q(U\rho U^\dagger, H) = F_Q(\rho, U^\dagger H U)$. -/
theorem quantumFisherInfo_conj_unitary (U : Matrix.unitaryGroup d ℂ) {ρ H : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) :
    quantumFisherInfo ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) H =
      quantumFisherInfo ρ ((U : Matrix d d ℂ)ᴴ * H * (U : Matrix d d ℂ)) := by
  have hρH : ρ.IsHermitian := hρ.isHermitian
  set u := hρH.eigenvectorBasis
  set lam := hρH.eigenvalues
  set e : EuclideanSpace ℂ d ≃ₗᵢ[ℂ] EuclideanSpace ℂ d :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv U
  set b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d) := u.map e
  have hUU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self U
  have heig : ∀ i : d,
      ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ).toEuclideanLin (b i) =
        (lam i : ℂ) • b i := fun i ↦ by
    simp only [b, OrthonormalBasis.map_apply, e]
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    change ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ).toEuclideanLin
        ((U : Matrix d d ℂ).toEuclideanLin (u i)) =
      (lam i : ℂ) • (U : Matrix d d ℂ).toEuclideanLin (u i)
    have hcomp : ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ).toEuclideanLin
        ((U : Matrix d d ℂ).toEuclideanLin (u i)) =
        (U : Matrix d d ℂ).toEuclideanLin (ρ.toEuclideanLin (u i)) := by
      simp only [Matrix.toEuclideanLin]
      rw [Matrix.mul_assoc (U : Matrix d d ℂ) ρ (U : Matrix d d ℂ)ᴴ, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        ← LinearMap.comp_apply ((Matrix.toLpLin 2 2) (U : Matrix d d ℂ)ᴴ),
        ← Matrix.toLpLin_mul_same, hUU, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hcomp]
    have hu_eig : ρ.toEuclideanLin (u i) = (lam i : ℂ) • u i :=
      hρH.toEuclideanLin_eigenvectorBasis i
    rw [hu_eig, map_smul]
  rw [quantumFisherInfo_eq_sum_of_orthonormalBasis b lam heig,
    quantumFisherInfo_of_isHermitian hρH]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  have hinner : ⟪b i, H.toEuclideanLin (b j)⟫_ℂ =
      ⟪u i, ((U : Matrix d d ℂ)ᴴ * H * (U : Matrix d d ℂ)).toEuclideanLin (u j)⟫_ℂ := by
    simp only [b, OrthonormalBasis.map_apply, e]
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    change ⟪(U : Matrix d d ℂ).toEuclideanLin (u i),
        H.toEuclideanLin ((U : Matrix d d ℂ).toEuclideanLin (u j))⟫_ℂ =
      ⟪u i, ((U : Matrix d d ℂ)ᴴ * H * (U : Matrix d d ℂ)).toEuclideanLin (u j)⟫_ℂ
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hinner]

/-- **Hamiltonian-commuting unitary invariance**: if $[U, H] = 0$, then
$F_Q(U\rho U^\dagger, H) = F_Q(\rho, H)$. -/
theorem quantumFisherInfo_conj_unitary_of_commute (U : Matrix.unitaryGroup d ℂ)
    {ρ H : Matrix d d ℂ} (hρ : ρ.PosSemidef)
    (hcomm : Commute (U : Matrix d d ℂ) H) :
    quantumFisherInfo ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) H =
      quantumFisherInfo ρ H := by
  have hUU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self U
  rw [quantumFisherInfo_conj_unitary U hρ, Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc,
    hUU, Matrix.one_mul]

/-- The quantum Fisher information vanishes on the maximally mixed state $(\dim d)^{-1} I$. -/
theorem quantumFisherInfo_inv_card_smul_one (H : Matrix d d ℂ) :
    quantumFisherInfo ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)) H = 0 := by
  set b := EuclideanSpace.basisFun d ℂ
  have heig : ∀ i : d,
      ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)).toEuclideanLin (b i) =
        (((Fintype.card d : ℝ)⁻¹ : ℝ) : ℂ) • b i := fun i ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
    rfl
  rw [quantumFisherInfo_eq_sum_of_orthonormalBasis b (fun _ ↦ (Fintype.card d : ℝ)⁻¹) heig]
  simp

end PureAndUnitary

/-! ### Continuity of Quantum Fisher Information on Positive Semidefinite Matrices -/

section Continuity

private def lyapunovMatrix {d : Type*} [DecidableEq d] (σ : Matrix d d ℂ) :
    Matrix (d × d) (d × d) ℂ :=
  σ ⊗ₖ (1 : Matrix d d ℂ) + (1 : Matrix d d ℂ) ⊗ₖ σᵀ

private lemma posDef_lyapunovMatrix {d : Type*} [Finite d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.PosDef) :
    (lyapunovMatrix σ).PosDef := by
  cases nonempty_fintype d
  exact (hσ.kronecker Matrix.PosDef.one).add (Matrix.PosDef.one.kronecker hσ.transpose)

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma kronecker_lyapunov_mulVec (σ Y : Matrix d d ℂ) (r c : d) :
    (lyapunovMatrix σ *ᵥ (fun p : d × d ↦ Y p.1 p.2)) (r, c) = (σ * Y + Y * σ) r c := by
  simp only [lyapunovMatrix, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.transpose_apply, Fintype.sum_prod_type, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  · rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [mul_comm]

private lemma quantumFisherInfo_posDef_eq_lyapunov {σ : Matrix d d ℂ} (hσ : σ.PosDef)
    (H : Matrix d d ℂ) :
    quantumFisherInfo σ H =
      2 * RCLike.re (star (fun p : d × d ↦ (σ * H - H * σ) p.1 p.2) ⬝ᵥ
        ((lyapunovMatrix σ)⁻¹ *ᵥ (fun p : d × d ↦ (σ * H - H * σ) p.1 p.2))) := by
  have hσH : σ.IsHermitian := hσ.isHermitian
  obtain ⟨U, hU⟩ : ∃ U : Matrix d d ℂ, U = hσH.eigenvectorUnitary := ⟨_, rfl⟩
  set μ := hσH.eigenvalues
  set b := hσH.eigenvectorBasis
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hσH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hσH.eigenvectorUnitary
  have hUU_mul : ∀ A : Matrix d d ℂ, Uᴴ * (U * A) = A := fun A ↦ by
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hUU'_mul : ∀ A : Matrix d d ℂ, U * (Uᴴ * A) = A := fun A ↦ by
    rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hspec : σ = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
    have hs := hσH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, ← hU] at hs
  obtain ⟨Htilde, hHtilde⟩ : ∃ Htilde : Matrix d d ℂ, Htilde = Uᴴ * H * U := ⟨_, rfl⟩
  let MY : Matrix d d ℂ := Matrix.of fun i j ↦
    ((μ i - μ j : ℝ) : ℂ) / ((μ i + μ j : ℝ) : ℂ) * Htilde i j
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix d d ℂ, Y = U * MY * Uᴴ := ⟨_, rfl⟩
  have hμ_pos : ∀ i j : d, μ i + μ j ≠ 0 := fun i j ↦
    (add_pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)).ne'
  have hX : σ * H - H * σ =
      U * (Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Htilde -
        Htilde * Matrix.diagonal (fun i ↦ (μ i : ℂ))) * Uᴴ := by
    rw [hHtilde]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hUU'_mul, hUU', Matrix.mul_one]
    rw [← Matrix.mul_assoc U _ (Uᴴ * H), ← Matrix.mul_assoc (U * _) Uᴴ H,
      ← Matrix.mul_assoc U _ Uᴴ, ← hspec]
  have hlyap_eq : σ * Y + Y * σ = σ * H - H * σ := by
    have h1 : σ * Y + Y * σ =
        U * (Matrix.diagonal (fun i ↦ (μ i : ℂ)) * MY +
          MY * Matrix.diagonal (fun i ↦ (μ i : ℂ))) * Uᴴ := by
      rw [hspec, hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hUU_mul]
    have hmid : Matrix.diagonal (fun i ↦ (μ i : ℂ)) * MY +
        MY * Matrix.diagonal (fun i ↦ (μ i : ℂ)) =
        Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Htilde -
          Htilde * Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
      ext i j
      simp only [MY, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
      have h0C : ((μ i + μ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ_pos i j)
      push_cast at h0C ⊢
      field_simp [h0C]
    rw [h1, hX, hmid]
  have hmulVec_eq : lyapunovMatrix σ *ᵥ (fun p : d × d ↦ Y p.1 p.2) =
      fun p : d × d ↦ (σ * H - H * σ) p.1 p.2 := by
    ext ⟨r, c⟩
    rw [kronecker_lyapunov_mulVec, hlyap_eq]
  have hinv_eq : (lyapunovMatrix σ)⁻¹ *ᵥ (fun p : d × d ↦ (σ * H - H * σ) p.1 p.2) =
      fun p : d × d ↦ Y p.1 p.2 := by
    have hdet : IsUnit (lyapunovMatrix σ).det :=
      Ne.isUnit (posDef_lyapunovMatrix hσ).det_pos.ne'
    rw [← hmulVec_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hinv_eq]
  have hdot : star (fun p : d × d ↦ (σ * H - H * σ) p.1 p.2) ⬝ᵥ
      (fun p : d × d ↦ Y p.1 p.2) =
      ((σ * H - H * σ)ᴴ * Y).trace := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
  have htr : ((σ * H - H * σ)ᴴ * Y).trace =
      ∑ i : d, ∑ j : d,
        (((μ i - μ j) ^ 2 / (μ i + μ j) * ‖⟪b i, H.toEuclideanLin (b j)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : (σ * H - H * σ)ᴴ * Y =
        U * ((Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Htilde -
          Htilde * Matrix.diagonal (fun i ↦ (μ i : ℂ)))ᴴ * MY) * Uᴴ := by
      rw [hX, hY]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        hUU_mul]
    rw [hconj, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace]
    simp only [MY, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hH_entry : Htilde i j = ⟪b i, H.toEuclideanLin (b j)⟫_ℂ := by
      rw [hHtilde, hU]
      exact (inner_toEuclideanLin_eigenvectorBasis hσH H i j).symm
    rw [← hH_entry]
    have hnorm : star (Htilde i j) * Htilde i j = ((‖Htilde i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h0C : ((μ i + μ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ_pos i j)
    simp only [star_sub, star_mul, RCLike.star_def, Complex.conj_ofReal]
    push_cast at h0C hnorm ⊢
    rw [← hnorm]
    field_simp [h0C]
    rw [← RCLike.star_def]
    ring
  rw [hdot, htr, quantumFisherInfo_of_isHermitian hσH]
  simp_rw [map_sum, RCLike.re_to_complex, Complex.ofReal_re]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  have hpos' : hσH.eigenvalues i + hσH.eigenvalues j ≠ 0 := hμ_pos i j
  simp [hpos', μ, b]

private lemma continuousOn_quantumFisherInfo_posDef (H : Matrix d d ℂ) :
    ContinuousOn (fun ρ : Matrix d d ℂ ↦ quantumFisherInfo ρ H)
      {ρ : Matrix d d ℂ | ρ.PosDef} := by
  let g : Matrix d d ℂ → ℝ := fun σ ↦
    2 * RCLike.re (star (fun p : d × d ↦ (σ * H - H * σ) p.1 p.2) ⬝ᵥ
      ((lyapunovMatrix σ)⁻¹ *ᵥ (fun p : d × d ↦ (σ * H - H * σ) p.1 p.2)))
  have hg : ContinuousOn g {σ : Matrix d d ℂ | σ.PosDef} := by
    intro σ hσ
    have hK_cont : Continuous (lyapunovMatrix (d := d)) := by
      refine Continuous.add ?_ ?_
      · exact continuous_matrix fun i j ↦
          (continuous_id.matrix_elem i.1 j.1).mul continuous_const
      · exact continuous_matrix fun i j ↦
          continuous_const.mul (continuous_id.matrix_transpose.matrix_elem i.2 j.2)
    have hinv_ring : ContinuousAt Ring.inverse (lyapunovMatrix σ).det := by
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_id.inv₀ (posDef_lyapunovMatrix hσ).det_pos.ne'
    have hinv_cont : ContinuousAt (fun M : Matrix d d ℂ ↦ (lyapunovMatrix M)⁻¹) σ :=
      (continuousAt_matrix_inv _ hinv_ring).comp hK_cont.continuousAt
    have hx_cont : Continuous (fun M : Matrix d d ℂ ↦
        fun p : d × d ↦ (M * H - H * M) p.1 p.2) :=
      continuous_pi fun p ↦
        ((continuous_id.matrix_mul continuous_const).sub
          (continuous_const.matrix_mul continuous_id)).matrix_elem p.1 p.2
    have hmulVec_cont : ContinuousAt (fun M : Matrix d d ℂ ↦
        (lyapunovMatrix M)⁻¹ *ᵥ (fun p : d × d ↦ (M * H - H * M) p.1 p.2)) σ := by
      refine continuousAt_pi.mpr fun p ↦ continuousAt_sum Finset.univ fun q _ ↦ ?_
      exact ((continuous_id.matrix_elem p q).continuousAt.comp hinv_cont).mul
        ((continuous_apply q).continuousAt.comp hx_cont.continuousAt)
    have hdot_cont : ContinuousAt (fun M : Matrix d d ℂ ↦
        star (fun p : d × d ↦ (M * H - H * M) p.1 p.2) ⬝ᵥ
          ((lyapunovMatrix M)⁻¹ *ᵥ (fun p : d × d ↦ (M * H - H * M) p.1 p.2))) σ := by
      refine continuousAt_sum Finset.univ fun p _ ↦ ?_
      exact (continuous_star.continuousAt.comp
        ((continuous_apply p).continuousAt.comp hx_cont.continuousAt)).mul
        ((continuous_apply p).continuousAt.comp hmulVec_cont)
    exact (continuousAt_const.mul (RCLike.continuous_re.continuousAt.comp
      hdot_cont)).continuousWithinAt
  exact hg.congr fun σ hσ ↦ quantumFisherInfo_posDef_eq_lyapunov hσ H

private lemma quantumFisherInfo_sub_add_smul_one_le {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef)
    (H : Matrix d d ℂ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ quantumFisherInfo ρ H - quantumFisherInfo (ρ + ε • (1 : Matrix d d ℂ)) H ∧
      quantumFisherInfo ρ H - quantumFisherInfo (ρ + ε • (1 : Matrix d d ℂ)) H ≤
        4 * (Fintype.card d : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ε := by
  have hρH : ρ.IsHermitian := hρ.isHermitian
  set u := hρH.eigenvectorBasis
  set lam := hρH.eigenvalues
  have hlam : ∀ i : d, 0 ≤ lam i := hρ.eigenvalues_nonneg
  have hu : ∀ i : d, ρ.toEuclideanLin (u i) = (lam i : ℂ) • u i :=
    hρH.toEuclideanLin_eigenvectorBasis
  have heig_pert : ∀ i : d,
      (ρ + ε • (1 : Matrix d d ℂ)).toEuclideanLin (u i) =
        ((lam i + ε : ℝ) : ℂ) • u i := fun i ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, hu i, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      ← add_smul]
    push_cast
    rfl
  have hpos : ∀ i j : d, lam i + ε + (lam j + ε) ≠ 0 := fun i j ↦ by
    linarith [hlam i, hlam j]
  have hdiff : quantumFisherInfo ρ H - quantumFisherInfo (ρ + ε • (1 : Matrix d d ℂ)) H =
      2 * ∑ i : d, ∑ j : d,
        (fisherWeight (lam i) (lam j) - (lam i - lam j) ^ 2 / (lam i + lam j + 2 * ε)) *
          ‖⟪u i, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 := by
    rw [quantumFisherInfo_of_isHermitian hρH,
      quantumFisherInfo_eq_sum_of_orthonormalBasis u (fun i ↦ lam i + ε) heig_pert,
      ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [fisherWeight, hpos i j, ↓reduceIte]
    have h1 : lam i + ε - (lam j + ε) = lam i - lam j := by ring
    have h2 : lam i + ε + (lam j + ε) = lam i + lam j + 2 * ε := by ring
    rw [h1, h2]
    ring
  rw [hdiff]
  refine ⟨mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (fisherWeight_sub_pert_nonneg (hlam i) (hlam j) hε) (sq_nonneg _)), ?_⟩
  have hterm : ∑ i : d, ∑ j : d,
      (fisherWeight (lam i) (lam j) - (lam i - lam j) ^ 2 / (lam i + lam j + 2 * ε)) *
        ‖⟪u i, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 ≤
      (2 * ε) * ∑ i : d, ∑ j : d, ‖⟪u i, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (fisherWeight_sub_pert_le (hlam i) (hlam j) hε) (sq_nonneg _)
  have hnorm_sum : ∑ i : d, ∑ j : d, ‖⟪u i, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2 ≤
      (Fintype.card d : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : d, ∑ i : d, ‖⟪u i, H.toEuclideanLin (u j)⟫_ℂ‖ ^ 2
        = ∑ j : d, ‖H.toEuclideanLin (u j)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ u.sum_sq_norm_inner_right (H.toEuclideanLin (u j))
      _ ≤ ∑ _j : d, ‖H.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle := ContinuousLinearMap.le_opNorm H.toEuclideanLin.toContinuousLinearMap (u j)
          rw [u.orthonormal.norm_eq_one j, mul_one] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (Fintype.card d : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith [hterm, mul_nonneg (show 0 ≤ 2 * ε by positivity) (sub_nonneg.mpr hnorm_sum)]

/-- **Continuity of quantum Fisher information**: for every matrix $H$, the map
$\rho \mapsto F_Q(\rho, H)$ is continuous on the positive semidefinite cone. -/
theorem continuousOn_quantumFisherInfo (H : Matrix d d ℂ) :
    ContinuousOn (fun ρ : Matrix d d ℂ ↦ quantumFisherInfo ρ H)
      {ρ : Matrix d d ℂ | ρ.PosSemidef} := by
  rw [continuousOn_iff]
  intro ρ₀ hρ₀ V hV hfV
  obtain ⟨η, hη, hballV⟩ := Metric.isOpen_iff.mp hV _ hfV
  set C : ℝ := 4 * (Fintype.card d : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ ^ 2
  have hC : 0 ≤ C := by positivity
  set ε : ℝ := (η / 3) / (C + 1)
  have hε : 0 < ε := by positivity
  have hCε : C * ε < η / 3 := by
    calc C * ε = (η / 3) * (C / (C + 1)) := by ring
      _ < (η / 3) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one C))
          (by positivity)
      _ = η / 3 := mul_one _
  have hcont_pert : ContinuousOn
      (fun ρ : Matrix d d ℂ ↦ quantumFisherInfo (ρ + ε • (1 : Matrix d d ℂ)) H)
      {ρ : Matrix d d ℂ | ρ.PosSemidef} :=
    (continuousOn_quantumFisherInfo_posDef H).comp
      (continuous_id.add continuous_const).continuousOn fun _ hρ ↦
      posSemidef_add_posDef hρ (Matrix.PosDef.one.smul hε)
  obtain ⟨U, hU, hρ₀U, hUball⟩ := continuousOn_iff.mp hcont_pert ρ₀ hρ₀
    (Metric.ball (quantumFisherInfo (ρ₀ + ε • (1 : Matrix d d ℂ)) H) (η / 3))
    Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
  refine ⟨U, hU, hρ₀U, ?_⟩
  rintro ρ ⟨hρU, hρs⟩
  refine hballV ?_
  have h1 := quantumFisherInfo_sub_add_smul_one_le hρs H hε
  have h2 := quantumFisherInfo_sub_add_smul_one_le hρ₀ H hε
  have hUball' : quantumFisherInfo (ρ + ε • (1 : Matrix d d ℂ)) H ∈
      Metric.ball (quantumFisherInfo (ρ₀ + ε • (1 : Matrix d d ℂ)) H) (η / 3) :=
    hUball ⟨hρU, hρs⟩
  have h3 : |quantumFisherInfo (ρ + ε • (1 : Matrix d d ℂ)) H -
      quantumFisherInfo (ρ₀ + ε • (1 : Matrix d d ℂ)) H| < η / 3 := by
    rwa [Metric.mem_ball, Real.dist_eq] at hUball'
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  dsimp only
  have habs1 : |quantumFisherInfo ρ H - quantumFisherInfo (ρ + ε • (1 : Matrix d d ℂ)) H| ≤
      C * ε := by
    dsimp only [C]
    rw [abs_of_nonneg h1.1]
    exact h1.2
  have habs2 : |quantumFisherInfo ρ₀ H - quantumFisherInfo (ρ₀ + ε • (1 : Matrix d d ℂ)) H| ≤
      C * ε := by
    dsimp only [C]
    rw [abs_of_nonneg h2.1]
    exact h2.2
  constructor <;> linarith [abs_le.mp habs1, abs_le.mp habs2, abs_lt.mp h3]

end Continuity

/-! ### Maximal Quantum Fisher Information and the Coherence Coordinate `q3Coherence` -/

section CoherenceCoordinate

private lemma re_inner_diagonal_op {d : Type*} [Fintype d]
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (T : EuclideanSpace ℂ d →ₗ[ℂ] EuclideanSpace ℂ d)
    (c : d → ℝ) (hT : ∀ i : d, T (b i) = (c i : ℂ) • b i) (ψ : EuclideanSpace ℂ d) :
    RCLike.re ⟪ψ, T ψ⟫_ℂ = ∑ i : d, c i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
  classical
  have hc : ⟪ψ, T ψ⟫_ℂ = ∑ i : d, ((c i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← b.sum_repr' ψ]
    simp only [map_sum, map_smul, hT, smul_smul, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, ← mul_assoc, mul_comm (starRingEnd ℂ ⟪b i, ψ⟫_ℂ), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [hc, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

private lemma inner_half_sqrt_two_add {d : Type*} [Fintype d]
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (T : EuclideanSpace ℂ d →ₗ[ℂ] EuclideanSpace ℂ d) (c : d → ℝ)
    (hT : ∀ i : d, T (b i) = (c i : ℂ) • b i) {i j : d} (hne : i ≠ j) :
    ⟪((1 / Real.sqrt 2 : ℝ) : ℂ) • (b i + b j),
      T (((1 / Real.sqrt 2 : ℝ) : ℂ) • (b i + b j))⟫_ℂ =
      (((c i + c j) / 2 : ℝ) : ℂ) := by
  classical
  set α : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hα : star α * α = ((1 / 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, one_div, ← mul_inv,
      Real.mul_self_sqrt zero_le_two]
    push_cast
    ring
  have hTψ : T (α • (b i + b j)) = α • ((c i : ℂ) • b i + (c j : ℂ) • b j) := by
    simp only [map_smul, map_add, hT]
  rw [hTψ]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    b.inner_eq_ite, hne, hne.symm, ↓reduceIte, mul_one, add_zero, zero_add, ← RCLike.star_def]
  have h_alg : α * ((c i : ℂ) * star α + (c j : ℂ) * star α) =
      (star α * α) * ((c i : ℂ) + (c j : ℂ)) := by ring
  rw [h_alg, hα]
  push_cast
  ring

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The maximal quantum Fisher information $F_Q^{\max}(H) = 4 \sup_{\|\psi\|=1}
\mathrm{Var}_\psi(H)$ over pure states in $\mathbb{C}^d$. -/
def maxQuantumFisherInfo (H : Matrix d d ℂ) : ℝ :=
  4 * sSup { v : ℝ | ∃ ψ : EuclideanSpace ℂ d, ‖ψ‖ = 1 ∧ v = pureStateVariance H ψ }

theorem maxQuantumFisherInfo_def (H : Matrix d d ℂ) :
    maxQuantumFisherInfo H =
      4 * sSup { v : ℝ | ∃ ψ : EuclideanSpace ℂ d, ‖ψ‖ = 1 ∧ v = pureStateVariance H ψ } :=
  rfl

private lemma pureStateVariance_eq_sum_eigenvalues {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ d) :
    pureStateVariance H ψ =
      (∑ i : d, hH.eigenvalues i ^ 2 * ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2) -
        (∑ i : d, hH.eigenvalues i * ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2) ^ 2 := by
  set b := hH.eigenvectorBasis
  set lam := hH.eigenvalues
  have hb : ∀ i : d, H.toEuclideanLin (b i) = (lam i : ℂ) • b i :=
    hH.toEuclideanLin_eigenvectorBasis
  have hHH : ∀ i : d, (H * H).toEuclideanLin (b i) = ((lam i ^ 2 : ℝ) : ℂ) • b i := fun i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [← Matrix.toEuclideanLin, hb i, map_smul, hb i, smul_smul]
    push_cast
    ring_nf
  rw [pureStateVariance_def, re_inner_diagonal_op b H.toEuclideanLin lam hb ψ,
    re_inner_diagonal_op b (H * H).toEuclideanLin (fun i ↦ lam i ^ 2) hHH ψ]

/-- The pure-state variance $\mathrm{Var}_\psi(H)$ is nonnegative for every normalized vector
$\psi$ and Hermitian observable $H$. -/
theorem pureStateVariance_nonneg {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ d} (hψ : ‖ψ‖ = 1) :
    0 ≤ pureStateVariance H ψ := by
  rw [pureStateVariance_eq_sum_eigenvalues hH ψ]
  set p : d → ℝ := fun i ↦ ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2
  set μ : ℝ := ∑ i : d, hH.eigenvalues i * p i
  have hp1 : ∑ i : d, p i = 1 := by
    rw [hH.eigenvectorBasis.sum_sq_norm_inner_right ψ, hψ, one_pow]
  have hid : (∑ i : d, hH.eigenvalues i ^ 2 * p i) - μ ^ 2 =
      ∑ i : d, p i * (hH.eigenvalues i - μ) ^ 2 := by
    have h_term : ∀ i : d, p i * (hH.eigenvalues i - μ) ^ 2 =
        hH.eigenvalues i ^ 2 * p i - 2 * μ * (hH.eigenvalues i * p i) + μ ^ 2 * p i :=
      fun i ↦ by ring
    simp_rw [h_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [μ]
    rw [hp1]
    ring
  rw [hid]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Popoviciu variance bound**: for a normalized vector $\psi$ and Hermitian $H$,
$\mathrm{Var}_\psi(H) \le \frac{1}{4}(\lambda_{\max}(H) - \lambda_{\min}(H))^2$. -/
theorem pureStateVariance_le_quarter_sq_spread {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ d} (hψ : ‖ψ‖ = 1) {i_max i_min : d}
    (hmax : ∀ i, hH.eigenvalues i ≤ hH.eigenvalues i_max)
    (hmin : ∀ i, hH.eigenvalues i_min ≤ hH.eigenvalues i) :
    pureStateVariance H ψ ≤ (1 / 4 : ℝ) * (hH.eigenvalues i_max - hH.eigenvalues i_min) ^ 2 := by
  rw [pureStateVariance_eq_sum_eigenvalues hH ψ]
  set p : d → ℝ := fun i ↦ ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2
  set μ : ℝ := ∑ i : d, hH.eigenvalues i * p i
  set M : ℝ := hH.eigenvalues i_max
  set m : ℝ := hH.eigenvalues i_min
  have hp1 : ∑ i : d, p i = 1 := by
    rw [hH.eigenvectorBasis.sum_sq_norm_inner_right ψ, hψ, one_pow]
  have hpop : 0 ≤ ∑ i : d, p i * ((hH.eigenvalues i - m) * (M - hH.eigenvalues i)) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (hmin i)) (sub_nonneg.mpr (hmax i)))
  have h1 : ∀ i : d, p i * ((hH.eigenvalues i - m) * (M - hH.eigenvalues i)) =
      (M + m) * (hH.eigenvalues i * p i) - M * m * p i - hH.eigenvalues i ^ 2 * p i :=
    fun i ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum] at hpop
  change 0 ≤ (M + m) * μ - M * m * (∑ i : d, p i) - ∑ i : d, hH.eigenvalues i ^ 2 * p i at hpop
  rw [hp1, mul_one] at hpop
  nlinarith [sq_nonneg (μ - (M + m) / 2)]

/-- Equal superposition of maximal and minimal eigenvectors attains
$\mathrm{Var}_\psi(H) = \frac{1}{4}(\lambda_{\max} - \lambda_{\min})^2$. -/
theorem pureStateVariance_half_sqrt_two_add {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {i_max i_min : d} (hne : i_max ≠ i_min) :
    pureStateVariance H
      (((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (hH.eigenvectorBasis i_max + hH.eigenvectorBasis i_min)) =
      (1 / 4 : ℝ) * (hH.eigenvalues i_max - hH.eigenvalues i_min) ^ 2 := by
  set b := hH.eigenvectorBasis
  set lam := hH.eigenvalues
  have hb : ∀ i : d, H.toEuclideanLin (b i) = (lam i : ℂ) • b i :=
    hH.toEuclideanLin_eigenvectorBasis
  have hHH : ∀ i : d, (H * H).toEuclideanLin (b i) = ((lam i ^ 2 : ℝ) : ℂ) • b i := fun i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [← Matrix.toEuclideanLin, hb i, map_smul, hb i, smul_smul]
    push_cast
    ring_nf
  rw [pureStateVariance_def, inner_half_sqrt_two_add b H.toEuclideanLin lam hb hne,
    inner_half_sqrt_two_add b (H * H).toEuclideanLin (fun i ↦ lam i ^ 2) hHH hne]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

private lemma norm_half_sqrt_two_add_eq_one {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {i_max i_min : d} (hne : i_max ≠ i_min) :
    ‖((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (hH.eigenvectorBasis i_max + hH.eigenvectorBasis i_min)‖ = 1 := by
  set b := hH.eigenvectorBasis
  have hsq : ‖b i_max + b i_min‖ ^ 2 = 2 := by
    simp_rw [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (b i_max) (b i_min)
      (by simp [b.inner_eq_ite, hne]),
      b.orthonormal.norm_eq_one i_max, b.orthonormal.norm_eq_one i_min]
    norm_num
  have hnorm : ‖b i_max + b i_min‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hnorm,
    one_div_mul_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two)]

/-- On a nonempty finite Hilbert space, the maximal quantum Fisher information of a Hermitian
generator $H$ equals $(\lambda_{\max}(H) - \lambda_{\min}(H))^2$. -/
theorem maxQuantumFisherInfo_eq_sq_spread [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    maxQuantumFisherInfo H =
      (sSup (Set.range hH.eigenvalues) - sInf (Set.range hH.eigenvalues)) ^ 2 := by
  rw [maxQuantumFisherInfo_def]
  set S : Set ℝ := { v : ℝ | ∃ ψ : EuclideanSpace ℂ d, ‖ψ‖ = 1 ∧ v = pureStateVariance H ψ }
  obtain ⟨⟨i_max, himax⟩, hmax⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue
  obtain ⟨⟨i_min, himin⟩, hmin⟩ := hH.isLeast_range_eigenvalues_minEigenvalue
  rw [← hH.maxEigenvalue_eq_sSup_range, ← hH.minEigenvalue_eq_sInf_range, ← himax, ← himin]
  have hmax' : ∀ i : d, hH.eigenvalues i ≤ hH.eigenvalues i_max := fun i ↦
    himax ▸ hmax ⟨i, rfl⟩
  have hmin' : ∀ i : d, hH.eigenvalues i_min ≤ hH.eigenvalues i := fun i ↦
    himin ▸ hmin ⟨i, rfl⟩
  have hmem : (1 / 4 : ℝ) * (hH.eigenvalues i_max - hH.eigenvalues i_min) ^ 2 ∈ S := by
    by_cases hne : i_max = i_min
    · subst hne
      refine ⟨hH.eigenvectorBasis i_max, hH.eigenvectorBasis.orthonormal.norm_eq_one i_max, ?_⟩
      have hvar := pureStateVariance_eq_sum_eigenvalues hH (hH.eigenvectorBasis i_max)
      have hite : ∀ x : d, ‖(if x = i_max then (1 : ℂ) else 0)‖ ^ 2 =
          if x = i_max then 1 else 0 := fun x ↦ by split_ifs <;> simp
      simp only [hH.eigenvectorBasis.inner_eq_ite] at hvar
      simp_rw [hite] at hvar
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        at hvar
      rw [hvar]
      ring
    · exact ⟨_, norm_half_sqrt_two_add_eq_one hH hne,
        (pureStateVariance_half_sqrt_two_add hH hne).symm⟩
  have hub : ∀ v ∈ S, v ≤ (1 / 4 : ℝ) * (hH.eigenvalues i_max - hH.eigenvalues i_min) ^ 2 := by
    rintro v ⟨ψ, hψ, rfl⟩
    exact pureStateVariance_le_quarter_sq_spread hH hψ hmax' hmin'
  have hsSup : sSup S = (1 / 4 : ℝ) * (hH.eigenvalues i_max - hH.eigenvalues i_min) ^ 2 :=
    le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)
  rw [hsSup]
  ring

/-- The maximal quantum Fisher information of a Hermitian matrix is nonnegative. -/
theorem maxQuantumFisherInfo_nonneg {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    0 ≤ maxQuantumFisherInfo H := by
  rcases isEmpty_or_nonempty d with hd | hd
  · have h0 : { v : ℝ | ∃ ψ : EuclideanSpace ℂ d, ‖ψ‖ = 1 ∧ v = pureStateVariance H ψ } = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro ψ hψ
      have hψ0 : ψ = 0 := Subsingleton.elim _ _
      simp [hψ0] at hψ
    rw [maxQuantumFisherInfo_def, h0, Real.sSup_empty, mul_zero]
  · rw [maxQuantumFisherInfo_eq_sq_spread hH]
    exact sq_nonneg _

/-- If $H$ is Hermitian and not a real scalar multiple of the identity, then
$0 < F_Q^{\max}(H)$. -/
theorem maxQuantumFisherInfo_pos_of_ne_smul_one {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (hne : ∀ c : ℝ, H ≠ (c : ℂ) • (1 : Matrix d d ℂ)) :
    0 < maxQuantumFisherInfo H := by
  have hd : Nonempty d := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne 0 (Subsingleton.elim _ _)
  rw [maxQuantumFisherInfo_eq_sq_spread hH]
  refine sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq ↦ ?_)
  set c : ℝ := sSup (Set.range hH.eigenvalues)
  obtain ⟨_, hmax⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue
  obtain ⟨_, hmin⟩ := hH.isLeast_range_eigenvalues_minEigenvalue
  have heig : ∀ i : d, hH.eigenvalues i = c := fun i ↦ by
    have h1 : hH.eigenvalues i ≤ c := by
      dsimp only [c]
      rw [← hH.maxEigenvalue_eq_sSup_range]
      exact hmax ⟨i, rfl⟩
    have h2 : c ≤ hH.eigenvalues i := by
      rw [heq, ← hH.minEigenvalue_eq_sInf_range]
      exact hmin ⟨i, rfl⟩
    linarith
  apply hne c
  conv_lhs => rw [hH.spectral_theorem]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (c : ℂ) • (1 : Matrix d d ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [heig i]
    · simp [hij]
  have hUU' : (hH.eigenvectorUnitary : Matrix d d ℂ) *
      star (hH.eigenvectorUnitary : Matrix d d ℂ) = 1 :=
    Unitary.coe_mul_star_self hH.eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']

/-- For every density matrix $\rho$ and Hermitian observable $H$,
$F_Q(\rho, H) \le F_Q^{\max}(H)$. -/
theorem quantumFisherInfo_le_maxQuantumFisherInfo {ρ H : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hH : H.IsHermitian) :
    quantumFisherInfo ρ H ≤ maxQuantumFisherInfo H := by
  have hd : Nonempty d := hρ.nonempty
  have hρH : ρ.IsHermitian := hρ.isHermitian
  set u := hρH.eigenvectorBasis
  set lam := hρH.eigenvalues
  let pureMat : EuclideanSpace ℂ d → Matrix d d ℂ := fun ψ ↦
    Matrix.of fun r c ↦ ψ.ofLp r * star (ψ.ofLp c)
  have hpure_psd : ∀ ψ : EuclideanSpace ℂ d, (pureMat ψ).PosSemidef := fun ψ ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [pureMat, mul_comm]
    · have hsum : star x ⬝ᵥ (pureMat ψ *ᵥ x) =
          (∑ i : d, star (x i) * ψ.ofLp i) * star (∑ j : d, star (x j) * ψ.ofLp j) := by
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, pureMat, Matrix.of_apply,
          Finset.sum_mul, RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum]
      exact mul_star_self_nonneg _
  have hdecomp : ρ = ∑ i : d, lam i • pureMat (u i) := by
    ext r c
    conv_lhs => rw [hρH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.sum_apply, Matrix.smul_apply, pureMat, Matrix.of_apply,
      RCLike.real_smul_eq_coe_mul, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hur : (hρH.eigenvectorUnitary : Matrix d d ℂ) r i = (u i).ofLp r := rfl
    have huc : (star (hρH.eigenvectorUnitary : Matrix d d ℂ)) i c = star ((u i).ofLp c) := rfl
    rw [hur, huc]
    ring
  have hsum_lam : ∑ i : d, lam i = 1 := by
    have htr : ρ.trace = ∑ i : d, (lam i : ℂ) := by
      conv_lhs => rw [hρH.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
        Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    have hre := congrArg RCLike.re (hρ.trace.symm.trans htr)
    simpa only [RCLike.one_re, map_sum, RCLike.re_to_complex, Complex.ofReal_re] using hre.symm
  have hconv := quantumFisherInfo_sum_smul_le hH (fun i _ ↦ hρ.posSemidef.eigenvalues_nonneg i)
    hsum_lam (fun i _ ↦ hpure_psd (u i))
  rw [← hdecomp] at hconv
  have hle_max : ∀ i : d, quantumFisherInfo (pureMat (u i)) H ≤ maxQuantumFisherInfo H := by
    intro i
    rw [quantumFisherInfo_pure hH (u.orthonormal.norm_eq_one i), maxQuantumFisherInfo_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨⟨i_max, himax⟩, hmax⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue
    obtain ⟨⟨i_min, himin⟩, hmin⟩ := hH.isLeast_range_eigenvalues_minEigenvalue
    refine le_csSup ⟨(1 / 4 : ℝ) * (hH.eigenvalues i_max - hH.eigenvalues i_min) ^ 2, ?_⟩
      ⟨u i, u.orthonormal.norm_eq_one i, rfl⟩
    rintro v ⟨ψ, hψ, rfl⟩
    exact pureStateVariance_le_quarter_sq_spread hH hψ
      (fun k ↦ himax ▸ hmax ⟨k, rfl⟩) (fun k ↦ himin ▸ hmin ⟨k, rfl⟩)
  calc quantumFisherInfo ρ H
      ≤ ∑ i : d, lam i * quantumFisherInfo (pureMat (u i)) H := hconv
    _ ≤ ∑ i : d, lam i * maxQuantumFisherInfo H :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hle_max i) (hρ.posSemidef.eigenvalues_nonneg i)
    _ = maxQuantumFisherInfo H := by
        rw [← Finset.sum_mul, hsum_lam, one_mul]

/-- The normalized coherence resource coordinate $q_3(\rho, H) = F_Q(\rho, H) / F_Q^{\max}(H)$
(taking the value $0$ when $F_Q^{\max}(H) = 0$). -/
def q3Coherence (ρ H : Matrix d d ℂ) : ℝ :=
  if maxQuantumFisherInfo H = 0 then 0 else quantumFisherInfo ρ H / maxQuantumFisherInfo H

theorem q3Coherence_def (ρ H : Matrix d d ℂ) :
    q3Coherence ρ H =
      if maxQuantumFisherInfo H = 0 then 0 else quantumFisherInfo ρ H / maxQuantumFisherInfo H :=
  rfl

private lemma q3Coherence_eq_inv_mul (ρ H : Matrix d d ℂ) :
    q3Coherence ρ H = (maxQuantumFisherInfo H)⁻¹ * quantumFisherInfo ρ H := by
  rw [q3Coherence_def]
  split_ifs with h <;> simp [h, div_eq_inv_mul]

/-- The coherence coordinate $q_3(\rho, H)$ is nonnegative for every positive semidefinite state
$\rho$ and Hermitian observable $H$. -/
theorem q3Coherence_nonneg {ρ H : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hH : H.IsHermitian) :
    0 ≤ q3Coherence ρ H := by
  rw [q3Coherence_eq_inv_mul]
  exact mul_nonneg (inv_nonneg.mpr (maxQuantumFisherInfo_nonneg hH)) (quantumFisherInfo_nonneg hρ)

/-- The coherence coordinate $q_3(\rho, H)$ is at most $1$ for every density matrix $\rho$ and
Hermitian observable $H$. -/
theorem q3Coherence_le_one {ρ H : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (hH : H.IsHermitian) :
    q3Coherence ρ H ≤ 1 := by
  rw [q3Coherence_def]
  split_ifs with h
  · exact zero_le_one
  · exact (div_le_one (lt_of_le_of_ne (maxQuantumFisherInfo_nonneg hH) (Ne.symm h))).mpr
      (quantumFisherInfo_le_maxQuantumFisherInfo hρ hH)

/-- The coherence coordinate vanishes on the maximally mixed state $(\dim d)^{-1} I$. -/
@[simp, grind =]
theorem q3Coherence_inv_card_smul_one (H : Matrix d d ℂ) :
    q3Coherence ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)) H = 0 := by
  rw [q3Coherence_eq_inv_mul, quantumFisherInfo_inv_card_smul_one, mul_zero]

/-- Invariance of the coherence coordinate $q_3(\rho, H)$ under unitaries $U$ commuting with
the coherence generator $H$. -/
theorem q3Coherence_conj_unitary_of_commute (U : Matrix.unitaryGroup d ℂ) {ρ H : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) (hcomm : Commute (U : Matrix d d ℂ) H) :
    q3Coherence ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) H = q3Coherence ρ H := by
  simp only [q3Coherence_def, quantumFisherInfo_conj_unitary_of_commute U hρ hcomm]

/-- For every Hermitian observable $H$, the map $\rho \mapsto q_3(\rho, H)$ is convex on the
positive semidefinite cone. -/
theorem convexOn_q3Coherence {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ConvexOn ℝ {ρ : Matrix d d ℂ | ρ.PosSemidef} (fun ρ ↦ q3Coherence ρ H) := by
  rw [show (fun ρ : Matrix d d ℂ ↦ q3Coherence ρ H) =
      fun ρ : Matrix d d ℂ ↦ (maxQuantumFisherInfo H)⁻¹ • quantumFisherInfo ρ H from
    funext fun ρ ↦ q3Coherence_eq_inv_mul ρ H]
  exact (convexOn_quantumFisherInfo hH).smul (inv_nonneg.mpr (maxQuantumFisherInfo_nonneg hH))

/-- For every matrix $H$, the map $\rho \mapsto q_3(\rho, H)$ is continuous on the
positive semidefinite cone. -/
theorem continuousOn_q3Coherence (H : Matrix d d ℂ) :
    ContinuousOn (fun ρ : Matrix d d ℂ ↦ q3Coherence ρ H)
      {ρ : Matrix d d ℂ | ρ.PosSemidef} := by
  rw [show (fun ρ : Matrix d d ℂ ↦ q3Coherence ρ H) =
      fun ρ : Matrix d d ℂ ↦ (maxQuantumFisherInfo H)⁻¹ * quantumFisherInfo ρ H from
    funext fun ρ ↦ q3Coherence_eq_inv_mul ρ H]
  exact continuousOn_const.mul (continuousOn_quantumFisherInfo H)

end CoherenceCoordinate

end Papers.arxiv_2506_11741
