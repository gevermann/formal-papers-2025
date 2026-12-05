module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn Tyloo, "Predicting the response of
   structurally altered and asymmetrical networks", arXiv:2506.14609 (v1),
   https://arxiv.org/abs/2506.14609, DOI: https://doi.org/10.1103/3s3d-qr4l. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2506_14609.ResponseExpansions

import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Special Cases, Stability Bounds, and Concrete Network Witnesses

This module formalizes the special regimes, stability properties, and concrete network examples
from Melvyn Tyloo, *Predicting the response of structurally altered and asymmetrical networks*
(`arXiv:2506.14609v1`):

- **Normal-matrix sanity check** (line 140): when `A + Δ` is normal (`Commute (A + Δ) (Aᵀ + Δᵀ)`),
  `bchMat₂_eq_zero_of_commute` (`M₂ = 0`), `bchMat₃_eq_zero_of_commute` (`M₃ = 0`), and
  `normal_case_exact` show the truncated BCH approximation equals the exact response for all `t`.
- **Unaltered asymmetrical networks** (lines 58, 237–238, 267): decomposing an arbitrary matrix `W`
  into `symmPart W + skewPart W` embeds unperturbed asymmetrical networks into the framework
  (`unaltered_asymmetrical_globalResponseDiff_neg_near_zero`).
- **Non-positive eigenvalues & negative graph Laplacians** (lines 77, 112, 181): characterization
  of `(-A).PosSemidef` by `eigenvalues ≤ 0` (`neg_posSemidef_iff_eigenvalues_nonpos`), exponential
  decay bound `x_j²(A, t) ≤ 1` for `t ≥ 0` (`localSquaredResponse_le_one_of_neg_posSemidef`),
  and positive semidefiniteness of `G.lapMatrix ℝ + Matrix.diagonal w` for `w ≥ 0`
  (`neg_lapMatrix_add_diagonal_spec`).
- **Non-degenerate 3-node network witness**: concrete 3-node path network with self-loops and
  non-commuting skew-symmetric perturbation jointly satisfying all standing hypotheses and
  demonstrating `0 < Tr[M₂²]`, short-time global response decrease, and the line-140 `M₃` symmetry
  counterexample (`witness_joint_and_bchMat₃_not_skewSymm`).
- **Faster-decay witness** (line 186 and Supplemental Material Fig. S1): structural perturbation
  yielding strictly smaller global squared response for every `t > 0`
  (`faster_decay_of_positive_scaling`, `witness_faster_decay`).
-/

open Filter
open scoped Matrix Topology ComplexOrder

public section

noncomputable section

namespace Papers.arxiv_2506_14609

section Helpers

/-- Any real symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA

end Helpers

section NormalCase

/-- When `A` is symmetric and `A + Δ` is normal (`Commute (A + Δ) (Aᵀ + Δᵀ)`), the second BCH
response matrix vanishes: `M₂ = 0` (line 140 of `arXiv:2506.14609v1`). -/
theorem bchMat₂_eq_zero_of_commute {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ : Matrix V V ℝ}
    (hnorm : Commute (A + Δ) (Aᵀ + Δᵀ)) :
    bchMat₂ A Δ = 0 := by
  rw [← commutator_add_transpose_eq hA, commutator_apply, hnorm.eq, sub_self]

/-- When `A` is symmetric and `A + Δ` is normal (`Commute (A + Δ) (Aᵀ + Δᵀ)`), the third BCH
response matrix vanishes: `M₃ = 0` (line 140 of `arXiv:2506.14609v1`). -/
theorem bchMat₃_eq_zero_of_commute {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ : Matrix V V ℝ}
    (hnorm : Commute (A + Δ) (Aᵀ + Δᵀ)) :
    bchMat₃ A Δ = 0 := by
  rw [bchMat₃_def, bchMat₂_eq_zero_of_commute hA hnorm, commutator_apply,
    Matrix.mul_zero, Matrix.zero_mul, sub_self]

/-- Sanity check for normal perturbed dynamics (`Commute (A + Δ) (Aᵀ + Δᵀ)`): for all `t : ℝ`,
the local and global BCH approximations coincide identically with the exact squared responses
`[exp(M₁ t)]_{jj}` and `Tr[exp(M₁ t)]` (line 140 of `arXiv:2506.14609v1`). -/
theorem normal_case_exact {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {Δ : Matrix V V ℝ}
    (hnorm : Commute (A + Δ) (Aᵀ + Δᵀ)) (t : ℝ) :
    bchApproxMatrix A Δ t = NormedSpace.exp (t • bchMat₁ A Δ) ∧
      (∀ j : V, localSquaredResponse (A + Δ) j t = bchLocalApprox A Δ j t) ∧
      globalSquaredResponse (A + Δ) t = bchGlobalApprox A Δ t := by
  have hm2 : bchMat₂ A Δ = 0 := bchMat₂_eq_zero_of_commute hA hnorm
  have hm3 : bchMat₃ A Δ = 0 := bchMat₃_eq_zero_of_commute hA hnorm
  have hexp_eq : bchApproxMatrix A Δ t = NormedSpace.exp (t • bchMat₁ A Δ) := by
    rw [bchApproxMatrix_def, bchExponent_def, hm2, hm3, smul_zero, smul_zero, add_zero, add_zero]
  have hcomm_t : Commute (t • (A + Δ)) (t • (Aᵀ + Δᵀ)) := hnorm.smul_left t |>.smul_right t
  have hprod : NormedSpace.exp (t • (A + Δ)) * NormedSpace.exp (t • (Aᵀ + Δᵀ)) =
      NormedSpace.exp (t • bchMat₁ A Δ) := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm_t, ← smul_add, ← bchMat₁_eq_add_transpose hA]
  refine ⟨hexp_eq, fun j => ?_, ?_⟩
  · rw [localSquaredResponse_eq_exp_mul_transpose, Matrix.transpose_add, hprod,
      bchLocalApprox_def, hexp_eq]
  · rw [globalSquaredResponse_eq_trace, Matrix.transpose_add, hprod, bchGlobalApprox_def, hexp_eq]

end NormalCase

section UnalteredAsymmetrical

/-- Symmetric part `(1 / 2) • (W + Wᵀ)` of a coupling matrix `W`. -/
def symmPart {V : Type*} (W : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (W + Wᵀ)

theorem symmPart_def {V : Type*} (W : Matrix V V ℝ) :
    symmPart W = (1 / 2 : ℝ) • (W + Wᵀ) := by
  unfold symmPart; rfl

/-- Skew-symmetric part `(1 / 2) • (W - Wᵀ)` of a coupling matrix `W`. -/
def skewPart {V : Type*} (W : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (W - Wᵀ)

theorem skewPart_def {V : Type*} (W : Matrix V V ℝ) :
    skewPart W = (1 / 2 : ℝ) • (W - Wᵀ) := by
  unfold skewPart; rfl

theorem symmPart_isSymm {V : Type*} (W : Matrix V V ℝ) :
    (symmPart W).IsSymm := by
  rw [symmPart_def]
  exact (Matrix.isSymm_add_transpose_self W).smul (1 / 2 : ℝ)

theorem skewPart_transpose_eq_neg {V : Type*} (W : Matrix V V ℝ) :
    (skewPart W)ᵀ = -skewPart W := by
  rw [skewPart_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
  ext i k
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem symmPart_add_skewPart {V : Type*} (W : Matrix V V ℝ) :
    symmPart W + skewPart W = W := by
  rw [symmPart_def, skewPart_def]
  ext i k
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem bchMat₁_symmPart_skewPart {V : Type*} (W : Matrix V V ℝ) :
    bchMat₁ (symmPart W) (skewPart W) = W + Wᵀ := by
  rw [bchMat₁_skewSymm _ (skewPart_transpose_eq_neg W), symmPart_def, smul_smul]
  norm_num

/-- Applying the framework to an unaltered asymmetrical network `W = symmPart W + skewPart W`
(lines 58, 237–238, and 267 of `arXiv:2506.14609v1`): when `[symmPart W, skewPart W] ≠ 0`,
`0 < Tr[M₂²]` and the global squared response of `W` is strictly smaller than that of its
symmetrized counterpart `symmPart W` for all sufficiently small nonzero `t`. -/
theorem unaltered_asymmetrical_globalResponseDiff_neg_near_zero {V : Type*} [Fintype V]
    [DecidableEq V] (W : Matrix V V ℝ) (hcomm : commutator (symmPart W) (skewPart W) ≠ 0) :
    0 < Matrix.trace (bchMat₂ (symmPart W) (skewPart W) ^ 2) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ →
        globalSquaredResponse W t < globalSquaredResponse (symmPart W) t := by
  rcases globalResponseDiff_skewSymm_neg_near_zero (symmPart_isSymm W)
    (skewPart_transpose_eq_neg W) hcomm with ⟨htr, δ, hδ, hneg⟩
  refine ⟨htr, δ, hδ, fun t ht0 htδ => ?_⟩
  have h := hneg t ht0 htδ
  rw [globalResponseDiff_def, symmPart_add_skewPart W, sub_lt_zero] at h
  exact h

end UnalteredAsymmetrical

section StabilityAndLaplacian

/-- Characterization of the paper's standing hypothesis (line 77 of `arXiv:2506.14609v1`):
a real symmetric matrix `A` has all eigenvalues non-positive if and only if `-A` is positive
semidefinite. -/
theorem neg_posSemidef_iff_eigenvalues_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (-A).PosSemidef ↔ ∀ i : V, (isHermitian_of_isSymm hA).eigenvalues i ≤ 0 := by
  have hAh : A.IsHermitian := isHermitian_of_isSymm hA
  refine ⟨fun hpsd i => ?_, fun hle => ?_⟩
  · let v : V → ℝ := ⇑(hAh.eigenvectorBasis i)
    have hnonneg : 0 ≤ star v ⬝ᵥ ((-A) *ᵥ v) := hpsd.dotProduct_mulVec_nonneg v
    have heig_vec : (-A) *ᵥ v = (-hAh.eigenvalues i) • v := by
      rw [Matrix.neg_mulVec, hAh.mulVec_eigenvectorBasis i, neg_smul]
    have hnorm : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hAh.eigenvectorBasis.orthonormal.1 i]
      norm_num
    rw [heig_vec, dotProduct_smul, hnorm, smul_eq_mul, mul_one] at hnonneg
    linarith
  · have hdiag : (Matrix.diagonal fun i : V => -hAh.eigenvalues i).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => neg_nonneg.mpr (hle i)
    have hu : IsUnit (hAh.eigenvectorUnitary : Matrix V V ℝ) := Unitary.isUnit_coe
    have hconj :
        (Unitary.conjStarAlgAut ℝ _ hAh.eigenvectorUnitary
          (Matrix.diagonal fun i : V => -hAh.eigenvalues i)).PosSemidef := by
      rw [Unitary.conjStarAlgAut_apply]
      exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu).mpr hdiag
    have hspec :
        -A = Unitary.conjStarAlgAut ℝ _ hAh.eigenvectorUnitary
          (Matrix.diagonal fun i : V => -hAh.eigenvalues i) := by
      have hs := hAh.spectral_theorem
      calc -A = -(Unitary.conjStarAlgAut ℝ _ hAh.eigenvectorUnitary
              (Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues))) := congr_arg Neg.neg hs
        _ = Unitary.conjStarAlgAut ℝ _ hAh.eigenvectorUnitary
              (-(Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues))) := (map_neg _ _).symm
        _ = Unitary.conjStarAlgAut ℝ _ hAh.eigenvectorUnitary
              (Matrix.diagonal fun i : V => -hAh.eigenvalues i) := by
            congr 1
            ext i j
            by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rwa [hspec]

/-- Spectral diagonalization of `NormedSpace.exp (s • A)` for a real symmetric matrix `A`. -/
private lemma exp_smul_eq_conj_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (s : ℝ) :
    NormedSpace.exp (s • A) =
      ((isHermitian_of_isSymm hA).eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal (fun k : V => Real.exp (s * (isHermitian_of_isSymm hA).eigenvalues k)) *
        star ((isHermitian_of_isSymm hA).eigenvectorUnitary : Matrix V V ℝ) := by
  let hAh : A.IsHermitian := isHermitian_of_isSymm hA
  let U : Matrix V V ℝ := (hAh.eigenvectorUnitary : Matrix V V ℝ)
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, star U, ?_, ?_⟩, rfl⟩
    · exact Unitary.coe_mul_star_self hAh.eigenvectorUnitary
    · exact Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hU_inv : U⁻¹ = star U := by
    rcases hU_unit with ⟨u, hu⟩
    have hmul2 : U * U⁻¹ = 1 := by
      rw [← hu]
      exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse u.inv_mul)
    calc U⁻¹ = 1 * U⁻¹ := (Matrix.one_mul _).symm
      _ = (star U * U) * U⁻¹ := by rw [Unitary.coe_star_mul_self hAh.eigenvectorUnitary]
      _ = star U * (U * U⁻¹) := Matrix.mul_assoc _ _ _
      _ = star U := by rw [hmul2, Matrix.mul_one]
  have hspec : s • A = U * Matrix.diagonal (fun k : V => s * hAh.eigenvalues k) * U⁻¹ := by
    have hA_spec := hAh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hA_spec
    calc s • A = s • ((U * Matrix.diagonal (fun k => hAh.eigenvalues k)) * star U) := by
          simpa [U, Function.comp_def] using congr_arg (s • ·) hA_spec
      _ = (s • (U * Matrix.diagonal (fun k => hAh.eigenvalues k))) * U⁻¹ := by
          rw [hU_inv, Matrix.smul_mul]
      _ = (U * (s • Matrix.diagonal (fun k => hAh.eigenvalues k))) * U⁻¹ := by
          rw [Matrix.mul_smul]
      _ = U * Matrix.diagonal (fun k : V => s * hAh.eigenvalues k) * U⁻¹ := by
          congr 2
          ext i j
          simp [Matrix.diagonal, smul_eq_mul]
  rw [hspec, Matrix.exp_conj _ _ hU_unit, Matrix.exp_diagonal, hU_inv]
  congr 1
  congr 1
  congr 1
  ext k
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (fun j : V => s * hAh.eigenvalues j) ^ n)
      (NormedSpace.exp (fun j : V => s * hAh.eigenvalues j)) :=
    NormedSpace.exp_series_hasSum_exp' _
  have hk_sum := (Pi.hasSum.mp hsum k).tsum_eq
  rw [Real.exp_eq_exp_ℝ, ← hk_sum,
    ← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s * hAh.eigenvalues k)).tsum_eq]
  simp only [Pi.smul_apply, Pi.pow_apply]

/-- Trace identity `Tr[exp(s • A)] = ∑ k, Real.exp (s * eigenvalues k)` for real symmetric `A`. -/
private lemma trace_exp_smul_of_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (s : ℝ) :
    Matrix.trace (NormedSpace.exp (s • A)) =
      ∑ k : V, Real.exp (s * (isHermitian_of_isSymm hA).eigenvalues k) := by
  rw [exp_smul_eq_conj_diagonal hA s]
  let hAh : A.IsHermitian := isHermitian_of_isSymm hA
  let U : Matrix V V ℝ := (hAh.eigenvectorUnitary : Matrix V V ℝ)
  let D : Matrix V V ℝ := Matrix.diagonal (fun k : V => Real.exp (s * hAh.eigenvalues k))
  have htr : Matrix.trace ((U * D) * star U) = Matrix.trace D := by
    calc Matrix.trace ((U * D) * star U)
        = Matrix.trace ((star U * U) * D) := Matrix.trace_mul_cycle U D (star U)
      _ = Matrix.trace D := by
          dsimp only [U]
          rw [Unitary.coe_star_mul_self hAh.eigenvectorUnitary, Matrix.one_mul]
  simpa [U, D, hAh] using htr.trans (Matrix.trace_diagonal _)

/-- When `A` is symmetric with non-positive eigenvalues (`(-A).PosSemidef`), the unperturbed
nodal squared response satisfies `x_j²(A, t) ≤ 1` for all `t ≥ 0` and nodes `j`. -/
theorem localSquaredResponse_le_one_of_neg_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hneg : (-A).PosSemidef) (j : V) {t : ℝ} (ht : 0 ≤ t) :
    localSquaredResponse A j t ≤ 1 := by
  let hAh : A.IsHermitian := isHermitian_of_isSymm hA
  rw [localSquaredResponse_symm_eq hA, exp_smul_eq_conj_diagonal hA]
  let U : Matrix V V ℝ := (hAh.eigenvectorUnitary : Matrix V V ℝ)
  have heig : ∀ k : V, hAh.eigenvalues k ≤ 0 :=
    (neg_posSemidef_iff_eigenvalues_nonpos hA).mp hneg
  have hdiag_entry :
      (U * Matrix.diagonal (fun k : V => Real.exp (2 * t * hAh.eigenvalues k)) *
        star U) j j =
      ∑ k : V, (U j k) ^ 2 * Real.exp (2 * t * hAh.eigenvalues k) := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, star_trivial,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hortho : ∑ k : V, (U j k) ^ 2 = 1 := by
    have h1 : (U * star U) j j = (1 : Matrix V V ℝ) j j := by
      dsimp only [U]
      rw [← Unitary.coe_star, Unitary.coe_mul_star_self hAh.eigenvectorUnitary]
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq] at h1
    simpa [sq] using h1
  rw [hdiag_entry]
  calc ∑ k : V, (U j k) ^ 2 * Real.exp (2 * t * hAh.eigenvalues k)
      ≤ ∑ k : V, (U j k) ^ 2 * 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hexp_le : Real.exp (2 * t * hAh.eigenvalues k) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (heig k)
        exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
    _ = 1 := by simpa using hortho

/-- Negative graph Laplacian with non-negative self-loop weights
`A = -(G.lapMatrix ℝ + Matrix.diagonal w)` (lines 112, 123, 181 of `arXiv:2506.14609v1`):
`A` is symmetric and `-A` is positive semidefinite, so `localSquaredResponse A j t ≤ 1`
for `t ≥ 0`. -/
theorem neg_lapMatrix_add_diagonal_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ i : V, 0 ≤ w i) :
    let A : Matrix V V ℝ := -(G.lapMatrix ℝ + Matrix.diagonal w)
    A.IsSymm ∧ (-A).PosSemidef ∧
      ∀ (j : V) {t : ℝ}, 0 ≤ t → localSquaredResponse A j t ≤ 1 := by
  dsimp only
  have hsymm : (-(G.lapMatrix ℝ + Matrix.diagonal w)).IsSymm :=
    ((G.isSymm_lapMatrix ℝ).add (Matrix.isSymm_diagonal w)).neg
  have hpsd : (-(-(G.lapMatrix ℝ + Matrix.diagonal w))).PosSemidef := by
    rw [neg_neg]
    exact (G.posSemidef_lapMatrix ℝ).add (Matrix.PosSemidef.diagonal hw)
  exact ⟨hsymm, hpsd, fun j {t} ht =>
    localSquaredResponse_le_one_of_neg_posSemidef hsymm hpsd j ht⟩

end StabilityAndLaplacian

section ConcreteWitnesses

/-- Adjacency predicate for the 3-node path graph `0 ~ 1 ~ 2` on `Fin 3`. -/
private def pathAdj3 (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

private instance : DecidableRel pathAdj3 := fun i j =>
  inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- 3-node path graph `0 ~ 1 ~ 2` on `Fin 3`. -/
private def pathGraph3 : SimpleGraph (Fin 3) where
  Adj := pathAdj3
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathAdj3]⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

private instance : DecidableRel pathGraph3.Adj :=
  inferInstanceAs (DecidableRel pathAdj3)

/-- Unperturbed dynamical matrix `A = -(L(pathGraph3) + 0.01 I)` on `Fin 3`, matching the
negative-Laplacian-plus-self-loops model of Fig. 1(a) and Fig. 3 of `arXiv:2506.14609v1`. -/
def witnessMatA : Matrix (Fin 3) (Fin 3) ℝ :=
  -(pathGraph3.lapMatrix ℝ + Matrix.diagonal (fun _ : Fin 3 => (1 / 100 : ℝ)))

private lemma witnessMatA_eq :
    witnessMatA =
      !![-(101 / 100 : ℝ), 1, 0;
         1, -(201 / 100 : ℝ), 1;
         0, 1, -(101 / 100 : ℝ)] := by
  have hd0 : pathGraph3.degree 0 = 1 := by decide
  have hd1 : pathGraph3.degree 1 = 2 := by decide
  have hd2 : pathGraph3.degree 2 = 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [witnessMatA, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.of_apply, hd0, hd1, hd2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp [pathGraph3, pathAdj3] <;>
    norm_num

/-- Non-commuting skew-symmetric perturbation `Δ` on `Fin 3` (`Δᵀ = -Δ`, `[A, Δ] ≠ 0`). -/
def witnessSkewDelta : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
    -1, 0, 2;
     0, -2, 0]

theorem witnessMatA_isSymm_and_neg_posSemidef :
    witnessMatA.IsSymm ∧ (-witnessMatA).PosSemidef := by
  have hw : ∀ i : Fin 3, (0 : ℝ) ≤ (1 / 100 : ℝ) := fun _ => by norm_num
  rcases neg_lapMatrix_add_diagonal_spec pathGraph3 hw with ⟨hsymm, hpsd, _⟩
  exact ⟨hsymm, hpsd⟩

theorem witnessSkewDelta_skewSymm :
    witnessSkewDeltaᵀ = -witnessSkewDelta := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessSkewDelta]

theorem witness_commutator_ne_zero :
    commutator witnessMatA witnessSkewDelta ≠ 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  rw [witnessMatA_eq] at h01
  simp [witnessSkewDelta, commutator_apply] at h01
  norm_num at h01

/-- Joint non-vacuity and line-140 erratum counterexample on `(witnessMatA, witnessSkewDelta)`:
1. `witnessMatA` is symmetric and `-witnessMatA` is positive semidefinite (standing hypotheses);
2. `witnessSkewDelta` is skew-symmetric and `[witnessMatA, witnessSkewDelta] ≠ 0`;
3. `0 < Tr[M₂²]` and `globalResponseDiff witnessMatA witnessSkewDelta t < 0` for small `t ≠ 0`;
4. `bchMat₃ witnessMatA witnessSkewDelta` is symmetric (`(bchMat₃ A Δ)ᵀ = bchMat₃ A Δ`) and has
   nonzero diagonal entry `bchMat₃ witnessMatA witnessSkewDelta 0 0 ≠ 0`, refuting the paper's
   line-140 statement that `M₃` is skew-symmetric. -/
theorem witness_joint_and_bchMat₃_not_skewSymm :
    witnessMatA.IsSymm ∧
      (-witnessMatA).PosSemidef ∧
      witnessSkewDeltaᵀ = -witnessSkewDelta ∧
      0 < Matrix.trace (bchMat₂ witnessMatA witnessSkewDelta ^ 2) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ →
        globalResponseDiff witnessMatA witnessSkewDelta t < 0) ∧
      (bchMat₃ witnessMatA witnessSkewDelta).IsSymm ∧
      bchMat₃ witnessMatA witnessSkewDelta 0 0 ≠ 0 ∧
      (bchMat₃ witnessMatA witnessSkewDelta)ᵀ ≠ -bchMat₃ witnessMatA witnessSkewDelta := by
  rcases witnessMatA_isSymm_and_neg_posSemidef with ⟨hA, hpsd⟩
  have hΔ := witnessSkewDelta_skewSymm
  rcases globalResponseDiff_skewSymm_neg_near_zero hA hΔ witness_commutator_ne_zero with
    ⟨htr, δ, hδ, hneg⟩
  have hM3_symm := bchMat₃_isSymm hA witnessSkewDelta
  have hdiag : bchMat₃ witnessMatA witnessSkewDelta 0 0 ≠ 0 := by
    rw [bchMat₃_def, bchMat₂_def, witnessMatA_eq]
    simp only [witnessSkewDelta, commutator_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hnot_skew :
      (bchMat₃ witnessMatA witnessSkewDelta)ᵀ ≠ -bchMat₃ witnessMatA witnessSkewDelta := by
    intro hskew
    have h00 := congr_fun (congr_fun hskew 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00
    exact hdiag (by linarith)
  exact ⟨hA, hpsd, hΔ, htr, ⟨δ, hδ, hneg⟩, hM3_symm, hdiag, hnot_skew⟩

/-- Faster-decay witness (line 186 and Supplemental Material Fig. S1 of `arXiv:2506.14609v1`):
for any symmetric matrix `A` with `(-A).PosSemidef` and `A ≠ 0` (such as `witnessMatA`) and the
uniform strengthening perturbation `Δ = (1 / 4 : ℝ) • A` (analogous to `Δ_{ij} = A_{ij} ξ_{ij}`
with `ξ_{ij} > 0`), the global squared response decays strictly faster than the unperturbed
network (`globalResponseDiff A Δ t < 0`) for every `t > 0`. -/
theorem faster_decay_of_positive_scaling {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hneg : (-A).PosSemidef) (hAne : A ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    globalResponseDiff A ((1 / 4 : ℝ) • A) t < 0 := by
  have hAh : A.IsHermitian := isHermitian_of_isSymm hA
  have heig_nonpos : ∀ k : V, hAh.eigenvalues k ≤ 0 :=
    (neg_posSemidef_iff_eigenvalues_nonpos hA).mp hneg
  have hex_neg : ∃ k₀ : V, hAh.eigenvalues k₀ < 0 := by
    by_contra h
    push Not at h
    have hzero : hAh.eigenvalues = 0 := by
      ext k
      exact le_antisymm (heig_nonpos k) (h k)
    exact hAne (hAh.eigenvalues_eq_zero_iff.mp hzero)
  have hpert_symm : (A + (1 / 4 : ℝ) • A).IsSymm := hA.add (hA.smul _)
  rw [globalResponseDiff_def, globalSquaredResponse_symm_eq hpert_symm t,
    globalSquaredResponse_symm_eq hA t]
  have hscale : (2 * t) • (A + (1 / 4 : ℝ) • A) = ((5 / 2 : ℝ) * t) • A := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [hscale, trace_exp_smul_of_isSymm hA ((5 / 2 : ℝ) * t),
    trace_exp_smul_of_isSymm hA (2 * t), sub_lt_zero]
  refine Finset.sum_lt_sum (fun k _ => ?_) ?_
  · rw [Real.exp_le_exp]
    have hk : hAh.eigenvalues k ≤ 0 := heig_nonpos k
    linarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ (1 / 2 : ℝ) * t by positivity) hk]
  · rcases hex_neg with ⟨k₀, hk₀⟩
    refine ⟨k₀, Finset.mem_univ k₀, ?_⟩
    rw [Real.exp_lt_exp]
    have hneg_half : ((1 / 2 : ℝ) * t) * hAh.eigenvalues k₀ < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hk₀
    linarith

theorem witness_faster_decay {t : ℝ} (ht : 0 < t) :
    globalResponseDiff witnessMatA ((1 / 4 : ℝ) • witnessMatA) t < 0 := by
  rcases witnessMatA_isSymm_and_neg_posSemidef with ⟨hA, hpsd⟩
  have hAne : witnessMatA ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [witnessMatA_eq] at h00
    norm_num at h00
  exact faster_decay_of_positive_scaling hA hpsd hAne ht

end ConcreteWitnesses

end Papers.arxiv_2506_14609

end
