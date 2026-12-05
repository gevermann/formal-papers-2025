module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alban Bloor Riley, Marcus Webb, Michael L.
   Baker, "A Riemannian Gradient Descent Method for the Least Squares Inverse Eigenvalue
   Problem", arXiv:2504.07809, https://arxiv.org/abs/2504.07809v1, DOI:
   https://doi.org/10.1007/s10543-026-01113-z. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2504_07809.LiftProjection

import PaperLib.Analysis.Matrix.HadamardVariation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Smoothness and Hadamard Variations of Simple Symmetric Eigenvalues

This module establishes regularity and first- and second-order perturbation formulas for simple
eigenvalues of real symmetric matrices, specializing them to the least squares inverse eigenvalue
problem (LSIEP) objective `objective` on affine symmetric matrix families `affineMatrix`:

- `IsSimpleEig`, `isSimpleEig_iff`, `IsSimpleEig.exists_gap`: spectral simplicity and positive
  spectral gap for an ascending eigenvalue `orderedEig hM j₀`.
- `abs_orderedEig_sub_le_norm`: eigenvalue Lipschitz continuity `|λ_j(M) - λ_j(M')| ≤ ‖M - M'‖`
  from the Hoffman–Wielandt inequality.
- `exists_contDiffAt_simple_eigenpair_of_eigvec`, `exists_contDiffAt_simple_eigenpair`,
  `contDiffAt_orderedEig_line`: real-analytic (`ContDiffAt ℝ ∞`) local simple eigenpair branches
  via the implicit function theorem and smoothness along smooth symmetric curves.
- `hasDerivAt_orderedEig_line`, `second_deriv_orderedEig_line`: first and second Hadamard
  variation formulas along linear symmetric perturbations `t ↦ M₀ + t • V`.
- `hasFDerivAt_orderedEig_affineMatrix`, `gradient_objective_eq_algGrad`,
  `second_deriv_objective_line`, `taylor_two_le_of_second_deriv_le`: Hellmann–Feynman Fréchet
  derivative, Euclidean gradient `∇F(x) = J_rᵀ r(x, ρ)`, second directional derivative of
  `objective`, and second-order Taylor remainder upper bound.

## Main declarations

- `IsSimpleEig`, `isSimpleEig_iff`, `IsSimpleEig.exists_gap`
- `abs_orderedEig_sub_le_norm`
- `exists_contDiffAt_simple_eigenpair_of_eigvec`, `exists_contDiffAt_simple_eigenpair`,
  `contDiffAt_orderedEig_line`
- `hasDerivAt_orderedEig_line`, `second_deriv_orderedEig_line`
- `hasFDerivAt_orderedEig_affineMatrix`, `gradient_objective_eq_algGrad`,
  `second_deriv_objective_line`, `taylor_two_le_of_second_deriv_le`

## Source correspondence

- Section 1 (`\eqref{eqn: Objective function}`): `hasFDerivAt_orderedEig_affineMatrix`,
  `gradient_objective_eq_algGrad`.
- Section 4 (`\eqref{eqn:Hessian}`):
  `second_deriv_orderedEig_line`, `second_deriv_objective_line`,
  `taylor_two_le_of_second_deriv_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius InnerProductSpace

noncomputable section

namespace Papers.arxiv_2504_07809

/-! ### Spectral Simplicity and Hoffman–Wielandt Lipschitz Continuity -/

section SimplicityAndLipschitz

/-- Simplicity of the `j₀`-th ascending eigenvalue of a real symmetric matrix `M`: every distinct
eigenvalue index `j ≠ j₀` carries a distinct ascending eigenvalue. -/
def IsSimpleEig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (j₀ : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ j₀ → orderedEig hM j ≠ orderedEig hM j₀

@[simp, grind =]
theorem isSimpleEig_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (j₀ : Fin n) :
    IsSimpleEig hM j₀ ↔ ∀ j : Fin n, j ≠ j₀ → orderedEig hM j ≠ orderedEig hM j₀ :=
  Iff.rfl

/-- A simple eigenvalue `orderedEig hM j₀` is separated from all other eigenvalues by a strictly
positive spectral gap `δ > 0`. -/
theorem IsSimpleEig.exists_gap {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {hM : M.IsHermitian}
    {j₀ : Fin n} (hsimp : IsSimpleEig hM j₀) :
    ∃ δ > 0, ∀ j : Fin n, j ≠ j₀ → δ < |orderedEig hM j - orderedEig hM j₀| := by
  classical
  set S : Finset ℝ :=
    (Finset.univ.erase j₀).image (fun j ↦ |orderedEig hM j - orderedEig hM j₀|)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS / 2, half_pos ((Finset.lt_min'_iff S hS).mpr ?_), fun j hj ↦ ?_⟩
    · intro x hx
      obtain ⟨j, hj', rfl⟩ := Finset.mem_image.mp hx
      exact abs_pos.mpr (sub_ne_zero.mpr (hsimp j (Finset.ne_of_mem_erase hj')))
    · have hmem : |orderedEig hM j - orderedEig hM j₀| ∈ S :=
        Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩
      have hpos : 0 < S.min' hS := (Finset.lt_min'_iff S hS).mpr fun x hx ↦ by
        obtain ⟨k, hk', rfl⟩ := Finset.mem_image.mp hx
        exact abs_pos.mpr (sub_ne_zero.mpr (hsimp k (Finset.ne_of_mem_erase hk')))
      linarith [Finset.min'_le S _ hmem]
  · refine ⟨1, zero_lt_one, fun j hj ↦ False.elim (hS ⟨|orderedEig hM j - orderedEig hM j₀|, ?_⟩)⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩

/-- **Hoffman–Wielandt eigenvalue Lipschitz bound**: for any two real symmetric `n × n` matrices
`M` and `M'`, each ordered eigenvalue satisfies `|λ_j(M) - λ_j(M')| ≤ ‖M - M'‖` in the Frobenius
norm. -/
theorem abs_orderedEig_sub_le_norm {n : ℕ} {M M' : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hM' : M'.IsHermitian) (j : Fin n) :
    |orderedEig hM j - orderedEig hM' j| ≤ ‖M - M'‖ := by
  have hhw := hM.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hM'
  set e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (finCongr (Fintype.card_fin n)).symm.trans Fin.revPerm
  have hsum : ∑ k : Fin n, (orderedEig hM k - orderedEig hM' k) ^ 2 ≤ ‖M - M'‖ ^ 2 := by
    refine le_of_eq_of_le ?_ hhw
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [e, orderedEig_eq_eigenvalues₀]
  have hsq : |orderedEig hM j - orderedEig hM' j| ^ 2 ≤ ‖M - M'‖ ^ 2 := by
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun k : Fin n ↦ (orderedEig hM k - orderedEig hM' k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hsum
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

end SimplicityAndLipschitz

/-! ### Implicit Function Smoothness of Simple Eigenpairs -/

section SmoothSimpleEigenpair

private noncomputable def eigenpairResidualMap (n : ℕ)
    (p : Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) × ℝ)) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  (p.1.toEuclideanLin p.2.1 - p.2.2 • p.2.1, ⟪p.2.1, p.2.1⟫_ℝ - 1)

private lemma contDiff_eigenpairResidualMap (n : ℕ) :
    ContDiff ℝ ∞ (eigenpairResidualMap n) := by
  let toEucl : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let matEntry (i j : Fin n) :
      Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    { toFun := fun p ↦ p.1 i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let vecEntry (j : Fin n) :
      Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    { toFun := fun p ↦ p.2.1 j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h1 : ContDiff ℝ ∞
      (fun p : Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        p.1.toEuclideanLin p.2.1) := by
    have hpi : ContDiff ℝ ∞
        (fun p : Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
          fun i : Fin n ↦ ∑ j : Fin n, matEntry i j p * vecEntry j p) :=
      contDiff_pi.mpr fun i ↦ ContDiff.sum fun j _ ↦
        (matEntry i j).contDiff.mul (vecEntry j).contDiff
    exact toEucl.contDiff.comp hpi
  have h2 : ContDiff ℝ ∞
      (fun p : Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        p.2.2 • p.2.1) :=
    (contDiff_snd.comp contDiff_snd).smul (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞
      (fun p : Matrix (Fin n) (Fin n) ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        ⟪p.2.1, p.2.1⟫_ℝ - 1) :=
    (ContDiff.inner (𝕜 := ℝ) (contDiff_fst.comp contDiff_snd)
      (contDiff_fst.comp contDiff_snd)).sub contDiff_const
  exact (h1.sub h2).prodMk h3

private lemma hasFDerivAt_eigenpairResidualMap_snd {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) ℝ) (q₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ eigenpairResidualMap n (M₀, y))
      (((M₀.toEuclideanLin.toContinuousLinearMap ∘L
            ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) -
          (μ₀ • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ +
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight q₀)).prod
        ((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) q₀) ∘L
          ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)))
      (q₀, μ₀) := by
  have hfst : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ y.1)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (q₀, μ₀) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ y.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (q₀, μ₀) :=
    hasFDerivAt_snd
  have hlin : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ M₀.toEuclideanLin y.1)
      (M₀.toEuclideanLin.toContinuousLinearMap ∘L
        ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (q₀, μ₀) :=
    M₀.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp (q₀, μ₀) hfst
  have hsmul : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ y.2 • y.1)
      (μ₀ • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ +
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight q₀) (q₀, μ₀) := by
    convert hsnd.smul hfst using 1
  have hinner : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ ⟪y.1, y.1⟫_ℝ - 1)
      ((2 : ℝ) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) q₀) ∘L
        ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (q₀, μ₀) := by
    have hi := (HasFDerivAt.inner ℝ hfst hfst).sub_const (1 : ℝ)
    refine hi.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
    simp [two_mul, real_inner_comm]
  exact (hlin.sub hsmul).prodMk hinner

private lemma isInvertible_fderiv_eigenpairResidualMap_inr {n : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.IsHermitian) {j₀ : Fin n}
    (hsimp : IsSimpleEig hM₀ j₀) {q₀ : EuclideanSpace ℝ (Fin n)}
    (hq₀_eig : M₀.toEuclideanLin q₀ = orderedEig hM₀ j₀ • q₀)
    (hq₀_norm : ⟪q₀, q₀⟫_ℝ = 1) :
    (fderiv ℝ (eigenpairResidualMap n) (M₀, (q₀, orderedEig hM₀ j₀)) ∘L
      ContinuousLinearMap.inr ℝ (Matrix (Fin n) (Fin n) ℝ)
        (EuclideanSpace ℝ (Fin n) × ℝ)).IsInvertible := by
  set μ₀ := orderedEig hM₀ j₀
  set L := fderiv ℝ (eigenpairResidualMap n) (M₀, (q₀, μ₀)) ∘L
    ContinuousLinearMap.inr ℝ (Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace ℝ (Fin n) × ℝ)
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ ↦ eigenpairResidualMap n (M₀, y))
      L (q₀, μ₀) :=
    ((contDiff_eigenpairResidualMap n).differentiable (by simp) (M₀, (q₀, μ₀))).hasFDerivAt.comp
      (q₀, μ₀) (hasFDerivAt_prodMk_right M₀ (q₀, μ₀))
  have hLeq := hL.unique (hasFDerivAt_eigenpairResidualMap_snd M₀ q₀ μ₀)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dq, dμ⟩ hzero
    rw [hLeq] at hzero
    have h1' : M₀.toEuclideanLin dq - (μ₀ • dq + dμ • q₀) = 0 := by
      simpa using congrArg Prod.fst hzero
    have h1 : (M₀.toEuclideanLin dq - μ₀ • dq) - dμ • q₀ = 0 := by
      rw [sub_sub]
      exact h1'
    have h2 : 2 * ⟪q₀, dq⟫_ℝ = 0 := by
      simpa using congrArg Prod.snd hzero
    have hinner_zero : ⟪q₀, dq⟫_ℝ = 0 := by linarith
    have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM₀
    have hdμ : dμ = 0 := by
      have hp := congrArg (fun v ↦ ⟪q₀, v⟫_ℝ) h1
      simp only [inner_sub_right, inner_smul_right, inner_zero_right, hinner_zero, mul_zero,
        sub_zero, hq₀_norm, mul_one] at hp
      rw [← hsymm q₀ dq, hq₀_eig, inner_smul_left, conj_trivial, hinner_zero, mul_zero,
        zero_sub, neg_eq_zero] at hp
      exact hp
    have hdq_eig : M₀.toEuclideanLin dq = μ₀ • dq := by
      rw [hdμ, zero_smul, sub_zero, sub_eq_zero] at h1
      exact h1
    set hQ := isOrderedEigenbasis_orderedEigenbasis M₀ hM₀ (Equiv.refl (Fin n))
    set b := hQ.orthonormalBasis
    have hb_eig : ∀ j : Fin n, M₀.toEuclideanLin (b j) = orderedEig hM₀ j • b j := by
      intro j
      dsimp only [b]
      rw [hQ.orthonormalBasis_apply]
      simpa using hQ.toEuclideanLin_colVec j
    have hortho_of_eig : ∀ {v : EuclideanSpace ℝ (Fin n)},
        M₀.toEuclideanLin v = μ₀ • v → ∀ j : Fin n, j ≠ j₀ → ⟪b j, v⟫_ℝ = 0 := by
      intro v hv j hj
      have hrel : orderedEig hM₀ j * ⟪b j, v⟫_ℝ = μ₀ * ⟪b j, v⟫_ℝ := by
        calc orderedEig hM₀ j * ⟪b j, v⟫_ℝ
            = ⟪orderedEig hM₀ j • b j, v⟫_ℝ := by rw [inner_smul_left, conj_trivial]
          _ = ⟪M₀.toEuclideanLin (b j), v⟫_ℝ := by rw [hb_eig j]
          _ = ⟪b j, M₀.toEuclideanLin v⟫_ℝ := hsymm (b j) v
          _ = ⟪b j, μ₀ • v⟫_ℝ := by rw [hv]
          _ = μ₀ * ⟪b j, v⟫_ℝ := by rw [inner_smul_right]
      have hdiff : (orderedEig hM₀ j - μ₀) * ⟪b j, v⟫_ℝ = 0 := by linear_combination hrel
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hsimp j hj))
    have hq₀_rep : q₀ = ⟪b j₀, q₀⟫_ℝ • b j₀ := by
      conv_lhs => rw [← b.sum_repr q₀]
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by rw [b.repr_apply_apply, hortho_of_eig hq₀_eig j hj, zero_smul])
        (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
      congr 1
      exact b.repr_apply_apply q₀ j₀
    have hdq_rep : dq = ⟪b j₀, dq⟫_ℝ • b j₀ := by
      conv_lhs => rw [← b.sum_repr dq]
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by rw [b.repr_apply_apply, hortho_of_eig hdq_eig j hj, zero_smul])
        (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
      congr 1
      exact b.repr_apply_apply dq j₀
    have hbj₀_norm : ⟪b j₀, b j₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j₀, one_pow]
    have hcoeff_ne : ⟪b j₀, q₀⟫_ℝ ≠ 0 := by
      intro hc
      rw [hq₀_rep, hc, zero_smul, inner_zero_left] at hq₀_norm
      norm_num at hq₀_norm
    have hdq_coeff : ⟪b j₀, dq⟫_ℝ = 0 := by
      have hi : ⟪b j₀, q₀⟫_ℝ * ⟪b j₀, dq⟫_ℝ = 0 := by
        calc ⟪b j₀, q₀⟫_ℝ * ⟪b j₀, dq⟫_ℝ
            = ⟪⟪b j₀, q₀⟫_ℝ • b j₀, ⟪b j₀, dq⟫_ℝ • b j₀⟫_ℝ := by
                rw [inner_smul_left, inner_smul_right, conj_trivial, hbj₀_norm, mul_one]
          _ = ⟪q₀, dq⟫_ℝ := by rw [← hq₀_rep, ← hdq_rep]
          _ = 0 := hinner_zero
      exact (mul_eq_zero.mp hi).resolve_left hcoeff_ne
    rw [hdq_rep, hdq_coeff, zero_smul, hdμ]
    exact Prod.zero_eq_mk.symm
  let e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  exact ⟨e, ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- Local `C^∞` continuation of a prescribed unit eigenvector `q₀` and simple eigenvalue
`orderedEig hM₀ j₀` in a neighborhood of `M₀`. -/
theorem exists_contDiffAt_simple_eigenpair_of_eigvec {n : ℕ}
    {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.IsHermitian) {j₀ : Fin n}
    (hsimp : IsSimpleEig hM₀ j₀) {q₀ : EuclideanSpace ℝ (Fin n)}
    (hq₀_eig : M₀.toEuclideanLin q₀ = orderedEig hM₀ j₀ • q₀)
    (hq₀_norm : ⟪q₀, q₀⟫_ℝ = 1) :
    ∃ (q : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n))
      (lam : Matrix (Fin n) (Fin n) ℝ → ℝ),
      ContDiffAt ℝ ∞ q M₀ ∧ ContDiffAt ℝ ∞ lam M₀ ∧
      q M₀ = q₀ ∧ lam M₀ = orderedEig hM₀ j₀ ∧
      (∀ᶠ M in 𝓝 M₀, M.toEuclideanLin (q M) = lam M • q M ∧ ⟪q M, q M⟫_ℝ = 1) ∧
      (∀ᶠ M in 𝓝 M₀, ∀ (hM : M.IsHermitian), lam M = orderedEig hM j₀) := by
  set μ₀ := orderedEig hM₀ j₀
  have hΦ : ContDiffAt ℝ ∞ (eigenpairResidualMap n) (M₀, (q₀, μ₀)) :=
    (contDiff_eigenpairResidualMap n).contDiffAt
  have hinv := isInvertible_fderiv_eigenpairResidualMap_inr hM₀ hsimp hq₀_eig hq₀_norm
  set ψ := hΦ.implicitFunction (by simp) hinv
  have hψ_cd : ContDiffAt ℝ ∞ ψ M₀ := hΦ.contDiffAt_implicitFunction (by simp) hinv
  have hψ_self : ψ M₀ = (q₀, μ₀) := hΦ.implicitFunction_apply_self (by simp) hinv
  have hψ_ev : ∀ᶠ M in 𝓝 M₀,
      eigenpairResidualMap n (M, ψ M) = eigenpairResidualMap n (M₀, (q₀, μ₀)) :=
    hΦ.eventually_apply_implicitFunction (by simp) hinv
  have hΦ₀ : eigenpairResidualMap n (M₀, (q₀, μ₀)) = (0, 0) :=
    Prod.ext (sub_eq_zero.mpr hq₀_eig) (sub_eq_zero.mpr hq₀_norm)
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := hsimp.exists_gap
  have hlam_cont : Filter.Tendsto (fun M ↦ (ψ M).2) (𝓝 M₀) (𝓝 μ₀) := by
    have hc : Filter.Tendsto (fun M ↦ (ψ M).2) (𝓝 M₀) (𝓝 (ψ M₀).2) :=
      (contDiffAt_snd.comp M₀ hψ_cd).continuousAt
    rw [congrArg Prod.snd hψ_self] at hc
    exact hc
  have hlam_ball : ∀ᶠ M in 𝓝 M₀, dist ((ψ M).2) μ₀ < δ / 2 :=
    hlam_cont.eventually (Metric.ball_mem_nhds μ₀ (half_pos hδ_pos))
  have hM_ball : ∀ᶠ M in 𝓝 M₀, dist M M₀ < δ / 2 :=
    Metric.ball_mem_nhds M₀ (half_pos hδ_pos)
  refine ⟨fun M ↦ (ψ M).1, fun M ↦ (ψ M).2, contDiffAt_fst.comp M₀ hψ_cd,
    contDiffAt_snd.comp M₀ hψ_cd, congrArg Prod.fst hψ_self, congrArg Prod.snd hψ_self, ?_, ?_⟩
  · filter_upwards [hψ_ev] with M hM_eq
    rw [hΦ₀] at hM_eq
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hM_eq), sub_eq_zero.mp (congrArg Prod.snd hM_eq)⟩
  · filter_upwards [hψ_ev, hlam_ball, hM_ball] with M hM_eq hlam_d hM_d hM
    rw [hΦ₀] at hM_eq
    have heig_M : M.toEuclideanLin (ψ M).1 = (ψ M).2 • (ψ M).1 :=
      sub_eq_zero.mp (congrArg Prod.fst hM_eq)
    have hnorm_M : ⟪(ψ M).1, (ψ M).1⟫_ℝ = 1 :=
      sub_eq_zero.mp (congrArg Prod.snd hM_eq)
    have hq_ne : (ψ M).1 ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hnorm_M
      norm_num at hnorm_M
    set hQM := isOrderedEigenbasis_orderedEigenbasis M hM (Equiv.refl (Fin n))
    set bM := hQM.orthonormalBasis
    have hex_k : ∃ k : Fin n, ⟪bM k, (ψ M).1⟫_ℝ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq_ne
      rw [← bM.sum_repr (ψ M).1]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [bM.repr_apply_apply, hall k, zero_smul]
    obtain ⟨k, hk_ne⟩ := hex_k
    have hsymmM := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    have heig_val : (ψ M).2 = orderedEig hM k := by
      have hbM_k : M.toEuclideanLin (bM k) = orderedEig hM k • bM k := by
        dsimp only [bM]
        rw [hQM.orthonormalBasis_apply]
        exact hQM.toEuclideanLin_colVec k
      have hrel : orderedEig hM k * ⟪bM k, (ψ M).1⟫_ℝ = (ψ M).2 * ⟪bM k, (ψ M).1⟫_ℝ := by
        calc orderedEig hM k * ⟪bM k, (ψ M).1⟫_ℝ
            = ⟪orderedEig hM k • bM k, (ψ M).1⟫_ℝ := by rw [inner_smul_left, conj_trivial]
          _ = ⟪M.toEuclideanLin (bM k), (ψ M).1⟫_ℝ := by rw [hbM_k]
          _ = ⟪bM k, M.toEuclideanLin (ψ M).1⟫_ℝ := hsymmM (bM k) (ψ M).1
          _ = ⟪bM k, (ψ M).2 • (ψ M).1⟫_ℝ := by rw [heig_M]
          _ = (ψ M).2 * ⟪bM k, (ψ M).1⟫_ℝ := by rw [inner_smul_right]
      have hdiff : (orderedEig hM k - (ψ M).2) * ⟪bM k, (ψ M).1⟫_ℝ = 0 := by
        linear_combination hrel
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hk_ne)).symm
    have hk_eq : k = j₀ := by
      by_contra hkj
      have h1 : |orderedEig hM₀ k - μ₀| ≤
          |orderedEig hM₀ k - orderedEig hM k| + |(ψ M).2 - μ₀| := by
        calc |orderedEig hM₀ k - μ₀|
            = |(orderedEig hM₀ k - orderedEig hM k) + ((ψ M).2 - μ₀)| := by
                congr 1; linarith [heig_val]
          _ ≤ |orderedEig hM₀ k - orderedEig hM k| + |(ψ M).2 - μ₀| := abs_add_le _ _
      have h2 : |orderedEig hM₀ k - orderedEig hM k| < δ / 2 := by
        rw [dist_comm, dist_eq_norm] at hM_d
        exact (abs_orderedEig_sub_le_norm hM₀ hM k).trans_lt hM_d
      have h3 : |(ψ M).2 - μ₀| < δ / 2 := by simpa [Real.dist_eq] using hlam_d
      linarith [hδ_gap k hkj]
    rw [heig_val, hk_eq]

/-- Existence of local `C^∞` unit eigenvector and eigenvalue maps around any real symmetric
matrix `M₀` with a simple eigenvalue `orderedEig hM₀ j₀`. -/
theorem exists_contDiffAt_simple_eigenpair {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℝ}
    (hM₀ : M₀.IsHermitian) {j₀ : Fin n} (hsimp : IsSimpleEig hM₀ j₀) :
    ∃ (q : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n))
      (lam : Matrix (Fin n) (Fin n) ℝ → ℝ),
      ContDiffAt ℝ ∞ q M₀ ∧ ContDiffAt ℝ ∞ lam M₀ ∧
      ⟪q M₀, q M₀⟫_ℝ = 1 ∧ lam M₀ = orderedEig hM₀ j₀ ∧
      (∀ᶠ M in 𝓝 M₀, M.toEuclideanLin (q M) = lam M • q M ∧ ⟪q M, q M⟫_ℝ = 1) ∧
      (∀ᶠ M in 𝓝 M₀, ∀ (hM : M.IsHermitian), lam M = orderedEig hM j₀) := by
  set hQ := isOrderedEigenbasis_orderedEigenbasis M₀ hM₀ (Equiv.refl (Fin n))
  set q₀ := colVec (orderedEigenbasis M₀ hM₀ (Equiv.refl (Fin n))) j₀
  have hq₀_eig : M₀.toEuclideanLin q₀ = orderedEig hM₀ j₀ • q₀ := by
    simpa [q₀] using hQ.toEuclideanLin_colVec j₀
  have hq₀_norm : ⟪q₀, q₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (orthonormal_colVec hQ.1).1 j₀, one_pow]
  obtain ⟨q, lam, hq_cd, hlam_cd, _, hlam0, heig, hmatch⟩ :=
    exists_contDiffAt_simple_eigenpair_of_eigvec hM₀ hsimp hq₀_eig hq₀_norm
  refine ⟨q, lam, hq_cd, hlam_cd, ?_, hlam0, heig, hmatch⟩
  exact heig.self_of_nhds.2

/-- Along a `C^∞` family `M : ℝ → Matrix (Fin n) (Fin n) ℝ` of real symmetric matrices, a simple
ordered eigenvalue `t ↦ orderedEig (hM t) j₀` is `C^∞` at `t₀`. -/
theorem contDiffAt_orderedEig_line {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ t : ℝ, (M t).IsHermitian) {j₀ : Fin n} {t₀ : ℝ}
    (hM_smooth : ContDiffAt ℝ ∞ M t₀) (hsimp : IsSimpleEig (hM t₀) j₀) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ orderedEig (hM t) j₀) t₀ := by
  obtain ⟨_, lam, _, hlam_cd, _, _, _, hmatch⟩ :=
    exists_contDiffAt_simple_eigenpair (hM t₀) hsimp
  have hcomp : ContDiffAt ℝ ∞ (fun t : ℝ ↦ lam (M t)) t₀ := hlam_cd.comp t₀ hM_smooth
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hM_smooth.continuousAt.eventually hmatch] with t ht
  exact (ht (hM t)).symm

end SmoothSimpleEigenpair

/-! ### First and Second Hadamard Variations on Real Symmetric Matrices -/

section HadamardVariations

private def realToComplexMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map (algebraMap ℝ ℂ)

private noncomputable def realToComplexVecCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ ((v i : ℝ) : ℂ)
      map_add' := fun v w ↦ by ext i; simp
      map_smul' := fun c v ↦ by ext i; simp [Complex.real_smul] }

private def realToComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  realToComplexVecCLM n v

@[simp]
private lemma realToComplexVec_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    realToComplexVec v i = ((v i : ℝ) : ℂ) :=
  rfl

private lemma isHermitian_realToComplexMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : (realToComplexMat M).IsHermitian := by
  ext r s
  have hsr : M s r = M r s := by simpa using hM.apply r s
  simp [realToComplexMat, hsr]

private lemma realToComplexMat_add_smul {n : ℕ} (M₀ V : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    realToComplexMat (M₀ + t • V) = realToComplexMat M₀ + (t : ℂ) • realToComplexMat V := by
  ext r s
  simp [realToComplexMat]

private lemma realToComplexMat_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (realToComplexMat M).toEuclideanLin (realToComplexVec v) =
      realToComplexVec (M.toEuclideanLin v) := by
  ext r
  simp [realToComplexMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma realToComplexVec_smul {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    realToComplexVec (c • v) = (c : ℂ) • realToComplexVec v := by
  ext r
  simp

private lemma inner_realToComplexVec {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪realToComplexVec v, realToComplexVec w⟫_ℂ = ((⟪v, w⟫_ℝ : ℝ) : ℂ) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma norm_realToComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖realToComplexVec v‖ = ‖v‖ := by
  have hc : ‖realToComplexVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h := congrArg Complex.re (inner_realToComplexVec v v)
    rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h
    norm_cast at h
  nlinarith [norm_nonneg (realToComplexVec v), norm_nonneg v]

private lemma isHermitian_add_smul_real {n : ℕ} {M₀ V : Matrix (Fin n) (Fin n) ℝ}
    (hM₀ : M₀.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    (M₀ + t • V).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
    hM₀.eq, hV.eq]

/-- **First Hadamard Variation (Hellmann–Feynman theorem)** along a linear symmetric perturbation
`t ↦ M₀ + t • V`: at `t = 0`, the derivative of a simple eigenvalue `orderedEig (hM_t t) j₀` with
unit eigenvector `q₀` equals `⟪q₀, V.toEuclideanLin q₀⟫_ℝ`. -/
theorem hasDerivAt_orderedEig_line {n : ℕ} {M₀ V : Matrix (Fin n) (Fin n) ℝ}
    (hM₀ : M₀.IsHermitian) (hV : V.IsHermitian)
    (hM_t : ∀ t : ℝ, (M₀ + t • V).IsHermitian) {j₀ : Fin n}
    (hsimp : IsSimpleEig hM₀ j₀) {q₀ : EuclideanSpace ℝ (Fin n)}
    (hq₀_eig : M₀.toEuclideanLin q₀ = orderedEig hM₀ j₀ • q₀)
    (hq₀_norm : ⟪q₀, q₀⟫_ℝ = 1) :
    HasDerivAt (fun t : ℝ ↦ orderedEig (hM_t t) j₀) ⟪q₀, V.toEuclideanLin q₀⟫_ℝ 0 := by
  obtain ⟨q_loc, lam_loc, hq_cd, hlam_cd, hq0, hlam0, heig, hmatch⟩ :=
    exists_contDiffAt_simple_eigenpair_of_eigvec hM₀ hsimp hq₀_eig hq₀_norm
  let line : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ M₀ + t • V
  have hline_cd : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline0 : line 0 = M₀ := by simp [line]
  have hline_tendsto : Filter.Tendsto line (𝓝 (0 : ℝ)) (𝓝 M₀) :=
    hline0 ▸ hline_cd.continuous.continuousAt
  have hu_cd : ContDiffAt ℝ ∞ (fun t ↦ q_loc (line t)) 0 := by
    rw [← hline0] at hq_cd
    exact hq_cd.comp 0 hline_cd.contDiffAt
  have hl_cd : ContDiffAt ℝ ∞ (fun t ↦ lam_loc (line t)) 0 := by
    rw [← hline0] at hlam_cd
    exact hlam_cd.comp 0 hline_cd.contDiffAt
  have hu_deriv : HasDerivAt (fun t ↦ realToComplexVec (q_loc (line t)))
      (realToComplexVec (deriv (fun t ↦ q_loc (line t)) 0)) 0 :=
    (realToComplexVecCLM n).hasFDerivAt.comp_hasDerivAt 0
      (hu_cd.differentiableAt (by simp)).hasDerivAt
  have hl_deriv : HasDerivAt (fun t ↦ lam_loc (line t))
      (deriv (fun t ↦ lam_loc (line t)) 0) 0 :=
    (hl_cd.differentiableAt (by simp)).hasDerivAt
  have heig_ℂ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (realToComplexMat M₀ + (t : ℂ) • realToComplexMat V).toEuclideanLin
          (realToComplexVec (q_loc (line t))) =
        (lam_loc (line t) : ℂ) • realToComplexVec (q_loc (line t)) := by
    filter_upwards [hline_tendsto.eventually heig] with t ht
    rw [← realToComplexMat_add_smul M₀ V t, realToComplexMat_toEuclideanLin, ht.1,
      realToComplexVec_smul]
  have hnorm_ℂ : ‖realToComplexVec (q_loc (line 0))‖ = 1 := by
    have hsq : ‖q₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hq₀_norm]
    rw [hline0, hq0, norm_realToComplexVec]
    nlinarith [norm_nonneg q₀]
  have hfirst := Matrix.hadamard_first_variation_linear
    (isHermitian_realToComplexMat hM₀) (isHermitian_realToComplexMat hV)
    heig_ℂ hl_deriv hu_deriv hnorm_ℂ
  have hval : deriv (fun t ↦ lam_loc (line t)) 0 = ⟪q₀, V.toEuclideanLin q₀⟫_ℝ := by
    rw [hfirst, hline0, hq0, realToComplexMat_toEuclideanLin, inner_realToComplexVec,
      Complex.ofReal_re]
  rw [hval] at hl_deriv
  have hev_lam : ∀ᶠ t in 𝓝 (0 : ℝ), orderedEig (hM_t t) j₀ = lam_loc (line t) := by
    filter_upwards [hline_tendsto.eventually hmatch] with t ht
    exact (ht (hM_t t)).symm
  exact hl_deriv.congr_of_eventuallyEq hev_lam

/-- **Second Hadamard Variation Formula** along a linear symmetric perturbation `t ↦ M₀ + t • V`:
for a simple eigenvalue `orderedEig hM₀ (ρ i)` with ordered eigenbasis `Q`,
`λ_{ρ(i)}''(0) = 2 * ∑ j ≠ i, ⟪q_j, V q_i⟫² / (λ_{ρ(i)}(M₀) - λ_{ρ(j)}(M₀))`. -/
theorem second_deriv_orderedEig_line {n : ℕ} {M₀ V : Matrix (Fin n) (Fin n) ℝ}
    (hM₀ : M₀.IsHermitian) (hV : V.IsHermitian)
    (hM_t : ∀ t : ℝ, (M₀ + t • V).IsHermitian)
    {ρ : Equiv.Perm (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis M₀ hM₀ ρ Q) (i : Fin n) (hsimp : IsSimpleEig hM₀ (ρ i)) :
    deriv (deriv (fun t : ℝ ↦ orderedEig (hM_t t) (ρ i))) 0 =
      2 * ∑ j ∈ Finset.univ.erase i,
        ⟪colVec Q j, V.toEuclideanLin (colVec Q i)⟫_ℝ ^ 2 /
          (orderedEig hM₀ (ρ i) - orderedEig hM₀ (ρ j)) := by
  set q₀ := colVec Q i
  have hq₀_eig : M₀.toEuclideanLin q₀ = orderedEig hM₀ (ρ i) • q₀ := hQ.toEuclideanLin_colVec i
  have hq₀_norm : ⟪q₀, q₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (orthonormal_colVec hQ.1).1 i, one_pow]
  obtain ⟨q_loc, lam_loc, hq_cd, hlam_cd, hq0, hlam0, heig, hmatch⟩ :=
    exists_contDiffAt_simple_eigenpair_of_eigvec hM₀ hsimp hq₀_eig hq₀_norm
  let line : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ M₀ + t • V
  have hline_cd : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline0 : line 0 = M₀ := by simp [line]
  have hline_tendsto : Filter.Tendsto line (𝓝 (0 : ℝ)) (𝓝 M₀) :=
    hline0 ▸ hline_cd.continuous.continuousAt
  have hu_cd : ContDiffAt ℝ ∞ (fun t ↦ q_loc (line t)) 0 := by
    rw [← hline0] at hq_cd
    exact hq_cd.comp 0 hline_cd.contDiffAt
  have hl_cd : ContDiffAt ℝ ∞ (fun t ↦ lam_loc (line t)) 0 := by
    rw [← hline0] at hlam_cd
    exact hlam_cd.comp 0 hline_cd.contDiffAt
  set u := fun t ↦ q_loc (line t)
  set lam := fun t ↦ lam_loc (line t)
  have hu_cd2 : ContDiffAt ℝ 2 u 0 := hu_cd.of_le (by simp)
  have hl_cd2 : ContDiffAt ℝ 2 lam 0 := hl_cd.of_le (by simp)
  have hlam_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt lam (deriv lam t) t := by
    filter_upwards [hl_cd2.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt
  have hlam'_deriv : HasDerivAt (deriv lam) (deriv (deriv lam) 0) 0 :=
    ((hl_cd2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hu_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (deriv u t) t := by
    filter_upwards [hu_cd2.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt
  have hu'_deriv : HasDerivAt (deriv u) (deriv (deriv u) 0) 0 :=
    ((hu_cd2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have huℂ_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s ↦ realToComplexVec (u s)) (realToComplexVec (deriv u t)) t := by
    filter_upwards [hu_ev] with t ht
    exact (realToComplexVecCLM n).hasFDerivAt.comp_hasDerivAt t ht
  have huℂ'_deriv : HasDerivAt (fun t ↦ realToComplexVec (deriv u t))
      (realToComplexVec (deriv (deriv u) 0)) 0 :=
    (realToComplexVecCLM n).hasFDerivAt.comp_hasDerivAt 0 hu'_deriv
  have heig_ℂ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (realToComplexMat M₀ + (t : ℂ) • realToComplexMat V).toEuclideanLin
          (realToComplexVec (u t)) = (lam t : ℂ) • realToComplexVec (u t) := by
    filter_upwards [hline_tendsto.eventually heig] with t ht
    dsimp only [u, lam]
    rw [← realToComplexMat_add_smul M₀ V t, realToComplexMat_toEuclideanLin, ht.1,
      realToComplexVec_smul]
  have hon_ℂ : Orthonormal ℂ (fun j : Fin n ↦ realToComplexVec (colVec Q j)) := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [inner_realToComplexVec, orthonormal_iff_ite.mp (orthonormal_colVec hQ.1) j k]
    split_ifs <;> simp
  let bℂ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    OrthonormalBasis.mk hon_ℂ (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hon_ℂ.linearIndependent).trans finrank_euclideanSpace.symm)).ge
  have hbℂ_apply : ∀ j : Fin n, bℂ j = realToComplexVec (colVec Q j) := fun j ↦ by
    simp [bℂ]
  have hbℂ_eig : ∀ j : Fin n,
      (realToComplexMat M₀).toEuclideanLin (bℂ j) =
        ((orderedEig hM₀ (ρ j) : ℝ) : ℂ) • bℂ j := fun j ↦ by
    rw [hbℂ_apply, realToComplexMat_toEuclideanLin, hQ.toEuclideanLin_colVec j,
      realToComplexVec_smul]
  have hsecond := Matrix.hadamard_second_variation_linear_zero_eq_two_mul
    (isHermitian_realToComplexMat hM₀) (isHermitian_realToComplexMat hV)
    heig_ℂ hlam_ev hlam'_deriv huℂ_ev huℂ'_deriv bℂ (fun j ↦ orderedEig hM₀ (ρ j)) hbℂ_eig
    i (by simp [u, hline0, hq0, q₀, hbℂ_apply]) (by simp [lam, hline0, hlam0])
    (fun j hj ↦ hsimp (ρ j) (ρ.injective.ne hj))
  have hev_lam : (fun t : ℝ ↦ orderedEig (hM_t t) (ρ i)) =ᶠ[𝓝 (0 : ℝ)] lam := by
    filter_upwards [hline_tendsto.eventually hmatch] with t ht
    exact (ht (hM_t t)).symm
  rw [hev_lam.deriv.deriv_eq, hsecond]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [hbℂ_apply, hbℂ_apply, realToComplexMat_toEuclideanLin, inner_realToComplexVec,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end HadamardVariations

/-! ### Hellmann–Feynman Gradient, Second Directional Derivative, and Taylor Bound -/

section ObjectiveDerivatives

/-- **Hellmann–Feynman Fréchet derivative on `affineMatrix`**: at any `x` where `orderedEig` at
index `j₀` is simple with unit eigenvector `q₀`, the Fréchet derivative of
`y ↦ orderedEig (isHermitian_affineMatrix hA₀ hA y) j₀` at `x` is the dual of the vector
`r ↦ ⟪q₀, (A r).toEuclideanLin q₀⟫_ℝ`. -/
theorem hasFDerivAt_orderedEig_affineMatrix {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ} (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (x : EuclideanSpace ℝ (Fin ℓ)) {j₀ : Fin n}
    (hsimp : IsSimpleEig (isHermitian_affineMatrix hA₀ hA x) j₀)
    {q₀ : EuclideanSpace ℝ (Fin n)}
    (hq₀_eig : (affineMatrix A₀ A x).toEuclideanLin q₀ =
      orderedEig (isHermitian_affineMatrix hA₀ hA x) j₀ • q₀)
    (hq₀_norm : ⟪q₀, q₀⟫_ℝ = 1) :
    HasFDerivAt (fun y ↦ orderedEig (isHermitian_affineMatrix hA₀ hA y) j₀)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin ℓ)))
        (WithLp.toLp 2 fun r : Fin ℓ ↦ ⟪q₀, (A r).toEuclideanLin q₀⟫_ℝ)) x := by
  let f : EuclideanSpace ℝ (Fin ℓ) → ℝ :=
    fun y ↦ orderedEig (isHermitian_affineMatrix hA₀ hA y) j₀
  have haff_cd : ContDiff ℝ ∞ (affineMatrix A₀ A) := by
    rw [show affineMatrix A₀ A = fun y : EuclideanSpace ℝ (Fin ℓ) ↦ A₀ + ∑ i : Fin ℓ, y i • A i
      from rfl]
    exact contDiff_const.add (ContDiff.sum fun i _ ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ).contDiff.smul contDiff_const)
  obtain ⟨_, lam, _, hlam_cd, _, _, _, hmatch⟩ :=
    exists_contDiffAt_simple_eigenpair (isHermitian_affineMatrix hA₀ hA x) hsimp
  have hf_cd : ContDiffAt ℝ ∞ f x := by
    refine (hlam_cd.comp x haff_cd.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [haff_cd.continuous.continuousAt.eventually hmatch] with y hy
    exact (hy (isHermitian_affineMatrix hA₀ hA y)).symm
  have hf_diff : DifferentiableAt ℝ f x := hf_cd.differentiableAt (by simp)
  set w : EuclideanSpace ℝ (Fin ℓ) :=
    WithLp.toLp 2 fun r : Fin ℓ ↦ ⟪q₀, (A r).toEuclideanLin q₀⟫_ℝ
  have hfeq : fderiv ℝ f x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin ℓ))) w := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hline_eq : (fun t : ℝ ↦ affineMatrix A₀ A (x + t • v)) =
        (fun t : ℝ ↦ affineMatrix A₀ A x + t • linearMatrix A v) := funext fun t ↦ by
      simp [affineMatrix_eq_add_linearMatrix, add_assoc]
    have hd1 : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
      have hseg : HasDerivAt (fun t : ℝ ↦ x + t • v)
          ((0 : EuclideanSpace ℝ (Fin ℓ)) + (1 : ℝ) • v) 0 :=
        (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      simp only [zero_add, one_smul] at hseg
      have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
        simpa using hf_diff.hasFDerivAt
      have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ x + t • v) (fderiv ℝ f x v) 0 := by
        simpa using hfx.comp_hasDerivAt 0 hseg
      exact hcomp
    have hd2 : HasDerivAt (fun t : ℝ ↦ f (x + t • v))
        ⟪q₀, (linearMatrix A v).toEuclideanLin q₀⟫_ℝ 0 := by
      have h := hasDerivAt_orderedEig_line (isHermitian_affineMatrix hA₀ hA x)
        (isHermitian_linearMatrix hA v)
        (fun t ↦ isHermitian_add_smul_real (isHermitian_affineMatrix hA₀ hA x)
          (isHermitian_linearMatrix hA v) t) hsimp hq₀_eig hq₀_norm
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      dsimp only [f]
      exact congrFun (orderedEig_congr (congrFun hline_eq t) _ _) j₀
    rw [hd1.unique hd2, InnerProductSpace.toDual_apply_apply, linearMatrix_def,
      map_sum, LinearMap.sum_apply, inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [w, RCLike.inner_apply, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  rw [← hfeq]
  exact hf_diff.hasFDerivAt

/-- **Euclidean gradient of the LSIEP objective**: when the `m` matched eigenvalues
`λ_{ρ(i)}(A(x))` are simple, `∇F(x) = J_rᵀ r(x, ρ) = algGrad`. -/
theorem gradient_objective_eq_algGrad {n ℓ m : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ} (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (hmn : m ≤ n) (lamStar : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin ℓ))
    {ρ : Equiv.Perm (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hsimp : ∀ i : Fin m,
      IsSimpleEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i))) :
    gradient (fun y ↦ objective hA₀ hA hmn lamStar y ρ) x =
      algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q) := by
  have hterm : ∀ i : Fin m,
      HasFDerivAt
        (fun y ↦ (1 / 2 : ℝ) *
          (orderedEig (isHermitian_affineMatrix hA₀ hA y) (ρ (Fin.castLE hmn i)) -
            lamStar i) ^ 2)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin ℓ)))
          (residual hA₀ hA hmn lamStar x ρ i •
            WithLp.toLp 2 fun r : Fin ℓ ↦
              ⟪colVec Q (Fin.castLE hmn i), (A r).toEuclideanLin (colVec Q (Fin.castLE hmn i))⟫_ℝ))
        x := by
    intro i
    set j₀ := ρ (Fin.castLE hmn i)
    set q₀ := colVec Q (Fin.castLE hmn i)
    have hq₀_eig : (affineMatrix A₀ A x).toEuclideanLin q₀ =
        orderedEig (isHermitian_affineMatrix hA₀ hA x) j₀ • q₀ :=
      hQ.toEuclideanLin_colVec (Fin.castLE hmn i)
    have hq₀_norm : ⟪q₀, q₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (orthonormal_colVec hQ.1).1 (Fin.castLE hmn i), one_pow]
    have hf := (hasFDerivAt_orderedEig_affineMatrix hA₀ hA x (hsimp i) hq₀_eig hq₀_norm).sub_const
      (lamStar i)
    have hsq := ((hf.pow 2).const_mul (1 / 2 : ℝ))
    refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial, residual_apply, q₀]
    ring
  have hobj : HasFDerivAt (fun y ↦ objective hA₀ hA hmn lamStar y ρ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin ℓ)))
        (algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q))) x := by
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have heq_fun : (fun y ↦ ∑ i : Fin m, (1 / 2 : ℝ) *
        (orderedEig (isHermitian_affineMatrix hA₀ hA y) (ρ (Fin.castLE hmn i)) -
          lamStar i) ^ 2) = fun y ↦ objective hA₀ hA hmn lamStar y ρ :=
      funext fun y ↦ by rw [objective_eq_half_sum_sq, Finset.mul_sum]
    rw [heq_fun] at hsum
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, inner_smul_left, conj_trivial, RCLike.inner_apply, algGrad_apply,
      jacobianMatrix_apply, colVec_firstCols, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [mul_left_comm, mul_comm]
  rw [gradient, hobj.fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- **Second directional derivative of the LSIEP objective** along `t ↦ x + t • v` at `t = 0`:
`(d²/dt²)|_{t=0} F(x + t v, ρ)` decomposes into the Gauss–Newton term `‖J_r v‖²` plus the
residual-weighted second Hadamard variation sum. -/
theorem second_deriv_objective_line {n ℓ m : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ} (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (hmn : m ≤ n) (lamStar : Fin m → ℝ) (x v : EuclideanSpace ℝ (Fin ℓ))
    {ρ : Equiv.Perm (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (hsimp : ∀ i : Fin m,
      IsSimpleEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i))) :
    deriv (deriv (fun t : ℝ ↦ objective hA₀ hA hmn lamStar (x + t • v) ρ)) 0 =
      ‖(jacobianMatrix A (firstCols hmn Q)).toEuclideanLin v‖ ^ 2 +
        2 * ∑ k : Fin m, residual hA₀ hA hmn lamStar x ρ k *
          ∑ t ∈ Finset.univ.erase (Fin.castLE hmn k),
            ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
              (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
                orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) := by
  set M₀ := affineMatrix A₀ A x
  set hM₀ := isHermitian_affineMatrix hA₀ hA x
  set V := linearMatrix A v
  set hV := isHermitian_linearMatrix hA v
  have hline_eq : ∀ t : ℝ, affineMatrix A₀ A (x + t • v) = M₀ + t • V := fun t ↦ by
    simp [M₀, V, affineMatrix_eq_add_linearMatrix, add_assoc]
  set f : Fin m → ℝ → ℝ := fun k t ↦
    orderedEig (isHermitian_affineMatrix hA₀ hA (x + t • v)) (ρ (Fin.castLE hmn k))
  set h : Fin m → ℝ → ℝ := fun k t ↦ (1 / 2 : ℝ) * (f k t - lamStar k) ^ 2
  have hf_eq : ∀ k : Fin m, f k = fun t ↦
      orderedEig (isHermitian_add_smul_real hM₀ hV t) (ρ (Fin.castLE hmn k)) := fun k ↦
    funext fun t ↦ orderedEig_congr (hline_eq t) _ _ ▸ rfl
  have hf_cd2 : ∀ k : Fin m, ContDiffAt ℝ 2 (f k) 0 := by
    intro k
    rw [hf_eq k]
    have hline_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ M₀ + t • V) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h0 : M₀ + (0 : ℝ) • V = M₀ := by simp
    have hs : IsSimpleEig (isHermitian_add_smul_real hM₀ hV 0) (ρ (Fin.castLE hmn k)) := by
      have hc := orderedEig_congr h0 (isHermitian_add_smul_real hM₀ hV 0) hM₀
      intro j hj
      simpa [hc] using hsimp k j hj
    exact (contDiffAt_orderedEig_line (fun t ↦ isHermitian_add_smul_real hM₀ hV t)
      hline_cd.contDiffAt hs).of_le (by simp)
  have hh_deriv1 : ∀ k : Fin m, ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (h k) t = (f k t - lamStar k) * deriv (f k) t := by
    intro k
    filter_upwards [(hf_cd2 k).eventually (by simp)] with t ht
    have hft : HasDerivAt (f k) (deriv (f k) t) t := (ht.differentiableAt (by simp)).hasDerivAt
    have hht : HasDerivAt (h k) ((f k t - lamStar k) * deriv (f k) t) t := by
      convert (((hft.sub_const (lamStar k)).pow 2).const_mul (1 / 2 : ℝ)) using 1
      ring
    exact hht.deriv
  have hh_deriv2 : ∀ k : Fin m,
      HasDerivAt (deriv (h k))
        (deriv (f k) 0 ^ 2 + (f k 0 - lamStar k) * deriv (deriv (f k)) 0) 0 := by
    intro k
    have hf0 : HasDerivAt (f k) (deriv (f k) 0) 0 :=
      ((hf_cd2 k).differentiableAt (by simp)).hasDerivAt
    have hf'0 : HasDerivAt (deriv (f k)) (deriv (deriv (f k)) 0) 0 :=
      (((hf_cd2 k).derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
    have hprod : HasDerivAt (fun t ↦ (f k t - lamStar k) * deriv (f k) t)
        (deriv (f k) 0 ^ 2 + (f k 0 - lamStar k) * deriv (deriv (f k)) 0) 0 := by
      convert (hf0.sub_const (lamStar k)).mul hf'0 using 1
      ring
    exact hprod.congr_of_eventuallyEq (hh_deriv1 k)
  set g : ℝ → ℝ := fun t ↦ objective hA₀ hA hmn lamStar (x + t • v) ρ
  have hg_eq : g = fun t ↦ ∑ k : Fin m, h k t :=
    funext fun t ↦ by
      dsimp only [g, h]
      rw [objective_eq_half_sum_sq, Finset.mul_sum]
  have hg_deriv1 : ∀ᶠ t in 𝓝 (0 : ℝ), deriv g t = ∑ k : Fin m, deriv (h k) t := by
    have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k : Fin m, HasDerivAt (h k) (deriv (h k) t) t :=
      eventually_all.mpr fun k ↦ by
        filter_upwards [(hf_cd2 k).eventually (by simp), hh_deriv1 k] with t ht hht
        have hft : HasDerivAt (f k) (deriv (f k) t) t := (ht.differentiableAt (by simp)).hasDerivAt
        rw [hht]
        convert (((hft.sub_const (lamStar k)).pow 2).const_mul (1 / 2 : ℝ)) using 1
        ring
    filter_upwards [hall] with t ht
    rw [hg_eq]
    exact (HasDerivAt.fun_sum fun k _ ↦ ht k).deriv
  have hg_deriv2 : HasDerivAt (deriv g)
      (∑ k : Fin m, (deriv (f k) 0 ^ 2 + (f k 0 - lamStar k) * deriv (deriv (f k)) 0)) 0 :=
    (HasDerivAt.fun_sum fun k _ ↦ hh_deriv2 k).congr_of_eventuallyEq hg_deriv1
  rw [hg_deriv2.deriv, Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hq_eig : M₀.toEuclideanLin (colVec Q (Fin.castLE hmn k)) =
        orderedEig hM₀ (ρ (Fin.castLE hmn k)) • colVec Q (Fin.castLE hmn k) :=
      hQ.toEuclideanLin_colVec (Fin.castLE hmn k)
    have hq_norm : ⟪colVec Q (Fin.castLE hmn k), colVec Q (Fin.castLE hmn k)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (orthonormal_colVec hQ.1).1 (Fin.castLE hmn k), one_pow]
    have hd1 : HasDerivAt (f k)
        ⟪colVec Q (Fin.castLE hmn k), V.toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ 0 := by
      rw [hf_eq k]
      exact hasDerivAt_orderedEig_line hM₀ hV (fun t ↦ isHermitian_add_smul_real hM₀ hV t)
        (hsimp k) hq_eig hq_norm
    rw [hd1.deriv, Real.norm_eq_abs, sq_abs, jacobianMatrix_toEuclideanLin_apply, colVec_firstCols]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hres : f k 0 - lamStar k = residual hA₀ hA hmn lamStar x ρ k := by
      simp [f, residual_apply]
    have hd2 : deriv (deriv (f k)) 0 =
        2 * ∑ t ∈ Finset.univ.erase (Fin.castLE hmn k),
          ⟪colVec Q t, V.toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
            (orderedEig hM₀ (ρ (Fin.castLE hmn k)) - orderedEig hM₀ (ρ t)) := by
      rw [hf_eq k]
      exact second_deriv_orderedEig_line hM₀ hV (fun t ↦ isHermitian_add_smul_real hM₀ hV t)
        hQ (Fin.castLE hmn k) (hsimp k)
    rw [hres, hd2]
    ring

/-- **Second-order Taylor upper bound** on `[0, 1]`: if `f : ℝ → ℝ` is `C^2` on `[0, 1]`,
differentiable at `0`, and satisfies `f''(t) ≤ c` on `(0, 1)`, then
`f 1 ≤ f 0 + f' 0 + (1 / 2) * c`. -/
theorem taylor_two_le_of_second_deriv_le {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) (hd0 : DifferentiableAt ℝ f 0)
    (hc : ∀ t ∈ Set.Ioo 0 1, deriv (deriv f) t ≤ c) :
    f 1 ≤ f 0 + deriv f 0 + (1 / 2 : ℝ) * c := by
  have hf' : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hf
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv zero_ne_one hf'
  rw [Set.uIoo_of_le zero_le_one] at hξ
  rw [Set.uIcc_of_le zero_le_one] at hrem
  have htaylor : taylorWithinEval f 1 (Set.Icc 0 1) 0 1 = f 0 + deriv f 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have hdwithin : derivWithin f (Set.Icc 0 1) 0 = deriv f 0 :=
      hd0.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 (Set.left_mem_Icc.mpr zero_le_one))
    simp [iteratedDerivWithin_one, hdwithin]
  have hiter2 : iteratedDeriv 2 f ξ = deriv (deriv f) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [htaylor, hiter2] at hrem
  have hξ_le : deriv (deriv f) ξ ≤ c := hc ξ hξ
  have hrem_val : f 1 - (f 0 + deriv f 0) = deriv (deriv f) ξ * (1 / 2 : ℝ) := by
    rw [hrem]
    ring
  linarith

end ObjectiveDerivatives

end Papers.arxiv_2504_07809
