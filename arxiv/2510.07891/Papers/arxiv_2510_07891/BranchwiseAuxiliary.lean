module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Bermudez, "Metric Signature as an
   Auxiliary Order Parameter: A Causal Viability Criterion", arXiv:2510.07891 (v1),
   https://arxiv.org/abs/2510.07891v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2510_07891.SignatureAction

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.TotallyDisconnected
import TauCeti.Analysis.Matrix.HermitianSignature.Continuity

/-!
# Branchwise Auxiliary Separation of Variables and Coupled Field Equations

Formalizes the first part of Section 2.2 ("Branchwise separation of variables") and Equation `(2)`
of Miguel Bermudez, *Metric Signature as an Auxiliary Order Parameter: A Causal Viability
Criterion* (`arXiv:2510.07891v1`).

## Main declarations

* `Papers.arxiv_2510_07891.exists_sylvester_factorization`,
  `Papers.arxiv_2510_07891.sylvester_ambiguity_iff`,
  `Papers.arxiv_2510_07891.eventually_exists_sylvester_factorization`: Sylvester congruence
  $H = S H_{p,q} S^T$, exact $O(p,q)$ right-multiplication ambiguity, and local existence of
  factorizations around any invertible symmetric matrix.
* `Papers.arxiv_2510_07891.redefinedTetrad`,
  `Papers.arxiv_2510_07891.compositeMetric_sylvester_eq`,
  `Papers.arxiv_2510_07891.signatureActionDensity`,
  `Papers.arxiv_2510_07891.signatureActionDensity_o4_invariant`,
  `Papers.arxiv_2510_07891.signatureActionDensity_sylvester_eq`,
  `Papers.arxiv_2510_07891.exists_gl_not_invariant_quarticPotential`: tetrad redefinition
  $e' = eS$ absorbing $S$ into $g = e' H_{p,q} e'^T$, invariance of the Equation `(2)` action
  integrand under $O(n)$, separation of the metric sector onto $e'$, and non-invariance of
  $V(SH_{p,q}S^T)$ under $GL(n,\mathbb{R})$.
* `Papers.arxiv_2510_07891.traceGrad`, `Papers.arxiv_2510_07891.hasFDerivAt_det`,
  `Papers.arxiv_2510_07891.hasFDerivAt_sqrt_abs_det`,
  `Papers.arxiv_2510_07891.metricEulerDeriv`, `Papers.arxiv_2510_07891.metricActionDensity`,
  `Papers.arxiv_2510_07891.hasFDerivAt_metricActionDensity`,
  `Papers.arxiv_2510_07891.metricEulerDeriv_eq_of_fderiv`: trace gradient, Jacobi's
  determinant derivative, $\sqrt{|g|}$ variation, and the metric Euler derivative
  $\mathcal{E}^{\mu\nu} = \frac{2}{\sqrt{|g|}} \left.\frac{\delta S}{\delta g_{\mu\nu}}\right|_H$
  of Equation `(11)`.
* `Papers.arxiv_2510_07891.compositeMetricVarTetrad`,
  `Papers.arxiv_2510_07891.hasFDerivAt_compositeMetric_tetrad`,
  `Papers.arxiv_2510_07891.hasFDerivAt_signatureActionDensity_tetrad`,
  `Papers.arxiv_2510_07891.hasFDerivAt_signatureActionDensity_field`,
  `Papers.arxiv_2510_07891.signatureActionDensity_tetrad_eom_iff`,
  `Papers.arxiv_2510_07891.signatureActionDensity_field_eom_iff`,
  `Papers.arxiv_2510_07891.signatureActionDensity_coupled_eom_iff`,
  `Papers.arxiv_2510_07891.exists_field_eom_without_tetrad_eom_not_stationary`: coupled tetrad
  and $H$ Euler–Lagrange equations for `signatureActionDensity` (Equations `(11)`–`(14)`),
  exact equivalence with $\mathcal{E} = 0 \wedge \nabla V(H) = 0$ on non-degenerate branches, and a
  pre-coupling witness with $\mathcal{E} \neq 0$ and $\nabla V(H) \neq 0$.

## Source correspondence

* Section 2.1 (`signature_order_parameter_note.tex`, lines 98–103), Equation `(2)` (`eq:action`).
* Section 2.2 (`signature_order_parameter_note.tex`, lines 150–215), Equations `(8)`–`(14)`
  (`eq:sylvester`, `eq:new-tetrad`, `eq:fixed-internal-metric`, `eq:metric-euler`, `eq:tetrad-eom`,
  `eq:h-eom`, `eq:potential-eom`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07891

open Filter Topology
open scoped Finset Matrix Matrix.Norms.Frobenius

/-! ### 1. Sylvester Factorization, $O(p,q)$ Ambiguity, and Tetrad Redefinition -/

section SylvesterFactorization

private lemma permMatrix_mul_diagonal_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (d : n → ℝ) :
    σ.permMatrix ℝ * Matrix.diagonal d * (σ.permMatrix ℝ)ᵀ = Matrix.diagonal (d ∘ σ) := by
  ext i j
  rw [Matrix.mul_apply]
  have hrow : ∀ k : n, (σ.permMatrix ℝ * Matrix.diagonal d) i k =
      if σ i = k then d k else 0 := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, ↓reduceIte, Matrix.diagonal_apply]
      by_cases hk : σ i = k
      · subst hk; simp
      · simp [hk]
    · intro r _ hr
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul]
      rw [ite_eq_right_iff]
      intro heq
      exact absurd heq.symm hr
    · intro hmem; exact absurd (Finset.mem_univ (σ i)) hmem
  rw [Finset.sum_eq_single (σ i)]
  · rw [hrow (σ i)]
    simp only [↓reduceIte, Matrix.transpose_apply]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Matrix.diagonal_apply, Function.comp_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h).symm
      simp [hij, hne]
  · intro k _ hk
    rw [hrow k, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ (σ i)) hmem

private lemma isUnit_det_of_mul_transpose_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : A * Aᵀ = 1) : IsUnit A.det := by
  have hdet : A.det * A.det = 1 := by
    calc
      A.det * A.det = A.det * Aᵀ.det := by rw [Matrix.det_transpose]
      _ = (A * Aᵀ).det := (Matrix.det_mul A Aᵀ).symm
      _ = 1 := by rw [h, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-- **Sylvester factorization.** Every invertible real symmetric matrix `H` on `Fin n`
admits an invertible congruence `S` such that `S * signatureRep n p * Sᵀ = H`, where
`p = hH.negInertia`. -/
theorem exists_sylvester_factorization {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : Matrix.IsHermitian H) (hdet : IsUnit H.det) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ,
      IsUnit S.det ∧ S * signatureRep n (Matrix.IsHermitian.negInertia hH) * Sᵀ = H := by
  classical
  set p := Matrix.IsHermitian.negInertia hH
  have hcard_neg : Fintype.card {i : Fin n // hH.eigenvalues i < 0} = p := by
    dsimp only [p]
    rw [Matrix.IsHermitian.negInertia_def hH, Fintype.card_subtype]
  have hpn : p ≤ n := by
    calc
      p = Fintype.card {i : Fin n // hH.eigenvalues i < 0} := hcard_neg.symm
      _ ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
      _ = n := Fintype.card_fin n
  have hcard_pos : Fintype.card {i : Fin n // ¬ hH.eigenvalues i < 0} = n - p := by
    have hcomp := Fintype.card_subtype_compl (fun i : Fin n ↦ hH.eigenvalues i < 0)
    rw [hcard_neg, Fintype.card_fin] at hcomp
    omega
  have heig_ne : ∀ i : Fin n, hH.eigenvalues i ≠ 0 := by
    have hnull : H.nullity = 0 := (Matrix.nullity_eq_zero_iff_det_ne_zero H).mpr hdet.ne_zero
    have hzero : #{i : Fin n | hH.eigenvalues i = 0} = 0 := by
      rw [Matrix.IsHermitian.card_eigenvalues_eq_zero hH, hnull]
    rw [Finset.card_eq_zero] at hzero
    intro i hi
    have hmem : i ∈ Finset.univ.filter (fun k : Fin n ↦ hH.eigenvalues k = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hzero] at hmem
    exact Finset.notMem_empty i hmem
  let eNeg : {i : Fin n // hH.eigenvalues i < 0} ≃ Fin p :=
    Fintype.equivFinOfCardEq hcard_neg
  let ePos : {i : Fin n // ¬ hH.eigenvalues i < 0} ≃ Fin (n - p) :=
    Fintype.equivFinOfCardEq hcard_pos
  let eSplit : Fin n ≃ Fin p ⊕ Fin (n - p) :=
    (Equiv.sumCompl (fun i : Fin n ↦ hH.eigenvalues i < 0)).symm.trans (Equiv.sumCongr eNeg ePos)
  let eJoin : Fin p ⊕ Fin (n - p) ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hpn)).toEquiv
  let σ : Equiv.Perm (Fin n) := eSplit.trans eJoin
  have hσ_neg : ∀ j : Fin n, hH.eigenvalues (σ.symm j) < 0 ↔ j.val < p := by
    have hmem : ∀ k : Fin n, hH.eigenvalues k < 0 ↔ (σ k).val < p := fun k ↦ by
      change hH.eigenvalues k < 0 ↔
        ((Fin.castOrderIso (Nat.add_sub_of_le hpn))
          (finSumFinEquiv ((Equiv.sumCongr eNeg ePos)
            ((Equiv.sumCompl (fun i : Fin n ↦ hH.eigenvalues i < 0)).symm k)))).val < p
      by_cases hk : hH.eigenvalues k < 0
      · have hs : (Equiv.sumCompl (fun i : Fin n ↦ hH.eigenvalues i < 0)).symm k =
            Sum.inl ⟨k, hk⟩ := by
          apply (Equiv.sumCompl _).injective
          simp
        rw [hs, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
        simp [hk]
      · have hs : (Equiv.sumCompl (fun i : Fin n ↦ hH.eigenvalues i < 0)).symm k =
            Sum.inr ⟨k, hk⟩ := by
          apply (Equiv.sumCompl _).injective
          simp
        rw [hs, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
        simp only [Fin.coe_orderIso_apply, Fin.val_natAdd, hk, false_iff, not_lt]
        exact Nat.le_add_right p _
    intro j
    simpa only [σ.apply_symm_apply] using hmem (σ.symm j)
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let P : Matrix (Fin n) (Fin n) ℝ := σ.permMatrix ℝ
  let W : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun j : Fin n ↦ Real.sqrt |hH.eigenvalues (σ.symm j)|)
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hP_mul : P * Pᵀ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hW_det : IsUnit W.det := by
    rw [Matrix.det_diagonal]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    exact (Real.sqrt_pos.mpr (abs_pos.mpr (heig_ne (σ.symm j)))).ne'
  refine ⟨U * P * W, ?_, ?_⟩
  · simp only [Matrix.det_mul]
    exact ((isUnit_det_of_mul_transpose_eq_one hU_mul).mul
      (isUnit_det_of_mul_transpose_eq_one hP_mul)).mul hW_det
  · have hW_diag : W * signatureRep n p * Wᵀ =
        Matrix.diagonal (fun j : Fin n ↦ hH.eigenvalues (σ.symm j)) := by
      have hWT : Wᵀ = W := Matrix.diagonal_transpose _
      rw [hWT, signatureRep_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      ext j
      rw [signatureDiag_apply]
      have hsq : Real.sqrt |hH.eigenvalues (σ.symm j)| *
          (Real.sqrt |hH.eigenvalues (σ.symm j)|) = |hH.eigenvalues (σ.symm j)| :=
        Real.mul_self_sqrt (abs_nonneg _)
      by_cases hj : j.val < p
      · have hneg : hH.eigenvalues (σ.symm j) < 0 := (hσ_neg j).mpr hj
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)]
        calc
          Real.sqrt |hH.eigenvalues (σ.symm j)| * (-1 : ℝ) *
              Real.sqrt |hH.eigenvalues (σ.symm j)|
            = -(Real.sqrt |hH.eigenvalues (σ.symm j)| *
                Real.sqrt |hH.eigenvalues (σ.symm j)|) := by ring
          _ = -|hH.eigenvalues (σ.symm j)| := by rw [hsq]
          _ = hH.eigenvalues (σ.symm j) := by rw [abs_of_neg hneg, neg_neg]
      · have hpos : 0 < hH.eigenvalues (σ.symm j) :=
          lt_of_le_of_ne (not_lt.mp ((hσ_neg j).not.mpr hj)) (heig_ne (σ.symm j)).symm
        rw [ite_eq_right_iff.mpr (fun hl ↦ absurd hl hj)]
        calc
          Real.sqrt |hH.eigenvalues (σ.symm j)| * (1 : ℝ) *
              Real.sqrt |hH.eigenvalues (σ.symm j)|
            = Real.sqrt |hH.eigenvalues (σ.symm j)| *
                Real.sqrt |hH.eigenvalues (σ.symm j)| := by ring
          _ = |hH.eigenvalues (σ.symm j)| := hsq
          _ = hH.eigenvalues (σ.symm j) := abs_of_pos hpos
    have hP_diag : P * Matrix.diagonal (fun j : Fin n ↦ hH.eigenvalues (σ.symm j)) * Pᵀ =
        Matrix.diagonal hH.eigenvalues := by
      rw [permMatrix_mul_diagonal_mul_transpose]
      congr 1
      ext i
      simp only [Function.comp_apply, σ.symm_apply_apply]
    have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      have h := hH.spectral_theorem
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
        RCLike.ofReal_real_eq_id, id_eq] using h
    calc
      (U * P * W) * signatureRep n p * (U * P * W)ᵀ
        = U * (P * (W * signatureRep n p * Wᵀ) * Pᵀ) * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by rw [hW_diag, hP_diag]
      _ = H := hspec.symm

/-- For invertible `P : GL (Fin n) ℝ`, preserving `signatureRep n p` by `Pᵀ * H_{p,q} * P`
(membership in `Matrix.indefiniteOrthogonalSubgroup (signatureDiag n p)`) is equivalent to
preserving it by `P * H_{p,q} * Pᵀ`. -/
theorem mem_indefiniteOrthogonalSubgroup_signatureDiag_iff {n p : ℕ} (P : GL (Fin n) ℝ) :
    P ∈ Matrix.indefiniteOrthogonalSubgroup (signatureDiag n p) ↔
      (P : Matrix (Fin n) (Fin n) ℝ) * signatureRep n p *
        (P : Matrix (Fin n) (Fin n) ℝ)ᵀ = signatureRep n p := by
  rw [Matrix.mem_indefiniteOrthogonalSubgroup_iff, ← signatureRep_def]
  set H := signatureRep n p
  let Pm : Matrix (Fin n) (Fin n) ℝ := P
  let Pi : Matrix (Fin n) (Fin n) ℝ := (P⁻¹ : GL (Fin n) ℝ)
  have hHsq : H * H = 1 := signatureRep_mul_self n p
  have hP_mul : Pm * Pi = 1 := P.mul_inv
  have hP_inv_mul : Pi * Pm = 1 := P.inv_mul
  have hPT_mul : Pmᵀ * Piᵀ = 1 := by
    rw [← Matrix.transpose_mul, hP_inv_mul, Matrix.transpose_one]
  have hPT_inv_mul : Piᵀ * Pmᵀ = 1 := by
    rw [← Matrix.transpose_mul, hP_mul, Matrix.transpose_one]
  constructor
  · intro h
    have h1 : H * (P : Matrix (Fin n) (Fin n) ℝ) = (Pi)ᵀ * H := by
      calc
        H * (P : Matrix (Fin n) (Fin n) ℝ)
          = 1 * (H * (P : Matrix (Fin n) (Fin n) ℝ)) := (Matrix.one_mul _).symm
        _ = (Pi)ᵀ * ((P : Matrix (Fin n) (Fin n) ℝ)ᵀ * H *
              (P : Matrix (Fin n) (Fin n) ℝ)) := by
            rw [← hPT_inv_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (Pi)ᵀ * H := by rw [h]
    have h2 : (P : Matrix (Fin n) (Fin n) ℝ) * H = H * (Pi)ᵀ := by
      calc
        (P : Matrix (Fin n) (Fin n) ℝ) * H
          = (H * (H * (P : Matrix (Fin n) (Fin n) ℝ))) * H := by
            rw [← Matrix.mul_assoc, hHsq, Matrix.one_mul]
        _ = H * ((Pi)ᵀ * H) * H := by rw [h1]
        _ = H * (Pi)ᵀ * (H * H) := by simp only [Matrix.mul_assoc]
        _ = H * (Pi)ᵀ := by rw [hHsq, Matrix.mul_one]
    calc
      (P : Matrix (Fin n) (Fin n) ℝ) * H * (P : Matrix (Fin n) (Fin n) ℝ)ᵀ
        = H * ((Pi)ᵀ * (P : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
          rw [h2, Matrix.mul_assoc]
      _ = H := by rw [hPT_inv_mul, Matrix.mul_one]
  · intro h
    have h1 : H * (P : Matrix (Fin n) (Fin n) ℝ)ᵀ = Pi * H := by
      calc
        H * (P : Matrix (Fin n) (Fin n) ℝ)ᵀ
          = 1 * (H * (P : Matrix (Fin n) (Fin n) ℝ)ᵀ) := (Matrix.one_mul _).symm
        _ = Pi * ((P : Matrix (Fin n) (Fin n) ℝ) * H *
              (P : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            rw [← hP_inv_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = Pi * H := by rw [h]
    have h2 : (P : Matrix (Fin n) (Fin n) ℝ)ᵀ * H = H * Pi := by
      calc
        (P : Matrix (Fin n) (Fin n) ℝ)ᵀ * H
          = (H * (H * (P : Matrix (Fin n) (Fin n) ℝ)ᵀ)) * H := by
            rw [← Matrix.mul_assoc, hHsq, Matrix.one_mul]
        _ = H * (Pi * H) * H := by rw [h1]
        _ = H * Pi * (H * H) := by simp only [Matrix.mul_assoc]
        _ = H * Pi := by rw [hHsq, Matrix.mul_one]
    calc
      (P : Matrix (Fin n) (Fin n) ℝ)ᵀ * H * (P : Matrix (Fin n) (Fin n) ℝ)
        = H * (Pi * (P : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [h2, Matrix.mul_assoc]
      _ = H := by rw [hP_inv_mul, Matrix.mul_one]

/-- **$O(p,q)$ ambiguity of Sylvester factorization.** Two invertible matrices
`S₁, S₂ ∈ GL (Fin n) ℝ` give the same matrix `S * H_{p,q} * Sᵀ` if and only if
`S₁⁻¹ * S₂ ∈ O(p, q)`. -/
theorem sylvester_ambiguity_iff {n p : ℕ} (S₁ S₂ : GL (Fin n) ℝ) :
    S₁.1 * signatureRep n p * S₁.1ᵀ = S₂.1 * signatureRep n p * S₂.1ᵀ ↔
      S₁⁻¹ * S₂ ∈ Matrix.indefiniteOrthogonalSubgroup (signatureDiag n p) := by
  rw [mem_indefiniteOrthogonalSubgroup_signatureDiag_iff]
  let S₁i : Matrix (Fin n) (Fin n) ℝ := (S₁⁻¹ : GL (Fin n) ℝ)
  have hS₁ : S₁i * S₁.1 = 1 := S₁.inv_mul
  have hS₁' : S₁.1 * S₁i = 1 := S₁.mul_inv
  have hS₁T : S₁.1ᵀ * S₁iᵀ = 1 := by
    rw [← Matrix.transpose_mul, hS₁, Matrix.transpose_one]
  have hS₁T' : S₁iᵀ * S₁.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hS₁', Matrix.transpose_one]
  have hP : ((S₁⁻¹ * S₂ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      S₁i * S₂.1 := rfl
  constructor
  · intro h
    calc
      ((S₁⁻¹ * S₂ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * signatureRep n p *
          ((S₁⁻¹ * S₂ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ
        = S₁i * (S₂.1 * signatureRep n p * S₂.1ᵀ) *
            (S₁i)ᵀ := by
          rw [hP, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = S₁i * (S₁.1 * signatureRep n p * S₁.1ᵀ) *
            (S₁i)ᵀ := by rw [← h]
      _ = (S₁i * S₁.1) * signatureRep n p *
            (S₁.1ᵀ * (S₁i)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = signatureRep n p := by rw [hS₁, hS₁T, Matrix.one_mul, Matrix.mul_one]
  · intro h
    let S₁m : Matrix (Fin n) (Fin n) ℝ := S₁
    let S₂m : Matrix (Fin n) (Fin n) ℝ := S₂
    let Pm : Matrix (Fin n) (Fin n) ℝ := (S₁⁻¹ * S₂ : GL (Fin n) ℝ)
    have h' : Pm * signatureRep n p * Pmᵀ = signatureRep n p := h
    have hS₂ : S₂m = S₁m * Pm := by
      change S₂.1 = S₁.1 * ((S₁⁻¹ * S₂ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      rw [hP, ← Matrix.mul_assoc, hS₁', Matrix.one_mul]
    calc
      S₁.1 * signatureRep n p * S₁.1ᵀ
        = S₁m * (Pm * signatureRep n p * Pmᵀ) * S₁mᵀ := by rw [h']
      _ = (S₁m * Pm) * signatureRep n p * (S₁m * Pm)ᵀ := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = S₂.1 * signatureRep n p * S₂.1ᵀ := by rw [← hS₂]

/-- Around any invertible symmetric matrix `H₀`, all sufficiently close symmetric matrices `H`
share the negative inertia `p₀ = hH₀.negInertia` and admit an invertible Sylvester factorization
`S * signatureRep n p₀ * Sᵀ = H`. -/
theorem eventually_exists_sylvester_factorization {n : ℕ} {H₀ : Matrix (Fin n) (Fin n) ℝ}
    (hH₀ : Matrix.IsHermitian H₀) (hdet₀ : IsUnit H₀.det) :
    ∀ᶠ H : Matrix (Fin n) (Fin n) ℝ in 𝓝 H₀,
      ∀ hH : Matrix.IsHermitian H,
        Matrix.IsHermitian.negInertia hH = Matrix.IsHermitian.negInertia hH₀ ∧
        ∃ S : Matrix (Fin n) (Fin n) ℝ,
          IsUnit S.det ∧ S * signatureRep n (Matrix.IsHermitian.negInertia hH₀) * Sᵀ = H := by
  obtain ⟨S₀, hS₀_det, hS₀⟩ := exists_sylvester_factorization hH₀ hdet₀
  have hdet_ev : ∀ᶠ H : Matrix (Fin n) (Fin n) ℝ in 𝓝 H₀, IsUnit H.det := by
    have hopen : IsOpen {H : Matrix (Fin n) (Fin n) ℝ | IsUnit H.det} := by
      have hset : {H : Matrix (Fin n) (Fin n) ℝ | IsUnit H.det} =
          Matrix.det ⁻¹' {y : ℝ | y ≠ 0} := by
        ext H
        simp [isUnit_iff_ne_zero]
      rw [hset]
      exact isOpen_ne.preimage continuous_id.matrix_det
    exact hopen.mem_nhds hdet₀
  filter_upwards [hH₀.eventually_exists_conjTranspose_mul_mul_eq hdet₀,
    hH₀.eventually_signature_eq hdet₀, hdet_ev] with H hR_fn hsig_fn hdet_H hH
  refine ⟨?_, ?_⟩
  · have h1 := hH.two_mul_negInertia
    have h0 := hH₀.two_mul_negInertia
    rw [Matrix.rank_of_det_ne_zero hdet_H.ne_zero, hsig_fn hH] at h1
    rw [Matrix.rank_of_det_ne_zero hdet₀.ne_zero] at h0
    omega
  · obtain ⟨R, hR_det, hR⟩ := hR_fn hH
    refine ⟨Rᵀ * S₀, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_transpose]
      exact hR_det.mul hS₀_det
    · have hR' : Rᵀ * H₀ * R = H := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR
      calc
        (Rᵀ * S₀) * signatureRep n (Matrix.IsHermitian.negInertia hH₀) * (Rᵀ * S₀)ᵀ
          = Rᵀ * (S₀ * signatureRep n (Matrix.IsHermitian.negInertia hH₀) * S₀ᵀ) * R := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
        _ = Rᵀ * H₀ * R := by rw [hS₀]
        _ = H := hR'

/-- On any preconnected region `U` of invertible symmetric matrices, the negative inertia is
constant. -/
theorem negInertia_eq_of_isPreconnected {n : ℕ} {U : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hU : IsPreconnected U) (hHerm : ∀ H ∈ U, Matrix.IsHermitian H)
    (hDet : ∀ H ∈ U, IsUnit H.det) {H₁ H₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : H₁ ∈ U) (h₂ : H₂ ∈ U) :
    Matrix.IsHermitian.negInertia (hHerm H₁ h₁) = Matrix.IsHermitian.negInertia (hHerm H₂ h₂) := by
  classical
  let sigFn : Matrix (Fin n) (Fin n) ℝ → ℤ := fun H ↦
    if h : Matrix.IsHermitian H then Matrix.IsHermitian.signature h else 0
  have hcont : ContinuousOn sigFn U := fun H hH_mem ↦ by
    have hev : ∀ᶠ B in 𝓝 H, ∀ hB : Matrix.IsHermitian B,
        Matrix.IsHermitian.signature hB = Matrix.IsHermitian.signature (hHerm H hH_mem) :=
      (hHerm H hH_mem).eventually_signature_eq (hDet H hH_mem)
    have hev_within : ∀ᶠ B in 𝓝[U] H, sigFn B = sigFn H := by
      filter_upwards [nhdsWithin_le_nhds hev, eventually_mem_nhdsWithin] with B hB hB_mem
      have hBH := hHerm B hB_mem
      simp only [sigFn, dite_eq_left hBH, dite_eq_left (hHerm H hH_mem)]
      exact hB hBH
    exact tendsto_nhds_of_eventually_eq hev_within
  have hsig_eq := hU.constant hcont h₁ h₂
  have hsig_eq' : (hHerm H₁ h₁).signature = (hHerm H₂ h₂).signature := by
    simpa only [sigFn, dite_eq_left (hHerm H₁ h₁), dite_eq_left (hHerm H₂ h₂)] using hsig_eq
  have h1 := (hHerm H₁ h₁).two_mul_negInertia
  have h2 := (hHerm H₂ h₂).two_mul_negInertia
  rw [Matrix.rank_of_det_ne_zero (hDet H₁ h₁).ne_zero, hsig_eq'] at h1
  rw [Matrix.rank_of_det_ne_zero (hDet H₂ h₂).ne_zero] at h2
  omega

/-- Redefined tetrad `e' = e * S` absorbing the Sylvester factor `S`. -/
def redefinedTetrad {n : Type*} [Fintype n] (e S : Matrix n n ℝ) : Matrix n n ℝ :=
  e * S

/-- Unfolding formula for `redefinedTetrad`. -/
theorem redefinedTetrad_def {n : Type*} [Fintype n] (e S : Matrix n n ℝ) :
    redefinedTetrad e S = e * S := by rfl

/-- Entrywise expansion of `redefinedTetrad`. -/
@[simp]
theorem redefinedTetrad_apply {n : Type*} [Fintype n] (e S : Matrix n n ℝ) (μ a : n) :
    redefinedTetrad e S μ a = ∑ b : n, e μ b * S b a := by
  rw [redefinedTetrad_def, Matrix.mul_apply]

/-- The redefined tetrad `e' = e * S` is invertible whenever both `e` and `S` are invertible. -/
theorem isUnit_det_redefinedTetrad {n : Type*} [Fintype n] [DecidableEq n]
    {e S : Matrix n n ℝ} (he : IsUnit e.det) (hS : IsUnit S.det) :
    IsUnit (redefinedTetrad e S).det := by
  rw [redefinedTetrad_def, Matrix.det_mul]
  exact he.mul hS

/-- **Metric redefinition identity.** Under `H = S * H_{p,q} * Sᵀ` and `e' = e * S`,
the composite metric is `g = e' * H_{p,q} * e'ᵀ`, placing all derivatives of the metric sector
into `e'`. -/
theorem compositeMetric_sylvester_eq {n : ℕ} (e S : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) :
    compositeMetric e (S * signatureRep n p * Sᵀ) =
      compositeMetric (redefinedTetrad e S) (signatureRep n p) := by
  rw [compositeMetric_def, compositeMetric_def, redefinedTetrad_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Action integrand density $\sqrt{|g|}[L_g(g) - V(H)]$ with $g = e H e^T$. -/
def signatureActionDensity {n : Type*} [Fintype n] [DecidableEq n]
    (L_g : Matrix n n ℝ → ℝ) (lam : ℝ) (e H : Matrix n n ℝ) : ℝ :=
  Real.sqrt |(compositeMetric e H).det| * (L_g (compositeMetric e H) - quarticPotential lam H)

/-- Unfolding formula for `signatureActionDensity`. -/
theorem signatureActionDensity_def {n : Type*} [Fintype n] [DecidableEq n]
    (L_g : Matrix n n ℝ → ℝ) (lam : ℝ) (e H : Matrix n n ℝ) :
    signatureActionDensity L_g lam e H =
      Real.sqrt |(compositeMetric e H).det| *
        (L_g (compositeMetric e H) - quarticPotential lam H) := by
  rfl

/-- Local $O(n)$ invariance of the action density under `(e, H) ↦ (e * Λᵀ, Λ * H * Λᵀ)`. -/
theorem signatureActionDensity_o4_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (L_g : Matrix n n ℝ → ℝ) (lam : ℝ) (e H : Matrix n n ℝ)
    (Λ : Matrix.orthogonalGroup n ℝ) :
    signatureActionDensity L_g lam (o4TetradAction e Λ) (o4FieldAction Λ H) =
      signatureActionDensity L_g lam e H := by
  simp only [signatureActionDensity_def, compositeMetric_o4_invariant,
    quarticPotential_o4_invariant]

/-- **Branchwise separation in the action density.** Under the
local Sylvester factorization `H = S * H_{p,q} * Sᵀ` and tetrad redefinition `e' = e * S`, the
metric density and curvature Lagrangian depend purely on `g' = compositeMetric e' H_{p,q}`, while
the potential depends algebraically on `S * H_{p,q} * Sᵀ`. -/
theorem signatureActionDensity_sylvester_eq {n : ℕ} (L_g : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (lam : ℝ) (e S : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) :
    signatureActionDensity L_g lam e (S * signatureRep n p * Sᵀ) =
      Real.sqrt |(compositeMetric (redefinedTetrad e S) (signatureRep n p)).det| *
        (L_g (compositeMetric (redefinedTetrad e S) (signatureRep n p)) -
          quarticPotential lam (S * signatureRep n p * Sᵀ)) := by
  rw [signatureActionDensity_def, compositeMetric_sylvester_eq]

/-- Under $O(n)$ transformations `Λ`, the transformed representative `Λ * H_{p,q} * Λᵀ` remains a
zero of `quarticPotential`. -/
theorem quarticPotential_o4_sylvester {n : ℕ} (lam : ℝ) (Λ : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : ℕ) :
    quarticPotential lam
        ((Λ : Matrix (Fin n) (Fin n) ℝ) * signatureRep n p * (Λ : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
      0 := by
  rw [← o4FieldAction_def, quarticPotential_o4_invariant, quarticPotential_signatureRep]

/-- Exact evaluation of `quarticPotential lam` at `S * H_{p,q} * Sᵀ` for `S = 2 • 1 ∈ GL(n, ℝ)`. -/
theorem quarticPotential_sylvester_two_smul (n p : ℕ) (lam : ℝ) :
    quarticPotential lam
        (((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * signatureRep n p *
          ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ) =
      (225 / 4 : ℝ) * lam * (n : ℝ) := by
  have hS_conj : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * signatureRep n p *
      ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = (4 : ℝ) • signatureRep n p := by
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    norm_num
  have hsq : ((4 : ℝ) • signatureRep n p) * ((4 : ℝ) • signatureRep n p) - 1 =
      (15 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, signatureRep_mul_self, smul_smul]
    ext i j
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  rw [hS_conj, quarticPotential_def, hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Non-invariance under $GL(n, \mathbb{R})$.** Unlike the $O(n)$ gauge symmetry, general
`S ∈ GL(n, ℝ)` change the quartic potential `V(S * H_{p,q} * Sᵀ)` (confirming that Sylvester
factorization is a change of variables, not an enlargement of the gauge group to
$GL(n, \mathbb{R})$). -/
theorem exists_gl_not_invariant_quarticPotential {n : ℕ} (hn : 0 < n) (p : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ S : GL (Fin n) ℝ,
      0 < quarticPotential lam (S.1 * signatureRep n p * S.1ᵀ) ∧
      quarticPotential lam (S.1 * signatureRep n p * S.1ᵀ) ≠
        quarticPotential lam (signatureRep n p) := by
  let Smat : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let Sinv : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let S : GL (Fin n) ℝ := Units.mkOfMulEqOne Smat Sinv <| by
    simp only [Smat, Sinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hS_coe : S.1 = Smat := rfl
  have hval : quarticPotential lam (S.1 * signatureRep n p * S.1ᵀ) =
      (225 / 4 : ℝ) * lam * (n : ℝ) := by
    rw [hS_coe]
    exact quarticPotential_sylvester_two_smul n p lam
  have hpos : 0 < quarticPotential lam (S.1 * signatureRep n p * S.1ᵀ) := by
    rw [hval]
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  refine ⟨S, hpos, ?_⟩
  rw [quarticPotential_signatureRep]
  exact hpos.ne'

end SylvesterFactorization

/-! ### 2. Trace Gradient, Determinant Derivative, and Metric Euler Derivative -/

section MetricEulerDerivative

private def transposeCLE (n : Type*) :
    Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ where
  toLinearEquiv := Matrix.transposeLinearEquiv n n ℝ ℝ
  continuous_toFun := continuous_id.matrix_transpose
  continuous_invFun := continuous_id.matrix_transpose

/-- If `L_g` is transpose-invariant (`∀ M, L_g Mᵀ = L_g M`) and `g` is symmetric, then
`fderiv ℝ L_g g` is transpose-invariant (`∀ A, fderiv ℝ L_g g Aᵀ = fderiv ℝ L_g g A`). -/
theorem fderiv_transpose_invariant {n : Type*} [Finite n] {L_g : Matrix n n ℝ → ℝ}
    (hL : ∀ M : Matrix n n ℝ, L_g Mᵀ = L_g M) {g : Matrix n n ℝ} (hg : g.IsSymm)
    (A : Matrix n n ℝ) : fderiv ℝ L_g g Aᵀ = fderiv ℝ L_g g A := by
  cases nonempty_fintype n
  let T : Matrix n n ℝ ≃L[ℝ] Matrix n n ℝ := transposeCLE n
  have hfd := T.comp_right_fderiv (f := L_g) (x := g)
  have hcomp : (fun M : Matrix n n ℝ ↦ L_g (T M)) = L_g := funext hL
  have hTg : T g = g := hg.eq
  change fderiv ℝ (fun M : Matrix n n ℝ ↦ L_g (T M)) g =
    (fderiv ℝ L_g (T g)).comp (T : Matrix n n ℝ →L[ℝ] Matrix n n ℝ) at hfd
  rw [hcomp, hTg] at hfd
  exact (congrArg (fun φ : Matrix n n ℝ →L[ℝ] ℝ ↦ φ A) hfd).symm

section

variable {n : Type*} [DecidableEq n]

/-- Matrix representation of a continuous linear functional `ℓ : Matrix n n ℝ →L[ℝ] ℝ`
satisfying `(traceGrad ℓ * A).trace = ℓ A`. -/
def traceGrad (ℓ : Matrix n n ℝ →L[ℝ] ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ℓ (Matrix.single j i 1)

/-- Unfolding formula for `traceGrad`. -/
theorem traceGrad_def (ℓ : Matrix n n ℝ →L[ℝ] ℝ) :
    traceGrad ℓ = Matrix.of fun i j ↦ ℓ (Matrix.single j i 1) := by rfl

/-- Entrywise evaluation of `traceGrad`. -/
@[simp]
theorem traceGrad_apply (ℓ : Matrix n n ℝ →L[ℝ] ℝ) (i j : n) :
    traceGrad ℓ i j = ℓ (Matrix.single j i 1) := by rfl

/-- Symmetry of `traceGrad ℓ` whenever `ℓ` is transpose-invariant. -/
theorem traceGrad_isSymm {ℓ : Matrix n n ℝ →L[ℝ] ℝ}
    (hℓ : ∀ A : Matrix n n ℝ, ℓ Aᵀ = ℓ A) : (traceGrad ℓ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, traceGrad_apply, traceGrad_apply, ← hℓ (Matrix.single j i 1),
    Matrix.transpose_single]

end

section

variable {n : Type*} [Fintype n]

private lemma matrix_eq_sum_smul_single [DecidableEq n] (A : Matrix n n ℝ) :
    A = ∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℝ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A

private def matrixEntryCLM (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j

@[simp]
private lemma matrixEntryCLM_apply (i j : n) (M : Matrix n n ℝ) :
    matrixEntryCLM i j M = M i j := rfl

end

section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Trace pairing `(traceGrad ℓ * A).trace = ℓ A` representing any continuous linear functional on
`Matrix n n ℝ` via matrix multiplication and trace. -/
theorem trace_traceGrad_mul (ℓ : Matrix n n ℝ →L[ℝ] ℝ) (A : Matrix n n ℝ) :
    (traceGrad ℓ * A).trace = ℓ A := by
  conv_rhs => rw [matrix_eq_sum_smul_single A]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    traceGrad_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Jacobi's determinant derivative.** On `Matrix n n ℝ`, the Fréchet derivative of `Matrix.det`
at `A` is `δA ↦ (A.adjugate * δA).trace`. -/
theorem hasFDerivAt_det (A : Matrix n n ℝ) :
    HasFDerivAt (Matrix.det : Matrix n n ℝ → ℝ) (traceMulCLM A.adjugate) A := by
  let D : Matrix n n ℝ →L[ℝ] ℝ :=
    ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      ∑ i : n, (∏ j ∈ Finset.univ.erase i, A (σ j) j) • matrixEntryCLM (σ i) i
  have hprod : ∀ σ : Equiv.Perm n,
      HasFDerivAt (fun M : Matrix n n ℝ ↦ ∏ i : n, M (σ i) i)
        (∑ i : n, (∏ j ∈ Finset.univ.erase i, A (σ j) j) • matrixEntryCLM (σ i) i) A :=
    fun σ ↦ HasFDerivAt.finsetProd fun i _ ↦ (matrixEntryCLM (σ i) i).hasFDerivAt
  have hterm : ∀ σ : Equiv.Perm n,
      HasFDerivAt (fun M : Matrix n n ℝ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, M (σ i) i)
        (((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∑ i : n, (∏ j ∈ Finset.univ.erase i, A (σ j) j) • matrixEntryCLM (σ i) i) A :=
    fun σ ↦ (hprod σ).const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hsum := HasFDerivAt.sum fun σ (_ : σ ∈ Finset.univ) ↦ hterm σ
  have hdet_eq : (∑ σ : Equiv.Perm n,
      fun M : Matrix n n ℝ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, M (σ i) i) =
      Matrix.det := by
    funext M
    rw [Matrix.det_apply]
    simp only [Finset.sum_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq] at hsum
  have htr : ∀ r s : n, (A.adjugate * Matrix.single r s (1 : ℝ)).trace =
      (A.updateRow r (Pi.single s (1 : ℝ))).det := fun r s ↦ by
    have htr_eq :
        (A.adjugate * Matrix.single r s (1 : ℝ)).trace = Matrix.of.symm A.adjugate s r := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hj.symm]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    exact htr_eq.trans (Matrix.adjugate_apply A s r)
  have hD_basis : ∀ r s : n,
      D (Matrix.single r s (1 : ℝ)) = (A.updateRow r (Pi.single s (1 : ℝ))).det := by
    intro r s
    rw [Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, D, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, matrixEntryCLM_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    by_cases hσ : σ s = r
    · have hsum_s : (∑ i : n, (∏ j ∈ Finset.univ.erase i, A (σ j) j) *
          Matrix.single r s (1 : ℝ) (σ i) i) =
          ∏ j ∈ Finset.univ.erase s, A (σ j) j := by
        rw [Finset.sum_eq_single s]
        · rw [hσ, Matrix.single_apply_same, mul_one]
        · intro i _ hi; rw [Matrix.single_apply_of_col_ne r (σ i) hi.symm 1, mul_zero]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      have hprod_upd : (∏ j : n, A.updateRow r (Pi.single s (1 : ℝ)) (σ j) j) =
          ∏ j ∈ Finset.univ.erase s, A (σ j) j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), hσ,
          Matrix.updateRow_self, Pi.single_eq_same, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : σ j ≠ r := fun heq ↦
          (Finset.mem_erase.mp hj).1 (σ.injective (heq.trans hσ.symm))
        rw [Matrix.updateRow_ne hne]
      rw [hsum_s, hprod_upd]
    · have hsum_s : (∑ i : n, (∏ j ∈ Finset.univ.erase i, A (σ j) j) *
          Matrix.single r s (1 : ℝ) (σ i) i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i = s
        · subst hi; rw [Matrix.single_apply_of_row_ne (Ne.symm hσ), mul_zero]
        · rw [Matrix.single_apply_of_col_ne r (σ i) (Ne.symm hi) 1, mul_zero]
      have hprod_upd : (∏ j : n, A.updateRow r (Pi.single s (1 : ℝ)) (σ j) j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm r)) ?_
        have hne : σ.symm r ≠ s := fun heq ↦ hσ (heq ▸ σ.apply_symm_apply r)
        simp [Matrix.updateRow_apply, Pi.single_eq_of_ne hne]
      rw [hsum_s, hprod_upd]
  have hD_eq : ∀ δA : Matrix n n ℝ, D δA = (A.adjugate * δA).trace := fun δA ↦ by
    conv_lhs => rw [matrix_eq_sum_smul_single δA]
    conv_rhs => rw [matrix_eq_sum_smul_single δA]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hD_basis r s, ← htr r s]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun δA ↦ ?_)
  exact (hD_eq δA).trans (traceMulCLM_apply A.adjugate δA).symm

/-- **Jacobi's determinant derivative for invertible matrices.** When `IsUnit A.det`, the Fréchet
derivative of `Matrix.det` at `A` is `δA ↦ A.det * (A⁻¹ * δA).trace`. -/
theorem hasFDerivAt_det_of_isUnit {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    HasFDerivAt (Matrix.det : Matrix n n ℝ → ℝ) (A.det • traceMulCLM A⁻¹) A := by
  refine (hasFDerivAt_det A).congr_fderiv (ContinuousLinearMap.ext fun δA ↦ ?_)
  have hadj : A.adjugate = A.det • A⁻¹ := by
    calc
      A.adjugate = A⁻¹ * (A * A.adjugate) := (A.nonsing_inv_mul_cancel_left A.adjugate hA).symm
      _ = A⁻¹ * (A.det • (1 : Matrix n n ℝ)) := by rw [Matrix.mul_adjugate]
      _ = A.det • A⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  simp only [traceMulCLM_apply, smul_apply, smul_eq_mul, hadj, Matrix.smul_mul, Matrix.trace_smul]

/-- Pointwise evaluation of `fderiv ℝ Matrix.det A` for invertible `A`. -/
theorem fderiv_det_of_isUnit_apply {A : Matrix n n ℝ} (hA : IsUnit A.det) (δA : Matrix n n ℝ) :
    fderiv ℝ (Matrix.det : Matrix n n ℝ → ℝ) A δA = A.det * (A⁻¹ * δA).trace := by
  rw [(hasFDerivAt_det_of_isUnit hA).fderiv]
  simp only [smul_apply, traceMulCLM_apply, smul_eq_mul]

/-- **Variation of the volume element `√|det g|`.** For `IsUnit g.det`, the Fréchet derivative of
`M ↦ Real.sqrt |M.det|` at `g` is `δg ↦ (1 / 2) * Real.sqrt |g.det| * (g⁻¹ * δg).trace`. -/
theorem hasFDerivAt_sqrt_abs_det {g : Matrix n n ℝ} (hg : IsUnit g.det) :
    HasFDerivAt (fun M : Matrix n n ℝ ↦ Real.sqrt |M.det|)
      (((1 / 2 : ℝ) * Real.sqrt |g.det|) • traceMulCLM g⁻¹) g := by
  have hdet_ne : g.det ≠ 0 := hg.ne_zero
  have habs : HasFDerivAt (fun M : Matrix n n ℝ ↦ |M.det|) (|g.det| • traceMulCLM g⁻¹) g := by
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · have hcomp := (hasDerivAt_abs_neg hneg).comp_hasFDerivAt g (hasFDerivAt_det_of_isUnit hg)
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun δg ↦ ?_)
      change (-1 : ℝ) * (g.det * traceMulCLM g⁻¹ δg) = |g.det| * traceMulCLM g⁻¹ δg
      rw [abs_of_neg hneg]
      ring
    · have hcomp := (hasDerivAt_abs_pos hpos).comp_hasFDerivAt g (hasFDerivAt_det_of_isUnit hg)
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun δg ↦ ?_)
      change (1 : ℝ) * (g.det * traceMulCLM g⁻¹ δg) = |g.det| * traceMulCLM g⁻¹ δg
      rw [abs_of_pos hpos]
      ring
  have habs_ne : |g.det| ≠ 0 := abs_ne_zero.mpr hdet_ne
  have hsqrt := (Real.hasDerivAt_sqrt habs_ne).comp_hasFDerivAt g habs
  refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun δg ↦ ?_)
  change (1 / (2 * Real.sqrt |g.det|)) * (|g.det| * traceMulCLM g⁻¹ δg) =
    ((1 / 2 : ℝ) * Real.sqrt |g.det|) * traceMulCLM g⁻¹ δg
  have hsq : Real.sqrt |g.det| * Real.sqrt |g.det| = |g.det| := Real.mul_self_sqrt (abs_nonneg _)
  have hs_ne : Real.sqrt |g.det| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hdet_ne)).ne'
  rw [← mul_assoc]
  congr 1
  field_simp
  nlinarith [hsq]

/-- Pointwise evaluation of `fderiv ℝ (fun M ↦ Real.sqrt |M.det|) g` for invertible `g`. -/
theorem fderiv_sqrt_abs_det_apply {g : Matrix n n ℝ} (hg : IsUnit g.det) (δg : Matrix n n ℝ) :
    fderiv ℝ (fun M : Matrix n n ℝ ↦ Real.sqrt |M.det|) g δg =
      (1 / 2 : ℝ) * Real.sqrt |g.det| * (g⁻¹ * δg).trace := by
  rw [(hasFDerivAt_sqrt_abs_det hg).fderiv]
  simp only [smul_apply, traceMulCLM_apply, smul_eq_mul]

/-- Symmetric metric Euler derivative
`ℰ = 2 • traceGrad (fderiv ℝ L_g g) + (L_g g - V(H)) • g⁻¹` evaluated at `g = e * H * eᵀ`,
including the metric variation of the measure factor `√|g|` multiplying `-V(H)`. -/
def metricEulerDeriv (L_g : Matrix n n ℝ → ℝ) (lam : ℝ) (e H : Matrix n n ℝ) : Matrix n n ℝ :=
  let g := compositeMetric e H
  (2 : ℝ) • traceGrad (fderiv ℝ L_g g) + (L_g g - quarticPotential lam H) • g⁻¹

/-- Unfolding formula for `metricEulerDeriv`. -/
theorem metricEulerDeriv_def (L_g : Matrix n n ℝ → ℝ) (lam : ℝ) (e H : Matrix n n ℝ) :
    metricEulerDeriv L_g lam e H =
      (2 : ℝ) • traceGrad (fderiv ℝ L_g (compositeMetric e H)) +
        (L_g (compositeMetric e H) - quarticPotential lam H) • (compositeMetric e H)⁻¹ := by
  rfl

/-- Symmetry of `metricEulerDeriv` when `H` is symmetric and `L_g` is transpose-invariant. -/
theorem metricEulerDeriv_isSymm {L_g : Matrix n n ℝ → ℝ} (lam : ℝ) {e H : Matrix n n ℝ}
    (hH : H.IsSymm) (hL : ∀ M : Matrix n n ℝ, L_g Mᵀ = L_g M) :
    (metricEulerDeriv L_g lam e H).IsSymm := by
  have hg : (compositeMetric e H).IsSymm := compositeMetric_isSymm hH
  have hgrad : (traceGrad (fderiv ℝ L_g (compositeMetric e H))).IsSymm :=
    traceGrad_isSymm (fderiv_transpose_invariant hL hg)
  rw [metricEulerDeriv_def]
  exact (hgrad.smul (2 : ℝ)).add (hg.inv.smul (L_g (compositeMetric e H) - quarticPotential lam H))

/-- Metric-sector action density `√|det g| * (L_g g - v)` at fixed potential value `v`. -/
def metricActionDensity (L_g : Matrix n n ℝ → ℝ) (v : ℝ) (g : Matrix n n ℝ) : ℝ :=
  Real.sqrt |g.det| * (L_g g - v)

/-- Unfolding formula for `metricActionDensity`. -/
theorem metricActionDensity_def (L_g : Matrix n n ℝ → ℝ) (v : ℝ) (g : Matrix n n ℝ) :
    metricActionDensity L_g v g = Real.sqrt |g.det| * (L_g g - v) := by rfl

/-- Fréchet derivative of `metricActionDensity L_g (quarticPotential lam H)` at
`g = compositeMetric e H`, matching `(1 / 2) * √|det g| * Tr(metricEulerDeriv L_g lam e H * δg)`. -/
theorem hasFDerivAt_metricActionDensity {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (hg : IsUnit (compositeMetric e H).det)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) :
    HasFDerivAt (metricActionDensity L_g (quarticPotential lam H))
      (((1 / 2 : ℝ) * Real.sqrt |(compositeMetric e H).det|) •
        traceMulCLM (metricEulerDeriv L_g lam e H))
      (compositeMetric e H) := by
  set g := compositeMetric e H
  have hsub : HasFDerivAt (fun M : Matrix n n ℝ ↦ L_g M - quarticPotential lam H)
      (fderiv ℝ L_g g) g :=
    hd.hasFDerivAt.sub_const (quarticPotential lam H)
  have hmul := ((hasFDerivAt_sqrt_abs_det hg).mul hsub).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun δg ↦ ?_)
  change Real.sqrt |g.det| * fderiv ℝ L_g g δg +
      (L_g g - quarticPotential lam H) *
        ((1 / 2 : ℝ) * Real.sqrt |g.det| * traceMulCLM g⁻¹ δg) =
    ((1 / 2 : ℝ) * Real.sqrt |g.det|) * traceMulCLM (metricEulerDeriv L_g lam e H) δg
  rw [traceMulCLM_apply, traceMulCLM_apply, ← trace_traceGrad_mul (fderiv ℝ L_g g) δg,
    metricEulerDeriv_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Pointwise evaluation of `fderiv ℝ (metricActionDensity L_g (quarticPotential lam H)) g`. -/
theorem fderiv_metricActionDensity_apply {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (hg : IsUnit (compositeMetric e H).det)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) (δg : Matrix n n ℝ) :
    fderiv ℝ (metricActionDensity L_g (quarticPotential lam H)) (compositeMetric e H) δg =
      (1 / 2 : ℝ) * Real.sqrt |(compositeMetric e H).det| *
        (metricEulerDeriv L_g lam e H * δg).trace := by
  rw [(hasFDerivAt_metricActionDensity lam hg hd).fderiv]
  simp only [smul_apply, traceMulCLM_apply, smul_eq_mul]

/-- Identification of `metricEulerDeriv L_g lam e H` with the normalized metric variation
`(2 / √|det g|) * (δS / δg)|_H` at fixed `H`. -/
theorem metricEulerDeriv_eq_of_fderiv {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (hg : IsUnit (compositeMetric e H).det)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) (δg : Matrix n n ℝ) :
    (2 / Real.sqrt |(compositeMetric e H).det|) *
        fderiv ℝ (metricActionDensity L_g (quarticPotential lam H)) (compositeMetric e H) δg =
      (metricEulerDeriv L_g lam e H * δg).trace := by
  have hsqrt_ne : Real.sqrt |(compositeMetric e H).det| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr hg.ne_zero)).ne'
  rw [fderiv_metricActionDensity_apply lam hg hd δg]
  field_simp

end

end MetricEulerDerivative

/-! ### 3. Coupled Tetrad and $H$ Euler–Lagrange Equations -/

section CoupledEquations

variable {n : Type*} [Fintype n]

/-- First variation of `compositeMetric e H` with respect to the tetrad `e`:
`δg = δe * H * eᵀ + e * H * δeᵀ`. -/
def compositeMetricVarTetrad (e H δe : Matrix n n ℝ) : Matrix n n ℝ :=
  δe * H * eᵀ + e * H * δeᵀ

/-- Unfolding formula for `compositeMetricVarTetrad`. -/
theorem compositeMetricVarTetrad_def (e H δe : Matrix n n ℝ) :
    compositeMetricVarTetrad e H δe = δe * H * eᵀ + e * H * δeᵀ := by rfl

/-- Entrywise expansion of `compositeMetricVarTetrad`. -/
@[simp]
theorem compositeMetricVarTetrad_apply (e H δe : Matrix n n ℝ) (μ ν : n) :
    compositeMetricVarTetrad e H δe μ ν = (δe * H * eᵀ) μ ν + (e * H * δeᵀ) μ ν := by
  rw [compositeMetricVarTetrad_def, Matrix.add_apply]

/-- Symmetrized expression $\delta g_{\mu\nu} = 2\,\delta e_{(\mu}{}^a H_{ab} e_{\nu)}{}^b$
when `H` is symmetric. -/
theorem compositeMetricVarTetrad_eq_add_transpose {e H : Matrix n n ℝ} (hH : H.IsSymm)
    (δe : Matrix n n ℝ) :
    compositeMetricVarTetrad e H δe = δe * H * eᵀ + (δe * H * eᵀ)ᵀ := by
  rw [compositeMetricVarTetrad_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq]
  simp only [Matrix.mul_assoc]

/-- Continuous linear map `δe ↦ δe * H * eᵀ + e * H * δeᵀ` giving the Fréchet derivative of
`e' ↦ compositeMetric e' H`. -/
def compositeMetricVarTetradCLM (e H : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toLinearMap :=
    { toFun := fun δe ↦ compositeMetricVarTetrad e H δe
      map_add' := fun δe₁ δe₂ ↦ by
        simp only [compositeMetricVarTetrad_def, Matrix.add_mul, Matrix.mul_add,
          Matrix.transpose_add]
        abel
      map_smul' := fun c δe ↦ by
        simp only [compositeMetricVarTetrad_def, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.transpose_smul, smul_add]
        rfl }
  cont :=
    ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const).add
      ((continuous_const.matrix_mul continuous_const).matrix_mul
        continuous_id.matrix_transpose)

/-- Evaluation formula for `compositeMetricVarTetradCLM`. -/
@[simp]
theorem compositeMetricVarTetradCLM_apply (e H δe : Matrix n n ℝ) :
    compositeMetricVarTetradCLM e H δe = compositeMetricVarTetrad e H δe := by
  simp only [compositeMetricVarTetradCLM]
  rfl

/-- Exact Fréchet derivative of `e' ↦ compositeMetric e' H` on `Matrix n n ℝ`. -/
theorem hasFDerivAt_compositeMetric_tetrad (e H : Matrix n n ℝ) :
    HasFDerivAt (fun e' ↦ compositeMetric e' H) (compositeMetricVarTetradCLM e H) e := by
  let B₀ (A : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun C ↦ A * H * Cᵀ
      map_add' := fun C₁ C₂ ↦ by simp [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun r C ↦ by simp [Matrix.transpose_smul, Matrix.mul_smul] }
  let Bc (A : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    { toLinearMap := B₀ A
      cont := continuous_const.matrix_mul continuous_id.matrix_transpose }
  let B_lin : Matrix n n ℝ →ₗ[ℝ] (Matrix n n ℝ →L[ℝ] Matrix n n ℝ) :=
    { toFun := Bc
      map_add' := fun A₁ A₂ ↦ by
        ext C i j
        simp [Bc, B₀, Matrix.add_mul]
      map_smul' := fun r A ↦ by
        ext C i j
        simp [Bc, B₀, Matrix.smul_mul] }
  let B : Matrix n n ℝ →L[ℝ] Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    { toLinearMap := B_lin
      cont := B_lin.continuous_of_finiteDimensional }
  have hB_apply : ∀ A C : Matrix n n ℝ, B A C = A * H * Cᵀ := fun _ _ ↦ rfl
  have hderiv := B.hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℝ) e) (hasFDerivAt_id (𝕜 := ℝ) e)
  have hfun : (fun e' ↦ compositeMetric e' H) = fun e' ↦ B e' e' := by
    funext e'
    rw [compositeMetric_def, hB_apply]
  rw [hfun]
  refine hderiv.congr_fderiv (ContinuousLinearMap.ext fun δe ↦ ?_)
  change B e δe + B δe e = compositeMetricVarTetradCLM e H δe
  rw [hB_apply, hB_apply, compositeMetricVarTetradCLM_apply, compositeMetricVarTetrad_def, add_comm]

/-- Continuous linear map `δH ↦ e * δH * eᵀ` giving the Fréchet derivative of
`H' ↦ compositeMetric e H'`. -/
def compositeMetricVarFieldCLM (e : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toLinearMap :=
    { toFun := fun δH ↦ e * δH * eᵀ
      map_add' := fun δH₁ δH₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c δH ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-- Evaluation formula for `compositeMetricVarFieldCLM`. -/
@[simp]
theorem compositeMetricVarFieldCLM_apply (e δH : Matrix n n ℝ) :
    compositeMetricVarFieldCLM e δH = e * δH * eᵀ := by
  simp [compositeMetricVarFieldCLM]

/-- Exact Fréchet derivative of `H' ↦ compositeMetric e H'` on `Matrix n n ℝ`. -/
theorem hasFDerivAt_compositeMetric_field (e H : Matrix n n ℝ) :
    HasFDerivAt (compositeMetric e) (compositeMetricVarFieldCLM e) H := by
  have hfun : compositeMetric e = (compositeMetricVarFieldCLM e : Matrix n n ℝ → Matrix n n ℝ) := by
    funext H'
    rw [compositeMetric_def, compositeMetricVarFieldCLM_apply]
  rw [hfun]
  exact (compositeMetricVarFieldCLM e).hasFDerivAt

private lemma trace_mul_transpose_eq_sum_sq {m : Type*} [Fintype m] (A : Matrix m m ℝ) :
    (A * Aᵀ).trace = ∑ i : m, ∑ j : m, A i j ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma trace_mul_transpose_eq_zero_iff {m : Type*} [Fintype m] (A : Matrix m m ℝ) :
    (A * Aᵀ).trace = 0 ↔ A = 0 := by
  rw [trace_mul_transpose_eq_sum_sq]
  constructor
  · intro h
    ext i j
    have hle : A i j ^ 2 ≤ ∑ r : m, ∑ s : m, A r s ^ 2 :=
      le_trans (Finset.single_le_sum (fun s _ ↦ sq_nonneg (A i s)) (Finset.mem_univ j))
        (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg (A r s))
          (Finset.mem_univ i))
    have hsq0 : A i j ^ 2 = 0 := le_antisymm (hle.trans_eq h) (sq_nonneg _)
    simpa only [sq_eq_zero_iff, Matrix.zero_apply] using hsq0
  · rintro rfl
    simp

private lemma trace_sq_eq_sum_sq_of_isSymm {m : Type*} [Fintype m] {A : Matrix m m ℝ}
    (hA : A.IsSymm) : (A * A).trace = ∑ i : m, ∑ j : m, A i j ^ 2 := by
  simpa only [hA.eq] using trace_mul_transpose_eq_sum_sq A

private lemma trace_sq_eq_zero_iff_of_isSymm {m : Type*} [Fintype m] {A : Matrix m m ℝ}
    (hA : A.IsSymm) : (A * A).trace = 0 ↔ A = 0 := by
  simpa only [hA.eq] using trace_mul_transpose_eq_zero_iff A

private lemma trace_tetrad_variation_eq {ℰ e H δe : Matrix n n ℝ} (hℰ : ℰ.IsSymm)
    (hH : H.IsSymm) :
    (ℰ * compositeMetricVarTetrad e H δe).trace = 2 * ((ℰ * e * H)ᵀ * δe).trace := by
  rw [compositeMetricVarTetrad_def, Matrix.mul_add, Matrix.trace_add]
  have ht1 : (ℰ * (δe * H * eᵀ)).trace = ((ℰ * e * H)ᵀ * δe).trace := by
    calc
      (ℰ * (δe * H * eᵀ)).trace
        = (ℰ * (δe * (H * eᵀ))).trace := by rw [Matrix.mul_assoc δe H eᵀ]
      _ = ((ℰ * δe) * (H * eᵀ)).trace := by rw [Matrix.mul_assoc ℰ δe (H * eᵀ)]
      _ = ((H * eᵀ) * (ℰ * δe)).trace := Matrix.trace_mul_comm (ℰ * δe) (H * eᵀ)
      _ = ((ℰ * e * H)ᵀ * δe).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hH.eq, hℰ.eq]
          simp only [Matrix.mul_assoc]
  have ht2 : (ℰ * (e * H * δeᵀ)).trace = ((ℰ * e * H)ᵀ * δe).trace := by
    calc
      (ℰ * (e * H * δeᵀ)).trace
        = ((ℰ * (e * H * δeᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (δe * (H * eᵀ * ℰ)).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hH.eq, hℰ.eq]
          simp only [Matrix.mul_assoc]
      _ = ((H * eᵀ * ℰ) * δe).trace := Matrix.trace_mul_comm δe _
      _ = ((ℰ * e * H)ᵀ * δe).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hH.eq, hℰ.eq]
          simp only [Matrix.mul_assoc]
  rw [ht1, ht2]
  ring

/-- **Tetrad Euler–Lagrange equation.** For symmetric `ℰ` and symmetric `H`,
vanishing of the tetrad variation `Tr(ℰ * δ_e g) = 0` for all `δe` is equivalent to
`ℰ * e * H = 0`. -/
theorem tetrad_eom_iff {ℰ e H : Matrix n n ℝ} (hℰ : ℰ.IsSymm) (hH : H.IsSymm) :
    (∀ δe : Matrix n n ℝ, (ℰ * compositeMetricVarTetrad e H δe).trace = 0) ↔
      ℰ * e * H = 0 := by
  constructor
  · intro h
    have htr := h (ℰ * e * H)
    rw [trace_tetrad_variation_eq hℰ hH, mul_eq_zero] at htr
    have hzero : ((ℰ * e * H)ᵀ * (ℰ * e * H)).trace = 0 := htr.resolve_left (by norm_num)
    have hzero' : ((ℰ * e * H)ᵀ * ((ℰ * e * H)ᵀ)ᵀ).trace = 0 := by
      simpa only [Matrix.transpose_transpose] using hzero
    rw [trace_mul_transpose_eq_zero_iff] at hzero'
    exact Matrix.transpose_eq_zero.mp hzero'
  · intro h δe
    rw [trace_tetrad_variation_eq hℰ hH, h, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.trace_zero, mul_zero]

/-- Fréchet-derivative formulation of the tetrad Euler–Lagrange equivalence. -/
theorem tetrad_eom_fderiv_iff {ℰ e H : Matrix n n ℝ} (hℰ : ℰ.IsSymm) (hH : H.IsSymm) :
    (∀ δe : Matrix n n ℝ,
        (ℰ * fderiv ℝ (fun e' ↦ compositeMetric e' H) e δe).trace = 0) ↔
      ℰ * e * H = 0 := by
  have hfd : fderiv ℝ (fun e' ↦ compositeMetric e' H) e = compositeMetricVarTetradCLM e H :=
    (hasFDerivAt_compositeMetric_tetrad e H).fderiv
  simpa only [hfd, compositeMetricVarTetradCLM_apply] using tetrad_eom_iff hℰ hH

section
variable [DecidableEq n]

/-- For invertible `e` and `H`, the tetrad equation `ℰ * e * H = 0` forces `ℰ = 0`. -/
theorem tetrad_eom_eq_zero_of_isUnit {ℰ e H : Matrix n n ℝ} (he : IsUnit e.det)
    (hH : IsUnit H.det) :
    ℰ * e * H = 0 ↔ ℰ = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun M ↦ M * H⁻¹ * e⁻¹) h
    simp only [Matrix.zero_mul] at h1
    rw [Matrix.mul_assoc (ℰ * e) H H⁻¹, H.mul_nonsing_inv hH, Matrix.mul_one,
      Matrix.mul_assoc ℰ e e⁻¹, e.mul_nonsing_inv he, Matrix.mul_one] at h1
    exact h1
  · rintro rfl
    simp

/-- **$H$-field Euler–Lagrange equation.** For symmetric `ℰ` and symmetric `H`,
vanishing of the $H$ variation `(1/2) Tr(ℰ * e δH eᵀ) - Tr(∇V(H) δH) = 0` for all symmetric
`δH` is equivalent to `(1/2) • (eᵀ * ℰ * e) - quarticPotentialGrad lam H = 0`. -/
theorem field_eom_iff (lam : ℝ) {ℰ e H : Matrix n n ℝ} (hℰ : ℰ.IsSymm) (hH : H.IsSymm) :
    (∀ δH : Matrix n n ℝ, δH.IsSymm →
        (1 / 2 : ℝ) * (ℰ * (e * δH * eᵀ)).trace -
          (quarticPotentialGrad lam H * δH).trace = 0) ↔
      (1 / 2 : ℝ) • (eᵀ * ℰ * e) - quarticPotentialGrad lam H = 0 := by
  let R : Matrix n n ℝ := (1 / 2 : ℝ) • (eᵀ * ℰ * e) - quarticPotentialGrad lam H
  have hR_symm : R.IsSymm := by
    dsimp only [R]
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hℰ.eq,
      (quarticPotentialGrad_isSymm lam hH).eq]
    simp only [Matrix.mul_assoc]
  have htrace : ∀ δH : Matrix n n ℝ,
      (1 / 2 : ℝ) * (ℰ * (e * δH * eᵀ)).trace - (quarticPotentialGrad lam H * δH).trace =
        (R * δH).trace := fun δH ↦ by
    have hcyc : (ℰ * (e * δH * eᵀ)).trace = ((eᵀ * ℰ * e) * δH).trace := by
      calc
        (ℰ * (e * δH * eᵀ)).trace
          = (ℰ * ((e * δH) * eᵀ)).trace := by rfl
        _ = (eᵀ * (ℰ * (e * δH))).trace := by
            rw [← Matrix.mul_assoc ℰ (e * δH) eᵀ, Matrix.trace_mul_comm (ℰ * (e * δH)) eᵀ]
        _ = ((eᵀ * ℰ * e) * δH).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  constructor
  · intro h
    have hR0 := h R hR_symm
    rw [htrace R, trace_sq_eq_zero_iff_of_isSymm hR_symm] at hR0
    exact hR0
  · intro h δH _
    change R = 0 at h
    rw [htrace δH, h, Matrix.zero_mul, Matrix.trace_zero]

/-- Fréchet-derivative formulation of the $H$-field Euler–Lagrange equivalence. -/
theorem field_eom_fderiv_iff (lam : ℝ) {ℰ e H : Matrix n n ℝ} (hℰ : ℰ.IsSymm) (hH : H.IsSymm) :
    (∀ δH : Matrix n n ℝ, δH.IsSymm →
        (1 / 2 : ℝ) * (ℰ * fderiv ℝ (compositeMetric e) H δH).trace -
          fderiv ℝ (quarticPotential lam) H δH = 0) ↔
      (1 / 2 : ℝ) • (eᵀ * ℰ * e) - quarticPotentialGrad lam H = 0 := by
  have hfc : fderiv ℝ (compositeMetric e) H = compositeMetricVarFieldCLM e :=
    (hasFDerivAt_compositeMetric_field e H).fderiv
  simpa only [hfc, compositeMetricVarFieldCLM_apply, fderiv_quarticPotential_apply] using
    field_eom_iff lam hℰ hH

/-- **Combined EOMs eliminate $H$ dynamically.** On any non-degenerate branch
(`IsUnit e.det`, `IsUnit H.det`), the coupled tetrad and $H$ Euler–Lagrange equations force both
`ℰ = 0` and the algebraic stationarity equation `quarticPotentialGrad lam H = 0` (hence
`H * (H * H - 1) = 0` and `H * H = 1` when `lam ≠ 0`). -/
theorem coupled_eom_implies_potential_eom (lam : ℝ) {ℰ e H : Matrix n n ℝ} (he : IsUnit e.det)
    (hH_det : IsUnit H.det) (hℰ : ℰ.IsSymm) (hH : H.IsSymm)
    (htetrad : ∀ δe : Matrix n n ℝ, (ℰ * compositeMetricVarTetrad e H δe).trace = 0)
    (hfield : ∀ δH : Matrix n n ℝ, δH.IsSymm →
      (1 / 2 : ℝ) * (ℰ * (e * δH * eᵀ)).trace -
        (quarticPotentialGrad lam H * δH).trace = 0) :
    ℰ = 0 ∧ quarticPotentialGrad lam H = 0 ∧
      (lam ≠ 0 → H * (H * H - 1) = 0 ∧ H * H = 1) := by
  have hℰ0 : ℰ = 0 :=
    (tetrad_eom_eq_zero_of_isUnit he hH_det).mp ((tetrad_eom_iff hℰ hH).mp htetrad)
  have hgrad0 : quarticPotentialGrad lam H = 0 := by
    have hfe := (field_eom_iff lam hℰ hH).mp hfield
    rw [hℰ0, Matrix.mul_zero, Matrix.zero_mul, smul_zero, zero_sub, neg_eq_zero] at hfe
    exact hfe
  refine ⟨hℰ0, hgrad0, fun hlam ↦ ?_⟩
  have hstat : H * (H * H - 1) = 0 := by
    rw [quarticPotentialGrad_def, smul_eq_zero] at hgrad0
    exact hgrad0.resolve_left hlam
  exact ⟨hstat, (nondegenerate_stationary_iff_sq_eq_one hH_det).mp hstat⟩

/-- **Exact equivalence of coupled EOMs and decoupled metric + algebraic equations.** On any
non-degenerate branch (`IsUnit e.det`, `IsUnit H.det`), for symmetric `ℰ` and `H`, the coupled
tetrad and $H$ Euler–Lagrange equations hold if and only if `ℰ = 0` and
`quarticPotentialGrad lam H = 0`. -/
theorem coupled_eom_iff_potential_eom (lam : ℝ) {ℰ e H : Matrix n n ℝ} (he : IsUnit e.det)
    (hH_det : IsUnit H.det) (hℰ : ℰ.IsSymm) (hH : H.IsSymm) :
    ((∀ δe : Matrix n n ℝ, (ℰ * compositeMetricVarTetrad e H δe).trace = 0) ∧
      (∀ δH : Matrix n n ℝ, δH.IsSymm →
        (1 / 2 : ℝ) * (ℰ * (e * δH * eᵀ)).trace -
          (quarticPotentialGrad lam H * δH).trace = 0)) ↔
      (ℰ = 0 ∧ quarticPotentialGrad lam H = 0) := by
  constructor
  · rintro ⟨htetrad, hfield⟩
    have h := coupled_eom_implies_potential_eom lam he hH_det hℰ hH htetrad hfield
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨rfl, hgrad⟩
    refine ⟨?_, ?_⟩
    · exact (tetrad_eom_iff Matrix.isSymm_zero hH).mpr (by simp)
    · refine (field_eom_iff lam Matrix.isSymm_zero hH).mpr ?_
      simp [hgrad]

/-- Exact Fréchet derivative of `e' ↦ signatureActionDensity L_g lam e' H` with respect to the
tetrad `e`, via the chain rule through `metricActionDensity`. -/
theorem hasFDerivAt_signatureActionDensity_tetrad {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (hg : IsUnit (compositeMetric e H).det)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) :
    HasFDerivAt (fun e' ↦ signatureActionDensity L_g lam e' H)
      ((((1 / 2 : ℝ) * Real.sqrt |(compositeMetric e H).det|) •
        traceMulCLM (metricEulerDeriv L_g lam e H)).comp (compositeMetricVarTetradCLM e H)) e := by
  have hcomp := (hasFDerivAt_metricActionDensity lam hg hd).comp e
    (hasFDerivAt_compositeMetric_tetrad e H)
  have hfun : metricActionDensity L_g (quarticPotential lam H) ∘
      (fun e' ↦ compositeMetric e' H) =
      fun e' ↦ signatureActionDensity L_g lam e' H := by
    funext e'
    rfl
  rwa [hfun] at hcomp

/-- Pointwise evaluation of the tetrad Fréchet derivative of `signatureActionDensity`. -/
theorem fderiv_signatureActionDensity_tetrad_apply {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (hg : IsUnit (compositeMetric e H).det)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) (δe : Matrix n n ℝ) :
    fderiv ℝ (fun e' ↦ signatureActionDensity L_g lam e' H) e δe =
      (1 / 2 : ℝ) * Real.sqrt |(compositeMetric e H).det| *
        (metricEulerDeriv L_g lam e H * compositeMetricVarTetrad e H δe).trace := by
  rw [(hasFDerivAt_signatureActionDensity_tetrad lam hg hd).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    traceMulCLM_apply, compositeMetricVarTetradCLM_apply]

/-- Exact Fréchet derivative of `H' ↦ signatureActionDensity L_g lam e H'` with respect to the
internal field `H`, accounting for both the metric dependence inside `√|g| L_g(g)` and the
measure-weighted potential `√|g| V(H)`. -/
theorem hasFDerivAt_signatureActionDensity_field {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (hg : IsUnit (compositeMetric e H).det)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) :
    HasFDerivAt (fun H' ↦ signatureActionDensity L_g lam e H')
      (Real.sqrt |(compositeMetric e H).det| •
        (((1 / 2 : ℝ) • traceMulCLM (metricEulerDeriv L_g lam e H)).comp
          (compositeMetricVarFieldCLM e) - traceMulCLM (quarticPotentialGrad lam H))) H := by
  set g := compositeMetric e H
  have hs : HasFDerivAt (fun H' ↦ Real.sqrt |(compositeMetric e H').det|)
      (((1 / 2 : ℝ) * Real.sqrt |g.det|) •
        (traceMulCLM g⁻¹).comp (compositeMetricVarFieldCLM e)) H :=
    ((hasFDerivAt_sqrt_abs_det hg).comp H
      (hasFDerivAt_compositeMetric_field e H)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hL : HasFDerivAt (fun H' ↦ L_g (compositeMetric e H'))
      ((fderiv ℝ L_g g).comp (compositeMetricVarFieldCLM e)) H :=
    hd.hasFDerivAt.comp H (hasFDerivAt_compositeMetric_field e H)
  have hdiff := (hs.mul hL).sub (hs.mul (hasFDerivAt_quarticPotential lam H))
  refine (hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun H' ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun δH ↦ ?_)
  · change signatureActionDensity L_g lam e H' =
      Real.sqrt |(compositeMetric e H').det| * L_g (compositeMetric e H') -
      Real.sqrt |(compositeMetric e H').det| * quarticPotential lam H'
    rw [signatureActionDensity_def, mul_sub]
  · change (Real.sqrt |g.det| * fderiv ℝ L_g g (compositeMetricVarFieldCLM e δH) +
        L_g g * ((1 / 2 : ℝ) * Real.sqrt |g.det| *
          traceMulCLM g⁻¹ (compositeMetricVarFieldCLM e δH))) -
        (Real.sqrt |g.det| * traceMulCLM (quarticPotentialGrad lam H) δH +
        quarticPotential lam H * ((1 / 2 : ℝ) * Real.sqrt |g.det| *
          traceMulCLM g⁻¹ (compositeMetricVarFieldCLM e δH))) =
      Real.sqrt |g.det| * ((1 / 2 : ℝ) *
        traceMulCLM (metricEulerDeriv L_g lam e H) (compositeMetricVarFieldCLM e δH) -
        traceMulCLM (quarticPotentialGrad lam H) δH)
    rw [traceMulCLM_apply, traceMulCLM_apply, traceMulCLM_apply,
      compositeMetricVarFieldCLM_apply, ← trace_traceGrad_mul (fderiv ℝ L_g g) (e * δH * eᵀ),
      metricEulerDeriv_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring

/-- Pointwise evaluation of the internal-field Fréchet derivative of `signatureActionDensity`. -/
theorem fderiv_signatureActionDensity_field_apply {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (hg : IsUnit (compositeMetric e H).det)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) (δH : Matrix n n ℝ) :
    fderiv ℝ (fun H' ↦ signatureActionDensity L_g lam e H') H δH =
      Real.sqrt |(compositeMetric e H).det| *
        ((1 / 2 : ℝ) * (metricEulerDeriv L_g lam e H * (e * δH * eᵀ)).trace -
          (quarticPotentialGrad lam H * δH).trace) := by
  rw [(hasFDerivAt_signatureActionDensity_field lam hg hd).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, traceMulCLM_apply,
    compositeMetricVarFieldCLM_apply, smul_eq_mul]

/-- **Tetrad Euler–Lagrange equation for `signatureActionDensity`.** Stationarity with respect to
`e` is equivalent to `metricEulerDeriv L_g lam e H * e * H = 0`. -/
theorem signatureActionDensity_tetrad_eom_iff {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (hg : IsUnit (compositeMetric e H).det)
    (hL : ∀ M : Matrix n n ℝ, L_g Mᵀ = L_g M) (hH : H.IsSymm)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) :
    (∀ δe : Matrix n n ℝ,
        fderiv ℝ (fun e' ↦ signatureActionDensity L_g lam e' H) e δe = 0) ↔
      metricEulerDeriv L_g lam e H * e * H = 0 := by
  have hcoeff : (1 / 2 : ℝ) * Real.sqrt |(compositeMetric e H).det| ≠ 0 := by
    have hpos : 0 < Real.sqrt |(compositeMetric e H).det| :=
      Real.sqrt_pos.mpr (abs_pos.mpr hg.ne_zero)
    positivity
  have hℰ : (metricEulerDeriv L_g lam e H).IsSymm :=
    metricEulerDeriv_isSymm lam hH hL
  have heq : (∀ δe : Matrix n n ℝ,
        fderiv ℝ (fun e' ↦ signatureActionDensity L_g lam e' H) e δe = 0) ↔
      (∀ δe : Matrix n n ℝ,
        (metricEulerDeriv L_g lam e H * compositeMetricVarTetrad e H δe).trace = 0) := by
    refine forall_congr' fun δe ↦ ?_
    rw [fderiv_signatureActionDensity_tetrad_apply lam hg hd δe, mul_eq_zero,
      or_iff_right hcoeff]
  exact heq.trans (tetrad_eom_iff hℰ hH)

/-- For invertible `e` and `H`, stationarity of `signatureActionDensity` with respect to `e` is
equivalent to `metricEulerDeriv L_g lam e H = 0`. -/
theorem signatureActionDensity_tetrad_eom_eq_zero_iff {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (he : IsUnit e.det) (hH_det : IsUnit H.det)
    (hL : ∀ M : Matrix n n ℝ, L_g Mᵀ = L_g M) (hH : H.IsSymm)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) :
    (∀ δe : Matrix n n ℝ,
        fderiv ℝ (fun e' ↦ signatureActionDensity L_g lam e' H) e δe = 0) ↔
      metricEulerDeriv L_g lam e H = 0 := by
  have hg : IsUnit (compositeMetric e H).det :=
    (isUnit_det_compositeMetric_iff e H).mpr ⟨he, hH_det⟩
  exact (signatureActionDensity_tetrad_eom_iff lam hg hL hH hd).trans
    (tetrad_eom_eq_zero_of_isUnit he hH_det)

/-- **$H$-field Euler–Lagrange equation for `signatureActionDensity`.** Stationarity under
symmetric variations `δH` is equivalent to
`(1 / 2 : ℝ) • (eᵀ * metricEulerDeriv L_g lam e H * e) - quarticPotentialGrad lam H = 0`. -/
theorem signatureActionDensity_field_eom_iff {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (hg : IsUnit (compositeMetric e H).det)
    (hL : ∀ M : Matrix n n ℝ, L_g Mᵀ = L_g M) (hH : H.IsSymm)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) :
    (∀ δH : Matrix n n ℝ, δH.IsSymm →
        fderiv ℝ (fun H' ↦ signatureActionDensity L_g lam e H') H δH = 0) ↔
      (1 / 2 : ℝ) • (eᵀ * metricEulerDeriv L_g lam e H * e) -
        quarticPotentialGrad lam H = 0 := by
  have hsqrt : Real.sqrt |(compositeMetric e H).det| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr hg.ne_zero)).ne'
  have hℰ : (metricEulerDeriv L_g lam e H).IsSymm :=
    metricEulerDeriv_isSymm lam hH hL
  have heq : (∀ δH : Matrix n n ℝ, δH.IsSymm →
        fderiv ℝ (fun H' ↦ signatureActionDensity L_g lam e H') H δH = 0) ↔
      (∀ δH : Matrix n n ℝ, δH.IsSymm →
        (1 / 2 : ℝ) * (metricEulerDeriv L_g lam e H * (e * δH * eᵀ)).trace -
          (quarticPotentialGrad lam H * δH).trace = 0) := by
    refine forall₂_congr fun δH _ ↦ ?_
    rw [fderiv_signatureActionDensity_field_apply lam hg hd δH, mul_eq_zero,
      or_iff_right hsqrt]
  exact heq.trans (field_eom_iff lam hℰ hH)

/-- **Coupled stationarity equivalence for `signatureActionDensity`.** On a non-degenerate branch,
joint stationarity with respect to `e` and symmetric `H` holds if and only if
`metricEulerDeriv L_g lam e H = 0 ∧ quarticPotentialGrad lam H = 0`. -/
theorem signatureActionDensity_coupled_eom_iff {L_g : Matrix n n ℝ → ℝ} (lam : ℝ)
    {e H : Matrix n n ℝ} (he : IsUnit e.det) (hH_det : IsUnit H.det)
    (hL : ∀ M : Matrix n n ℝ, L_g Mᵀ = L_g M) (hH : H.IsSymm)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H)) :
    ((∀ δe : Matrix n n ℝ,
        fderiv ℝ (fun e' ↦ signatureActionDensity L_g lam e' H) e δe = 0) ∧
      (∀ δH : Matrix n n ℝ, δH.IsSymm →
        fderiv ℝ (fun H' ↦ signatureActionDensity L_g lam e H') H δH = 0)) ↔
      (metricEulerDeriv L_g lam e H = 0 ∧ quarticPotentialGrad lam H = 0) := by
  have hg : IsUnit (compositeMetric e H).det :=
    (isUnit_det_compositeMetric_iff e H).mpr ⟨he, hH_det⟩
  have hℰ : (metricEulerDeriv L_g lam e H).IsSymm :=
    metricEulerDeriv_isSymm lam hH hL
  rw [signatureActionDensity_tetrad_eom_iff lam hg hL hH hd,
    signatureActionDensity_field_eom_iff lam hg hL hH hd,
    ← tetrad_eom_iff hℰ hH, ← field_eom_iff lam hℰ hH]
  exact coupled_eom_iff_potential_eom lam he hH_det hℰ hH

/-- **Algebraic elimination of `H` from the coupled action variations.** Joint stationarity of
`signatureActionDensity` on a non-degenerate branch forces `metricEulerDeriv L_g lam e H = 0`,
`quarticPotentialGrad lam H = 0`, and `H * (H * H - 1) = 0 ∧ H * H = 1` when `lam ≠ 0`. -/
theorem signatureActionDensity_coupled_eom_implies_potential_eom {L_g : Matrix n n ℝ → ℝ}
    (lam : ℝ) {e H : Matrix n n ℝ} (he : IsUnit e.det) (hH_det : IsUnit H.det)
    (hL : ∀ M : Matrix n n ℝ, L_g Mᵀ = L_g M) (hH : H.IsSymm)
    (hd : DifferentiableAt ℝ L_g (compositeMetric e H))
    (htetrad : ∀ δe : Matrix n n ℝ,
      fderiv ℝ (fun e' ↦ signatureActionDensity L_g lam e' H) e δe = 0)
    (hfield : ∀ δH : Matrix n n ℝ, δH.IsSymm →
      fderiv ℝ (fun H' ↦ signatureActionDensity L_g lam e H') H δH = 0) :
    metricEulerDeriv L_g lam e H = 0 ∧ quarticPotentialGrad lam H = 0 ∧
      (lam ≠ 0 → H * (H * H - 1) = 0 ∧ H * H = 1) := by
  have hg : IsUnit (compositeMetric e H).det :=
    (isUnit_det_compositeMetric_iff e H).mpr ⟨he, hH_det⟩
  have hℰ : (metricEulerDeriv L_g lam e H).IsSymm :=
    metricEulerDeriv_isSymm lam hH hL
  have htet : ∀ δe : Matrix n n ℝ,
      (metricEulerDeriv L_g lam e H * compositeMetricVarTetrad e H δe).trace = 0 :=
    (tetrad_eom_iff hℰ hH).mpr
      ((signatureActionDensity_tetrad_eom_iff lam hg hL hH hd).mp htetrad)
  have hf : ∀ δH : Matrix n n ℝ, δH.IsSymm →
      (1 / 2 : ℝ) * (metricEulerDeriv L_g lam e H * (e * δH * eᵀ)).trace -
        (quarticPotentialGrad lam H * δH).trace = 0 :=
    (field_eom_iff lam hℰ hH).mpr
      ((signatureActionDensity_field_eom_iff lam hg hL hH hd).mp hfield)
  exact coupled_eom_implies_potential_eom lam he hH_det hℰ hH htet hf

/-- **Pre-coupling witness.** Before substituting the tetrad equation `ℰ = 0`, the $H$-field
equation `(1/2) eᵀ ℰ e - ∇V(H) = 0` alone is not purely algebraic: for the explicit smooth
transpose-invariant Lagrangian `L_g(M) = (11 / 4) Tr(M)`, `e = 1`, `H = 2 • 1` solves the $H$
stationarity equation for `signatureActionDensity` while `metricEulerDeriv L_g 1 e H ≠ 0`,
`quarticPotentialGrad 1 H ≠ 0`, and `H * H ≠ 1`. -/
theorem exists_field_eom_without_tetrad_eom_not_stationary :
    ∃ (L_g : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (e H : Matrix (Fin 4) (Fin 4) ℝ),
      Differentiable ℝ L_g ∧ (∀ M : Matrix (Fin 4) (Fin 4) ℝ, L_g Mᵀ = L_g M) ∧
      IsUnit e.det ∧ IsUnit H.det ∧ H.IsSymm ∧
      (∀ δH : Matrix (Fin 4) (Fin 4) ℝ, δH.IsSymm →
        fderiv ℝ (fun H' ↦ signatureActionDensity L_g 1 e H') H δH = 0) ∧
      metricEulerDeriv L_g 1 e H ≠ 0 ∧ quarticPotentialGrad 1 H ≠ 0 ∧ H * H ≠ 1 := by
  let L_g : Matrix (Fin 4) (Fin 4) ℝ → ℝ := fun M ↦ (11 / 4 : ℝ) * M.trace
  let L_clm : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ := (11 / 4 : ℝ) • traceMulCLM 1
  have hL_eq : L_g = fun M ↦ L_clm M := by
    funext M
    simp only [L_g, L_clm, smul_apply, traceMulCLM_apply, Matrix.one_mul, smul_eq_mul]
  have hL_diff : Differentiable ℝ L_g := by
    rw [hL_eq]
    exact L_clm.differentiable
  have hL_symm : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, L_g Mᵀ = L_g M := fun M ↦ by
    simp only [L_g, Matrix.trace_transpose]
  let e : Matrix (Fin 4) (Fin 4) ℝ := 1
  let H : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have he : IsUnit e.det := by simp [e]
  have hH_det : IsUnit H.det := by
    simp only [H, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num
  have hg : IsUnit (compositeMetric e H).det :=
    (isUnit_det_compositeMetric_iff e H).mpr ⟨he, hH_det⟩
  have hH : H.IsSymm := Matrix.isSymm_one.smul 2
  have hg_eq : compositeMetric e H = H := by simp [compositeMetric_def, e]
  have hfd_L : fderiv ℝ L_g (compositeMetric e H) = L_clm := by
    rw [hL_eq]
    exact L_clm.hasFDerivAt.fderiv
  have htrGrad : traceGrad (fderiv ℝ L_g (compositeMetric e H)) =
      (11 / 4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [hfd_L]
    ext i j
    simp only [traceGrad_apply, L_clm, smul_apply, traceMulCLM_apply, Matrix.one_mul, smul_eq_mul,
      Matrix.smul_apply, Matrix.one_apply, Matrix.trace]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hg_inv : (compositeMetric e H)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    have hmul : compositeMetric e H * ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 1 := by
      simp only [hg_eq, H, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    have h := congrArg (fun M ↦ (compositeMetric e H)⁻¹ * M) hmul
    simpa only [← Matrix.mul_assoc, (compositeMetric e H).nonsing_inv_mul hg,
      Matrix.one_mul, Matrix.mul_one] using h.symm
  have hLg_val : L_g (compositeMetric e H) = 22 := by
    rw [hg_eq]
    simp only [L_g, H, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hsq1 : H * H - 1 = (3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    simp only [H, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    ext i j
    by_cases hij : i = j <;> simp [hij]; norm_num
  have hV_val : quarticPotential 1 H = 9 := by
    rw [quarticPotential_def, hsq1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hℰ_eq : metricEulerDeriv L_g 1 e H = (12 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [metricEulerDeriv_def, htrGrad, hg_inv, hLg_val, hV_val]
    ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
  have hgrad : quarticPotentialGrad 1 H = (6 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [quarticPotentialGrad_def, one_smul, hsq1]
    simp only [H, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hdiff : (1 / 2 : ℝ) • (eᵀ * metricEulerDeriv L_g 1 e H * e) -
      quarticPotentialGrad 1 H = 0 := by
    rw [hℰ_eq, hgrad]
    ext i j; by_cases hij : i = j <;> simp [e, hij]; norm_num
  have hfield := (signatureActionDensity_field_eom_iff 1 hg hL_symm hH
    (hL_diff (compositeMetric e H))).mpr hdiff
  have hℰ_ne : metricEulerDeriv L_g 1 e H ≠ 0 := fun h ↦ by
    simpa [hℰ_eq] using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
  have hgrad_ne : quarticPotentialGrad 1 H ≠ 0 := fun h ↦ by
    simpa [hgrad] using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
  have hsq_ne : H * H ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
    simp [H] at h0
    norm_num at h0
  exact ⟨L_g, e, H, hL_diff, hL_symm, he, hH_det, hH, hfield, hℰ_ne, hgrad_ne, hsq_ne⟩

end

end CoupledEquations

end Papers.arxiv_2510_07891
