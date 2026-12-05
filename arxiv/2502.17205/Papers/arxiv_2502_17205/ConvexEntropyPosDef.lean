module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.ConvexEntropyDefs
public import Papers.arxiv_2502_17205.ConvexEntropyRQuad
public import Papers.arxiv_2502_17205.ConvexEntropySymm

/-!
# Positive Definiteness of the Entropy Hessian

Section 4.2 (`Entropytheorem`, `reducedcriterion`) $H_{\bar E}$-orthogonality of right eigenvectors
and positive definiteness of $H_{\bar E}(\mathbf{U})$ on $\mathcal{U}$ (`arXiv:2502.17205v2`,
`main.tex:1130–1141`).

## Main definitions

* None (proves properties of `convexEntropyHessian` from
  `Papers.arxiv_2502_17205.ConvexEntropyDefs`).

## Main results

* `ri_hessian_rj_eq_zero`: $H_{\bar E}$-orthogonality of distinct right eigenvectors on
  $\mathcal{U}$.
* `convexEntropyHessian_posDef`: positive definiteness of $H_{\bar E}(\mathbf{U})$ on
  $\mathcal{U}$.

## References

* Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
  perfectly soluble anti-surfactant*, `arXiv:2502.17205v2`, DOI `10.1137/25m1736992`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

/-! ### Orthogonality and positive definiteness (`Entropytheorem`) -/

/-- $H_{\bar E}$-orthogonality of distinct right eigenvectors on $\mathcal{U}$. -/
theorem ri_hessian_rj_eq_zero {U : State} (hU : InStateSpace U) {i j : Fin 4} (hij : i ≠ j) :
    dotProduct
      (![rightEigenvector1 U, rightEigenvector2 U, rightEigenvector3 U, rightEigenvector4 U] i)
      (convexEntropyHessian U *ᵥ
        ![rightEigenvector1 U, rightEigenvector2 U, rightEigenvector3 U, rightEigenvector4 U]
          j) = 0 := by
  let rv := ![rightEigenvector1 U, rightEigenvector2 U, rightEigenvector3 U, rightEigenvector4 U]
  let lam : Fin 4 → ℝ := fun k ↦ match k with
    | 0 => eigenval1 U | 1 => eigenval2 U | 2 => eigenval3 U | 3 => eigenval4 U
  have hFr : ∀ k : Fin 4, fluxJacobian U *ᵥ rv k = lam k • rv k := fun k ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := fluxJacobian_mulVec_rightEigenvector hU; fin_cases k <;> assumption
  have h12 : lam j * dotProduct (rv i) (convexEntropyHessian U *ᵥ rv j) =
      lam i * dotProduct (rv i) (convexEntropyHessian U *ᵥ rv j) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul, ← hFr j, Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (convexEntropyHessian_mul_fluxJacobian_isSymm hU).eq, ← Matrix.mulVec_mulVec,
      dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (convexEntropyHessian_isSymm U).eq, dotProduct_comm, hFr i, smul_dotProduct, smul_eq_mul]
  obtain ⟨hl12, hl23, hl34⟩ := eigenval_strictMono hU
  have hne : lam j - lam i ≠ 0 := fun h ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [lam] at h <;> first | exact hij rfl | linarith
  exact (mul_eq_zero.mp (by rw [sub_mul, h12, sub_self])).resolve_left hne

/-- Full positive definiteness of $H_{\bar E}(\mathbf{U})$ on $\mathcal{U}$. -/
theorem convexEntropyHessian_posDef {U : State} (hU : InStateSpace U) :
    (convexEntropyHessian U).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (convexEntropyHessian_isSymm U).eq, fun v hv ↦ ?_⟩
  let rv := ![rightEigenvector1 U, rightEigenvector2 U, rightEigenvector3 U, rightEigenvector4 U]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (((linearIndependent_rightEigenvectors hU).span_eq_top_of_card_eq_finrank (by simp)) ▸
      Submodule.mem_top : v ∈ Submodule.span ℝ (Set.range rv))
  have hdiag : ∀ k : Fin 4, 0 < dotProduct (rv k) (convexEntropyHessian U *ᵥ rv k) := fun k ↦ by
    fin_cases k <;> first | exact (r1_hessian_r1_pos hU).2 | exact (r2_hessian_r2_pos hU).2 |
      exact (r3_hessian_r3_pos hU).2 | exact (r4_hessian_r4_pos hU).2
  have hexp : dotProduct (star v) (convexEntropyHessian U *ᵥ v) =
      ∑ k : Fin 4, c k ^ 2 * dotProduct (rv k) (convexEntropyHessian U *ᵥ rv k) := by
    rw [← hc]; simp only [star_trivial, sum_dotProduct, Matrix.mulVec_sum, dotProduct_sum,
      smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hij ↦ by
      rw [show dotProduct (rv j) (convexEntropyHessian U *ᵥ rv i) = 0 from
        ri_hessian_rj_eq_zero hU hij]; simp) (fun h ↦ absurd (Finset.mem_univ i) h)]; ring
  rw [hexp]; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp
    (show c ≠ 0 from fun h0 ↦ hv (by rw [← hc, h0]; simp))
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (sq_nonneg _) (hdiag k).le)
    ⟨k₀, Finset.mem_univ k₀, mul_pos (sq_pos_iff.mpr hk₀) (hdiag k₀)⟩

end Papers.arxiv_2502_17205
