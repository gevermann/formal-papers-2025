module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Vera, "Trivial Isochronous Centers in
   Odd Degrees: a Two--Branch Picture", arXiv:2510.25795 (v1), https://arxiv.org/abs/2510.25795v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25795.Defs
public import Papers.arxiv_2510_25795.TriangularBranch
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Quadratic-Shear (`Q`) Branch when `n ≡ 3 (mod 4)` and Branch Alternation

Formalizes Section 3 (`eq:Q-def`, `eq:septic-branch`, `prop:Q-branch`, `eq:Q-branch`,
`cor:alternation`) and Section 4 of `arXiv:2510.25795` on the canonical carriers from
`PaperLib.Dynamics.PlanarCenter.TrivialIsochronous`,
`PaperLib.RingTheory.Jacobian.PolyMap`, and `Papers.arxiv_2510_25795.Defs`:

1. **Quadratic-shear branch (`prop:Q-branch`, `eq:septic-branch`)**: For `m ≥ 2`,
   `Q(x, y) = y + Γ x²`, `f₁(x, y) = x + ∑_{i=1}^m β_i Q^i`, and `f₂(x, y) = Q + λ f₁`, the
   Jacobian determinant satisfies `(jacobianMatrix ![f₁, f₂]).det = 1` and `f(0, 0) = (0, 0)`, so
   `H = (f₁² + f₂²) / 2` satisfies `Dynamics.IsTrivialIsochronousCenterPoly` and generates a
   genuine `Dynamics.IsPlanarIsochronousCenter` of period `2π` at `(0, 0)`. Moreover, `(f₁, f₂)`
   admits an explicit polynomial inverse (`MvPolynomial.IsPolyInverse` and
   `MvPolynomial.HasPolyInverse`), yielding `Dynamics.IsGlobalTrivialIsochronousCenter` and
   `Dynamics.IsGlobalPlanarIsochronousCenter`. When `Γ ≠ 0` and `β_m ≠ 0`, `deg f = 2m`,
   `deg H = 4m`, and `planarHamiltonianSystemDegree H = 4m - 1 ≡ 3 (mod 4)`.
2. **Branch alternation (`cor:alternation`)**: Non-degenerate `Q`-branch system degrees are
   precisely the integers `n ≥ 7` with `n ≡ 3 (mod 4)`. No `Q`-branch exists for
   `n ≡ 1 (mod 4)`: at `n = 9` only the triangular branch realizes a global isochronous center,
   whereas at `n = 11` both branches coexist (`k = 6` and `m = 3`).
3. **Linear inequivalence (`cor:alternation` & Section 4)**: For every `m ≥ 2` with `Γ ≠ 0` and
   `β_m ≠ 0` (including the septic case `m = 2, k = 4`), `¬ MvPolynomial.IsPlanarLinearlyEquivalent`
   holds between any triangular-branch map and the `Q`-branch map.

## Main declarations (in `Papers.arxiv_2510_25795`)

- `jacobian_qBranchF_eq_one`:
  `(MvPolynomial.jacobianMatrix ![qBranchF1 m Gamma beta, ...]).det = 1`.
- `isTrivialIsochronousCenterPoly_qBranch`, `isTrivialIsochronousCenter_qBranch`,
  `isPlanarIsochronousCenter_qBranch`, `isGlobalTrivialIsochronousCenter_qBranch`,
  `isGlobalPlanarIsochronousCenter_qBranch`: trivial and global planar isochronous center results.
- `qBranchMap_isPolyInverse`, `qBranchMap_hasPolyInverse`, `qBranchMap_bijective`,
  `qBranchMap_injective`: explicit polynomial inverse and global bijectivity/injectivity.
- `totalDegree_and_systemDegree_qBranchHamiltonian`, `septic_qBranch_systemDegree`:
  degree counting for general `m ≥ 2` and the septic case `m = 2`.
- `exists_qBranch_degree_iff_mod_four_eq_three`, `exists_nondeg_qBranch_iff_mod_four_eq_three`,
  `degree_nine_only_triangular`, `degree_eleven_both_branches`: branch alternation.
- `qBranch_not_isPlanarLinearlyEquivalent_triangular`,
  `septic_not_isPlanarLinearlyEquivalent_triangular`: linear inequivalence via
  `MvPolynomial.IsPlanarLinearlyEquivalent`.

## Source correspondence

- `trivial_isochronous_centers_note.tex`, Section 3
  (`eq:Q-def`, `eq:septic-branch`, `prop:Q-branch`, `eq:Q-branch`, `cor:alternation`,
  lines 134–192) and Section 4 (lines 194–213), from `arXiv:2510.25795v1`.
-/

public section

namespace Papers.arxiv_2510_25795

open MvPolynomial Dynamics

/-! ### 1. Partial derivatives and Jacobian cancellation (`det Df ≡ 1`) -/

/-- Partial derivative `∂_x Q = 2 Γ x` of `Q(x, y) = y + Γ x²`. -/
theorem pderiv_zero_quadraticShearQ (Gamma : ℝ) :
    pderiv 0 (quadraticShearQ Gamma) = C (2 * Gamma) * polyX := by
  rw [quadraticShearQ_def, polyX_def, polyY_def, map_add,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, pderiv_C_mul, sq,
    Derivation.leibniz, pderiv_X_self]
  simp only [smul_eq_mul]
  rw [map_mul, map_ofNat C 2]
  ring

/-- Partial derivative `∂_y Q = 1` of `Q(x, y) = y + Γ x²`. -/
theorem pderiv_one_quadraticShearQ (Gamma : ℝ) :
    pderiv 1 (quadraticShearQ Gamma) = 1 := by
  rw [quadraticShearQ_def, polyX_def, polyY_def, map_add, pderiv_X_self, pderiv_C_mul, sq,
    Derivation.leibniz, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private lemma pderiv_pow_quadraticShearQ (j : Fin 2) (Gamma : ℝ) (i : ℕ) :
    pderiv j (quadraticShearQ Gamma ^ i) =
      (i : ℝ) • (quadraticShearQ Gamma ^ (i - 1) * pderiv j (quadraticShearQ Gamma)) := by
  rw [Derivation.leibniz_pow, smul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- `∂_x f₁ = 1 + (∂_x Q) S` where `S = ∑_{i=1}^m i β_i Q^{i-1}`. -/
theorem pderiv_zero_qBranchF1 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) :
    pderiv 0 (qBranchF1 m Gamma beta) =
      1 + pderiv 0 (quadraticShearQ Gamma) * qBranchSeriesDeriv m Gamma beta := by
  rw [qBranchF1_def, polyX_def, map_add, pderiv_X_self, map_sum, qBranchSeriesDeriv_def,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_C_mul, pderiv_pow_quadraticShearQ, Algebra.smul_def, ← C_eq_algebraMap, map_mul]
  ring

/-- `∂_y f₁ = S` where `S = ∑_{i=1}^m i β_i Q^{i-1}`. -/
theorem pderiv_one_qBranchF1 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) :
    pderiv 1 (qBranchF1 m Gamma beta) = qBranchSeriesDeriv m Gamma beta := by
  rw [qBranchF1_def, polyX_def, map_add,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add, map_sum, qBranchSeriesDeriv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_C_mul, pderiv_pow_quadraticShearQ, pderiv_one_quadraticShearQ, mul_one,
    Algebra.smul_def, ← C_eq_algebraMap, map_mul]
  ring

/-- `∂_x f₂ = ∂_x Q + λ ∂_x f₁`. -/
theorem pderiv_zero_qBranchF2 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    pderiv 0 (qBranchF2 m Gamma beta lam) =
      pderiv 0 (quadraticShearQ Gamma) + C lam * pderiv 0 (qBranchF1 m Gamma beta) := by
  rw [qBranchF2_def, map_add, pderiv_C_mul]

/-- `∂_y f₂ = 1 + λ ∂_y f₁`. -/
theorem pderiv_one_qBranchF2 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    pderiv 1 (qBranchF2 m Gamma beta lam) = 1 + C lam * pderiv 1 (qBranchF1 m Gamma beta) := by
  rw [qBranchF2_def, map_add, pderiv_one_quadraticShearQ, pderiv_C_mul]

/-- Jacobian cancellation (`prop:Q-branch`): `det D(f₁, f₂) = 1` for the quadratic-shear branch. -/
theorem jacobian_qBranchF_eq_one (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    (jacobianMatrix ![qBranchF1 m Gamma beta, qBranchF2 m Gamma beta lam]).det = 1 := by
  simp only [Matrix.det_fin_two, jacobianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    pderiv_zero_qBranchF1, pderiv_one_qBranchF1, pderiv_zero_qBranchF2, pderiv_one_qBranchF2]
  ring

/-! ### 2. Origin vanishing, polynomial inverse, and global planar isochronous center -/

/-- `Q(0, 0) = 0`. -/
theorem quadraticShearQ_eval_zero (Gamma : ℝ) :
    evalPlanar (quadraticShearQ Gamma) (0, 0) = 0 := by
  simp

/-- `f₁(0, 0) = 0` for the quadratic-shear branch. -/
theorem qBranchF1_eval_zero (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) :
    evalPlanar (qBranchF1 m Gamma beta) (0, 0) = 0 := by
  rw [evalPlanar_qBranchF1, quadraticShearQ_eval_zero, zero_add]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [zero_pow (by omega : i ≠ 0), mul_zero]

/-- `f₂(0, 0) = 0` for the quadratic-shear branch. -/
theorem qBranchF2_eval_zero (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    evalPlanar (qBranchF2 m Gamma beta lam) (0, 0) = 0 := by
  rw [evalPlanar_qBranchF2, quadraticShearQ_eval_zero, qBranchF1_eval_zero]
  ring

/-- `H(0, 0) = 0` for the quadratic-shear Hamiltonian. -/
theorem qBranchHamiltonian_eval_zero (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    evalPlanar (qBranchHamiltonian m Gamma beta lam) (0, 0) = 0 := by
  rw [evalPlanar_qBranchHamiltonian, qBranchF1_eval_zero, qBranchF2_eval_zero]
  ring

/-- For every `m`, `Γ`, `β`, and `λ`, `qBranchHamiltonian m Gamma beta lam` satisfies the
canonical trivial isochrony criterion `IsTrivialIsochronousCenterPoly`. -/
theorem isTrivialIsochronousCenterPoly_qBranch (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    IsTrivialIsochronousCenterPoly (qBranchHamiltonian m Gamma beta lam)
      (qBranchF1 m Gamma beta) (qBranchF2 m Gamma beta lam) :=
  isTrivialIsochronousCenterPoly_iff.mpr
    ⟨qBranchHamiltonian_eval_zero m Gamma beta lam,
      qBranchHamiltonian_def m Gamma beta lam,
      jacobian_qBranchF_eq_one m Gamma beta lam,
      qBranchF1_eval_zero m Gamma beta,
      qBranchF2_eval_zero m Gamma beta lam⟩

/-- For every `m`, `Γ`, `β`, and `λ`, `qBranchHamiltonian m Gamma beta lam` generates a trivial
isochronous center at the origin. -/
theorem isTrivialIsochronousCenter_qBranch (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    IsTrivialIsochronousCenter (qBranchHamiltonian m Gamma beta lam) :=
  isTrivialIsochronousCenter_iff.mpr
    ⟨qBranchF1 m Gamma beta, qBranchF2 m Gamma beta lam,
      isTrivialIsochronousCenterPoly_qBranch m Gamma beta lam⟩

/-- The quadratic-shear Hamiltonian vector field has a genuine planar isochronous center of
period `2π` at `(0, 0)` on `Set.univ`. -/
theorem isPlanarIsochronousCenter_qBranch (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    IsPlanarIsochronousCenter
      (planarHamiltonianFieldEval (qBranchHamiltonian m Gamma beta lam)) Set.univ (0, 0)
      (2 * Real.pi) :=
  (isTrivialIsochronousCenter_qBranch m Gamma beta lam).isPlanarIsochronousCenter

/-- Left inverse property of `(qBranchInv1, qBranchInv2)` for the `Q`-branch map. -/
theorem qBranchMap_leftInverse (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    (evalPlanar (qBranchInv1 m beta lam)
        (evalPlanar (qBranchF1 m Gamma beta) p, evalPlanar (qBranchF2 m Gamma beta lam) p),
      evalPlanar (qBranchInv2 m Gamma beta lam)
        (evalPlanar (qBranchF1 m Gamma beta) p,
          evalPlanar (qBranchF2 m Gamma beta lam) p)) = p := by
  have hQ :
      evalPlanar (qBranchF2 m Gamma beta lam) p - lam * evalPlanar (qBranchF1 m Gamma beta) p =
        evalPlanar (quadraticShearQ Gamma) p := by
    rw [evalPlanar_qBranchF2]
    ring
  have hx : evalPlanar (qBranchInv1 m beta lam)
      (evalPlanar (qBranchF1 m Gamma beta) p, evalPlanar (qBranchF2 m Gamma beta lam) p) = p.1 := by
    rw [evalPlanar_qBranchInv1, hQ, evalPlanar_qBranchF1]
    ring
  ext
  · exact hx
  · rw [evalPlanar_qBranchInv2, hQ, hx, evalPlanar_quadraticShearQ]
    ring

/-- Right inverse property of `(qBranchInv1, qBranchInv2)` for the `Q`-branch map. -/
theorem qBranchMap_rightInverse (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) (q : ℝ × ℝ) :
    (evalPlanar (qBranchF1 m Gamma beta)
        (evalPlanar (qBranchInv1 m beta lam) q, evalPlanar (qBranchInv2 m Gamma beta lam) q),
      evalPlanar (qBranchF2 m Gamma beta lam)
        (evalPlanar (qBranchInv1 m beta lam) q,
          evalPlanar (qBranchInv2 m Gamma beta lam) q)) = q := by
  have hQ : evalPlanar (quadraticShearQ Gamma)
      (evalPlanar (qBranchInv1 m beta lam) q, evalPlanar (qBranchInv2 m Gamma beta lam) q) =
      q.2 - lam * q.1 := by
    rw [evalPlanar_quadraticShearQ, evalPlanar_qBranchInv2]
    ring
  have hx :
      evalPlanar (qBranchF1 m Gamma beta)
        (evalPlanar (qBranchInv1 m beta lam) q,
          evalPlanar (qBranchInv2 m Gamma beta lam) q) = q.1 := by
    rw [evalPlanar_qBranchF1, hQ, evalPlanar_qBranchInv1]
    ring
  ext
  · exact hx
  · rw [evalPlanar_qBranchF2, hQ, hx]
    ring

private lemma eval_fin2_pair_eq (f₁ f₂ : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (fun j : Fin 2 ↦ eval x (![f₁, f₂] j)) =
      ![evalPlanar f₁ (x 0, x 1), evalPlanar f₂ (x 0, x 1)] := by
  have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
  ext j; fin_cases j <;> simp [evalPlanar_def, ← hx]

/-- The explicit polynomial inverse `(qBranchInv1, qBranchInv2)` satisfies
`MvPolynomial.IsPolyInverse` for the `Q`-branch polynomial map. -/
theorem qBranchMap_isPolyInverse (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    IsPolyInverse ![qBranchF1 m Gamma beta, qBranchF2 m Gamma beta lam]
      ![qBranchInv1 m beta lam, qBranchInv2 m Gamma beta lam] := by
  rw [isPolyInverse_iff_eval]
  refine ⟨fun x ↦ funext fun i ↦ ?_, fun y ↦ funext fun i ↦ ?_⟩
  · have hL := qBranchMap_leftInverse m Gamma beta lam (x 0, x 1)
    rw [eval_fin2_pair_eq]
    fin_cases i
    · simpa [evalPlanar_def] using congrArg Prod.fst hL
    · simpa [evalPlanar_def] using congrArg Prod.snd hL
  · have hR := qBranchMap_rightInverse m Gamma beta lam (y 0, y 1)
    rw [eval_fin2_pair_eq]
    fin_cases i
    · simpa [evalPlanar_def] using congrArg Prod.fst hR
    · simpa [evalPlanar_def] using congrArg Prod.snd hR

/-- The `Q`-branch polynomial map admits a two-sided polynomial inverse
(`MvPolynomial.HasPolyInverse`). -/
theorem qBranchMap_hasPolyInverse (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    HasPolyInverse ![qBranchF1 m Gamma beta, qBranchF2 m Gamma beta lam] :=
  (hasPolyInverse_def _).mpr
    ⟨![qBranchInv1 m beta lam, qBranchInv2 m Gamma beta lam],
      qBranchMap_isPolyInverse m Gamma beta lam⟩

/-- The `Q`-branch polynomial map `(x, y) ↦ (f₁(x, y), f₂(x, y))` is globally bijective on
`ℝ × ℝ`. -/
theorem qBranchMap_bijective (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    Function.Bijective (fun p : ℝ × ℝ ↦
      (evalPlanar (qBranchF1 m Gamma beta) p, evalPlanar (qBranchF2 m Gamma beta lam) p)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun q ↦ (evalPlanar (qBranchInv1 m beta lam) q, evalPlanar (qBranchInv2 m Gamma beta lam) q),
      qBranchMap_leftInverse m Gamma beta lam,
      qBranchMap_rightInverse m Gamma beta lam⟩

/-- The `Q`-branch polynomial map `(x, y) ↦ (f₁(x, y), f₂(x, y))` is globally injective on
`ℝ × ℝ`. -/
theorem qBranchMap_injective (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    Function.Injective (fun p : ℝ × ℝ ↦
      (evalPlanar (qBranchF1 m Gamma beta) p, evalPlanar (qBranchF2 m Gamma beta lam) p)) :=
  (qBranchMap_bijective m Gamma beta lam).injective

/-- Every `Q`-branch Hamiltonian generates a global trivial isochronous center. -/
theorem isGlobalTrivialIsochronousCenter_qBranch (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    IsGlobalTrivialIsochronousCenter (qBranchHamiltonian m Gamma beta lam) :=
  isGlobalTrivialIsochronousCenter_iff.mpr
    ⟨qBranchF1 m Gamma beta, qBranchF2 m Gamma beta lam,
      isTrivialIsochronousCenterPoly_qBranch m Gamma beta lam,
      qBranchMap_injective m Gamma beta lam⟩

/-- Every `Q`-branch Hamiltonian generates a global planar isochronous center of period `2π` at
`(0, 0)`. -/
theorem isGlobalPlanarIsochronousCenter_qBranch (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    IsGlobalPlanarIsochronousCenter
      (planarHamiltonianFieldEval (qBranchHamiltonian m Gamma beta lam)) (0, 0) (2 * Real.pi) :=
  (isTrivialIsochronousCenterPoly_qBranch m Gamma beta
    lam).isGlobalPlanarIsochronousCenter_of_isPolyInverse
    (qBranchMap_isPolyInverse m Gamma beta lam)

/-! ### 3. Degree counting (`prop:Q-branch`) and septic case `m = 2` (`eq:septic-branch`) -/

private lemma totalDegree_finset_sum_le' {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin 2) ℝ) (d : ℕ) (hF : ∀ i ∈ s, (F i).totalDegree ≤ d) :
    (∑ i ∈ s, F i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact hF a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)

/-- When `Γ ≠ 0`, `Q(x, y) = y + Γ x²` has exact total degree `2`. -/
theorem totalDegree_quadraticShearQ {Gamma : ℝ} (hΓ : Gamma ≠ 0) :
    (quadraticShearQ Gamma).totalDegree = 2 := by
  refine le_antisymm ?_ ?_
  · rw [quadraticShearQ_def, polyX_def, polyY_def]
    refine le_trans (totalDegree_add _ _) (max_le (by simp [totalDegree_X]) ?_)
    refine le_trans (totalDegree_mul _ _) ?_
    have hpow : ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 := by
      simp
    rw [totalDegree_C, zero_add]
    exact hpow
  · set s := Finsupp.single (0 : Fin 2) 2
    have hcoeff : (quadraticShearQ Gamma).coeff s = Gamma := by
      rw [quadraticShearQ_def, polyX_def, polyY_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_X, coeff_C_mul, X_pow_eq_monomial, coeff_monomial,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      have hs_ne : Finsupp.single (1 : Fin 2) 1 ≠ s := by
        intro h
        have := DFunLike.congr_fun h 0
        simp [s] at this
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne, zero_add]
    have hmem : s ∈ (quadraticShearQ Gamma).support :=
      mem_support_iff.mpr (by rw [hcoeff]; exact hΓ)
    have hdeg_s : s.sum (fun _ e ↦ e) = 2 := by simp [s]
    calc (2 : ℕ) = s.sum (fun _ e ↦ e) := hdeg_s.symm
      _ ≤ (quadraticShearQ Gamma).totalDegree :=
        Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem

private lemma coeff_quadraticShearQ_pow_top (Gamma : ℝ) (i : ℕ) :
    ((quadraticShearQ Gamma) ^ i).coeff (Finsupp.single (0 : Fin 2) (2 * i)) = Gamma ^ i := by
  have hQ_le : (quadraticShearQ Gamma).totalDegree ≤ 2 := by
    by_cases hΓ : Gamma = 0
    · subst hΓ
      rw [show quadraticShearQ 0 = polyY by simp [quadraticShearQ_def], polyY_def, totalDegree_X]
      decide
    · rw [totalDegree_quadraticShearQ hΓ]
  have hcomp := PlaneAutomorphism.homogeneousComponent_pow_top hQ_le i
  have hhomQ : homogeneousComponent 2 (quadraticShearQ Gamma) =
      C Gamma * (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 := by
    ext d
    rw [coeff_homogeneousComponent, quadraticShearQ_def, polyX_def, polyY_def,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_C_mul, X_pow_eq_monomial,
      coeff_monomial]
    by_cases hd : d = Finsupp.single (0 : Fin 2) 2
    · subst hd
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 2 := fun h ↦ by
        have := DFunLike.congr_fun h 0; simp at this
      simp [hne]
    · by_cases hdeg : d.degree = 2
      · have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ d := fun h ↦ by subst h; simp at hdeg
        simp [hdeg, hne1, Ne.symm hd]
      · simp [hdeg, Ne.symm hd]
  have hcoeff_comp := congr_arg
    (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff (Finsupp.single (0 : Fin 2) (2 * i))) hcomp
  rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd (by simp [mul_comm]) h,
    hhomQ, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul, X_pow_eq_monomial, coeff_monomial,
    ite_eq_left_iff.mpr fun h ↦ absurd (by ring_nf) h, mul_one] at hcoeff_comp
  exact hcoeff_comp

private lemma coeff_qBranchF1_top {m : ℕ} (hm : 1 ≤ m) {Gamma : ℝ} (hΓ : Gamma ≠ 0)
    (beta : ℕ → ℝ) :
    (qBranchF1 m Gamma beta).coeff (Finsupp.single (0 : Fin 2) (2 * m)) = beta m * Gamma ^ m := by
  have hQ : (quadraticShearQ Gamma).totalDegree = 2 := totalDegree_quadraticShearQ hΓ
  set s := Finsupp.single (0 : Fin 2) (2 * m)
  rw [qBranchF1_def, polyX_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
  have hs_ne : Finsupp.single (0 : Fin 2) 1 ≠ s := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp [s] at this; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne, zero_add, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_C_mul, coeff_quadraticShearQ_pow_top]
  · intro i hi him
    have him_lt : i < m := lt_of_le_of_ne (Finset.mem_Icc.mp hi).2 him
    have hdeg_gt : ((quadraticShearQ Gamma) ^ i).totalDegree < s.degree := by
      have hs_deg : s.degree = 2 * m := by simp [s]
      have hpow : ((quadraticShearQ Gamma) ^ i).totalDegree ≤ 2 * i := by
        have := totalDegree_pow (quadraticShearQ Gamma) i; rw [hQ] at this; omega
      omega
    rw [coeff_C_mul, coeff_eq_zero_of_totalDegree_lt hdeg_gt, mul_zero]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hnot

/-- When `2 ≤ m`, `Γ ≠ 0`, and `β m ≠ 0`, `f₁` has exact total degree `2m`. -/
theorem totalDegree_qBranchF1 {m : ℕ} (hm : 2 ≤ m) {Gamma : ℝ} (hΓ : Gamma ≠ 0) {beta : ℕ → ℝ}
    (hβ : beta m ≠ 0) :
    (qBranchF1 m Gamma beta).totalDegree = 2 * m := by
  have hQ : (quadraticShearQ Gamma).totalDegree = 2 := totalDegree_quadraticShearQ hΓ
  refine le_antisymm ?_ ?_
  · rw [qBranchF1_def, polyX_def]
    refine le_trans (totalDegree_add _ _) (max_le (by simpa [totalDegree_X] using by omega) ?_)
    refine totalDegree_finset_sum_le' _ _ (2 * m) fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    refine le_trans (totalDegree_mul _ _) ?_
    have hpow : ((quadraticShearQ Gamma) ^ i).totalDegree ≤ 2 * i := by
      have := totalDegree_pow (quadraticShearQ Gamma) i; rw [hQ] at this; omega
    rw [totalDegree_C, zero_add]; omega
  · set s := Finsupp.single (0 : Fin 2) (2 * m)
    have hcoeff_ne : (qBranchF1 m Gamma beta).coeff s ≠ 0 := by
      rw [coeff_qBranchF1_top (by omega) hΓ beta]
      exact mul_ne_zero hβ (pow_ne_zero m hΓ)
    calc 2 * m = s.sum (fun _ e ↦ e) := by simp [s]
      _ ≤ (qBranchF1 m Gamma beta).totalDegree :=
        Finset.le_sup (f := fun d : Fin 2 →₀ ℕ ↦ d.sum fun _ e ↦ e)
          (mem_support_iff.mpr hcoeff_ne)

/-- When `2 ≤ m`, `Γ ≠ 0`, and `β m ≠ 0`, `max (deg f₁) (deg f₂) = 2m`. -/
theorem max_totalDegree_qBranchF {m : ℕ} (hm : 2 ≤ m) {Gamma : ℝ} (hΓ : Gamma ≠ 0) {beta : ℕ → ℝ}
    (hβ : beta m ≠ 0) (lam : ℝ) :
    max (qBranchF1 m Gamma beta).totalDegree (qBranchF2 m Gamma beta lam).totalDegree = 2 * m := by
  have hf1 : (qBranchF1 m Gamma beta).totalDegree = 2 * m := totalDegree_qBranchF1 hm hΓ hβ
  have hQ : (quadraticShearQ Gamma).totalDegree = 2 := totalDegree_quadraticShearQ hΓ
  have hf2_le : (qBranchF2 m Gamma beta lam).totalDegree ≤ 2 * m := by
    rw [qBranchF2_def]
    refine le_trans (totalDegree_add _ _) (max_le (by omega) ?_)
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, hf1, zero_add]
  omega

/-- When `2 ≤ m`, `Γ ≠ 0`, and `β m ≠ 0`, the quadratic-shear Hamiltonian has total degree `4m`
and system degree `n = 4m - 1 ≡ 3 (mod 4)` (`prop:Q-branch`). -/
theorem totalDegree_and_systemDegree_qBranchHamiltonian {m : ℕ} (hm : 2 ≤ m) {Gamma : ℝ}
    (hΓ : Gamma ≠ 0) {beta : ℕ → ℝ} (hβ : beta m ≠ 0) (lam : ℝ) :
    (qBranchHamiltonian m Gamma beta lam).totalDegree = 4 * m ∧
      planarHamiltonianSystemDegree (qBranchHamiltonian m Gamma beta lam) = 4 * m - 1 ∧
      planarHamiltonianSystemDegree (qBranchHamiltonian m Gamma beta lam) % 4 = 3 := by
  obtain ⟨_, hH, hsys⟩ := totalDegree_and_systemDegree_of_isTrivialIsochronousCenterPoly
    (isTrivialIsochronousCenterPoly_qBranch m Gamma beta lam)
  rw [max_totalDegree_qBranchF hm hΓ hβ lam] at hH hsys
  refine ⟨by omega, by omega, by omega⟩

/-- Explicit septic case `m = 2` (`eq:septic-branch`): for `Γ ≠ 0` and `β₂ ≠ 0`, the `Q`-branch
Hamiltonian has system degree `7` and generates a global planar isochronous center at `(0, 0)`. -/
theorem septic_qBranch_systemDegree {Gamma : ℝ} (hΓ : Gamma ≠ 0) {beta : ℕ → ℝ}
    (hβ : beta 2 ≠ 0) (lam : ℝ) :
    planarHamiltonianSystemDegree (qBranchHamiltonian 2 Gamma beta lam) = 7 ∧
      IsTrivialIsochronousCenter (qBranchHamiltonian 2 Gamma beta lam) ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval (qBranchHamiltonian 2 Gamma beta lam)) (0, 0) (2 * Real.pi) :=
  ⟨(totalDegree_and_systemDegree_qBranchHamiltonian (by decide) hΓ hβ lam).2.1,
    isTrivialIsochronousCenter_qBranch 2 Gamma beta lam,
    isGlobalPlanarIsochronousCenter_qBranch 2 Gamma beta lam⟩

/-! ### 4. Alternation of branches (`cor:alternation`) -/

private lemma isGlobalCenter_triangular_of_coeff {k : ℕ} (hk : 2 ≤ k) :
    let c : ℕ → ℝ := fun _ ↦ 1
    IsTrivialIsochronousCenter (triangularHamiltonian k c 0) ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval (triangularHamiltonian k c 0)) (0, 0) (2 * Real.pi) ∧
      planarHamiltonianSystemDegree (triangularHamiltonian k c 0) = 2 * k - 1 := by
  let c : ℕ → ℝ := fun _ ↦ 1
  obtain ⟨_, _, htriv, _, hglob, _, hsys⟩ :=
    triangular_branch_isGlobalIsochronousCenter hk (c := c) (by simp [c]) 0
  exact ⟨htriv, hglob, hsys⟩

/-- Exact arithmetic characterization of `Q`-branch system degrees (`cor:alternation`): an
integer `n` has the form `n = 4m - 1` with `m ≥ 2` if and only if `n ≥ 7` and `n ≡ 3 (mod 4)`. -/
theorem exists_qBranch_degree_iff_mod_four_eq_three (n : ℕ) :
    (∃ m : ℕ, 2 ≤ m ∧ n = 4 * m - 1) ↔ 7 ≤ n ∧ n % 4 = 3 := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hn7, hmod⟩
    exact ⟨(n + 1) / 4, by omega, by omega⟩

/-- Realizability characterization (`cor:alternation`): a degree `n` is realized by a
non-degenerate `Q`-branch global planar isochronous center (`m ≥ 2`, `Γ ≠ 0`, `β_m ≠ 0`) if and
only if `n ≥ 7` and `n ≡ 3 (mod 4)`. -/
theorem exists_nondeg_qBranch_iff_mod_four_eq_three (n : ℕ) :
    (∃ (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ),
      2 ≤ m ∧ Gamma ≠ 0 ∧ beta m ≠ 0 ∧
      IsTrivialIsochronousCenter (qBranchHamiltonian m Gamma beta lam) ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval (qBranchHamiltonian m Gamma beta lam)) (0, 0) (2 * Real.pi) ∧
      planarHamiltonianSystemDegree (qBranchHamiltonian m Gamma beta lam) = n) ↔
    7 ≤ n ∧ n % 4 = 3 := by
  constructor
  · rintro ⟨m, Gamma, beta, lam, hm, hΓ, hβ, _, _, rfl⟩
    have hdeg := totalDegree_and_systemDegree_qBranchHamiltonian hm hΓ hβ lam
    exact (exists_qBranch_degree_iff_mod_four_eq_three _).mp ⟨m, hm, hdeg.2.1⟩
  · intro hn
    obtain ⟨m, hm, hnm⟩ := (exists_qBranch_degree_iff_mod_four_eq_three n).mpr hn
    refine ⟨m, 1, fun _ ↦ 1, 0, hm, one_ne_zero, one_ne_zero,
      isTrivialIsochronousCenter_qBranch m 1 (fun _ ↦ 1) 0,
      isGlobalPlanarIsochronousCenter_qBranch m 1 (fun _ ↦ 1) 0, ?_⟩
    rw [(totalDegree_and_systemDegree_qBranchHamiltonian hm one_ne_zero one_ne_zero 0).2.1, ← hnm]

/-- For `n ≡ 1 (mod 4)` (e.g. `n = 5, 9, 13, …`), no integer `m` satisfies `n = 4m - 1`. -/
theorem no_qBranch_degree_of_mod_four_eq_one {n : ℕ} (hmod : n % 4 = 1) :
    ¬ ∃ m : ℕ, n = 4 * m - 1 := by
  rintro ⟨m, rfl⟩
  omega

/-- At degree `n = 9`, no `Q`-branch degree `4m - 1 = 9` exists, whereas the triangular branch
(`k = 5`) realizes a non-degenerate global planar isochronous center of system degree `9`. -/
theorem degree_nine_only_triangular :
    (¬ ∃ m : ℕ, 9 = 4 * m - 1) ∧
      ∃ (k : ℕ) (c : ℕ → ℝ) (lam : ℝ),
        2 ≤ k ∧ c k ≠ 0 ∧
        IsTrivialIsochronousCenter (triangularHamiltonian k c lam) ∧
        IsGlobalPlanarIsochronousCenter
          (planarHamiltonianFieldEval (triangularHamiltonian k c lam)) (0, 0) (2 * Real.pi) ∧
        planarHamiltonianSystemDegree (triangularHamiltonian k c lam) = 9 := by
  obtain ⟨h1, h2, h3⟩ := isGlobalCenter_triangular_of_coeff (k := 5) (by decide)
  exact ⟨no_qBranch_degree_of_mod_four_eq_one (by decide),
    5, fun _ ↦ 1, 0, by decide, one_ne_zero, h1, h2, h3⟩

/-- At degree `n = 11`, both the triangular branch (`k = 6`) and the `Q`-branch (`m = 3`) yield
non-degenerate global planar isochronous centers of system degree `11`. -/
theorem degree_eleven_both_branches :
    (∃ (k : ℕ) (c : ℕ → ℝ) (lam : ℝ),
      2 ≤ k ∧ c k ≠ 0 ∧
      IsTrivialIsochronousCenter (triangularHamiltonian k c lam) ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval (triangularHamiltonian k c lam)) (0, 0) (2 * Real.pi) ∧
      planarHamiltonianSystemDegree (triangularHamiltonian k c lam) = 11) ∧
    (∃ (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ),
      2 ≤ m ∧ Gamma ≠ 0 ∧ beta m ≠ 0 ∧
      IsTrivialIsochronousCenter (qBranchHamiltonian m Gamma beta lam) ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval (qBranchHamiltonian m Gamma beta lam)) (0, 0) (2 * Real.pi) ∧
      planarHamiltonianSystemDegree (qBranchHamiltonian m Gamma beta lam) = 11) := by
  obtain ⟨h1, h2, h3⟩ := isGlobalCenter_triangular_of_coeff (k := 6) (by decide)
  exact ⟨⟨6, fun _ ↦ 1, 0, by decide, one_ne_zero, h1, h2, h3⟩,
    ⟨3, 1, fun _ ↦ 1, 0, by decide, one_ne_zero, one_ne_zero,
      isTrivialIsochronousCenter_qBranch 3 1 (fun _ ↦ 1) 0,
      isGlobalPlanarIsochronousCenter_qBranch 3 1 (fun _ ↦ 1) 0,
      (totalDegree_and_systemDegree_qBranchHamiltonian (beta := fun _ ↦ 1) (by decide)
        one_ne_zero one_ne_zero 0).2.1⟩⟩

/-! ### 5. Linear inequivalence via `MvPolynomial.IsPlanarLinearlyEquivalent` -/

private lemma totalDegree_linear_subst_le_one (p : MvPolynomial (Fin 2) ℝ) (hp : p.totalDegree ≤ 1)
    (σ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ)
    (hσ0 : (σ polyX).totalDegree ≤ 1) (hσ1 : (σ polyY).totalDegree ≤ 1) :
    (σ p).totalDegree ≤ 1 := by
  rw [PlaneAutomorphism.eq_linear_of_totalDegree_le_one hp, map_add, map_add, map_mul, map_mul,
    algHom_C, algHom_C, algHom_C]
  refine le_trans (totalDegree_add _ _) (max_le ?_ (by simp))
  refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [← C_eq_algebraMap, totalDegree_C, zero_add]
    exact hσ0
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [← C_eq_algebraMap, totalDegree_C, zero_add]
    exact hσ1

private lemma triangular_has_linear_combination_deg_le_one (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    ∃ u₁ u₂ : ℝ, (u₁ ≠ 0 ∨ u₂ ≠ 0) ∧
      (C u₁ * triangularF1 k c + C u₂ * triangularF2 k c lam).totalDegree ≤ 1 := by
  refine ⟨-lam, 1, Or.inr one_ne_zero, ?_⟩
  have heq : C (-lam) * triangularF1 k c + C (1 : ℝ) * triangularF2 k c lam = polyY := by
    rw [triangularF2_def, map_neg, map_one]
    ring
  rw [heq, polyY_def, totalDegree_X]

private lemma qBranch_no_linear_combination_deg_le_one {m : ℕ} (hm : 2 ≤ m) {Gamma : ℝ}
    (hΓ : Gamma ≠ 0) {beta : ℕ → ℝ} (hβ : beta m ≠ 0) (lam : ℝ) {w₁ w₂ : ℝ}
    (hw : w₁ ≠ 0 ∨ w₂ ≠ 0) :
    2 ≤ (C w₁ * qBranchF1 m Gamma beta + C w₂ * qBranchF2 m Gamma beta lam).totalDegree := by
  set P := C w₁ * qBranchF1 m Gamma beta + C w₂ * qBranchF2 m Gamma beta lam
  by_cases hcomb : w₁ + w₂ * lam = 0
  · have hw2 : w₂ ≠ 0 := by
      intro hw2_0
      rcases hw with hw1 | hw2_1
      · rw [hw2_0, zero_mul, add_zero] at hcomb
        exact hw1 hcomb
      · exact hw2_1 hw2_0
    have hP : P = C w₂ * quadraticShearQ Gamma := by
      have hw1 : w₁ = -(w₂ * lam) := eq_neg_of_add_eq_zero_left hcomb
      rw [show P = C w₁ * qBranchF1 m Gamma beta + C w₂ * qBranchF2 m Gamma beta lam from rfl,
        qBranchF2_def, hw1, map_neg, map_mul]
      ring
    have hQ_ne : quadraticShearQ Gamma ≠ 0 := by
      intro h0
      have hdeg := totalDegree_quadraticShearQ hΓ
      rw [h0, totalDegree_zero] at hdeg
      omega
    rw [hP, totalDegree_mul_of_isDomain (C_ne_zero.mpr hw2) hQ_ne,
      totalDegree_C, zero_add, totalDegree_quadraticShearQ hΓ]
  · set s := Finsupp.single (0 : Fin 2) (2 * m)
    have hP_rewrite : P = C (w₁ + w₂ * lam) * qBranchF1 m Gamma beta +
        C w₂ * quadraticShearQ Gamma := by
      rw [show P = C w₁ * qBranchF1 m Gamma beta + C w₂ * qBranchF2 m Gamma beta lam from rfl,
        qBranchF2_def, map_add, map_mul]
      ring
    have hcoeff_Q : (quadraticShearQ Gamma).coeff s = 0 := by
      have hdeg_lt : (quadraticShearQ Gamma).totalDegree < s.degree := by
        rw [totalDegree_quadraticShearQ hΓ]
        have : s.degree = 2 * m := by simp [s]
        omega
      exact coeff_eq_zero_of_totalDegree_lt hdeg_lt
    have hcoeff_P : P.coeff s = (w₁ + w₂ * lam) * (beta m * Gamma ^ m) := by
      rw [hP_rewrite, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul,
        coeff_qBranchF1_top (by omega) hΓ beta, hcoeff_Q, mul_zero, add_zero]
    have hcoeff_ne : P.coeff s ≠ 0 := by
      rw [hcoeff_P]
      exact mul_ne_zero hcomb (mul_ne_zero hβ (pow_ne_zero m hΓ))
    have hdeg_s : s.sum (fun _ e ↦ e) = 2 * m := by simp [s]
    have hle : 2 * m ≤ P.totalDegree := by
      calc 2 * m = s.sum (fun _ e ↦ e) := hdeg_s.symm
        _ ≤ P.totalDegree :=
          Finset.le_sup (f := fun d : Fin 2 →₀ ℕ ↦ d.sum fun _ e ↦ e)
            (mem_support_iff.mpr hcoeff_ne)
    omega

/-- No non-degenerate `Q`-branch polynomial map (`m ≥ 2`, `Γ ≠ 0`, `β_m ≠ 0`) is linearly
equivalent (`MvPolynomial.IsPlanarLinearlyEquivalent`) to any triangular-branch polynomial map
(`cor:alternation` and Section 4). -/
theorem qBranch_not_isPlanarLinearlyEquivalent_triangular {m : ℕ} (hm : 2 ≤ m) {Gamma : ℝ}
    (hΓ : Gamma ≠ 0) {beta : ℕ → ℝ} (hβ : beta m ≠ 0) (lamQ : ℝ) (k : ℕ) (c : ℕ → ℝ)
    (lamT : ℝ) :
    ¬ IsPlanarLinearlyEquivalent (triangularF1 k c) (triangularF2 k c lamT)
      (qBranchF1 m Gamma beta) (qBranchF2 m Gamma beta lamQ) := by
  rw [isPlanarLinearlyEquivalent_iff]
  rintro ⟨A, B, h1, h2⟩
  set σB : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    aeval (fun i ↦ ∑ j : Fin 2, C (B.1 i j) * X j)
  obtain ⟨u₁, u₂, hu, hdeg_tri⟩ := triangular_has_linear_combination_deg_le_one k c lamT
  have hσ0 : (σB polyX).totalDegree ≤ 1 := by
    rw [show σB polyX = C (B.1 0 0) * polyX + C (B.1 0 1) * polyY by
      simp [σB, polyX_def, polyY_def, Fin.sum_univ_two]]
    exact le_trans (totalDegree_add _ _) (max_le
      (le_trans (totalDegree_mul _ _) (by simp [polyX_def, totalDegree_X]))
      (le_trans (totalDegree_mul _ _) (by simp [polyY_def, totalDegree_X])))
  have hσ1 : (σB polyY).totalDegree ≤ 1 := by
    rw [show σB polyY = C (B.1 1 0) * polyX + C (B.1 1 1) * polyY by
      simp [σB, polyX_def, polyY_def, Fin.sum_univ_two]]
    exact le_trans (totalDegree_add _ _) (max_le
      (le_trans (totalDegree_mul _ _) (by simp [polyX_def, totalDegree_X]))
      (le_trans (totalDegree_mul _ _) (by simp [polyY_def, totalDegree_X])))
  have hdeg_subst :
      (C u₁ * σB (triangularF1 k c) + C u₂ * σB (triangularF2 k c lamT)).totalDegree ≤ 1 := by
    rw [show C u₁ * σB (triangularF1 k c) + C u₂ * σB (triangularF2 k c lamT) =
        σB (C u₁ * triangularF1 k c + C u₂ * triangularF2 k c lamT) by
      rw [map_add, map_mul, map_mul, algHom_C, algHom_C, ← C_eq_algebraMap]]
    exact totalDegree_linear_subst_le_one _ hdeg_tri σB hσ0 hσ1
  set Ainv := (A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ)
  set w₁ : ℝ := u₁ * Ainv.1 0 0 + u₂ * Ainv.1 1 0
  set w₂ : ℝ := u₁ * Ainv.1 0 1 + u₂ * Ainv.1 1 1
  have hinv_mul : Ainv.1 * A.1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := Units.inv_mul A
  have h00 : Ainv.1 0 0 * A.1 0 0 + Ainv.1 0 1 * A.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv_mul 0) 0
  have h01 : Ainv.1 0 0 * A.1 0 1 + Ainv.1 0 1 * A.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv_mul 0) 1
  have h10 : Ainv.1 1 0 * A.1 0 0 + Ainv.1 1 1 * A.1 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv_mul 1) 0
  have h11 : Ainv.1 1 0 * A.1 0 1 + Ainv.1 1 1 * A.1 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv_mul 1) 1
  have hw_ne : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hw1_0 : u₁ * Ainv.1 0 0 + u₂ * Ainv.1 1 0 = 0 := hboth.1
    have hw2_0 : u₁ * Ainv.1 0 1 + u₂ * Ainv.1 1 1 = 0 := hboth.2
    have hu1_zero : u₁ = 0 := by
      linear_combination A.1 0 0 * hw1_0 + A.1 1 0 * hw2_0 - u₁ * h00 - u₂ * h10
    have hu2_zero : u₂ = 0 := by
      linear_combination A.1 0 1 * hw1_0 + A.1 1 1 * hw2_0 - u₁ * h01 - u₂ * h11
    rcases hu with hu1 | hu2
    · exact hu1 hu1_zero
    · exact hu2 hu2_zero
  have hcomb_eq : C w₁ * qBranchF1 m Gamma beta + C w₂ * qBranchF2 m Gamma beta lamQ =
      C u₁ * σB (triangularF1 k c) + C u₂ * σB (triangularF2 k c lamT) := by
    rw [h1, h2]
    simp only [w₁, w₂, map_add, map_mul]
    have hC00 : (C (Ainv.1 0 0) : MvPolynomial (Fin 2) ℝ) * C (A.1 0 0) +
        C (Ainv.1 0 1) * C (A.1 1 0) = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, h00, map_one]
    have hC01 : (C (Ainv.1 0 0) : MvPolynomial (Fin 2) ℝ) * C (A.1 0 1) +
        C (Ainv.1 0 1) * C (A.1 1 1) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, h01, map_zero]
    have hC10 : (C (Ainv.1 1 0) : MvPolynomial (Fin 2) ℝ) * C (A.1 0 0) +
        C (Ainv.1 1 1) * C (A.1 1 0) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, h10, map_zero]
    have hC11 : (C (Ainv.1 1 0) : MvPolynomial (Fin 2) ℝ) * C (A.1 0 1) +
        C (Ainv.1 1 1) * C (A.1 1 1) = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, h11, map_one]
    linear_combination (C u₁ * σB (triangularF1 k c)) * hC00 +
      (C u₁ * σB (triangularF2 k c lamT)) * hC01 +
      (C u₂ * σB (triangularF1 k c)) * hC10 +
      (C u₂ * σB (triangularF2 k c lamT)) * hC11
  have hge := qBranch_no_linear_combination_deg_le_one hm hΓ hβ lamQ hw_ne
  rw [hcomb_eq] at hge
  omega

/-- Specialization to system degree `n = 7` (`m = 2`, `k = 4`): the septic `Q`-branch is not
linearly equivalent to the septic triangular branch (`cor:alternation` and Section 4). -/
theorem septic_not_isPlanarLinearlyEquivalent_triangular {Gamma : ℝ} (hΓ : Gamma ≠ 0)
    {beta : ℕ → ℝ} (hβ : beta 2 ≠ 0) (lamQ : ℝ) (c : ℕ → ℝ) (lamT : ℝ) :
    ¬ IsPlanarLinearlyEquivalent (triangularF1 4 c) (triangularF2 4 c lamT)
      (qBranchF1 2 Gamma beta) (qBranchF2 2 Gamma beta lamQ) :=
  qBranch_not_isPlanarLinearlyEquivalent_triangular (by decide) hΓ hβ lamQ 4 c lamT

/-- Boundary zero-coefficient witness: when `m = 2`, `Γ = 1`, `β = 0`, and `λ = 0`,
`qBranchHamiltonian 2 1 (fun _ ↦ 0) 0` collapses to `planarHamiltonianSystemDegree = 3 ≠ 7`. -/
theorem qBranchHamiltonian_zero_coeff_systemDegree :
    planarHamiltonianSystemDegree (qBranchHamiltonian 2 1 (fun _ ↦ 0) 0) = 3 := by
  obtain ⟨_, _, hsys⟩ := totalDegree_and_systemDegree_of_isTrivialIsochronousCenterPoly
    (isTrivialIsochronousCenterPoly_qBranch 2 1 (fun _ ↦ 0) 0)
  have hf1 : (qBranchF1 2 1 (fun _ ↦ 0)).totalDegree = 1 := by
    have heq : qBranchF1 2 1 (fun _ ↦ 0) = polyX := by
      rw [qBranchF1_def]
      simp
    rw [heq, polyX_def, totalDegree_X]
  have hf2 : (qBranchF2 2 1 (fun _ ↦ 0) 0).totalDegree = 2 := by
    have heq : qBranchF2 2 1 (fun _ ↦ 0) 0 = quadraticShearQ 1 := by
      rw [qBranchF2_def]
      simp
    rw [heq, totalDegree_quadraticShearQ (by norm_num : (1 : ℝ) ≠ 0)]
  rw [hf1, hf2] at hsys
  simpa using hsys

end Papers.arxiv_2510_25795
