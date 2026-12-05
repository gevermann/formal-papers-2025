module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Igor Pontes Duff, Pawan
   Goyal, Peter Benner, "On the representation of energy-preserving quadratic operators with
   application to Operator Inference", arXiv:2503.10824, https://arxiv.org/abs/2503.10824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MatrixRegression
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2503_10824.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Application to Operator Inference (`Seq_OpInf_EP`) and 2D Burgers' Energy Balance

This module formalizes Section 3 of Gkimisis, Pontes Duff, Goyal, and Benner:
- Section 3.1: the Operator Inference (`OpInf`) quadratic residual matrix, row-wise Frobenius
  decomposition (`\eqref{OpInf}`–`\eqref{seqls}`), uniform `L₂`-regularized Frobenius equivalence,
  symmetric quadratic monomial compression (`\eqref{seqls3}`, `Seq_OpInf`) over `r(r+1)/2` terms,
  and closed-form Ridge least-squares characterization via `Matrix.ridgeLeastSquares`.
- Section 3.2: sequential Operator Inference for energy-preserving nonlinearities (`Seq_OpInf_EP`,
  `\eqref{seqls4}`–`\eqref{seqls5}`), counting the `(j - 1)r` fixed entries `f_j` and `r² - jr`
  free entries `d_j` summing to `r²(r - 1)/2`, assembling `Ĥ` via block skew-symmetry so that
  `HasSkewSymmetricBlocks Ĥ` and `IsEnergyPreserving Ĥ` hold identically, and proving exact
  stage-wise residual equivalence.
- Section 3.3: analytical energy preservation `\eqref{integral}` for the periodic 2D Burgers'
  advection nonlinearity and kinetic energy dissipation `\eqref{burg2}` for the semi-discrete
  viscous Burgers system.

## Main declarations

- `opInfResidual`, `frobenius_sq_opInfResidual`, `frobenius_sq_opInfResidual_ridge`.
- `SymPair`, `card_symPair`, `symQuadRowApply`, `exists_symQuad_row_equiv`.
- `rowRidgeObj`, `isMinOn_rowRidgeObj_iff_eq_ridgeLeastSquares`, `seqOpInfRowFeat`,
  `seqOpInfEPRowFeat`.
- `fixedQuadSet`, `freeQuadSet`, `card_fixedQuadSet`, `card_freeQuadSet`, `sum_card_freeQuadSet`.
- `assembleSeqOpInfEP`, `assembleSeqOpInfEP_hasSkewSymmetricBlocks`,
  `assembleSeqOpInfEP_isEnergyPreserving`, `assembleSeqOpInfEP_row_residual_eq`.
- `burgers2D_advection_integral_eq_zero`, `burgers2D_semidiscrete_energy_deriv`,
  `burgers2D_semidiscrete_energy_deriv_nonpos`.

## Source correspondence

- `example.tex` (`arXiv:2503.10824`), Section 3: `\eqref{OpInf}`–`\eqref{seqls5}` and
  `\eqref{burg}`–`\eqref{burg2}`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Interval

namespace Papers.arxiv_2503_10824

/-! ### Section 3.1: The OpInf Framework -/

section OpInfFramework

variable {r k m : ℕ}

/-- The `r × m` residual matrix `\hat{c} 1ᵀ + \hat{A}\hat{X} + \hat{H}(\hat{X} ⊗ \hat{X}) +
\hat{B} U - \dot{\hat{X}}` appearing in the quadratic OpInf least-squares objective
`\eqref{OpInf}`. -/
@[expose] def opInfResidual (c : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin r × Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (Xhat : Matrix (Fin r) (Fin m) ℝ) (U : Matrix (Fin k) (Fin m) ℝ)
    (dXhat : Matrix (Fin r) (Fin m) ℝ) : Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun j s ↦
    c j + (A * Xhat) j s + quadApply H (fun i ↦ Xhat i s) j + (B * U) j s - dXhat j s

/-- Definitional unfolding of `opInfResidual`. -/
theorem opInfResidual_def (c : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin r × Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (Xhat : Matrix (Fin r) (Fin m) ℝ) (U : Matrix (Fin k) (Fin m) ℝ)
    (dXhat : Matrix (Fin r) (Fin m) ℝ) :
    opInfResidual c A H B Xhat U dXhat =
      Matrix.of fun j s ↦
        c j + (A * Xhat) j s + quadApply H (fun i ↦ Xhat i s) j + (B * U) j s - dXhat j s :=
  rfl

/-- Entrywise formula for `opInfResidual`. -/
@[simp]
theorem opInfResidual_apply (c : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin r × Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (Xhat : Matrix (Fin r) (Fin m) ℝ) (U : Matrix (Fin k) (Fin m) ℝ)
    (dXhat : Matrix (Fin r) (Fin m) ℝ) (j : Fin r) (s : Fin m) :
    opInfResidual c A H B Xhat U dXhat j s =
      c j + (A * Xhat) j s + quadApply H (fun i ↦ Xhat i s) j + (B * U) j s - dXhat j s :=
  rfl

/-- Exact row-wise Frobenius norm decomposition relating `\eqref{OpInf}` to `\eqref{seqls}`. -/
theorem frobenius_sq_opInfResidual (c : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin r × Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (Xhat : Matrix (Fin r) (Fin m) ℝ) (U : Matrix (Fin k) (Fin m) ℝ)
    (dXhat : Matrix (Fin r) (Fin m) ℝ) :
    ‖opInfResidual c A H B Xhat U dXhat‖ ^ 2 =
      ∑ j : Fin r, ∑ s : Fin m, (opInfResidual c A H B Xhat U dXhat j s) ^ 2 :=
  Matrix.frobenius_norm_sq_eq_sum_sq _

/-- Uniform `L₂`-regularized Frobenius decomposition across the `r` row problems when a common
regularization parameter `lam` is shared across all `r` modes. -/
theorem frobenius_sq_opInfResidual_ridge (lam : ℝ)
    (c : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin r × Fin r) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (Xhat : Matrix (Fin r) (Fin m) ℝ) (U : Matrix (Fin k) (Fin m) ℝ)
    (dXhat : Matrix (Fin r) (Fin m) ℝ) :
    ‖opInfResidual c A H B Xhat U dXhat‖ ^ 2 +
        lam * (‖Matrix.replicateCol (Fin 1) c‖ ^ 2 + ‖A‖ ^ 2 + ‖H‖ ^ 2 + ‖B‖ ^ 2) =
      ∑ j : Fin r,
        ((∑ s : Fin m, (opInfResidual c A H B Xhat U dXhat j s) ^ 2) +
          lam * ((c j) ^ 2 + (∑ i : Fin r, (A j i) ^ 2) +
            (∑ p : Fin r × Fin r, (H j p) ^ 2) + (∑ l : Fin k, (B j l) ^ 2))) := by
  rw [frobenius_sq_opInfResidual,
    Matrix.frobenius_norm_sq_eq_sum_sq (Matrix.replicateCol (Fin 1) c),
    Matrix.frobenius_norm_sq_eq_sum_sq A, Matrix.frobenius_norm_sq_eq_sum_sq H,
    Matrix.frobenius_norm_sq_eq_sum_sq B]
  simp only [Matrix.replicateCol_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_one, one_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]

/-- Index set of unique upper-triangular quadratic monomials `(i, l)` with `i ≤ l` in `Fin r`,
used in the compressed `Seq_OpInf` formulation `\eqref{seqls3}`. -/
abbrev SymPair (r : ℕ) :=
  {p : Fin r × Fin r // p.1 ≤ p.2}

/-- The number of unique quadratic monomials in `SymPair r` equals `r * (r + 1) / 2`. -/
@[simp]
theorem card_symPair (r : ℕ) : Fintype.card (SymPair r) = r * (r + 1) / 2 := by
  let L : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let G : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.2 < p.1
  let S : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
  let D : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hLG : L.card + G.card = r * r := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      not_le_of_gt h2 h1), show L ∪ G = Finset.univ by
      ext p; simp only [L, G, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact le_or_gt p.1 p.2, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hGS : G.card = S.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simpa [G, S] using hp)
      (fun _ _ _ _ hpq ↦ Prod.ext (Prod.mk.inj hpq).2 (Prod.mk.inj hpq).1)
      (fun p hp ↦ ⟨(p.2, p.1), by simpa [G, S] using hp, rfl⟩)
  have hD : D.card = r := by
    simpa [Fintype.card_fin] using (Finset.card_bij (s := D) (t := (Finset.univ : Finset (Fin r)))
      (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p hp q hq hpq ↦ Prod.ext hpq ((Finset.mem_filter.mp hp).2.symm.trans
        (hpq.trans (Finset.mem_filter.mp hq).2)))
      (fun i _ ↦ ⟨(i, i), by simp [D], rfl⟩))
  have hLSD : L.card = S.card + D.card := by
    rw [show L = S ∪ D by
      ext p; simp only [L, S, D, mem_union, mem_filter, mem_univ, true_and]; exact le_iff_lt_or_eq,
      Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h1 h2)]
  have hL : Fintype.card (SymPair r) = L.card := Fintype.card_subtype _
  have h2L : 2 * L.card = r * (r + 1) := by
    calc 2 * L.card = r * r + r := by linarith
      _ = r * (r + 1) := by ring
  omega

/-- Evaluation of a compressed quadratic row `hSym : SymPair r → ℝ` on state `x : Fin r → ℝ`. -/
@[expose] def symQuadRowApply (hSym : SymPair r → ℝ) (x : Fin r → ℝ) : ℝ :=
  ∑ p : SymPair r, hSym p * (x p.1.1 * x p.1.2)

/-- Definitional unfolding of `symQuadRowApply`. -/
theorem symQuadRowApply_def (hSym : SymPair r → ℝ) (x : Fin r → ℝ) :
    symQuadRowApply hSym x = ∑ p : SymPair r, hSym p * (x p.1.1 * x p.1.2) :=
  rfl

/-- Componentwise formula for `symQuadRowApply`. -/
@[simp]
theorem symQuadRowApply_apply (hSym : SymPair r → ℝ) (x : Fin r → ℝ) :
    symQuadRowApply hSym x = ∑ p : SymPair r, hSym p * (x p.1.1 * x p.1.2) :=
  rfl

private lemma full_row_eq_symQuadRowApply (hRow : Fin r × Fin r → ℝ) (x : Fin r → ℝ) :
    (∑ p : Fin r × Fin r, hRow p * (x p.1 * x p.2)) =
      symQuadRowApply (fun p : SymPair r ↦
        if p.1.1 = p.1.2 then hRow p.1 else hRow (p.1.1, p.1.2) + hRow (p.1.2, p.1.1)) x := by
  let L : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let G : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.2 < p.1
  let S : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hsplit : (∑ p : Fin r × Fin r, hRow p * (x p.1 * x p.2)) =
      (∑ p ∈ L, hRow p * (x p.1 * x p.2)) + (∑ p ∈ G, hRow p * (x p.1 * x p.2)) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h2 h1),
      show L ∪ G = Finset.univ by
        ext p; simp only [L, G, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact le_or_gt p.1 p.2]
  have hGS : (∑ p ∈ G, hRow p * (x p.1 * x p.2)) =
      ∑ p ∈ S, hRow (p.2, p.1) * (x p.1 * x p.2) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simpa [G, S] using hp)
      (fun _ _ _ _ hpq ↦ Prod.ext (Prod.mk.inj hpq).2 (Prod.mk.inj hpq).1)
      (fun p hp ↦ ⟨(p.2, p.1), by simpa [G, S] using hp, rfl⟩)
      (fun _ _ ↦ by ring)
  have hSL : (∑ p ∈ L, (if p.1 = p.2 then 0 else hRow (p.2, p.1) * (x p.1 * x p.2))) =
      ∑ p ∈ S, hRow (p.2, p.1) * (x p.1 * x p.2) := by
    simp only [L, S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
    · simp [h1, ne_of_lt h1, le_of_lt h1]
    · simp [h2]
    · simp [not_lt_of_gt h3, not_le_of_gt h3]
  rw [hsplit, hGS, ← hSL, ← Finset.sum_add_distrib, symQuadRowApply_apply,
    Finset.sum_subtype L (p := fun p : Fin r × Fin r ↦ p.1 ≤ p.2) (h := fun p ↦ by simp [L])]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> ring

private lemma symQuadRowApply_eq_full_row (hSym : SymPair r → ℝ) (x : Fin r → ℝ) :
    symQuadRowApply hSym x =
      ∑ p : Fin r × Fin r,
        (if h : p.1 ≤ p.2 then hSym ⟨p, h⟩ else 0) * (x p.1 * x p.2) := by
  let L : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  have hlhs : symQuadRowApply hSym x =
      ∑ p : SymPair r,
        (if h : p.1.1 ≤ p.1.2 then hSym ⟨p.1, h⟩ else 0) * (x p.1.1 * x p.1.2) := by
    rw [symQuadRowApply_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [p.2]
  rw [hlhs,
    ← Finset.sum_subtype L (p := fun p : Fin r × Fin r ↦ p.1 ≤ p.2) (h := fun p ↦ by simp [L])
      (fun p ↦ (if h : p.1 ≤ p.2 then hSym ⟨p, h⟩ else 0) * (x p.1 * x p.2))]
  refine Finset.sum_subset (Finset.subset_univ L) fun p _ hpL ↦ ?_
  have hnot : ¬ (p.1 ≤ p.2) := by simpa [L] using hpL
  simp [hnot]

/-- Exact equivalence of row-wise residuals between unconstrained quadratic rows over
`Fin r × Fin r` (`\eqref{seqls2}`) and compressed symmetric monomial rows over `SymPair r`
(`\eqref{seqls3}`). -/
theorem exists_symQuad_row_equiv (cj : ℝ) (aRow : Fin r → ℝ) (bRow : Fin k → ℝ)
    (Xhat : Matrix (Fin r) (Fin m) ℝ) (U : Matrix (Fin k) (Fin m) ℝ) (dxRow : Fin m → ℝ) :
    (∀ hRow : Fin r × Fin r → ℝ, ∃ hSym : SymPair r → ℝ, ∀ s : Fin m,
      cj + (∑ i : Fin r, aRow i * Xhat i s) +
          (∑ p : Fin r × Fin r, hRow p * (Xhat p.1 s * Xhat p.2 s)) +
          (∑ l : Fin k, bRow l * U l s) - dxRow s =
        cj + (∑ i : Fin r, aRow i * Xhat i s) +
          symQuadRowApply hSym (fun i ↦ Xhat i s) +
          (∑ l : Fin k, bRow l * U l s) - dxRow s) ∧
    (∀ hSym : SymPair r → ℝ, ∃ hRow : Fin r × Fin r → ℝ, ∀ s : Fin m,
      cj + (∑ i : Fin r, aRow i * Xhat i s) +
          symQuadRowApply hSym (fun i ↦ Xhat i s) +
          (∑ l : Fin k, bRow l * U l s) - dxRow s =
        cj + (∑ i : Fin r, aRow i * Xhat i s) +
          (∑ p : Fin r × Fin r, hRow p * (Xhat p.1 s * Xhat p.2 s)) +
          (∑ l : Fin k, bRow l * U l s) - dxRow s) := by
  refine ⟨fun hRow ↦ ?_, fun hSym ↦ ?_⟩
  · refine ⟨fun p : SymPair r ↦
      if p.1.1 = p.1.2 then hRow p.1 else hRow (p.1.1, p.1.2) + hRow (p.1.2, p.1.1), fun s ↦ ?_⟩
    rw [full_row_eq_symQuadRowApply hRow (fun i ↦ Xhat i s)]
  · refine ⟨fun p : Fin r × Fin r ↦ if h : p.1 ≤ p.2 then hSym ⟨p, h⟩ else 0, fun s ↦ ?_⟩
    rw [symQuadRowApply_eq_full_row hSym (fun i ↦ Xhat i s)]

/-- Unscaled row-wise `L₂`-regularized least-squares objective
`∑ s, (∑ q, K 0 q * feat s q - rhs s)² + lam * ∑ q, (K 0 q)²`. -/
@[expose] noncomputable def rowRidgeObj {ι : Type*} [Fintype ι]
    (feat : Fin m → EuclideanSpace ℝ ι) (rhs : Fin m → ℝ) (lam : ℝ)
    (K : Matrix (Fin 1) ι ℝ) : ℝ :=
  (∑ s : Fin m, (∑ q : ι, K 0 q * feat s q - rhs s) ^ 2) + lam * ∑ q : ι, (K 0 q) ^ 2

/-- Definitional unfolding of `rowRidgeObj`. -/
theorem rowRidgeObj_def {ι : Type*} [Fintype ι]
    (feat : Fin m → EuclideanSpace ℝ ι) (rhs : Fin m → ℝ) (lam : ℝ)
    (K : Matrix (Fin 1) ι ℝ) :
    rowRidgeObj feat rhs lam K =
      (∑ s : Fin m, (∑ q : ι, K 0 q * feat s q - rhs s) ^ 2) + lam * ∑ q : ι, (K 0 q) ^ 2 :=
  rfl

/-- Closed-form Ridge characterization for a row least-squares problem (`0 < m`, `0 < lam`) via
`Matrix.ridgeLeastSquares` and
`Matrix.isMinOn_empiricalMatrixRidgeObj_univ_iff_eq_ridgeLeastSquares`. -/
theorem isMinOn_rowRidgeObj_iff_eq_ridgeLeastSquares {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 0 < m) (feat : Fin m → EuclideanSpace ℝ ι) (rhs : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (K : Matrix (Fin 1) ι ℝ) :
    let target : Fin m → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ rhs s)
    IsMinOn (rowRidgeObj feat rhs lam) Set.univ K ↔
      K = Matrix.ridgeLeastSquares feat target (lam / (m : ℝ)) := by
  intro target
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hobj : ∀ K' : Matrix (Fin 1) ι ℝ,
      rowRidgeObj feat rhs lam K' =
        (m : ℝ) * Matrix.empiricalMatrixRidgeObj feat target (lam / (m : ℝ)) K' := by
    intro K'
    rw [rowRidgeObj_def, Matrix.empiricalMatrixRidgeObj_def, Matrix.empiricalMatrixRisk_def,
      Matrix.frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one]
    have hnorm : ∀ s : Fin m,
        ‖target s - K'.toEuclideanLin (feat s)‖ ^ 2 =
          (∑ q : ι, K' 0 q * feat s q - rhs s) ^ 2 := by
      intro s
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      have hcoord : (target s - K'.toEuclideanLin (feat s)) 0 =
          rhs s - ∑ q : ι, K' 0 q * feat s q := by
        simp [target, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hcoord]; ring
    simp_rw [hnorm]
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, ← mul_assoc,
      mul_div_cancel₀ _ hm_pos.ne']
  have hiff_min : IsMinOn (rowRidgeObj feat rhs lam) Set.univ K ↔
      IsMinOn (Matrix.empiricalMatrixRidgeObj feat target (lam / (m : ℝ))) Set.univ K := by
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, hobj]
    exact ⟨fun h K' hK' ↦ le_of_mul_le_mul_left (h K' hK') hm_pos,
      fun h K' hK' ↦ mul_le_mul_of_nonneg_left (h K' hK') hm_pos.le⟩
  rw [hiff_min, Matrix.isMinOn_empiricalMatrixRidgeObj_univ_iff_eq_ridgeLeastSquares _ _
    (div_pos hlam hm_pos)]

/-- Feature vector `d_s = [1, x̂(:, s)ᵀ, (x̂(:, s)²_{sym})ᵀ, u(:, s)ᵀ]ᵀ` for `Seq_OpInf`
(`\eqref{seqls3}`). -/
noncomputable def seqOpInfRowFeat (Xhat : Matrix (Fin r) (Fin m) ℝ)
    (U : Matrix (Fin k) (Fin m) ℝ) (s : Fin m) :
    EuclideanSpace ℝ (Unit ⊕ Fin r ⊕ SymPair r ⊕ Fin k) :=
  (EuclideanSpace.equiv _ ℝ).symm fun q ↦
    match q with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl i) => Xhat i s
    | Sum.inr (Sum.inr (Sum.inl p)) => Xhat p.1.1 s * Xhat p.1.2 s
    | Sum.inr (Sum.inr (Sum.inr l)) => U l s

/-- Componentwise evaluation of `seqOpInfRowFeat`. -/
@[simp]
theorem seqOpInfRowFeat_apply (Xhat : Matrix (Fin r) (Fin m) ℝ)
    (U : Matrix (Fin k) (Fin m) ℝ) (s : Fin m) (q : Unit ⊕ Fin r ⊕ SymPair r ⊕ Fin k) :
    seqOpInfRowFeat Xhat U s q =
      match q with
      | Sum.inl () => 1
      | Sum.inr (Sum.inl i) => Xhat i s
      | Sum.inr (Sum.inr (Sum.inl p)) => Xhat p.1.1 s * Xhat p.1.2 s
      | Sum.inr (Sum.inr (Sum.inr l)) => U l s := by
  rcases q with _ | i | p | l <;> simp [seqOpInfRowFeat]

/-- The feature dimension of `seqOpInfRowFeat` is `1 + r + r * (r + 1) / 2 + k`. -/
theorem card_seqOpInfRowFeat_idx (r k : ℕ) :
    Fintype.card (Unit ⊕ Fin r ⊕ SymPair r ⊕ Fin k) = 1 + r + r * (r + 1) / 2 + k := by
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, card_symPair]
  omega

/-- Exact identification of `rowRidgeObj (seqOpInfRowFeat Xhat U) (dXhat j) lam K` with the `j`-th
`L₂`-regularized `Seq_OpInf` objective (`\eqref{seqls3}`), whose unique minimizer for `0 < m` and
`0 < lam` is `Matrix.ridgeLeastSquares`. -/
theorem rowRidgeObj_seqOpInfRowFeat_eq
    (Xhat : Matrix (Fin r) (Fin m) ℝ) (U : Matrix (Fin k) (Fin m) ℝ)
    (dXhat : Matrix (Fin r) (Fin m) ℝ) (j : Fin r) (lam : ℝ)
    (K : Matrix (Fin 1) (Unit ⊕ Fin r ⊕ SymPair r ⊕ Fin k) ℝ) :
    let cj : ℝ := K 0 (Sum.inl ())
    let aRow : Fin r → ℝ := fun i ↦ K 0 (Sum.inr (Sum.inl i))
    let hSym : SymPair r → ℝ := fun p ↦ K 0 (Sum.inr (Sum.inr (Sum.inl p)))
    let bRow : Fin k → ℝ := fun l ↦ K 0 (Sum.inr (Sum.inr (Sum.inr l)))
    rowRidgeObj (seqOpInfRowFeat Xhat U) (fun s ↦ dXhat j s) lam K =
      (∑ s : Fin m,
        (cj + (∑ i : Fin r, aRow i * Xhat i s) + symQuadRowApply hSym (fun i ↦ Xhat i s) +
          (∑ l : Fin k, bRow l * U l s) - dXhat j s) ^ 2) +
      lam * (cj ^ 2 + (∑ i : Fin r, (aRow i) ^ 2) + (∑ p : SymPair r, (hSym p) ^ 2) +
        (∑ l : Fin k, (bRow l) ^ 2)) := by
  simp only [rowRidgeObj_def, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
    seqOpInfRowFeat_apply, symQuadRowApply_apply]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · ring

end OpInfFramework

/-! ### Section 3.2: Sequential Operator Inference `Seq_OpInf_EP` -/

section SeqOpInfEP

variable {r k m : ℕ}

/-- Fixed quadratic entries `f_j = {(i, l) : l < j}` at stage `j : Fin r` in `Seq_OpInf_EP`,
determined by skew-symmetry from earlier stages `0, ..., j - 1`. -/
@[expose] def fixedQuadSet (r : ℕ) (j : Fin r) : Finset (Fin r × Fin r) :=
  Finset.univ.filter fun p ↦ p.2 < j

/-- Definitional unfolding of `fixedQuadSet`. -/
theorem fixedQuadSet_def (r : ℕ) (j : Fin r) :
    fixedQuadSet r j = Finset.univ.filter fun p ↦ p.2 < j :=
  rfl

/-- Free quadratic entries `d_j = {(i, l) : j < l}` inferred at stage `j : Fin r` in
`Seq_OpInf_EP` (with sub-matrix diagonals `l = j` identically zero). -/
@[expose] def freeQuadSet (r : ℕ) (j : Fin r) : Finset (Fin r × Fin r) :=
  Finset.univ.filter fun p ↦ j < p.2

/-- Definitional unfolding of `freeQuadSet`. -/
theorem freeQuadSet_def (r : ℕ) (j : Fin r) :
    freeQuadSet r j = Finset.univ.filter fun p ↦ j < p.2 :=
  rfl

private lemma card_fin_lt (r : ℕ) (j : Fin r) :
    (Finset.univ.filter fun l : Fin r ↦ l < j).card = j.val := by
  rw [← Finset.card_range j.val]
  refine Finset.card_bij (fun l _ ↦ l.val)
    (fun _ hl ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
    (fun _ _ _ _ hab ↦ Fin.ext hab)
    (fun n hn ↦ ?_)
  have hnj : n < j.val := Finset.mem_range.mp hn
  refine ⟨⟨n, lt_trans hnj j.isLt⟩, ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hnj

/-- The number of fixed quadratic entries `(fixedQuadSet r j).card` at stage `j` equals `j.val * r`
(matching `(j - 1)r` in 1-indexed notation). -/
@[simp]
theorem card_fixedQuadSet (r : ℕ) (j : Fin r) : (fixedQuadSet r j).card = j.val * r := by
  have hprod : fixedQuadSet r j = Finset.univ ×ˢ (Finset.univ.filter fun l : Fin r ↦ l < j) := by
    ext p; simp [fixedQuadSet]
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, card_fin_lt r j, Nat.mul_comm]

/-- The number of free quadratic entries `(freeQuadSet r j).card` at stage `j` equals
`(r - 1 - j.val) * r` (matching `r² - jr` in 1-indexed notation). -/
@[simp]
theorem card_freeQuadSet (r : ℕ) (j : Fin r) : (freeQuadSet r j).card = (r - 1 - j.val) * r := by
  have hprod : freeQuadSet r j = Finset.univ ×ˢ (Finset.univ.filter fun l : Fin r ↦ j < l) := by
    ext p; simp [freeQuadSet]
  let L : Finset (Fin r) := Finset.univ.filter fun l ↦ l < j
  let G : Finset (Fin r) := Finset.univ.filter fun l ↦ j < l
  have hpart : L.card + 1 + G.card = r := by
    have hunion : (L ∪ {j}) ∪ G = Finset.univ := by
      ext l; simp only [L, G, mem_union, mem_filter, mem_univ, mem_singleton, true_and, iff_true]
      rcases lt_trichotomy l j with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    have hdisj1 : Disjoint L {j} := Finset.disjoint_singleton_right.mpr (by simp [L])
    have hdisj2 : Disjoint (L ∪ {j}) G := by
      rw [Finset.disjoint_left]; intro l hl hG
      simp only [L, G, mem_union, mem_filter, mem_univ, mem_singleton, true_and] at hl hG
      rcases hl with h1 | rfl
      · exact lt_asymm h1 hG
      · exact lt_irrefl _ hG
    calc L.card + 1 + G.card
        = ((L ∪ {j}) ∪ G).card := by
            rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
              Finset.card_singleton]
      _ = (Finset.univ : Finset (Fin r)).card := by rw [hunion]
      _ = r := by simp
  have hL : L.card = j.val := card_fin_lt r j
  have hG : G.card = r - 1 - j.val := by omega
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, hG, Nat.mul_comm]

private lemma two_mul_sum_fin_val (r : ℕ) : 2 * ∑ j : Fin r, j.val = r * (r - 1) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢; linarith

/-- Total number of free quadratic entries inferred across all `r` stages in `Seq_OpInf_EP`
equals `r * (r * (r - 1) / 2)` (matching `r²(r - 1)/2`). -/
theorem sum_card_freeQuadSet (r : ℕ) :
    ∑ j : Fin r, (freeQuadSet r j).card = r * (r * (r - 1) / 2) := by
  simp_rw [card_freeQuadSet]
  rw [← Finset.sum_mul]
  have hrev : (∑ j : Fin r, (r - 1 - j.val)) = ∑ j : Fin r, j.val := by
    refine Finset.sum_bij (fun j _ ↦ (⟨r - 1 - j.val, by omega⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (by have := congr_arg Fin.val hab; dsimp at this; omega))
      (fun y _ ↦ ⟨⟨r - 1 - y.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  rw [hrev]
  have h2 := two_mul_sum_fin_val r
  have hdiv : ∑ j : Fin r, j.val = r * (r - 1) / 2 := by omega
  rw [hdiv, Nat.mul_comm]

/-- Assembles the full quadratic operator `Ĥ : Matrix (Fin r) (Fin r × Fin r) ℝ` from the
sequential free stage solutions `freeH j : {p : Fin r × Fin r // j < p.2} → ℝ` by enforcing
sub-matrix skew-symmetry `Ĥ j (i, l) = -Ĥ l (i, j)` for `l < j` and `Ĥ j (i, j) = 0`. -/
@[expose] def assembleSeqOpInfEP {r : ℕ}
    (freeH : (j : Fin r) → {p : Fin r × Fin r // j < p.2} → ℝ) :
    Matrix (Fin r) (Fin r × Fin r) ℝ :=
  Matrix.of fun j p ↦
    if hjl : j < p.2 then freeH j ⟨p, hjl⟩
    else if hlj : p.2 < j then -freeH p.2 ⟨(p.1, j), hlj⟩
    else 0

/-- Definitional unfolding of `assembleSeqOpInfEP`. -/
theorem assembleSeqOpInfEP_def {r : ℕ}
    (freeH : (j : Fin r) → {p : Fin r × Fin r // j < p.2} → ℝ) :
    assembleSeqOpInfEP freeH =
      Matrix.of fun j p ↦
        if hjl : j < p.2 then freeH j ⟨p, hjl⟩
        else if hlj : p.2 < j then -freeH p.2 ⟨(p.1, j), hlj⟩
        else 0 :=
  rfl

/-- Every quadratic operator `assembleSeqOpInfEP freeH` produced by `Seq_OpInf_EP` automatically
satisfies sub-matrix skew-symmetry `HasSkewSymmetricBlocks` (`\eqref{skew1}`). -/
theorem assembleSeqOpInfEP_hasSkewSymmetricBlocks {r : ℕ}
    (freeH : (j : Fin r) → {p : Fin r × Fin r // j < p.2} → ℝ) :
    HasSkewSymmetricBlocks (assembleSeqOpInfEP freeH) := by
  rw [hasSkewSymmetricBlocks_iff]
  intro i j l
  dsimp [assembleSeqOpInfEP]
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · simp [hjl, not_lt_of_gt hjl]
  · simp
  · simp [hlj, not_lt_of_gt hlj]

/-- Every quadratic operator `assembleSeqOpInfEP freeH` produced by `Seq_OpInf_EP` is
identically energy-preserving (`IsEnergyPreserving`, `\eqref{energy_pres}`). -/
theorem assembleSeqOpInfEP_isEnergyPreserving {r : ℕ}
    (freeH : (j : Fin r) → {p : Fin r × Fin r // j < p.2} → ℝ) :
    IsEnergyPreserving (assembleSeqOpInfEP freeH) := by
  have : NeZero (6 : ℝ) := ⟨by norm_num⟩
  exact (assembleSeqOpInfEP_hasSkewSymmetricBlocks freeH).isEnergyPreserving

/-- Stage-wise residual equivalence (`\eqref{seqls4}`–`\eqref{seqls5}`): at every stage `j : Fin r`
and sample `s : Fin m`, the `(j, s)` residual of `assembleSeqOpInfEP freeH` equals the linear
residual in the free entries `freeH j` over `freeQuadSet r j` against the adjusted right-hand side
obtained by subtracting the fixed skew-symmetric contributions over `fixedQuadSet r j`. -/
theorem assembleSeqOpInfEP_row_residual_eq
    (c : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (freeH : (j : Fin r) → {p : Fin r × Fin r // j < p.2} → ℝ)
    (B : Matrix (Fin r) (Fin k) ℝ)
    (Xhat : Matrix (Fin r) (Fin m) ℝ) (U : Matrix (Fin k) (Fin m) ℝ)
    (dXhat : Matrix (Fin r) (Fin m) ℝ) (j : Fin r) (s : Fin m) :
    opInfResidual c A (assembleSeqOpInfEP freeH) B Xhat U dXhat j s =
      c j + (A * Xhat) j s +
        (∑ p ∈ (freeQuadSet r j).attach,
          freeH j ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ * (Xhat p.1.1 s * Xhat p.1.2 s)) +
        (B * U) j s -
        (dXhat j s -
          ∑ p ∈ (fixedQuadSet r j).attach,
            (-freeH p.1.2 ⟨(p.1.1, j), (Finset.mem_filter.mp p.2).2⟩) *
              (Xhat p.1.1 s * Xhat p.1.2 s)) := by
  rw [opInfResidual_apply, quadApply_apply]
  have hquad_prod :
      (∑ i : Fin r, ∑ l : Fin r,
        assembleSeqOpInfEP freeH j (i, l) * (Xhat i s * Xhat l s)) =
      ∑ p : Fin r × Fin r, assembleSeqOpInfEP freeH j p * (Xhat p.1 s * Xhat p.2 s) := by
    rw [Fintype.sum_prod_type]
  let D : Finset (Fin r × Fin r) := Finset.univ.filter fun p ↦ p.2 = j
  have hunion : (freeQuadSet r j ∪ fixedQuadSet r j) ∪ D = Finset.univ := by
    ext p
    simp only [freeQuadSet, fixedQuadSet, D, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy j p.2 with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2.symm
    · exact Or.inl (Or.inr h3)
  have hdisj1 : Disjoint (freeQuadSet r j) (fixedQuadSet r j) := by
    dsimp [freeQuadSet, fixedQuadSet]
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (freeQuadSet r j ∪ fixedQuadSet r j) D := by
    rw [Finset.disjoint_left]; intro p hp hD
    simp only [freeQuadSet, fixedQuadSet, D, mem_union, mem_filter, mem_univ, true_and] at hp hD
    rcases hp with h1 | h2
    · rw [hD] at h1; exact lt_irrefl _ h1
    · rw [hD] at h2; exact lt_irrefl _ h2
  have hsplit :
      (∑ p : Fin r × Fin r, assembleSeqOpInfEP freeH j p * (Xhat p.1 s * Xhat p.2 s)) =
        (∑ p ∈ freeQuadSet r j, assembleSeqOpInfEP freeH j p * (Xhat p.1 s * Xhat p.2 s)) +
        (∑ p ∈ fixedQuadSet r j, assembleSeqOpInfEP freeH j p * (Xhat p.1 s * Xhat p.2 s)) +
        (∑ p ∈ D, assembleSeqOpInfEP freeH j p * (Xhat p.1 s * Xhat p.2 s)) := by
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hD_zero :
      (∑ p ∈ D, assembleSeqOpInfEP freeH j p * (Xhat p.1 s * Xhat p.2 s)) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by simp [assembleSeqOpInfEP, (Finset.mem_filter.mp hp).2]
  have hfree_eq :
      (∑ p ∈ freeQuadSet r j, assembleSeqOpInfEP freeH j p * (Xhat p.1 s * Xhat p.2 s)) =
        ∑ p ∈ (freeQuadSet r j).attach,
          freeH j ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ * (Xhat p.1.1 s * Xhat p.1.2 s) := by
    rw [← Finset.sum_attach (freeQuadSet r j)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [assembleSeqOpInfEP, (Finset.mem_filter.mp p.2).2]
  have hfixed_eq :
      (∑ p ∈ fixedQuadSet r j, assembleSeqOpInfEP freeH j p * (Xhat p.1 s * Xhat p.2 s)) =
        ∑ p ∈ (fixedQuadSet r j).attach,
          (-freeH p.1.2 ⟨(p.1.1, j), (Finset.mem_filter.mp p.2).2⟩) *
            (Xhat p.1.1 s * Xhat p.1.2 s) := by
    rw [← Finset.sum_attach (fixedQuadSet r j)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hlj : p.1.2 < j := (Finset.mem_filter.mp p.2).2
    simp [assembleSeqOpInfEP, hlj, not_lt_of_gt hlj]
  rw [hquad_prod, hsplit, hD_zero, add_zero, hfree_eq, hfixed_eq]
  ring

/-- Stage-`j` feature vector `d_{j, s}` in `Seq_OpInf_EP` (`\eqref{seqls5}`), with dimension
`1 + r + (r - 1 - j.val) * r + k`. -/
noncomputable def seqOpInfEPRowFeat (j : Fin r) (Xhat : Matrix (Fin r) (Fin m) ℝ)
    (U : Matrix (Fin k) (Fin m) ℝ) (s : Fin m) :
    EuclideanSpace ℝ (Unit ⊕ Fin r ⊕ {p : Fin r × Fin r // j < p.2} ⊕ Fin k) :=
  (EuclideanSpace.equiv _ ℝ).symm fun q ↦
    match q with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl i) => Xhat i s
    | Sum.inr (Sum.inr (Sum.inl p)) => Xhat p.1.1 s * Xhat p.1.2 s
    | Sum.inr (Sum.inr (Sum.inr l)) => U l s

/-- Componentwise evaluation of `seqOpInfEPRowFeat`. -/
@[simp]
theorem seqOpInfEPRowFeat_apply (j : Fin r) (Xhat : Matrix (Fin r) (Fin m) ℝ)
    (U : Matrix (Fin k) (Fin m) ℝ) (s : Fin m)
    (q : Unit ⊕ Fin r ⊕ {p : Fin r × Fin r // j < p.2} ⊕ Fin k) :
    seqOpInfEPRowFeat j Xhat U s q =
      match q with
      | Sum.inl () => 1
      | Sum.inr (Sum.inl i) => Xhat i s
      | Sum.inr (Sum.inr (Sum.inl p)) => Xhat p.1.1 s * Xhat p.1.2 s
      | Sum.inr (Sum.inr (Sum.inr l)) => U l s := by
  rcases q with _ | i | p | l <;> simp [seqOpInfEPRowFeat]

/-- The stage-`j` feature dimension of `seqOpInfEPRowFeat` is `1 + r + (r - 1 - j.val) * r + k`. -/
theorem card_seqOpInfEPRowFeat_idx (r k : ℕ) (j : Fin r) :
    Fintype.card (Unit ⊕ Fin r ⊕ {p : Fin r × Fin r // j < p.2} ⊕ Fin k) =
      1 + r + (r - 1 - j.val) * r + k := by
  have hcard : Fintype.card {p : Fin r × Fin r // j < p.2} = (r - 1 - j.val) * r := by
    rw [Fintype.card_subtype]
    exact card_freeQuadSet r j
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hcard]
  omega

/-- Exact identification of `rowRidgeObj (seqOpInfEPRowFeat j Xhat U) rhs lam K` with the
stage-`j` `L₂`-regularized `Seq_OpInf_EP` objective (`\eqref{seqls4}`–`\eqref{seqls5}`), whose
unique closed-form minimizer for `0 < m` and `0 < lam` is `Matrix.ridgeLeastSquares`. -/
theorem rowRidgeObj_seqOpInfEPRowFeat_eq
    (j : Fin r) (Xhat : Matrix (Fin r) (Fin m) ℝ) (U : Matrix (Fin k) (Fin m) ℝ)
    (rhs : Fin m → ℝ) (lam : ℝ)
    (K : Matrix (Fin 1) (Unit ⊕ Fin r ⊕ {p : Fin r × Fin r // j < p.2} ⊕ Fin k) ℝ) :
    let cj : ℝ := K 0 (Sum.inl ())
    let aRow : Fin r → ℝ := fun i ↦ K 0 (Sum.inr (Sum.inl i))
    let hFree : {p : Fin r × Fin r // j < p.2} → ℝ := fun p ↦ K 0 (Sum.inr (Sum.inr (Sum.inl p)))
    let bRow : Fin k → ℝ := fun l ↦ K 0 (Sum.inr (Sum.inr (Sum.inr l)))
    rowRidgeObj (seqOpInfEPRowFeat j Xhat U) rhs lam K =
      (∑ s : Fin m,
        (cj + (∑ i : Fin r, aRow i * Xhat i s) +
          (∑ p : {p : Fin r × Fin r // j < p.2}, hFree p * (Xhat p.1.1 s * Xhat p.1.2 s)) +
          (∑ l : Fin k, bRow l * U l s) - rhs s) ^ 2) +
      lam * (cj ^ 2 + (∑ i : Fin r, (aRow i) ^ 2) +
        (∑ p : {p : Fin r × Fin r // j < p.2}, (hFree p) ^ 2) +
        (∑ l : Fin k, (bRow l) ^ 2)) := by
  simp only [rowRidgeObj_def, Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit,
    seqOpInfEPRowFeat_apply]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · ring

end SeqOpInfEP

/-! ### Section 3.3: Analytical Energy Preservation & Dissipation for 2D Burgers' Equation -/

section Burgers2D

/-- Continuous periodic 2D Burgers' advection energy identity (`\eqref{integral}`):
`∫₀¹ ∫₀¹ u(x, y)² (∂ₓu(x, y) + ∂ᵧu(x, y)) dx dy = 0` for any `C¹` function `u` that is
1-periodic in both `x` and `y`. -/
theorem burgers2D_advection_integral_eq_zero
    (u : ℝ × ℝ → ℝ) (ux uy : ℝ → ℝ → ℝ)
    (hu : Continuous u)
    (hux_cont : Continuous fun p : ℝ × ℝ ↦ ux p.1 p.2)
    (huy_cont : Continuous fun p : ℝ × ℝ ↦ uy p.1 p.2)
    (hux : ∀ x y : ℝ, HasDerivAt (fun s ↦ u (s, y)) (ux x y) x)
    (huy : ∀ x y : ℝ, HasDerivAt (fun t ↦ u (x, t)) (uy x y) y)
    (hper_x : ∀ y : ℝ, u (1, y) = u (0, y))
    (hper_y : ∀ x : ℝ, u (x, 1) = u (x, 0)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, u (x, y) ^ 2 * (ux x y + uy x y)) = 0 := by
  have hint_x : ∀ y : ℝ, (∫ x in (0 : ℝ)..1, u (x, y) ^ 2 * ux x y) = 0 := by
    intro y
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ (1 / 3 : ℝ) * u (s, y) ^ 3) (u (x, y) ^ 2 * ux x y) x := fun x _ ↦ by
      convert ((hux x y).pow 3).const_smul (1 / 3 : ℝ) using 1; ring
    have hcont : Continuous (fun s ↦ u (s, y) ^ 2 * ux s y) :=
      ((hu.comp (continuous_id.prodMk continuous_const)).pow 2).mul
        (hux_cont.comp (continuous_id.prodMk continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1),
      hper_x y, sub_self]
  have hint_y : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, u (x, y) ^ 2 * uy x y) = 0 := by
    intro x
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ (1 / 3 : ℝ) * u (x, t) ^ 3) (u (x, y) ^ 2 * uy x y) y := fun y _ ↦ by
      convert ((huy x y).pow 3).const_smul (1 / 3 : ℝ) using 1; ring
    have hcont : Continuous (fun t ↦ u (x, t) ^ 2 * uy x t) :=
      ((hu.comp (continuous_const.prodMk continuous_id)).pow 2).mul
        (huy_cont.comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1),
      hper_y x, sub_self]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, u (x, y) ^ 2 * (ux x y + uy x y)) =
        ∫ y in (0 : ℝ)..1, u (x, y) ^ 2 * ux x y := by
    intro x
    have hu_t : Continuous (fun t ↦ u (x, t)) := hu.comp (continuous_const.prodMk continuous_id)
    have h1 : IntervalIntegrable (fun t ↦ u (x, t) ^ 2 * ux x t) volume 0 1 :=
      ((hu_t.pow 2).mul (hux_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
        0 1
    have h2 : IntervalIntegrable (fun t ↦ u (x, t) ^ 2 * uy x t) volume 0 1 :=
      ((hu_t.pow 2).mul (huy_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
        0 1
    rw [show (fun y ↦ u (x, y) ^ 2 * (ux x y + uy x y)) =
        fun y ↦ u (x, y) ^ 2 * ux x y + u (x, y) ^ 2 * uy x y by ext y; ring,
      intervalIntegral.integral_add h1 h2, hint_y x, add_zero]
  simp_rw [hinner, intervalIntegral.integral_of_le zero_le_one]
  have hint_prod :
      Integrable (Function.uncurry fun x y ↦ u (x, y) ^ 2 * ux x y)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (((hu.pow 2).mul hux_cont).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  simp_rw [← intervalIntegral.integral_of_le zero_le_one, hint_x, intervalIntegral.integral_zero]

/-- Semi-discrete kinetic energy balance (`\eqref{burg2}`): along any differentiable trajectory
`x(t)` of `ẋ = A_v x + H_a (x ⊗ x)` with energy-preserving quadratic operator `H_a`, the rate of
change of kinetic energy `(1 / 2) ∑ j, x_j(t)²` equals `x(t)ᵀ A_v x(t)`. -/
theorem burgers2D_semidiscrete_energy_deriv {n : ℕ}
    (A_v : Matrix (Fin n) (Fin n) ℝ) (H_a : Matrix (Fin n) (Fin n × Fin n) ℝ)
    (hHa : IsEnergyPreserving H_a)
    (x : ℝ → Fin n → ℝ) (t : ℝ)
    (hx : ∀ j : Fin n, DifferentiableAt ℝ (fun s ↦ x s j) t)
    (hode : ∀ j : Fin n, deriv (fun s ↦ x s j) t = (A_v *ᵥ x t) j + quadApply H_a (x t) j) :
    deriv (fun s ↦ (1 / 2 : ℝ) * ∑ j : Fin n, (x s j) ^ 2) t =
      ∑ j : Fin n, x t j * (A_v *ᵥ x t) j := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s ↦ (x s j) ^ 2) (2 * x t j * deriv (fun s ↦ x s j) t) t := fun j _ ↦ by
    convert (hx j).hasDerivAt.pow 2 using 1; ring
  have henergy : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∑ j : Fin n, (x s j) ^ 2)
      ((1 / 2 : ℝ) * ∑ j : Fin n, 2 * x t j * deriv (fun s ↦ x s j) t) t := by
    convert (HasDerivAt.fun_sum hterm).const_smul (1 / 2 : ℝ) using 1
  rw [henergy.deriv]
  calc (1 / 2 : ℝ) * ∑ j : Fin n, 2 * x t j * deriv (fun s ↦ x s j) t
      = ∑ j : Fin n, x t j * deriv (fun s ↦ x s j) t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin n, x t j * (A_v *ᵥ x t) j) + (∑ j : Fin n, x t j * quadApply H_a (x t) j) := by
        simp_rw [hode, mul_add, Finset.sum_add_distrib]
    _ = ∑ j : Fin n, x t j * (A_v *ᵥ x t) j := by
        rw [(isEnergyPreserving_def H_a).mp hHa (x t), add_zero]

/-- Kinetic energy dissipation for the semi-discrete viscous Burgers system (`\eqref{burg2}`):
when `A_v` is dissipative (`vᵀ A_v v ≤ 0` for all `v`) and `H_a` is energy-preserving, kinetic
energy is non-increasing along every solution (`d/dt ((1/2) ‖x(t)‖₂²) ≤ 0`). -/
theorem burgers2D_semidiscrete_energy_deriv_nonpos {n : ℕ}
    (A_v : Matrix (Fin n) (Fin n) ℝ) (H_a : Matrix (Fin n) (Fin n × Fin n) ℝ)
    (hAv : ∀ v : Fin n → ℝ, ∑ j : Fin n, v j * (A_v *ᵥ v) j ≤ 0)
    (hHa : IsEnergyPreserving H_a)
    (x : ℝ → Fin n → ℝ) (t : ℝ)
    (hx : ∀ j : Fin n, DifferentiableAt ℝ (fun s ↦ x s j) t)
    (hode : ∀ j : Fin n, deriv (fun s ↦ x s j) t = (A_v *ᵥ x t) j + quadApply H_a (x t) j) :
    deriv (fun s ↦ (1 / 2 : ℝ) * ∑ j : Fin n, (x s j) ^ 2) t ≤ 0 := by
  rw [burgers2D_semidiscrete_energy_deriv A_v H_a hHa x t hx hode]
  exact hAv (x t)

end Burgers2D

end Papers.arxiv_2503_10824
