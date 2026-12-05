module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.ComplexRoot
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.FejerRiesz
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.GStability
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2503_19036.MultistepStability.AdamsBashforth

import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import PaperLib.LinearAlgebra.Matrix.CompanionRegular
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Linear Stability, Amplification Matrix, Jordan Normal Form, and Modal Decoupling

Formalization of the scalar and semidiscrete vector linear multistep recurrences, companion
amplification matrix $M(\xi)$, explicit eigenvectors, Jordan normal form $W(Z + P)W^{-1}$,
equivalence of power boundedness with the Dahlquist root condition, root-locus boundary curve,
and unitary modal decoupling from Section 5 of *Observations on Recurrent Loss in the Neural Network
Model of a Partial Differential Equation: the Advection-Diffusion Equation* (`arXiv:2503.19036`)
under standard Lean axioms.

## Main declarations

- `multistepLinearSeq`, `multistepStateVec`, `multistepAmpMatrix`,
  `multistepStateVec_succ_eq_mulVec`, `multistepStateVec_add_eq_pow_mulVec`.
- `charpoly_multistepAmpMatrix`, `charpoly_multistepAmpMatrix_natDegree_and_card_roots`,
  `det_sub_scalar_multistepAmpMatrix`, `ampEigenvector`,
  `multistepAmpMatrix_mulVec_ampEigenvector_eq_iff`,
  `finrank_ker_multistepAmpMatrix_sub_eq_one`, `exists_jordan_decomposition_multistepAmpMatrix`,
  `exists_jordan_decomposition_diagonalizable_witness`,
  `forall_jordan_decomposition_ab2_zero_eq_zero`.
- `multistepStabilityRegion`, `mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition`,
  `mem_multistepStabilityRegion_iff_forall_seq_bounded`, `stabilityBoundaryCurve`,
  `paperLiteralBoundaryCurve`, `eval_charpoly_exp_I_mul_eq_zero_iff`.
- `multistepVectorSeq`, `multistepVectorSeq_unitary_modal_decoupling`,
  `multistepVectorSeq_bounded_iff_forall_mem_stabilityRegion`.

## Source correspondence

- Section 5 (`arXiv:2503.19036`): scalar test ODE recurrence, companion amplification matrix $M$,
  characteristic polynomial, explicit eigenvectors, Jordan form $W(Z + P)W^{-1}$, power boundedness
  vs. Dahlquist root condition, root-locus boundary curve, and unitary modal decoupling.

## Formalization Notes

- **Section 5 (`arXiv:2503.19036`, line 240)**: lists $s + 1$ root symbols for the degree-$s$
  characteristic polynomial (`charpoly_multistepAmpMatrix_natDegree_and_card_roots`).
- **Section 5 (`arXiv:2503.19036`, line 245)**: claims `\|P\| = 1`, whereas diagonalizable $M$
  forces $P = 0$ in every Jordan-type decomposition
  (`exists_jordan_decomposition_diagonalizable_witness`,
  `forall_jordan_decomposition_ab2_zero_eq_zero`).
- **Section 5 (`arXiv:2503.19036`, line 251)**: writes `-i(s - 1 - l)\theta` in the denominator
  exponent instead of `+i(s - 1 - l)\theta` (counterexample in `AB23Stability`).
-/

@[expose] public section

namespace Papers.arxiv_2503_19036

open Polynomial
open scoped Matrix Matrix.Norms.Operator

section LinearStability

/-- Scalar test-ODE multistep recurrence sequence for $\mu'(t) = z \mu(t)$ with step size $h_t$,
coefficients $\alpha$, and starting values $\mu_0(0), \dots, \mu_0(s - 1)$. -/
def multistepLinearSeq (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ) (z : ℂ) (μ₀ : Fin s → ℂ) :
    ℕ → ℂ
  | n =>
    if hn : n < s then μ₀ ⟨n, hn⟩
    else if _hs : 0 < s then
      multistepLinearSeq s α h_t z μ₀ (n - 1) +
        (h_t : ℂ) * ∑ l : Fin s,
          (α l : ℂ) * z * multistepLinearSeq s α h_t z μ₀ (n - 1 - l.1)
    else 0
termination_by n => n
decreasing_by all_goals omega

/-- Definitional unfolding of `multistepLinearSeq`. -/
theorem multistepLinearSeq_def (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ) (z : ℂ) (μ₀ : Fin s → ℂ)
    (n : ℕ) :
    multistepLinearSeq s α h_t z μ₀ n =
      if hn : n < s then μ₀ ⟨n, hn⟩
      else if _hs : 0 < s then
        multistepLinearSeq s α h_t z μ₀ (n - 1) +
          (h_t : ℂ) * ∑ l : Fin s,
            (α l : ℂ) * z * multistepLinearSeq s α h_t z μ₀ (n - 1 - l.1)
      else 0 := by rw [multistepLinearSeq]

/-- Initial values of `multistepLinearSeq` for $n < s$. -/
@[simp, grind =]
theorem multistepLinearSeq_lt {s : ℕ} (α : Fin s → ℝ) (h_t : ℝ) (z : ℂ) (μ₀ : Fin s → ℂ)
    {n : ℕ} (hn : n < s) : multistepLinearSeq s α h_t z μ₀ n = μ₀ ⟨n, hn⟩ := by
  rw [multistepLinearSeq_def]; split_ifs; rfl

/-- Recurrence relation satisfied by `multistepLinearSeq` for $m \ge s - 1$ ($1 \le s$). -/
theorem multistepLinearSeq_succ_of_le {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (h_t : ℝ) (z : ℂ)
    (μ₀ : Fin s → ℂ) {m : ℕ} (hm : s - 1 ≤ m) :
    multistepLinearSeq s α h_t z μ₀ (m + 1) =
      multistepLinearSeq s α h_t z μ₀ m +
        (h_t : ℂ) * ∑ l : Fin s,
          (α l : ℂ) * z * multistepLinearSeq s α h_t z μ₀ (m - l.1) := by
  rw [multistepLinearSeq_def]; split_ifs with h1 h2
  · omega
  · rfl
  · omega

/-- `multistepLinearSeq` depends on $h_t$ and $z$ solely through the product $\xi = h_t z$. -/
theorem multistepLinearSeq_eq_of_mul_eq (s : ℕ) (α : Fin s → ℝ) {h₁ h₂ : ℝ} {z₁ z₂ : ℂ}
    (hξ : (h₁ : ℂ) * z₁ = (h₂ : ℂ) * z₂) (μ₀ : Fin s → ℂ) (n : ℕ) :
    multistepLinearSeq s α h₁ z₁ μ₀ n = multistepLinearSeq s α h₂ z₂ μ₀ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    conv_lhs => rw [multistepLinearSeq_def]
    conv_rhs => rw [multistepLinearSeq_def]
    split_ifs with hn hs
    · rfl
    · simp only [Finset.mul_sum]; rw [ih (n - 1) (by omega)]; congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ih (n - 1 - l.1) (by omega)]
      linear_combination ((α l : ℂ) * multistepLinearSeq s α h₂ z₂ μ₀ (n - 1 - l.1)) * hξ
    · rfl

/-- Reverse-ordered $s$-step state history vector $[\mu(m), \dots, \mu(m - (s-1))]^{\mathsf{T}}$. -/
def multistepStateVec (s : ℕ) (μ : ℕ → ℂ) (m : ℕ) : Fin s → ℂ := fun r ↦ μ (m - r.1)

/-- Definitional unfolding of `multistepStateVec`. -/
theorem multistepStateVec_def (s : ℕ) (μ : ℕ → ℂ) (m : ℕ) :
    multistepStateVec s μ m = fun r ↦ μ (m - r.1) := rfl

/-- Componentwise evaluation of `multistepStateVec`. -/
@[simp, grind =]
theorem multistepStateVec_apply (s : ℕ) (μ : ℕ → ℂ) (m : ℕ) (r : Fin s) :
    multistepStateVec s μ m r = μ (m - r.1) := rfl

/-- Companion amplification matrix $M(\xi) \in \mathbb{C}^{s \times s}$. -/
def multistepAmpMatrix (s : ℕ) (α : Fin s → ℝ) (ξ : ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 else 0) + (α j : ℂ) * ξ
    else if j.1 + 1 = i.1 then 1 else 0

/-- Definitional unfolding of `multistepAmpMatrix`. -/
theorem multistepAmpMatrix_def (s : ℕ) (α : Fin s → ℝ) (ξ : ℂ) :
    multistepAmpMatrix s α ξ = Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then 1 else 0) + (α j : ℂ) * ξ
      else if j.1 + 1 = i.1 then 1 else 0 := rfl

/-- Entrywise evaluation of `multistepAmpMatrix`. -/
@[simp, grind =]
theorem multistepAmpMatrix_apply (s : ℕ) (α : Fin s → ℝ) (ξ : ℂ) (i j : Fin s) :
    multistepAmpMatrix s α ξ i j =
      if i.1 = 0 then (if j.1 = 0 then 1 else 0) + (α j : ℂ) * ξ
      else if j.1 + 1 = i.1 then 1 else 0 := rfl

/-- One-step state-vector transition along `multistepAmpMatrix` for $m \ge s - 1$. -/
theorem multistepStateVec_succ_eq_mulVec {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (h_t : ℝ)
    (z : ℂ) (μ₀ : Fin s → ℂ) {m : ℕ} (hm : s - 1 ≤ m) :
    multistepStateVec s (multistepLinearSeq s α h_t z μ₀) (m + 1) =
      multistepAmpMatrix s α ((h_t : ℂ) * z) *ᵥ
        multistepStateVec s (multistepLinearSeq s α h_t z μ₀) m := by
  ext i; rw [multistepStateVec_apply, Matrix.mulVec, dotProduct]
  simp only [multistepAmpMatrix_apply, multistepStateVec_apply]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte, Nat.sub_zero]
    rw [multistepLinearSeq_succ_of_le hs α h_t z μ₀ hm]; simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single ⟨0, hs⟩]
      · simp
      · intro j _ hj; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [hi, ↓reduceIte]
    have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi
    rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · simp only [show (i.1 - 1) + 1 = i.1 by omega, ↓reduceIte, one_mul]; congr 1; omega
    · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Multi-step power evolution formula: for $1 \le s$ and all $l \in \mathbb{N}$,
$\tilde{\boldsymbol{\mu}}((s + l)h_t) = M(h_t z)^{l+1} \tilde{\boldsymbol{\mu}}((s-1)h_t)$. -/
theorem multistepStateVec_add_eq_pow_mulVec {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (h_t : ℝ)
    (z : ℂ) (μ₀ : Fin s → ℂ) (l : ℕ) :
    multistepStateVec s (multistepLinearSeq s α h_t z μ₀) (s + l) =
      (multistepAmpMatrix s α ((h_t : ℂ) * z)) ^ (l + 1) *ᵥ
        multistepStateVec s (multistepLinearSeq s α h_t z μ₀) (s - 1) := by
  induction l with
  | zero =>
    rw [show s + 0 = (s - 1) + 1 by omega, zero_add, pow_one]
    exact multistepStateVec_succ_eq_mulVec hs α h_t z μ₀ le_rfl
  | succ l ih =>
    rw [show s + (l + 1) = (s + l) + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    exact multistepStateVec_succ_eq_mulVec hs α h_t z μ₀ (by omega)

private lemma reindex_rev_multistepAmpMatrix (s : ℕ) (α : Fin s → ℝ) (ξ : ℂ) :
    (multistepAmpMatrix s α ξ).reindex Fin.revPerm Fin.revPerm =
      Matrix.kostantCompanion
        (fun j : Fin s ↦ -((if j.1 = 0 then 1 else 0) + (α j : ℂ) * ξ)) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kostantCompanion_apply,
    multistepAmpMatrix_apply]
  have hi_lt := i.isLt; have hj_lt := j.isLt
  have hrev_i : (Fin.revPerm.symm i).1 = s - 1 - i.1 := by
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; omega
  have hrev_j : (Fin.revPerm.symm j).1 = s - 1 - j.1 := by
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; omega
  rw [hrev_i, hrev_j]
  by_cases hij : i.1 + 1 = j.1
  · have hne0 : s - 1 - i.1 ≠ 0 := by omega
    have hsucc : s - 1 - j.1 + 1 = s - 1 - i.1 := by omega
    simp [hij, hne0, hsucc]
  · by_cases his : i.1 + 1 = s
    · have h0 : s - 1 - i.1 = 0 := by omega
      simp [his, h0, Fin.revPerm_symm, Fin.revPerm_apply, Nat.ne_of_gt hj_lt,
        show s - 1 - j.1 = s - (j.1 + 1) by omega]
    · have hne0 : s - 1 - i.1 ≠ 0 := by omega
      have hnsucc : s - 1 - j.1 + 1 ≠ s - 1 - i.1 := by omega
      simp [hij, his, hne0, hnsucc]

/-- Explicit characteristic polynomial of `multistepAmpMatrix s α ξ` for $1 \le s$. -/
theorem charpoly_multistepAmpMatrix {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (ξ : ℂ) :
    (multistepAmpMatrix s α ξ).charpoly =
      X ^ s - C (1 + (α ⟨0, hs⟩ : ℂ) * ξ) * X ^ (s - 1) -
        ∑ j ∈ Finset.univ.erase ⟨0, hs⟩, C ((α j : ℂ) * ξ) * X ^ (s - 1 - j.1) := by
  rw [← Matrix.charpoly_reindex Fin.revPerm (multistepAmpMatrix s α ξ),
    reindex_rev_multistepAmpMatrix, Matrix.charpoly_kostantCompanion]
  have hrev_sum : (∑ j : Fin s,
      C (-((if (Fin.rev j).1 = 0 then (1 : ℂ) else 0) + (α (Fin.rev j) : ℂ) * ξ)) * X ^ j.1) =
      ∑ k : Fin s,
        -(C ((if k.1 = 0 then (1 : ℂ) else 0) + (α k : ℂ) * ξ) * X ^ (s - 1 - k.1)) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, map_neg, neg_mul]
    congr 2; have := Fin.val_rev j; have := j.isLt; rw [show s - 1 - (Fin.rev j).1 = j.1 by omega]
  rw [hrev_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hs⟩)]
  simp only [↓reduceIte, Nat.sub_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have hrest : (∑ x ∈ Finset.univ.erase ⟨0, hs⟩,
      -(C ((if x.1 = 0 then (1 : ℂ) else 0) + (α x : ℂ) * ξ) * X ^ (s - 1 - x.1))) =
      ∑ j ∈ Finset.univ.erase ⟨0, hs⟩, -(C ((α j : ℂ) * ξ) * X ^ (s - 1 - j.1)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [show j.1 ≠ 0 from fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)]
  rw [hrest, add_assoc]

/-- Degree-$s$ and root-count theorem: `multistepAmpMatrix s α ξ` has characteristic polynomial
of degree $s$ and splits into $s$ roots over $\mathbb{C}$ (counted with multiplicity), strictly
fewer than $s + 1$. -/
theorem charpoly_multistepAmpMatrix_natDegree_and_card_roots (s : ℕ) (α : Fin s → ℝ) (ξ : ℂ) :
    (multistepAmpMatrix s α ξ).charpoly.natDegree = s ∧
      (multistepAmpMatrix s α ξ).charpoly.roots.card = s ∧
      (multistepAmpMatrix s α ξ).charpoly.roots.card < s + 1 := by
  have hdeg : (multistepAmpMatrix s α ξ).charpoly.natDegree = s := by
    simp
  have hcards : (multistepAmpMatrix s α ξ).charpoly.roots.card = s := by
    have hsplit := IsAlgClosed.splits (multistepAmpMatrix s α ξ).charpoly
    exact hsplit.natDegree_eq_card_roots.symm.trans hdeg
  exact ⟨hdeg, hcards, by omega⟩

/-- Relation between `det (M - X I)` and `M.charpoly`:
$\det(M \cdot C - X \cdot I) = (-1)^s \chi_M(X)$. -/
theorem det_sub_scalar_multistepAmpMatrix (s : ℕ) (α : Fin s → ℝ) (ξ : ℂ) :
    ((C : ℂ →+* ℂ[X]).mapMatrix (multistepAmpMatrix s α ξ) - Matrix.scalar (Fin s) X).det =
      (-1 : ℂ[X]) ^ s * (multistepAmpMatrix s α ξ).charpoly := by
  have hneg : (C : ℂ →+* ℂ[X]).mapMatrix (multistepAmpMatrix s α ξ) - Matrix.scalar (Fin s) X =
      -(multistepAmpMatrix s α ξ).charmatrix := by rw [Matrix.charmatrix, neg_sub]
  rw [hneg, Matrix.det_neg, Fintype.card_fin]; rfl

/-- Explicit candidate eigenvector
$v(\zeta) = [\zeta^{s-1}, \zeta^{s-2}, \dots, 1]^{\mathsf{T}}$. -/
def ampEigenvector (s : ℕ) (ζ : ℂ) : Fin s → ℂ := fun j ↦ ζ ^ (s - 1 - j.1)

/-- Definitional unfolding of `ampEigenvector`. -/
theorem ampEigenvector_def (s : ℕ) (ζ : ℂ) :
    ampEigenvector s ζ = fun j ↦ ζ ^ (s - 1 - j.1) := rfl

/-- Componentwise evaluation of `ampEigenvector`. -/
@[simp, grind =]
theorem ampEigenvector_apply (s : ℕ) (ζ : ℂ) (j : Fin s) :
    ampEigenvector s ζ j = ζ ^ (s - 1 - j.1) := rfl

/-- For $1 \le s$, `ampEigenvector s ζ` has last entry $1$ and is therefore nonzero. -/
theorem ampEigenvector_ne_zero {s : ℕ} (hs : 1 ≤ s) (ζ : ℂ) : ampEigenvector s ζ ≠ 0 := by
  intro h0; have := congrFun h0 ⟨s - 1, by omega⟩; simp at this

/-- For $1 \le s$, `1 ≤ ‖ampEigenvector s ζ‖`. -/
theorem one_le_norm_ampEigenvector {s : ℕ} (hs : 1 ≤ s) (ζ : ℂ) : 1 ≤ ‖ampEigenvector s ζ‖ :=
  (by simp : ‖ampEigenvector s ζ ⟨s - 1, by omega⟩‖ = 1) ▸
    norm_le_pi_norm (ampEigenvector s ζ) ⟨s - 1, by omega⟩

/-- Exact residual of $(M(\xi) - \zeta I) v(\zeta)$: nonzero only possibly in row $0$, where it
equals $-\chi_{M(\xi)}(\zeta)$. -/
theorem multistepAmpMatrix_mulVec_ampEigenvector_sub {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (ξ ζ : ℂ) (i : Fin s) :
    (multistepAmpMatrix s α ξ *ᵥ ampEigenvector s ζ - ζ • ampEigenvector s ζ) i =
      if i.1 = 0 then -(multistepAmpMatrix s α ξ).charpoly.eval ζ else 0 := by
  rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [multistepAmpMatrix_apply, ampEigenvector_apply]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte, Nat.sub_zero]
    rw [charpoly_multistepAmpMatrix hs, eval_sub, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_pow, eval_X, eval_finsetSum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hs⟩)]
    simp only [Nat.sub_zero, ↓reduceIte]
    have hrest : (∑ x ∈ Finset.univ.erase ⟨0, hs⟩,
        ((if x.1 = 0 then (1 : ℂ) else 0) + (α x : ℂ) * ξ) * ζ ^ (s - 1 - x.1)) =
        ∑ x ∈ Finset.univ.erase ⟨0, hs⟩, (C ((α x : ℂ) * ξ) * X ^ (s - 1 - x.1)).eval ζ :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [show j.1 ≠ 0 from fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)]
    rw [hrest, ← pow_succ', show s - 1 + 1 = s by omega]; ring
  · simp only [hi, ↓reduceIte]
    have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi
    rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · simp only [show (i.1 - 1) + 1 = i.1 by omega, ↓reduceIte, one_mul]
      rw [show s - 1 - (i.1 - 1) = (s - 1 - i.1) + 1 by omega, pow_succ']; ring
    · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- `ampEigenvector s ζ` is an eigenvector of `multistepAmpMatrix s α ξ` with eigenvalue $\zeta$
if and only if $\zeta$ is a root of the characteristic polynomial. -/
theorem multistepAmpMatrix_mulVec_ampEigenvector_eq_iff {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (ξ ζ : ℂ) :
    multistepAmpMatrix s α ξ *ᵥ ampEigenvector s ζ = ζ • ampEigenvector s ζ ↔
      (multistepAmpMatrix s α ξ).charpoly.eval ζ = 0 := by
  constructor
  · intro h
    have h0 := multistepAmpMatrix_mulVec_ampEigenvector_sub hs α ξ ζ ⟨0, hs⟩
    rw [h, sub_self, Pi.zero_apply] at h0; simpa using neg_eq_zero.mp h0.symm
  · intro hroot; ext i
    have hi := multistepAmpMatrix_mulVec_ampEigenvector_sub hs α ξ ζ i
    rw [hroot, neg_zero] at hi; simp only [ite_self] at hi; exact sub_eq_zero.mp hi

/-- Nonderogatory eigenspace theorem: for $1 \le s$ and any eigenvalue $\zeta$ of
`multistepAmpMatrix s α ξ`, $\ker(M(\xi) - \zeta I)$ has complex dimension $1$. -/
theorem finrank_ker_multistepAmpMatrix_sub_eq_one {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (ξ ζ : ℂ) (hroot : (multistepAmpMatrix s α ξ).charpoly.eval ζ = 0) :
    Module.finrank ℂ (LinearMap.ker ((multistepAmpMatrix s α ξ -
        algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) ζ).mulVecLin)) = 1 := by
  let v := ampEigenvector s ζ
  have hv_mem : v ∈ LinearMap.ker ((multistepAmpMatrix s α ξ -
      algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) ζ).mulVecLin) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.algebraMap_eq_diagonal,
      (multistepAmpMatrix_mulVec_ampEigenvector_eq_iff hs α ξ ζ).mpr hroot]
    ext i; simp [v, Matrix.mulVec_diagonal]
  have hker_eq : LinearMap.ker ((multistepAmpMatrix s α ξ -
      algebraMap ℂ (Matrix (Fin s) (Fin s) ℂ) ζ).mulVecLin) = ℂ ∙ v := by
    refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.algebraMap_eq_diagonal] at hu
    have hstep : ∀ i : Fin s, 0 < i.1 → u ⟨i.1 - 1, by omega⟩ = ζ * u i := fun i hipos ↦ by
      have hi := congrFun hu i
      rw [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_diagonal, sub_eq_zero,
        Matrix.mulVec, dotProduct] at hi
      simp only [multistepAmpMatrix_apply, show i.1 ≠ 0 by omega, ↓reduceIte] at hi
      rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩] at hi
      · simpa [show (i.1 - 1) + 1 = i.1 by omega] using hi
      · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hcoord : ∀ k : ℕ, ∀ j : Fin s, s - 1 - j.1 = k → u j = u ⟨s - 1, by omega⟩ * ζ ^ k := by
      intro k; induction k with
      | zero =>
        intro j hk; have := j.isLt
        have hj_eq : j = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [hj_eq]
      | succ k ih =>
        intro j hk; have := j.isLt; have hj1 : j.1 + 1 < s := by omega
        have hidx : s - 1 - (⟨j.1 + 1, hj1⟩ : Fin s).1 = k := by
          change s - 1 - (j.1 + 1) = k; omega
        simpa [pow_succ'] using (hstep ⟨j.1 + 1, hj1⟩ (by omega)).trans
          (by rw [ih ⟨j.1 + 1, hj1⟩ hidx]; ring)
    have hueq : u = u ⟨s - 1, by omega⟩ • v := by ext j; simp [v, hcoord (s - 1 - j.1) j rfl]
    rw [hueq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  rw [hker_eq]; exact finrank_span_singleton (ampEigenvector_ne_zero hs ζ)

private lemma row_nnnorm_sum_sigmaBlockDiag {p s : ℕ} {r : Fin p → ℕ} {hsum : ∑ i, r i = s}
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) (i : Fin p) (x : Fin (r i)) :
    ∑ b : Fin s, ‖Matrix.sigmaBlockDiag r hsum B
        (Fin.cast hsum (finSigmaFinEquiv ⟨i, x⟩)) b‖₊ = ∑ y : Fin (r i), ‖B i x y‖₊ := by
  let e : (Σ j : Fin p, Fin (r j)) ≃ Fin s := finSigmaFinEquiv.trans (finCongr hsum)
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun y _ ↦ by
      change ‖Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, x⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i, y⟩))‖₊ = _
      rw [Matrix.sigmaBlockDiag_apply_same]
  · intro j _ hj; exact Finset.sum_eq_zero fun y _ ↦ by
      change ‖Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, x⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨j, y⟩))‖₊ = 0
      rw [Matrix.sigmaBlockDiag_apply_ne r hsum _ hj.symm, nnNorm_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma jordan_block_eval_charpoly_eq_zero {p s : ℕ} {r : Fin p → ℕ} {μ : Fin p → ℂ}
    {hsum : ∑ i, r i = s} (hr : ∀ i, 0 < r i) {M : Matrix (Fin s) (Fin s) ℂ}
    (hsim : Matrix.IsSimilar M (Matrix.jordanNormalMatrix r μ hsum)) (i : Fin p) :
    M.charpoly.eval (μ i) = 0 := by
  let J := Matrix.jordanNormalMatrix r μ hsum
  let e : (Σ j : Fin p, Fin (r j)) ≃ Fin s := finSigmaFinEquiv.trans (finCongr hsum)
  rw [hsim.charpoly_eq, Matrix.charpoly_of_isUpperTriangular J
    (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum), eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (e ⟨i, ⟨0, hr i⟩⟩)) ?_
  change eval (μ i) (X - C (Matrix.jordanNormalMatrix r μ hsum
    (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩))
    (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩)))) = 0
  rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]; simp

/-- Jordan normal form decomposition of `multistepAmpMatrix s α ξ` for $1 \le s$. -/
theorem exists_jordan_decomposition_multistepAmpMatrix {s : ℕ} (_hs : 1 ≤ s) (α : Fin s → ℝ)
    (ξ : ℂ) :
    ∃ (W : (Matrix (Fin s) (Fin s) ℂ)ˣ) (Z P : Matrix (Fin s) (Fin s) ℂ),
      Z.IsDiag ∧ P ^ s = 0 ∧ Commute Z P ∧ (P = 0 ∨ ‖P‖ = 1) ∧
        (∀ i : Fin s, (multistepAmpMatrix s α ξ).charpoly.eval (Z i i) = 0) ∧
        multistepAmpMatrix s α ξ = W.val * (Z + P) * W.inv ∧
        (∀ l : ℕ, (multistepAmpMatrix s α ξ) ^ (l + 1) = W.val * (Z + P) ^ (l + 1) * W.inv) := by
  let M := multistepAmpMatrix s α ξ
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix M
  obtain ⟨W₀, hW₀⟩ := Matrix.isSimilar_iff.mp hsim.symm
  let Z : Matrix (Fin s) (Fin s) ℂ :=
    Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.scalar (Fin (r i)) (μ i))
  let P : Matrix (Fin s) (Fin s) ℂ :=
    Matrix.sigmaBlockDiag r hsum (fun i ↦ (TauCeti.superdiagonalShift (r i) :
      Matrix (Fin (r i)) (Fin (r i)) ℂ))
  have hJ_eq : Matrix.jordanNormalMatrix r μ hsum = Z + P := by
    rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_add]
    rfl
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin s := finSigmaFinEquiv.trans (finCongr hsum)
  have hZ_diag : Z.IsDiag := fun {a b} hab ↦ by
    dsimp only [Z]; rw [Matrix.sigmaBlockDiag_apply]; dsimp only; split_ifs with hblk
    · have hne : (e.symm a).2 ≠ Fin.cast (congrArg r hblk.symm) (e.symm b).2 := fun heq ↦ hab <|
        e.symm.injective <| Sigma.ext hblk (by
          have hcast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (x : Fin m₁) (y : Fin m₂),
              x = Fin.cast hm.symm y → HEq x y := by rintro m₁ _ rfl x y rfl; rfl
          exact hcast (congrArg r hblk) _ _ heq)
      dsimp only [e] at hne
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne]
    · rfl
  have hP_nil : P ^ s = 0 := by
    dsimp only [P]; rw [← Matrix.sigmaBlockDiag_pow]
    have hblk0 : (fun i : Fin p ↦
        (TauCeti.superdiagonalShift (r i) : Matrix (Fin (r i)) (Fin (r i)) ℂ) ^ s) = 0 := by
      funext i
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show r i ≤ s by
        rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      have hnil : (TauCeti.superdiagonalShift (r i) :
          Matrix (Fin (r i)) (Fin (r i)) ℂ) ^ (r i) = 0 := by
        rw [← Matrix.upperJordanBlock_zero]
        ext a b
        rw [Matrix.upperJordanBlock_pow_apply, Matrix.zero_apply]
        split_ifs with hab
        · have hne : r i - (b.1 - a.1) ≠ 0 := by have := b.isLt; omega
          simp [zero_pow hne]
        · rfl
      rw [hk, pow_add, hnil, zero_mul]; rfl
    rw [hblk0, Matrix.sigmaBlockDiag_zero]
  have hcomm : Commute Z P := by
    rw [Commute, SemiconjBy]; dsimp only [Z, P]
    rw [← Matrix.sigmaBlockDiag_mul, ← Matrix.sigmaBlockDiag_mul]
    congr 1; funext i; ext a b
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      TauCeti.superdiagonalShift_apply]; split_ifs <;> simp
  have hP_dich : P = 0 ∨ ‖P‖ = 1 := by
    by_cases hP0 : P = 0
    · exact Or.inl hP0
    · refine Or.inr ?_
      have hrow_le : ∀ a : Fin s, ∑ b : Fin s, ‖P a b‖₊ ≤ 1 := fun a ↦ by
        obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective a
        change ∑ b : Fin s, ‖P (Fin.cast hsum (finSigmaFinEquiv ⟨i, x⟩)) b‖₊ ≤ 1
        rw [row_nnnorm_sum_sigmaBlockDiag]
        by_cases hx : x.1 + 1 < r i
        · rw [Finset.sum_eq_single ⟨x.1 + 1, hx⟩]
          · simp [TauCeti.superdiagonalShift_apply]
          · intro y _ hy
            simp [TauCeti.superdiagonalShift_apply, show y.1 ≠ x.1 + 1 from fun h ↦ hy (Fin.ext h)]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · exact Finset.sum_eq_zero (fun y _ ↦ by
            simp [TauCeti.superdiagonalShift_apply, show y.1 ≠ x.1 + 1 by have := y.isLt; omega])
            |>.trans_le zero_le_one
      have hP_pos : ∃ a b : Fin s, P a b = 1 := by
        by_contra hnone; apply hP0; ext a b
        have h01 : P a b = 0 ∨ P a b = 1 := by
          dsimp only [P]; rw [Matrix.sigmaBlockDiag_apply]; dsimp only; split_ifs
          · simp only [TauCeti.superdiagonalShift_apply]
            split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
          · exact Or.inl rfl
        exact h01.elim id fun h1 ↦ False.elim (hnone ⟨a, b, h1⟩)
      obtain ⟨a₀, b₀, hab₀⟩ := hP_pos
      have h1_le : (1 : NNReal) ≤ ‖P‖₊ := by
        calc (1 : NNReal) = ‖P a₀ b₀‖₊ := by rw [hab₀, nnNorm_one]
          _ ≤ ‖P‖₊ := Matrix.nnNorm_apply_le_linfty_opNNNorm P a₀ b₀
      exact congrArg ((↑) : NNReal → ℝ) <| le_antisymm
        (by rw [Matrix.linfty_opNNNorm_def]; exact Finset.sup_le fun a _ ↦ hrow_le a) h1_le
  have hZeig : ∀ a : Fin s, M.charpoly.eval (Z a a) = 0 := fun a ↦ by
    obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective a
    have hZa : Z (e ⟨i, x⟩) (e ⟨i, x⟩) = μ i := by
      change Matrix.sigmaBlockDiag r hsum _ (Fin.cast hsum (finSigmaFinEquiv ⟨i, x⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i, x⟩)) = μ i
      rw [Matrix.sigmaBlockDiag_apply_same, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    exact hZa ▸ jordan_block_eval_charpoly_eq_zero hr hsim i
  have hM_eq : M = W₀.val * (Z + P) * W₀.inv := by rw [← hJ_eq, hW₀]
  refine ⟨W₀, Z, P, hZ_diag, hP_nil, hcomm, hP_dich, hZeig, hM_eq, fun l ↦ ?_⟩
  have hconj_pow : ∀ m : ℕ, M ^ m = W₀.val * (Z + P) ^ m * W₀.inv := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, hM_eq]; simp only [mul_assoc]; congr 2
      rw [← mul_assoc W₀.inv W₀.val, W₀.inv_val, one_mul]
  exact hconj_pow (l + 1)

/-- Concrete diagonalizable similarity witness for $M_{\mathrm{AB2}}(0)$ demonstrating $P = 0$
and $\|P\| = 0 \ne 1$. -/
theorem exists_jordan_decomposition_diagonalizable_witness :
    ∃ (W : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (Z P : Matrix (Fin 2) (Fin 2) ℂ),
      Z.IsDiag ∧ P = 0 ∧ ‖P‖ = 0 ∧
        multistepAmpMatrix 2 (adamsBashforthWeight 2) 0 = W.val * (Z + P) * W.inv := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]
  let Wval : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![1, 1]]
  let Winv : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![-1, 1]]
  refine ⟨⟨Wval, Winv,
      by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
         fin_cases i <;> fin_cases j <;> simp [Wval, Winv],
      by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
         fin_cases i <;> fin_cases j <;> simp [Wval, Winv]⟩,
    Z, 0, fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Z], rfl, by simp, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, add_zero]
  fin_cases i <;> fin_cases j <;> simp [Wval, Winv, Z, multistepAmpMatrix]

/-- Universal Jordan-form vanishing witness: for **every** similarity decomposition
$M_{\mathrm{AB2}}(0) = W (Z + P) W^{-1}$ with $Z$ diagonal, $P$ nilpotent, and $Z P = P Z$,
the nilpotent part vanishes identically ($P = 0$ and $\|P\| = 0 \ne 1$). -/
theorem forall_jordan_decomposition_ab2_zero_eq_zero
    (W : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (Z P : Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : Z.IsDiag) (hP : ∃ k : ℕ, P ^ k = 0) (hcomm : Commute Z P)
    (hM : multistepAmpMatrix 2 (adamsBashforthWeight 2) 0 = W.val * (Z + P) * W.inv) :
    P = 0 ∧ ‖P‖ = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := multistepAmpMatrix 2 (adamsBashforthWeight 2) 0
  have hM_idem : M * M = M := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [M, multistepAmpMatrix]
  have hQ_idem : (Z + P) * (Z + P) = Z + P := by
    have hconj : W.val * ((Z + P) * (Z + P)) * W.inv = W.val * (Z + P) * W.inv := by
      calc W.val * ((Z + P) * (Z + P)) * W.inv
          = (W.val * (Z + P) * W.inv) * (W.val * (Z + P) * W.inv) := by
            simp only [mul_assoc]; congr 2
            rw [← mul_assoc W.inv W.val, W.inv_val, one_mul]
        _ = M * M := by rw [← hM]
        _ = M := hM_idem
        _ = W.val * (Z + P) * W.inv := hM
    have hconj' := congrArg (fun A ↦ W.inv * A * W.val) hconj
    simpa only [mul_assoc, W.val_inv, mul_one, ← mul_assoc W.inv W.val, W.inv_val, one_mul]
      using hconj'
  obtain ⟨k, hk⟩ := hP
  have hZP : Z * P = P * Z := hcomm.eq
  let B : Matrix (Fin 2) (Fin 2) ℂ := -(Z + Z + P - 1)
  have hPB : Z * Z - Z = P * B := by
    have hexp : (Z + P) * (Z + P) - (Z + P) = 0 := sub_eq_zero.mpr hQ_idem
    have h1 : Z * Z - Z + P * (Z + Z + P - 1) = 0 := by
      calc Z * Z - Z + P * (Z + Z + P - 1)
          = Z * Z - Z + (P * Z + P * Z + P * P - P) := by noncomm_ring
        _ = Z * Z - Z + (Z * P + P * Z + P * P - P) := by rw [hZP]
        _ = (Z + P) * (Z + P) - (Z + P) := by noncomm_ring
        _ = 0 := hexp
    exact (eq_neg_of_add_eq_zero_left h1).trans (by dsimp only [B]; rw [mul_neg])
  have hcomm_PB : Commute P B := by
    change P * B = B * P
    dsimp only [B]
    simp only [mul_neg, neg_mul, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, hZP]
  have hDZk : (Z * Z - Z) ^ k = 0 := by
    rw [hPB, hcomm_PB.mul_pow, hk, zero_mul]
  have hDZ_diag : (Z * Z - Z).IsDiag := by
    intro i j hij
    rw [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero (fun r _ ↦ by
      by_cases hir : i = r
      · subst hir; simp [hZ hij]
      · simp [hZ hir]), zero_sub, hZ hij, neg_zero]
  have hZ2 : Z * Z = Z := by
    rcases k with _ | k
    · exfalso
      have h10 := congrFun (congrFun hDZk 0) 0
      simp at h10
    · have hD_eq : Matrix.diagonal (Z * Z - Z).diag = Z * Z - Z := hDZ_diag.diagonal_diag
      have hDk' : Matrix.diagonal ((Z * Z - Z).diag ^ (k + 1)) = 0 := by
        rw [← Matrix.diagonal_pow, hD_eq]; exact hDZk
      have hdiag0 : (Z * Z - Z).diag = 0 := funext fun i ↦ by
        have hi : (Z * Z - Z).diag i ^ (k + 1) = 0 := by
          simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] using
            congrFun (congrFun hDk' i) i
        exact eq_zero_of_pow_eq_zero hi
      have hDZ0 : Z * Z - Z = 0 := by rw [← hD_eq, hdiag0]; simp
      exact sub_eq_zero.mp hDZ0
  let C : Matrix (Fin 2) (Fin 2) ℂ := -(Z + Z - 1)
  have hC2 : C * C = 1 := by
    dsimp only [C]
    simp only [neg_mul_neg, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, hZ2]
    abel
  have hCP : Commute P C := by
    change P * C = C * P
    dsimp only [C]
    simp only [mul_neg, neg_mul, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, hZP]
  have hZPP : (Z + Z - 1) * P = -(P * P) := by
    have h1 : (Z + Z - 1) * P + P * P = 0 := by
      calc (Z + Z - 1) * P + P * P
          = Z * P + P * Z + P * P - P := by rw [← hZP]; noncomm_ring
        _ = (Z + P) * (Z + P) - (Z + P) - (Z * Z - Z) := by noncomm_ring
        _ = 0 := by rw [hQ_idem, hZ2, sub_self, sub_self, sub_zero]
    exact eq_neg_of_add_eq_zero_left h1
  have hP_step : P = C * (P * P) := by
    have hCP_sq : C * P = P * P := by dsimp only [C]; rw [neg_mul, hZPP, neg_neg]
    calc P = (C * C) * P := by rw [hC2, one_mul]
      _ = C * (C * P) := mul_assoc _ _ _
      _ = C * (P * P) := by rw [hCP_sq]
  have hP_pow : ∀ m : ℕ, P = C ^ m * P ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hcomm_Pm : P ^ m * C = C * P ^ m := (hCP.pow_left m).eq
      calc P = C ^ m * P ^ (m + 1) := ih
        _ = C ^ m * (P ^ m * P) := by rw [pow_succ]
        _ = C ^ m * (P ^ m * (C * (P * P))) := by nth_rw 2 [hP_step]
        _ = C ^ m * ((P ^ m * C) * (P * P)) := by simp only [mul_assoc]
        _ = C ^ m * (C * P ^ m * (P * P)) := by rw [hcomm_Pm]
        _ = (C ^ m * C) * ((P ^ m * P) * P) := by simp only [mul_assoc]
        _ = C ^ (m + 1) * P ^ (m + 2) := by rw [← pow_succ, ← pow_succ, ← pow_succ]
  have hP0 : P = 0 := by rw [hP_pow k, pow_succ', hk, mul_zero, mul_zero]
  exact ⟨hP0, by simp [hP0]⟩

/-- Linear stability region: $\xi \in \mathbb{C}$ with uniformly bounded $M(\xi)^l$. -/
def multistepStabilityRegion (s : ℕ) (α : Fin s → ℝ) : Set ℂ :=
  {ξ : ℂ | ∃ C : ℝ, ∀ l : ℕ, ‖(multistepAmpMatrix s α ξ) ^ l‖ ≤ C}

/-- Definitional unfolding of `multistepStabilityRegion`. -/
theorem multistepStabilityRegion_def (s : ℕ) (α : Fin s → ℝ) :
    multistepStabilityRegion s α =
      {ξ : ℂ | ∃ C : ℝ, ∀ l : ℕ, ‖(multistepAmpMatrix s α ξ) ^ l‖ ≤ C} := rfl

/-- Membership characterization for `multistepStabilityRegion`. -/
@[simp, grind =]
theorem mem_multistepStabilityRegion_iff (s : ℕ) (α : Fin s → ℝ) (ξ : ℂ) :
    ξ ∈ multistepStabilityRegion s α ↔
      ∃ C : ℝ, ∀ l : ℕ, ‖(multistepAmpMatrix s α ξ) ^ l‖ ≤ C := Iff.rfl

private lemma norm_sigmaBlockDiag_le_sup {p s : ℕ} {r : Fin p → ℕ} {hsum : ∑ i, r i = s}
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hB : ∀ i, ‖B i‖ ≤ C) : ‖Matrix.sigmaBlockDiag r hsum B‖ ≤ C := by
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin s := finSigmaFinEquiv.trans (finCongr hsum)
  have hnn : ‖Matrix.sigmaBlockDiag r hsum B‖₊ ≤ ⟨C, hC0⟩ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun a _ ↦ ?_
    obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective a
    change ∑ b : Fin s, ‖Matrix.sigmaBlockDiag r hsum B
        (Fin.cast hsum (finSigmaFinEquiv ⟨i, x⟩)) b‖₊ ≤ ⟨C, hC0⟩
    rw [row_nnnorm_sum_sigmaBlockDiag]
    have hBi : ‖B i‖₊ ≤ (⟨C, hC0⟩ : NNReal) := NNReal.coe_le_coe.mp (hB i)
    exact (Finset.le_sup (f := fun r₀ : Fin (r i) ↦ ∑ y, ‖B i r₀ y‖₊)
      (Finset.mem_univ x)).trans (by simpa [Matrix.linfty_opNNNorm_def] using hBi)
  exact_mod_cast hnn

private lemma jordanBlock_pow_bounded_of_norm_lt_one (m : ℕ) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, ‖(Matrix.upperJordanBlock m μ) ^ l‖ ≤ C := by
  have hterm : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ l : ℕ, (l.choose k : ℝ) * ‖μ‖ ^ (l - k) ≤ Ck := fun k ↦ by
    have hlim : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ) ^ k * ‖μ‖ ^ (l - k)) Filter.atTop (nhds 0) := by
      have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one k
        (r := ‖μ‖) ((abs_of_nonneg (norm_nonneg μ)).symm ▸ hμ)
      rcases eq_or_ne μ 0 with rfl | hμ0
      · exact tendsto_const_nhds.congr' <| by
          filter_upwards [Filter.eventually_ge_atTop (k + 1)] with l hl
          simp [show l - k ≠ 0 by omega]
      · have hpow_eq : (fun l : ℕ ↦ (l : ℝ) ^ k * ‖μ‖ ^ (l - k)) =ᶠ[Filter.atTop]
            fun l : ℕ ↦ (‖μ‖ ^ k)⁻¹ * ((l : ℝ) ^ k * ‖μ‖ ^ l) := by
          filter_upwards [Filter.eventually_ge_atTop k] with l hl
          have hsub : ‖μ‖ ^ (l - k) = (‖μ‖ ^ k)⁻¹ * ‖μ‖ ^ l := by
            rw [pow_sub₀ _ (norm_ne_zero_iff.mpr hμ0) hl, mul_comm]
          rw [hsub]; ring
        rw [← mul_zero (‖μ‖ ^ k)⁻¹]; exact (ht.const_mul (‖μ‖ ^ k)⁻¹).congr' hpow_eq.symm
    obtain ⟨Ck, hCk⟩ := hlim.bddAbove_range
    exact ⟨max Ck 0, le_max_right _ _, fun l ↦ (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_pow l k) (pow_nonneg (norm_nonneg _) _)).trans
      ((hCk ⟨l, rfl⟩).trans (le_max_left _ _))⟩
  choose Ck hCk0 hCk using hterm
  have hsum0 : 0 ≤ (m : ℝ) * ∑ k ∈ Finset.range m, Ck k :=
    mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun k _ ↦ hCk0 k)
  refine ⟨(m : ℝ) * ∑ k ∈ Finset.range m, Ck k, hsum0, fun l ↦ ?_⟩
  rw [Matrix.linfty_opNorm_def]
  have hrow : ∀ a : Fin m, (∑ b : Fin m, ‖((Matrix.upperJordanBlock m μ) ^ l) a b‖) ≤
      (m : ℝ) * ∑ k ∈ Finset.range m, Ck k := fun a ↦ by
    calc ∑ b : Fin m, ‖((Matrix.upperJordanBlock m μ) ^ l) a b‖
        ≤ ∑ _b : Fin m, ∑ k ∈ Finset.range m, Ck k := Finset.sum_le_sum fun b _ ↦ by
          rw [Matrix.upperJordanBlock_pow_apply]; split_ifs with hab
          · rw [norm_mul, Complex.norm_natCast, norm_pow]
            exact (hCk (b.1 - a.1) l).trans (Finset.single_le_sum (fun k _ ↦ hCk0 k)
              (Finset.mem_range.mpr (by omega)))
          · simpa using Finset.sum_nonneg fun k _ ↦ hCk0 k
      _ = (m : ℝ) * ∑ k ∈ Finset.range m, Ck k := by simp
  let Bnn : NNReal := ⟨(m : ℝ) * ∑ k ∈ Finset.range m, Ck k, hsum0⟩
  have hBnn : (Bnn : ℝ) = (m : ℝ) * ∑ k ∈ Finset.range m, Ck k := rfl
  have hnn : (Finset.univ.sup fun a : Fin m ↦
      ∑ b : Fin m, ‖((Matrix.upperJordanBlock m μ) ^ l) a b‖₊) ≤ Bnn :=
    Finset.sup_le fun a _ ↦ by
      rw [← NNReal.coe_le_coe, hBnn]; simpa [NNReal.coe_sum, coe_nnNorm] using hrow a
  exact_mod_cast hnn

private def ampGenEigenvector (s : ℕ) (ζ : ℂ) : Fin s → ℂ :=
  fun j ↦ ((s - 1 - j.1 : ℕ) : ℂ) * ζ ^ (s - 2 - j.1)

private lemma multistepAmpMatrix_mulVec_ampGenEigenvector {s : ℕ} (hs : 2 ≤ s) (α : Fin s → ℝ)
    (ξ ζ : ℂ) (hderiv : (multistepAmpMatrix s α ξ).charpoly.derivative.eval ζ = 0) :
    multistepAmpMatrix s α ξ *ᵥ ampGenEigenvector s ζ =
      ζ • ampGenEigenvector s ζ + ampEigenvector s ζ := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  ext i; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  simp only [multistepAmpMatrix_apply, ampGenEigenvector, ampEigenvector_apply]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte, Nat.sub_zero]
    rw [charpoly_multistepAmpMatrix (by omega) α ξ, derivative_sub, derivative_sub,
      derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
      derivative_sum] at hderiv
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_finsetSum,
      derivative_C_mul, derivative_X_pow] at hderiv
    have hrest_d :
        (∑ x ∈ Finset.univ.erase ⟨0, by omega⟩,
            (α x : ℂ) * ξ * (((m + 2 - 1 - x.1 : ℕ) : ℂ) * ζ ^ (m + 2 - 1 - x.1 - 1))) =
          ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩,
            (α x : ℂ) * ξ * (((m + 2 - 1 - x.1 : ℕ) : ℂ) * ζ ^ (m + 2 - 2 - x.1)) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [show m + 2 - 1 - x.1 - 1 = m + 2 - 2 - x.1 by omega]
    rw [hrest_d] at hderiv
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
    simp only [Nat.sub_zero, ↓reduceIte]
    have hrest : (∑ x ∈ Finset.univ.erase ⟨0, by omega⟩,
        ((if x.1 = 0 then (1 : ℂ) else 0) + (α x : ℂ) * ξ) *
          (((m + 2 - 1 - x.1 : ℕ) : ℂ) * ζ ^ (m + 2 - 2 - x.1))) =
        ∑ x ∈ Finset.univ.erase ⟨0, by omega⟩,
          (α x : ℂ) * ξ * (((m + 2 - 1 - x.1 : ℕ) : ℂ) * ζ ^ (m + 2 - 2 - x.1)) :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [show x.1 ≠ 0 from fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)]
    rw [hrest]
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hderiv ⊢
    rw [show m + 1 - 1 = m by omega] at hderiv
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hderiv ⊢
    rw [show ζ ^ (m + 1) = ζ * ζ ^ m from pow_succ' ζ m] at hderiv ⊢
    linear_combination -hderiv
  · simp only [hi, ↓reduceIte]; have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi
    rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · simp only [show (i.1 - 1) + 1 = i.1 by omega, ↓reduceIte, one_mul]
      by_cases hilast : i.1 = m + 1
      · rw [hilast, show m + 2 - 1 - (m + 1 - 1) = 1 by omega,
          show m + 2 - 2 - (m + 1 - 1) = 0 by omega, show m + 2 - 1 - (m + 1) = 0 by omega,
          show m + 2 - 2 - (m + 1) = 0 by omega]; simp
      · obtain ⟨k, hk⟩ : ∃ k, m + 1 - i.1 = k + 1 := ⟨m - i.1, by omega⟩
        rw [show m + 2 - 1 - (i.1 - 1) = k + 2 by omega,
          show m + 2 - 2 - (i.1 - 1) = k + 1 by omega,
          show m + 2 - 1 - i.1 = k + 1 by omega, show m + 2 - 2 - i.1 = k by omega, pow_succ']
        push_cast; ring
    · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma exists_unbounded_orbit_of_not_dahlquist {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (ξ : ℂ) (hnot : ¬ LinearMultistep.SatisfiesDahlquistRootCondition
      (multistepAmpMatrix s α ξ).charpoly) :
    ∃ v₀ : Fin s → ℂ, ∀ B : ℝ, ∃ l : ℕ,
      B < ‖((multistepAmpMatrix s α ξ) ^ (l + 1) *ᵥ v₀) ⟨0, hs⟩‖ := by
  let M := multistepAmpMatrix s α ξ
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff] at hnot
  simp only [not_forall, not_and] at hnot
  obtain ⟨ζ, hζ, hcase⟩ := hnot
  have hζ_eval : M.charpoly.eval ζ = 0 := by simpa using hζ
  have hv_eig : ∀ l : ℕ, M ^ l *ᵥ ampEigenvector s ζ = ζ ^ l • ampEigenvector s ζ := fun l ↦ by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        (multistepAmpMatrix_mulVec_ampEigenvector_eq_iff hs α ξ ζ).mpr hζ_eval, smul_smul,
        pow_succ', mul_comm]
  by_cases hgt : 1 < ‖ζ‖
  · refine ⟨ampEigenvector s ζ, fun B ↦ ?_⟩
    obtain ⟨l, hl⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop B).exists
    refine ⟨l, lt_of_lt_of_le hl ?_⟩
    rw [show ((M ^ (l + 1) *ᵥ ampEigenvector s ζ) ⟨0, hs⟩) = ζ ^ (l + 1) * ζ ^ (s - 1) by
      rw [hv_eig (l + 1)]; simp, norm_mul, norm_pow, norm_pow]
    exact (pow_le_pow_right₀ hgt.le (Nat.le_succ l)).trans
      (le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) (one_le_pow₀ hgt.le))
  · have hcase' := hcase (not_lt.mp hgt); rw [not_imp] at hcase'
    obtain ⟨hζ1, hderiv⟩ := hcase'
    have hderiv_eval : M.charpoly.derivative.eval ζ = 0 := by simpa using hderiv
    rcases Nat.eq_or_lt_of_le hs with rfl | hs2
    · exfalso
      have hcp : M.charpoly = Polynomial.X - Polynomial.C (1 + (α 0 : ℂ) * ξ) := by
        rw [charpoly_multistepAmpMatrix le_rfl α ξ]
        have her : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
        have h0 : (⟨0, by decide⟩ : Fin 1) = 0 := rfl
        rw [h0, her, Finset.sum_empty, sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one]
      rw [hcp, derivative_sub, derivative_X, derivative_C, sub_zero, eval_one] at hderiv_eval
      exact one_ne_zero hderiv_eval
    · have hw_pow : ∀ l : ℕ, M ^ (l + 1) *ᵥ ampGenEigenvector s ζ =
          ζ ^ (l + 1) • ampGenEigenvector s ζ +
            (((l + 1 : ℕ) : ℂ) * ζ ^ l) • ampEigenvector s ζ := fun l ↦ by
        induction l with
        | zero => simpa using multistepAmpMatrix_mulVec_ampGenEigenvector hs2 α ξ ζ hderiv_eval
        | succ l ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul,
            (multistepAmpMatrix_mulVec_ampEigenvector_eq_iff (by omega) α ξ ζ).mpr hζ_eval,
            multistepAmpMatrix_mulVec_ampGenEigenvector hs2 α ξ ζ hderiv_eval]
          ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
          rw [pow_succ', pow_succ']; ring
      refine ⟨ampGenEigenvector s ζ, fun B ↦ ?_⟩
      obtain ⟨l, hl⟩ := exists_nat_gt (B + ‖ampGenEigenvector s ζ ⟨0, hs⟩‖)
      refine ⟨l, ?_⟩
      rw [show ((M ^ (l + 1) *ᵥ ampGenEigenvector s ζ) ⟨0, hs⟩) =
          ζ ^ (l + 1) * ampGenEigenvector s ζ ⟨0, hs⟩ +
            ((l + 1 : ℕ) : ℂ) * ζ ^ l * ζ ^ (s - 1) by rw [hw_pow l]; simp [mul_assoc]]
      have hl_eq : (l + 1 : ℝ) = ‖((l + 1 : ℕ) : ℂ) * ζ ^ l * ζ ^ (s - 1)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, hζ1, one_pow, one_pow,
          mul_one, mul_one]; norm_cast
      have hz_eq : ‖ζ ^ (l + 1) * ampGenEigenvector s ζ ⟨0, hs⟩‖ =
          ‖ampGenEigenvector s ζ ⟨0, hs⟩‖ := by rw [norm_mul, norm_pow, hζ1, one_pow, one_mul]
      have hle' := norm_sub_le (ζ ^ (l + 1) * ampGenEigenvector s ζ ⟨0, hs⟩ +
          ((l + 1 : ℕ) : ℂ) * ζ ^ l * ζ ^ (s - 1))
        (ζ ^ (l + 1) * ampGenEigenvector s ζ ⟨0, hs⟩)
      rw [show ζ ^ (l + 1) * ampGenEigenvector s ζ ⟨0, hs⟩ +
          ((l + 1 : ℕ) : ℂ) * ζ ^ l * ζ ^ (s - 1) -
          ζ ^ (l + 1) * ampGenEigenvector s ζ ⟨0, hs⟩ =
          ((l + 1 : ℕ) : ℂ) * ζ ^ l * ζ ^ (s - 1) by ring, ← hl_eq, hz_eq] at hle'
      linarith

/-- Power boundedness of $M(\xi)$ holds if and only if $\chi_{M(\xi)}$ satisfies the Dahlquist
root condition. -/
theorem mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition
    {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (ξ : ℂ) :
    ξ ∈ multistepStabilityRegion s α ↔
      LinearMultistep.SatisfiesDahlquistRootCondition (multistepAmpMatrix s α ξ).charpoly := by
  let M := multistepAmpMatrix s α ξ
  constructor
  · rintro ⟨B, hB⟩; by_contra hnot
    obtain ⟨v₀, hv₀⟩ := exists_unbounded_orbit_of_not_dahlquist hs α ξ hnot
    obtain ⟨l, hl⟩ := hv₀ (max 0 B * ‖v₀‖)
    exact not_lt_of_ge ((norm_le_pi_norm _ _).trans ((Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right ((hB (l + 1)).trans (le_max_right _ _)) (norm_nonneg _)))) hl
  · intro hroot
    obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix M
    obtain ⟨W, hW⟩ := Matrix.isSimilar_iff.mp hsim.symm
    let J := Matrix.jordanNormalMatrix r μ hsum
    have hM_pow : ∀ l : ℕ, M ^ l = W.val * J ^ l * W.inv := fun l ↦ by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [pow_succ, pow_succ, ih, ← hW]; simp only [mul_assoc]; congr 2
        rw [← mul_assoc W.inv W.val, W.inv_val, one_mul]
    have hblk_bd : ∀ i : Fin p, ∃ Ci : ℝ, 0 ≤ Ci ∧
        ∀ l : ℕ, ‖(Matrix.upperJordanBlock (r i) (μ i)) ^ l‖ ≤ Ci := fun i ↦ by
      obtain ⟨hμ_le, hμ_unit⟩ := hroot (μ i)
        (by simpa using jordan_block_eval_charpoly_eq_zero hr hsim i)
      rcases lt_or_eq_of_le hμ_le with hlt | heq1
      · exact jordanBlock_pow_bounded_of_norm_lt_one (r i) hlt
      · have hri1 : r i = 1 := by
          by_contra hne1
          have hri2 : 2 ≤ r i := by have := hr i; omega
          let e : (Σ j : Fin p, Fin (r j)) ≃ Fin s := finSigmaFinEquiv.trans (finCongr hsum)
          have hdvd : (Polynomial.X - Polynomial.C (μ i)) ^ (r i) ∣ J.charpoly := by
            rw [Matrix.charpoly_of_isUpperTriangular J
              (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum)]
            let S : Finset (Fin s) := Finset.univ.image (fun k : Fin (r i) ↦ e ⟨i, k⟩)
            have hprod_S : ∏ a ∈ S, (Polynomial.X - Polynomial.C (J a a)) =
                (Polynomial.X - Polynomial.C (μ i)) ^ (r i) := by
              rw [Finset.prod_image (fun a _ b _ hab ↦
                eq_of_heq (Sigma.ext_iff.mp (e.injective hab)).2)]
              have hdiag : ∀ k : Fin (r i), J (e ⟨i, k⟩) (e ⟨i, k⟩) = μ i := fun k ↦ by
                change Matrix.jordanNormalMatrix r μ hsum
                  (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩))
                  (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩)) = μ i
                rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
              simp [hdiag]
            exact hprod_S ▸ Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ S)
          obtain ⟨Q, hQ⟩ := (pow_dvd_pow (Polynomial.X - Polynomial.C (μ i)) hri2).trans
            (hsim.charpoly_eq ▸ hdvd)
          have hderiv0 : M.charpoly.derivative.eval (μ i) = 0 := by
            rw [hQ, derivative_mul, pow_two, derivative_mul, derivative_sub, derivative_X,
              derivative_C, sub_zero, one_mul]; simp
          exact hμ_unit heq1 (by simpa using hderiv0)
        refine ⟨1, zero_le_one, fun l ↦ ?_⟩
        rw [show (Matrix.upperJordanBlock (r i) (μ i)) ^ l =
            Matrix.diagonal (fun _ : Fin (r i) ↦ (μ i) ^ l) by
          rw [hri1, Matrix.upperJordanBlock_one, Matrix.diagonal_pow]; rfl,
          Matrix.linfty_opNorm_diagonal]
        have hpi : ‖fun _ : Fin (r i) ↦ (μ i) ^ l‖ = 1 := by
          rw [Pi.norm_def, hri1]; simp [heq1]
        exact hpi.le
    choose Ci hCi0 hCi using hblk_bd
    have hp_pos : 0 < p := by
      by_contra h0; have hp0 : p = 0 := by omega
      subst hp0; simp at hsum; omega
    let K_J : ℝ := Finset.univ.sup' ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩ Ci
    have hKJ0 : 0 ≤ K_J :=
      le_trans (hCi0 ⟨0, hp_pos⟩) (Finset.le_sup' Ci (Finset.mem_univ ⟨0, hp_pos⟩))
    refine ⟨‖W.val‖ * K_J * ‖W.inv‖, fun l ↦ ?_⟩
    rw [hM_pow l]
    have hJ_bd : ‖J ^ l‖ ≤ K_J := by
      rw [show J ^ l = Matrix.sigmaBlockDiag r hsum
        (fun i ↦ (Matrix.upperJordanBlock (r i) (μ i)) ^ l) by
          dsimp only [J]; rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_pow]]
      exact norm_sigmaBlockDiag_le_sup _ hKJ0 fun i ↦
        (hCi i l).trans (Finset.le_sup' Ci (Finset.mem_univ i))
    calc ‖W.val * J ^ l * W.inv‖ ≤ ‖W.val‖ * ‖J ^ l‖ * ‖W.inv‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖W.val‖ * K_J * ‖W.inv‖ := by gcongr

/-- Trajectory boundedness equivalence: $\xi \in \mathbb{C}$ lies in `multistepStabilityRegion s α`
if and only if `multistepLinearSeq s α 1 ξ μ₀` is bounded for every $\mu_0$. -/
theorem mem_multistepStabilityRegion_iff_forall_seq_bounded {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ)
    (ξ : ℂ) :
    ξ ∈ multistepStabilityRegion s α ↔
      ∀ μ₀ : Fin s → ℂ, ∃ C : ℝ, ∀ n : ℕ, ‖multistepLinearSeq s α 1 ξ μ₀ n‖ ≤ C := by
  constructor
  · rintro ⟨C, hC⟩ μ₀
    let init := multistepStateVec s (multistepLinearSeq s α 1 ξ μ₀) (s - 1)
    refine ⟨max ‖μ₀‖ (max 0 C * ‖init‖), fun n ↦ ?_⟩
    by_cases hn : n < s
    · rw [multistepLinearSeq_lt α 1 ξ μ₀ hn]
      exact (norm_le_pi_norm μ₀ ⟨n, hn⟩).trans (le_max_left _ _)
    · obtain ⟨l, rfl⟩ : ∃ l, n = s + l := ⟨n - s, by omega⟩
      have h0 : multistepLinearSeq s α 1 ξ μ₀ (s + l) =
          (multistepAmpMatrix s α ((1 : ℝ) * ξ) ^ (l + 1) *ᵥ init) ⟨0, hs⟩ := by
        simpa [multistepStateVec_apply] using
          congrFun (multistepStateVec_add_eq_pow_mulVec hs α 1 ξ μ₀ l) ⟨0, hs⟩
      rw [h0, Complex.ofReal_one, one_mul]
      exact (norm_le_pi_norm _ _).trans ((Matrix.linfty_opNorm_mulVec _ _).trans
        ((mul_le_mul_of_nonneg_right ((hC (l + 1)).trans (le_max_right _ _))
          (norm_nonneg _)).trans (le_max_right _ _)))
  · intro hbd; rw [mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition hs α ξ]
    by_contra hnot
    obtain ⟨v₀, hv₀⟩ := exists_unbounded_orbit_of_not_dahlquist hs α ξ hnot
    let μ₀ : Fin s → ℂ := fun r ↦ v₀ ⟨s - 1 - r.1, by omega⟩
    obtain ⟨C, hC⟩ := hbd μ₀; obtain ⟨l, hl⟩ := hv₀ C
    have hinit : multistepStateVec s (multistepLinearSeq s α 1 ξ μ₀) (s - 1) = v₀ := by
      ext r; have := r.isLt
      rw [multistepStateVec_apply, multistepLinearSeq_lt α 1 ξ μ₀ (by omega)]
      dsimp only [μ₀]; congr 1; exact Fin.ext (by dsimp; omega)
    have h0 : ((multistepAmpMatrix s α ξ ^ (l + 1) *ᵥ v₀) ⟨0, hs⟩) =
        multistepLinearSeq s α 1 ξ μ₀ (s + l) := by
      simpa [multistepStateVec_apply, hinit] using
        (congrFun (multistepStateVec_add_eq_pow_mulVec hs α 1 ξ μ₀ l) ⟨0, hs⟩).symm
    exact not_lt_of_ge (h0 ▸ hC (s + l)) hl

/-- Root-locus boundary curve of an explicit $s$-step multistep method. -/
noncomputable def stabilityBoundaryCurve (s : ℕ) (α : Fin s → ℝ) (θ : ℝ) : ℂ :=
  (Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) -
      Complex.exp (Complex.I * ((s - 1 : ℕ) : ℂ) * (θ : ℂ))) /
    ∑ l : Fin s, (α l : ℂ) * Complex.exp (Complex.I * ((s - 1 - l.1 : ℕ) : ℂ) * (θ : ℂ))

/-- Definitional unfolding of `stabilityBoundaryCurve`. -/
theorem stabilityBoundaryCurve_def (s : ℕ) (α : Fin s → ℝ) (θ : ℝ) :
    stabilityBoundaryCurve s α θ =
      (Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) -
          Complex.exp (Complex.I * ((s - 1 : ℕ) : ℂ) * (θ : ℂ))) /
        ∑ l : Fin s, (α l : ℂ) *
          Complex.exp (Complex.I * ((s - 1 - l.1 : ℕ) : ℂ) * (θ : ℂ)) :=
  rfl

/-- Sign-flipped boundary-curve quotient using denominator exponents `-i(s - 1 - l)θ` for
discrepancy witnessing. -/
noncomputable def paperLiteralBoundaryCurve (s : ℕ) (α : Fin s → ℝ) (θ : ℝ) : ℂ :=
  (Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) -
      Complex.exp (Complex.I * ((s - 1 : ℕ) : ℂ) * (θ : ℂ))) /
    ∑ l : Fin s, (α l : ℂ) * Complex.exp (-Complex.I * ((s - 1 - l.1 : ℕ) : ℂ) * (θ : ℂ))

/-- Definitional unfolding of `paperLiteralBoundaryCurve`. -/
theorem paperLiteralBoundaryCurve_def (s : ℕ) (α : Fin s → ℝ) (θ : ℝ) :
    paperLiteralBoundaryCurve s α θ =
      (Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) -
          Complex.exp (Complex.I * ((s - 1 : ℕ) : ℂ) * (θ : ℂ))) /
        ∑ l : Fin s, (α l : ℂ) *
          Complex.exp (-Complex.I * ((s - 1 - l.1 : ℕ) : ℂ) * (θ : ℂ)) :=
  rfl

/-- Exact root-locus characterization: when the boundary denominator at $\theta$ is nonzero,
$\zeta = e^{i\theta}$ is a root of $\chi_{M(\xi)}$ iff
$\xi = \mathrm{stabilityBoundaryCurve}\,s\,\alpha\,\theta$. -/
theorem eval_charpoly_exp_I_mul_eq_zero_iff {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (ξ : ℂ)
    (θ : ℝ)
    (hden : ∑ l : Fin s,
        (α l : ℂ) * Complex.exp (Complex.I * ((s - 1 - l.1 : ℕ) : ℂ) * (θ : ℂ)) ≠ 0) :
    (multistepAmpMatrix s α ξ).charpoly.eval (Complex.exp (Complex.I * (θ : ℂ))) = 0 ↔
      ξ = stabilityBoundaryCurve s α θ := by
  let ζ := Complex.exp (Complex.I * (θ : ℂ))
  have hpow : ∀ n : ℕ, ζ ^ n = Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) :=
    fun n ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
  have hev : (multistepAmpMatrix s α ξ).charpoly.eval ζ =
      Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) -
        Complex.exp (Complex.I * ((s - 1 : ℕ) : ℂ) * (θ : ℂ)) -
        ξ * ∑ l : Fin s,
          (α l : ℂ) * Complex.exp (Complex.I * ((s - 1 - l.1 : ℕ) : ℂ) * (θ : ℂ)) := by
    rw [charpoly_multistepAmpMatrix hs α ξ, eval_sub, eval_sub, eval_pow, eval_X, eval_mul,
      eval_C, eval_pow, eval_X, eval_finsetSum, ← Finset.add_sum_erase Finset.univ
        (fun l : Fin s ↦ (α l : ℂ) * Complex.exp (Complex.I * ((s - 1 - l.1 : ℕ) : ℂ) * (θ : ℂ)))
        (Finset.mem_univ ⟨0, hs⟩)]
    simp only [Nat.sub_zero, hpow]
    have hrest : (∑ j ∈ Finset.univ.erase ⟨0, hs⟩,
        (C ((α j : ℂ) * ξ) * X ^ (s - 1 - j.1)).eval ζ) =
        ξ * ∑ l ∈ Finset.univ.erase ⟨0, hs⟩,
          (α l : ℂ) * Complex.exp (Complex.I * ((s - 1 - l.1 : ℕ) : ℂ) * (θ : ℂ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [hpow]; ring
    rw [hrest]; ring
  rw [hev, stabilityBoundaryCurve_def, sub_eq_zero, eq_div_iff hden]
  exact ⟨fun h ↦ by linear_combination h.symm, fun h ↦ by linear_combination h.symm⟩

/-- Semidiscrete vector rollout generated by an explicit $s$-step multistep method on
$\mathbf{u}'(t) = D \mathbf{u}(t)$ with step size $h_t$. -/
def multistepVectorSeq {ι : Type*} [Fintype ι] (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix ι ι ℂ) (u₀ : Fin s → ι → ℂ) : ℕ → ι → ℂ
  | n =>
    if hn : n < s then u₀ ⟨n, hn⟩
    else if _hs : 0 < s then
      multistepVectorSeq s α h_t D u₀ (n - 1) +
        (h_t : ℂ) • ∑ l : Fin s,
          (α l : ℂ) • (D *ᵥ multistepVectorSeq s α h_t D u₀ (n - 1 - l.1))
    else 0
termination_by n => n
decreasing_by all_goals omega

/-- Definitional unfolding of `multistepVectorSeq`. -/
theorem multistepVectorSeq_def {ι : Type*} [Fintype ι] (s : ℕ) (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix ι ι ℂ) (u₀ : Fin s → ι → ℂ) (n : ℕ) :
    multistepVectorSeq s α h_t D u₀ n =
      if hn : n < s then u₀ ⟨n, hn⟩
      else if _hs : 0 < s then
        multistepVectorSeq s α h_t D u₀ (n - 1) +
          (h_t : ℂ) • ∑ l : Fin s,
            (α l : ℂ) • (D *ᵥ multistepVectorSeq s α h_t D u₀ (n - 1 - l.1))
      else 0 := by rw [multistepVectorSeq]

/-- Initial histories of `multistepVectorSeq` for $n < s$. -/
@[simp, grind =]
theorem multistepVectorSeq_lt {ι : Type*} [Fintype ι] {s : ℕ} (α : Fin s → ℝ) (h_t : ℝ)
    (D : Matrix ι ι ℂ) (u₀ : Fin s → ι → ℂ) {n : ℕ} (hn : n < s) :
    multistepVectorSeq s α h_t D u₀ n = u₀ ⟨n, hn⟩ := by
  rw [multistepVectorSeq_def]; split_ifs; rfl

/-- Recurrence relation satisfied by `multistepVectorSeq` for $m \ge s - 1$ ($1 \le s$). -/
theorem multistepVectorSeq_succ_of_le {ι : Type*} [Fintype ι] {s : ℕ} (hs : 1 ≤ s)
    (α : Fin s → ℝ) (h_t : ℝ) (D : Matrix ι ι ℂ) (u₀ : Fin s → ι → ℂ) {m : ℕ}
    (hm : s - 1 ≤ m) :
    multistepVectorSeq s α h_t D u₀ (m + 1) =
      multistepVectorSeq s α h_t D u₀ m +
        (h_t : ℂ) • ∑ l : Fin s,
          (α l : ℂ) • (D *ᵥ multistepVectorSeq s α h_t D u₀ (m - l.1)) := by
  rw [multistepVectorSeq_def]; split_ifs with h1 h2
  · omega
  · rfl
  · omega

/-- Unitary modal decoupling: $D = V \mathrm{diag}(\lambda) V^{\mathrm{H}}$ decouples
`multistepVectorSeq` via $\mathbf{w}(n) = V^{\mathrm{H}} \mathbf{u}(n)$ into independent scalar
multistep recurrences. -/
theorem multistepVectorSeq_unitary_modal_decoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (h_t : ℝ) (D : Matrix ι ι ℂ)
    (V : Matrix.unitaryGroup ι ℂ) (lam : ι → ℂ)
    (hdiag : (star (V : Matrix ι ι ℂ)) * D * (V : Matrix ι ι ℂ) = Matrix.diagonal lam)
    (u₀ : Fin s → ι → ℂ) (n : ℕ) (k : ι) :
    ((star (V : Matrix ι ι ℂ)) *ᵥ multistepVectorSeq s α h_t D u₀ n) k =
      multistepLinearSeq s α h_t (lam k)
        (fun r : Fin s ↦ ((star (V : Matrix ι ι ℂ)) *ᵥ u₀ r) k) n := by
  have hV_mul : (V : Matrix ι ι ℂ) * (star (V : Matrix ι ι ℂ)) = 1 :=
    Unitary.coe_mul_star_self V
  have hD_mode : ∀ v : ι → ℂ, ((star (V : Matrix ι ι ℂ)) *ᵥ (D *ᵥ v)) k =
      lam k * ((star (V : Matrix ι ι ℂ)) *ᵥ v) k := fun v ↦ by
    have heq : (star (V : Matrix ι ι ℂ)) *ᵥ (D *ᵥ v) =
        Matrix.diagonal lam *ᵥ ((star (V : Matrix ι ι ℂ)) *ᵥ v) := by
      calc (star (V : Matrix ι ι ℂ)) *ᵥ (D *ᵥ v)
          = (star (V : Matrix ι ι ℂ)) *ᵥ
              (D *ᵥ (((V : Matrix ι ι ℂ) * star (V : Matrix ι ι ℂ)) *ᵥ v)) := by
            rw [hV_mul, Matrix.one_mulVec]
        _ = ((star (V : Matrix ι ι ℂ)) * D * (V : Matrix ι ι ℂ)) *ᵥ
              ((star (V : Matrix ι ι ℂ)) *ᵥ v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Matrix.diagonal lam *ᵥ ((star (V : Matrix ι ι ℂ)) *ᵥ v) := by rw [hdiag]
    rw [heq, Matrix.mulVec_diagonal]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < s
    · rw [multistepVectorSeq_lt α h_t D u₀ hn, multistepLinearSeq_lt α h_t (lam k) _ hn]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : s - 1 ≤ m := by omega
      rw [multistepVectorSeq_succ_of_le hs α h_t D u₀ hm,
        multistepLinearSeq_succ_of_le hs α h_t (lam k) _ hm,
        Matrix.mulVec_add, Pi.add_apply, ih m (by omega), Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
      congr 2; rw [Matrix.mulVec_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hD_mode, ih (m - l.1) (by omega)]; ring

/-- Modal stability characterization: the unitary-diagonalizable semidiscrete rollout is uniformly
bounded for every initial history iff
$h_t \lambda_k \in \mathrm{multistepStabilityRegion}\,s\,\alpha$ for every eigenvalue
$\lambda_k$. -/
theorem multistepVectorSeq_bounded_iff_forall_mem_stabilityRegion {ι : Type*} [Fintype ι]
    [DecidableEq ι] {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (h_t : ℝ) (D : Matrix ι ι ℂ)
    (V : Matrix.unitaryGroup ι ℂ) (lam : ι → ℂ)
    (hdiag : (star (V : Matrix ι ι ℂ)) * D * (V : Matrix ι ι ℂ) = Matrix.diagonal lam) :
    (∀ u₀ : Fin s → ι → ℂ, ∃ C : ℝ, ∀ n : ℕ, ‖multistepVectorSeq s α h_t D u₀ n‖ ≤ C) ↔
      ∀ k : ι, (h_t : ℂ) * lam k ∈ multistepStabilityRegion s α := by
  have hV_mul : (V : Matrix ι ι ℂ) * (star (V : Matrix ι ι ℂ)) = 1 :=
    Unitary.coe_mul_star_self V
  have hmul_V : (star (V : Matrix ι ι ℂ)) * (V : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self V
  constructor
  · intro hbd k
    rw [mem_multistepStabilityRegion_iff_forall_seq_bounded hs α ((h_t : ℂ) * lam k)]
    intro w₀; let u₀ : Fin s → ι → ℂ := fun r ↦ (V : Matrix ι ι ℂ) *ᵥ Pi.single k (w₀ r)
    obtain ⟨C, hC⟩ := hbd u₀
    have hw_init : (fun r : Fin s ↦ ((star (V : Matrix ι ι ℂ)) *ᵥ u₀ r) k) = w₀ := by
      ext r; dsimp only [u₀]
      rw [Matrix.mulVec_mulVec, hmul_V, Matrix.one_mulVec, Pi.single_eq_same]
    refine ⟨‖(star (V : Matrix ι ι ℂ))‖ * max 0 C, fun n ↦ ?_⟩
    have hdec := multistepVectorSeq_unitary_modal_decoupling hs α h_t D V lam hdiag u₀ n k
    rw [hw_init] at hdec
    rw [multistepLinearSeq_eq_of_mul_eq s α (h₁ := 1) (h₂ := h_t) (z₁ := (h_t : ℂ) * lam k)
      (z₂ := lam k) (by simp) w₀ n, ← hdec]
    exact (norm_le_pi_norm _ k).trans ((Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_left ((hC n).trans (le_max_right _ _)) (norm_nonneg _)))
  · intro hreg u₀
    by_cases hι : Nonempty ι
    · obtain ⟨k₀⟩ := hι
      have hmode_bd : ∀ k : ι, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ n : ℕ,
          ‖((star (V : Matrix ι ι ℂ)) *ᵥ multistepVectorSeq s α h_t D u₀ n) k‖ ≤ Ck := fun k ↦ by
        obtain ⟨Ck, hCk⟩ := (mem_multistepStabilityRegion_iff_forall_seq_bounded hs α
          ((h_t : ℂ) * lam k)).mp (hreg k) (fun r ↦ ((star (V : Matrix ι ι ℂ)) *ᵥ u₀ r) k)
        refine ⟨max 0 Ck, le_max_left _ _, fun n ↦ ?_⟩
        rw [multistepVectorSeq_unitary_modal_decoupling hs α h_t D V lam hdiag u₀ n k,
          ← multistepLinearSeq_eq_of_mul_eq s α (h₁ := 1) (h₂ := h_t)
            (z₁ := (h_t : ℂ) * lam k) (z₂ := lam k) (by simp)]
        exact (hCk n).trans (le_max_right _ _)
      choose Ck hCk0 hCk using hmode_bd
      let M_w : ℝ := Finset.univ.sup' ⟨k₀, Finset.mem_univ k₀⟩ Ck
      have hMw0 : 0 ≤ M_w := le_trans (hCk0 k₀) (Finset.le_sup' Ck (Finset.mem_univ k₀))
      refine ⟨‖(V : Matrix ι ι ℂ)‖ * M_w, fun n ↦ ?_⟩
      rw [show multistepVectorSeq s α h_t D u₀ n = (V : Matrix ι ι ℂ) *ᵥ
          ((star (V : Matrix ι ι ℂ)) *ᵥ multistepVectorSeq s α h_t D u₀ n) by
        rw [Matrix.mulVec_mulVec, hV_mul, Matrix.one_mulVec]]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left
        ((pi_norm_le_iff_of_nonneg hMw0).mpr fun k ↦
          (hCk k n).trans (Finset.le_sup' Ck (Finset.mem_univ k))) (norm_nonneg _))
    · exact ⟨0, fun n ↦ (pi_norm_le_iff_of_nonneg le_rfl).mpr fun k ↦ False.elim (hι ⟨k⟩)⟩

end LinearStability

end Papers.arxiv_2503_19036
