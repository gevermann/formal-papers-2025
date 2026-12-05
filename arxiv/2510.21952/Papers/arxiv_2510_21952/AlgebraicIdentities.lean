module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Samuel Zhou, Gregory W.
   Wornell, "Revisiting Orbital Minimization Method for Neural Operator Decomposition",
   arXiv:2510.21952 (v1), https://arxiv.org/abs/2510.21952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21952.Defs
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Real.Star
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Interval.Finset.SuccPred

/-!
# Algebraic Identities and Structural Properties of OMM

This module establishes the foundational algebraic identities and structural properties of the
orbital minimization method (OMM) objectives defined in `Papers.«arxiv-2510.21952».Defs`.

All declarations live in `namespace Papers.«arxiv-2510.21952»` under standard Lean axioms.

## Main declarations

* `one_sub_mul_transpose_pow`, `ommObj_eq_ommTildeObj`, `ommObj_eq_ommBinomialObj`,
  `ommOneObj_eq_ommObj_one`, `ommOneObj_eq_ommTildeObj_one`, `ommOneObj_eq_ommBinomialObj_one`:
  unconditional equivalences among the trace-power, Neumann-series, expanded binomial, and
  first-order matrix OMM objectives.
* `lagrangianObj`, `neg_lagrangianObj_eq_ommOneObj`, `kkt_multiplier_eq`: Lagrange multiplier
  motivation for the OMM-1 objective.
* `ommOneObj_smul_eigenvector`, `ommObj_one_smul_eigenvector`,
  `tendsto_ommObj_one_atBot_of_neg_eigenvalue`, `posSemidef_add_smul_one`,
  `posSemidef_add_smul_one_of_dotProduct`: divergence for negative eigenvalues and PSD spectrum
  shifting.
* `ommObj_one_add_smul_one`, `ommObj_one_add_smul_one_frobenius`,
  `isMinOn_ommObj_one_shift_iff`, `isMinOn_ommObj_one_shift_frobenius_iff`,
  `trace_transpose_mul_sub_one_sq_eq_zero_of_proj`,
  `isMinOn_ommObj_one_add_smul_one_iff_of_exists_orth_min`: equivalence between orthonormality
  Frobenius regularization and spectrum shifting, and preservation of global optima.
* `integral_norm_sub_proj_sq_eq_trace`, `integral_norm_sub_proj_sq_id_eq_trace`,
  `integral_norm_sub_proj_sq_eq_trace_covMatrix`: connection between OMM-1 and PCA
  reconstruction error via `ProbabilityTheory.secondMomentMatrix` and `TauCeti.covMatrix`.
* `jointDensity`, `marginalDensity`, `cdkMatrix`, `cdkMatrix_isSymm`, `cdkMatrix_posSemidef`,
  `cdkMatrix_posSemidef_of_pos`: symmetry and positive semidefiniteness of the canonical
  dependence kernel (CDK).
* `opOmmInvObj_eq_opOmmOneObj_symm`: inverse-operator OMM-1 identity for invertible linear maps.

## Source correspondence

Formalizes the algebraic identities and remarks in
`neurips_2025.tex` (`arXiv:2510.21952v1`) across Sections
2.2.1–2.2.3, Section 3.2.2, Section 3.3, and Appendix A.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21952

open Matrix Finset MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Matrix OMM-p Unconditional Equivalences -/

section MatrixEquiv

private theorem mul_transpose_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι κ ℝ) (j : ℕ) :
    (V * Vᵀ) ^ (j + 1) = V * (Vᵀ * V) ^ j * Vᵀ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    simp only [pow_succ, Matrix.mul_assoc]

private theorem one_sub_pow_eq_sum {R : Type*} [Ring R] [Algebra ℝ R] (X : R) (n : ℕ) :
    (1 - X) ^ n = ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ j * (n.choose j : ℝ)) • X ^ j := by
  rw [sub_eq_neg_add, (Commute.one_right (-X)).add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, ← neg_one_smul ℝ X, smul_pow, ← nsmul_eq_mul',
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (n.choose j : ℝ)]

/-- Unconditional Neumann-series polynomial identity
`(I_d - V V^T)^n = I_d - V (\sum_{i=0}^{n-1} (I_k - V^T V)^i) V^T` without requiring
invertibility of `V^T V`. -/
theorem one_sub_mul_transpose_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι κ ℝ) (n : ℕ) :
    ((1 : Matrix ι ι ℝ) - V * Vᵀ) ^ n =
      (1 : Matrix ι ι ℝ) -
        V * (∑ i ∈ Finset.range n, ((1 : Matrix κ κ ℝ) - Vᵀ * V) ^ i) * Vᵀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    set S : Matrix κ κ ℝ := ∑ i ∈ Finset.range n, ((1 : Matrix κ κ ℝ) - Vᵀ * V) ^ i
    have hsum : ∑ i ∈ Finset.range (n + 1), ((1 : Matrix κ κ ℝ) - Vᵀ * V) ^ i =
        1 + ((1 : Matrix κ κ ℝ) - Vᵀ * V) * S := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
    rw [pow_succ', ih, hsum]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
    abel

/-- Unconditional equivalence `\mathcal{L}_{\mathrm{omm}}^{(p)}(V) =
\tilde{\mathcal{L}}_{\mathrm{omm}}^{(p)}(V)` between the trace-power and Neumann-series forms of
matrix OMM-`p`. -/
theorem ommObj_eq_ommTildeObj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommObj p A V = ommTildeObj p A V := by
  rw [ommObj_def, ommTildeObj_def, ommNeumannPoly_def, one_sub_mul_transpose_pow]
  set Q : Matrix κ κ ℝ := ∑ i ∈ Finset.range (2 * p), ((1 : Matrix κ κ ℝ) - Vᵀ * V) ^ i
  rw [sub_mul, one_mul, Matrix.trace_sub, sub_sub_cancel_left]
  congr 1
  calc
    (V * Q * Vᵀ * A).trace = (V * (Q * (Vᵀ * A))).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * (Vᵀ * A) * V).trace := Matrix.trace_mul_comm V (Q * (Vᵀ * A))
    _ = (Q * (Vᵀ * A * V)).trace := by simp only [Matrix.mul_assoc]

/-- Unconditional equivalence between the trace-power form `\mathcal{L}_{\mathrm{omm}}^{(p)}(V)`
and its expanded binomial polynomial form. -/
theorem ommObj_eq_ommBinomialObj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommObj p A V = ommBinomialObj p A V := by
  rw [ommObj_def, ommBinomialObj_def, one_sub_pow_eq_sum, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (2 * p)), zero_add,
    Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul, add_mul, one_mul,
    Matrix.trace_add, add_sub_cancel_left, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [Nat.add_sub_cancel, mul_transpose_pow]
  congr 1
  calc
    (V * (Vᵀ * V) ^ m * Vᵀ * A).trace
      = (V * ((Vᵀ * V) ^ m * (Vᵀ * A))).trace := by simp only [Matrix.mul_assoc]
    _ = ((Vᵀ * V) ^ m * (Vᵀ * A) * V).trace := Matrix.trace_mul_comm V ((Vᵀ * V) ^ m * (Vᵀ * A))
    _ = ((Vᵀ * V) ^ m * (Vᵀ * A * V)).trace := by simp only [Matrix.mul_assoc]

/-- The first-order matrix OMM objective equals the Neumann-series OMM-1 objective. -/
theorem ommOneObj_eq_ommTildeObj_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommOneObj A V = ommTildeObj 1 A V := by
  rw [ommOneObj_def, ommTildeObj_def, ommNeumannPoly_def]
  congr 2
  rw [mul_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    ← one_add_one_eq_two, add_smul, one_smul]
  abel_nf

/-- The first-order matrix OMM objective equals the trace-power OMM-1 objective. -/
theorem ommOneObj_eq_ommObj_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommOneObj A V = ommObj 1 A V := by
  rw [ommOneObj_eq_ommTildeObj_one, ommObj_eq_ommTildeObj]

/-- The first-order matrix OMM objective equals the expanded binomial OMM-1 objective. -/
theorem ommOneObj_eq_ommBinomialObj_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommOneObj A V = ommBinomialObj 1 A V := by
  have hmat : ∑ j ∈ Finset.Icc 1 (2 * 1),
      ((-1 : ℝ) ^ j * (Nat.choose (2 * 1) j : ℝ)) • (Vᵀ * V) ^ (j - 1) =
      -((2 : ℝ) • (1 : Matrix κ κ ℝ) - Vᵀ * V) := by
    rw [mul_one, Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
    have h1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
    have h2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    have h3 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [h1, h2]
    simp only [Nat.sub_self, Nat.add_sub_cancel, pow_zero, pow_one, h3, neg_mul, one_mul,
      neg_smul, one_smul, ← one_add_one_eq_two, add_smul]
    abel
  rw [ommOneObj_def, ommBinomialObj_def, hmat, neg_mul, Matrix.trace_neg]

end MatrixEquiv

/-! ### 2. Lagrange Multiplier Motivation -/

section Lagrange

/-- The Lagrangian `\mathrm{tr}(V^T A V) - \mathrm{tr}(\Xi (V^T V - I_k))` for the constrained
multicolumn Rayleigh quotient problem. -/
def lagrangianObj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) (Ξ : Matrix κ κ ℝ) : ℝ :=
  (Vᵀ * A * V).trace - (Ξ * (Vᵀ * V - 1)).trace

/-- Definitional unfolding for `lagrangianObj`. -/
theorem lagrangianObj_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) (Ξ : Matrix κ κ ℝ) :
    lagrangianObj A V Ξ = (Vᵀ * A * V).trace - (Ξ * (Vᵀ * V - 1)).trace :=
  (rfl)

/-- Substituting the optimal Lagrange multiplier `\Xi = V^T A V` into the negative Lagrangian
yields the first-order OMM objective. -/
theorem neg_lagrangianObj_eq_ommOneObj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    -(lagrangianObj A V (Vᵀ * A * V)) = ommOneObj A V := by
  rw [lagrangianObj_def, ommOneObj_def, Matrix.trace_mul_comm (Vᵀ * A * V) (Vᵀ * V - 1)]
  have h : (2 : ℝ) • (1 : Matrix κ κ ℝ) - Vᵀ * V = 1 - (Vᵀ * V - 1) := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
    abel
  conv_rhs => rw [h, sub_mul, one_mul, Matrix.trace_sub]

/-- Under the orthonormality constraint `V^T V = I_k`, the stationarity equation `A V = V \Xi`
forces the Lagrange multiplier to equal `\Xi = V^T A V`. -/
theorem kkt_multiplier_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {V : Matrix ι κ ℝ} {Ξ : Matrix κ κ ℝ}
    (hV : Vᵀ * V = 1) (hstat : A * V = V * Ξ) :
    Ξ = Vᵀ * A * V := by
  calc
    Ξ = 1 * Ξ := (one_mul Ξ).symm
    _ = (Vᵀ * V) * Ξ := by rw [hV]
    _ = Vᵀ * (V * Ξ) := Matrix.mul_assoc Vᵀ V Ξ
    _ = Vᵀ * (A * V) := by rw [hstat]
    _ = Vᵀ * A * V := (Matrix.mul_assoc Vᵀ A V).symm

end Lagrange

/-! ### 3. Non-PSD Spectrum Divergence and Spectrum Shift -/

section SpectrumShift

private theorem rankOne_transpose_mul_self {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw_norm : w ⬝ᵥ w = 1) (c : ℝ) :
    let V : Matrix ι (Fin 1) ℝ := Matrix.of fun r _ ↦ c * w r
    Vᵀ * V = (c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro V
  ext i j
  fin_cases i; fin_cases j
  simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  calc
    ∑ x : ι, c * w x * (c * w x) = c ^ 2 * ∑ x : ι, w x * w x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    _ = c ^ 2 := by
      rw [show (∑ x : ι, w x * w x) = w ⬝ᵥ w from rfl, hw_norm, mul_one]

private theorem rankOne_transpose_mul_mul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {w : ι → ℝ} {lam : ℝ} (hw : A *ᵥ w = lam • w) (hw_norm : w ⬝ᵥ w = 1) (c : ℝ) :
    let V : Matrix ι (Fin 1) ℝ := Matrix.of fun r _ ↦ c * w r
    Vᵀ * A * V = (c ^ 2 * lam) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro V
  ext i j
  fin_cases i; fin_cases j
  rw [Matrix.mul_assoc Vᵀ A V]
  simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hrow (r : ι) : ∑ x : ι, A r x * (c * w x) = c * (lam * w r) := by
    have h := congrFun hw r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    calc
      ∑ x : ι, A r x * (c * w x) = c * ∑ x : ι, A r x * w x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = c * (lam * w r) := by rw [h]
  simp_rw [hrow]
  calc
    ∑ r : ι, c * w r * (c * (lam * w r)) = c ^ 2 * lam * ∑ r : ι, w r * w r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ = c ^ 2 * lam := by
      rw [show (∑ r : ι, w r * w r) = w ⬝ᵥ w from rfl, hw_norm, mul_one]

/-- Evaluating `ommOneObj` along a scaled unit eigenvector `c w` yields `(1 - c^2)^2 \lambda -
\lambda`. -/
theorem ommOneObj_smul_eigenvector {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {w : ι → ℝ}
    {lam : ℝ} (hw : A *ᵥ w = lam • w) (hw_norm : w ⬝ᵥ w = 1) (c : ℝ) :
    ommOneObj A (Matrix.of fun r (_ : Fin 1) ↦ c * w r) = (1 - c ^ 2) ^ 2 * lam - lam := by
  rw [ommOneObj_def, rankOne_transpose_mul_self w hw_norm c,
    rankOne_transpose_mul_mul hw hw_norm c]
  have h1 : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (c ^ 2) • 1 =
      (2 - c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [sub_smul]
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  simp only [Nat.cast_one, smul_eq_mul]
  ring

/-- Evaluating `ommObj 1` along a scaled unit eigenvector `c w` yields `(1 - c^2)^2 \lambda -
\lambda`. -/
theorem ommObj_one_smul_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} (hw : A *ᵥ w = lam • w)
    (hw_norm : w ⬝ᵥ w = 1) (c : ℝ) :
    ommObj 1 A (Matrix.of fun r (_ : Fin 1) ↦ c * w r) = (1 - c ^ 2) ^ 2 * lam - lam := by
  rw [← ommOneObj_eq_ommObj_one, ommOneObj_smul_eigenvector hw hw_norm c]

/-- If `A` has a negative eigenvalue `\lambda < 0` with unit eigenvector `w`, then
`\mathcal{L}_{\mathrm{omm}}^{(1)}(c w) \to -\infty` as `c \to +\infty`. -/
theorem tendsto_ommObj_one_atBot_of_neg_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {w : ι → ℝ} {lam : ℝ} (hlam : lam < 0) (hw : A *ᵥ w = lam • w)
    (hw_norm : w ⬝ᵥ w = 1) :
    Filter.Tendsto (fun c : ℝ ↦ ommObj 1 A (Matrix.of fun r (_ : Fin 1) ↦ c * w r))
      Filter.atTop Filter.atBot := by
  simp_rw [ommObj_one_smul_eigenvector hw hw_norm]
  have hsq : Filter.Tendsto (fun c : ℝ ↦ c ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by decide)
  have hsub : Filter.Tendsto (fun c : ℝ ↦ c ^ 2 - 1) Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using hsq.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hsq2 : Filter.Tendsto (fun c : ℝ ↦ (1 - c ^ 2) ^ 2) Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun c : ℝ ↦ (c ^ 2 - 1) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by decide)).comp hsub
    refine hpow.congr (fun c ↦ ?_)
    ring
  have hmul : Filter.Tendsto (fun c : ℝ ↦ lam * (1 - c ^ 2) ^ 2) Filter.atTop Filter.atBot :=
    hsq2.const_mul_atTop_of_neg hlam
  have hfinal : Filter.Tendsto (fun c : ℝ ↦ lam * (1 - c ^ 2) ^ 2 - lam)
      Filter.atTop Filter.atBot := by
    simpa only [sub_eq_add_neg] using hmul.atBot_add (tendsto_const_nhds (x := -lam))
  refine hfinal.congr (fun c ↦ ?_)
  ring

/-- Shifting a real Hermitian matrix `A` whose eigenvalues are all at least `-\kappa` by
`\kappa I` yields a positive semidefinite matrix `A + \kappa I`. -/
theorem posSemidef_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {s : ℝ} (hs : ∀ i, -s ≤ hA.eigenvalues i) :
    (A + s • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have hdiag : (Matrix.diagonal fun i ↦ hA.eigenvalues i + s).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by dsimp; linarith [hs i]
  have hspec : A + s • (1 : Matrix ι ι ℝ) =
      (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        (Matrix.diagonal fun i ↦ hA.eigenvalues i + s) *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
    have hA_eq := hA.spectral_theorem
    have hid : (1 : Matrix ι ι ℝ) =
        (hA.eigenvectorUnitary : Matrix ι ι ℝ) * 1 *
          (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
      have hu : (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
          (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
      rw [mul_one, hu]
    have hdiag_add : Matrix.diagonal (fun i ↦ hA.eigenvalues i + s) =
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) + s • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← hid]
    conv_lhs => rw [hA_eq]
    rfl
  rw [hspec]
  exact hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι ℝ)

/-- Shifting a real Hermitian matrix `A` satisfying `x^T A x \ge -\kappa x^T x` for all `x`
yields a positive semidefinite matrix `A + \kappa I`. -/
theorem posSemidef_add_smul_one_of_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {s : ℝ}
    (hs : ∀ x : ι → ℝ, -s * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    (A + s • (1 : Matrix ι ι ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · exact hA.add ((Matrix.isHermitian_one).smul (IsSelfAdjoint.all s))
  · simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [hs x]

end SpectrumShift

/-! ### 4. Equivalence of Regularization and Spectrum Shift -/

section Regularization

private theorem gram_sub_one_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℝ) :
    (Vᵀ * V - (1 : Matrix κ κ ℝ))ᵀ * (Vᵀ * V - 1) =
      (Vᵀ * V) * (Vᵀ * V) - (Vᵀ * V + Vᵀ * V) + 1 := by
  have hsym : (Vᵀ * V - (1 : Matrix κ κ ℝ))ᵀ = Vᵀ * V - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  rw [hsym]
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  abel

private theorem one_sub_mul_transpose_sq_sub_one_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V : Matrix ι κ ℝ) :
    (((1 : Matrix ι ι ℝ) - V * Vᵀ) ^ 2 - 1).trace =
      ((Vᵀ * V - 1)ᵀ * (Vᵀ * V - 1)).trace - (Fintype.card κ : ℝ) := by
  have hL : ((1 : Matrix ι ι ℝ) - V * Vᵀ) ^ 2 - 1 =
      -(V * Vᵀ + V * Vᵀ) + (V * Vᵀ) * (V * Vᵀ) := by
    rw [sq]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [hL, gram_sub_one_sq]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_one]
  have htr1 : (V * Vᵀ).trace = (Vᵀ * V).trace := Matrix.trace_mul_comm V Vᵀ
  have htr2 : (V * Vᵀ * (V * Vᵀ)).trace = (Vᵀ * V * (Vᵀ * V)).trace := by
    calc
      (V * Vᵀ * (V * Vᵀ)).trace = (V * (Vᵀ * (V * Vᵀ))).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᵀ * (V * Vᵀ) * V).trace := Matrix.trace_mul_comm V (Vᵀ * (V * Vᵀ))
      _ = (Vᵀ * V * (Vᵀ * V)).trace := by simp only [Matrix.mul_assoc]
  rw [htr1, htr2]
  ring

/-- Spectrum-shifting `A` to `A + c I_d` in OMM-1 equals adding the trace-squared orthonormality
penalty `c \mathrm{tr}((V^T V - I_k)^T (V^T V - I_k)) - c k`. -/
theorem ommObj_one_add_smul_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) (c : ℝ) :
    ommObj 1 (A + c • (1 : Matrix ι ι ℝ)) V =
      ommObj 1 A V + c * ((Vᵀ * V - 1)ᵀ * (Vᵀ * V - 1)).trace -
        c * (Fintype.card κ : ℝ) := by
  rw [ommObj_def, ommObj_def, mul_one]
  simp only [mul_add, Matrix.mul_smul, mul_one, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul]
  have htr := one_sub_mul_transpose_sq_sub_one_trace V
  rw [Matrix.trace_sub, Matrix.trace_one] at htr
  linear_combination c * htr

open scoped Matrix.Norms.Frobenius in
/-- Spectrum-shifting `A` to `A + c I_d` in OMM-1 equals adding the squared Frobenius penalty
`c \|V^T V - I_k\|_F^2 - c k`. -/
theorem ommObj_one_add_smul_one_frobenius {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) (c : ℝ) :
    ommObj 1 (A + c • (1 : Matrix ι ι ℝ)) V =
      ommObj 1 A V + c * ‖Vᵀ * V - 1‖ ^ 2 - c * (Fintype.card κ : ℝ) := by
  rw [ommObj_one_add_smul_one]
  have hnorm : ‖Vᵀ * V - 1‖ ^ 2 = ((Vᵀ * V - 1)ᵀ * (Vᵀ * V - 1)).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    rfl
  rw [hnorm]

/-- Global minimizers of `ommObj 1 (A + c I_d)` coincide with global minimizers of the
trace-penalty regularized OMM-1 objective. -/
theorem isMinOn_ommObj_one_shift_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (c : ℝ) (V : Matrix ι κ ℝ) :
    IsMinOn (ommObj 1 (A + c • (1 : Matrix ι ι ℝ))) Set.univ V ↔
      IsMinOn (fun U ↦ ommObj 1 A U + c * ((Uᵀ * U - 1)ᵀ * (Uᵀ * U - 1)).trace)
        Set.univ V := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_const]
  refine forall_congr' fun U ↦ ?_
  rw [ommObj_one_add_smul_one, ommObj_one_add_smul_one]
  constructor <;> intro h <;> linarith

open scoped Matrix.Norms.Frobenius in
/-- Global minimizers of `ommObj 1 (A + c I_d)` coincide with global minimizers of the
Frobenius-regularized OMM-1 objective. -/
theorem isMinOn_ommObj_one_shift_frobenius_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (c : ℝ) (V : Matrix ι κ ℝ) :
    IsMinOn (ommObj 1 (A + c • (1 : Matrix ι ι ℝ))) Set.univ V ↔
      IsMinOn (fun U ↦ ommObj 1 A U + c * ‖Uᵀ * U - 1‖ ^ 2) Set.univ V := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_const]
  refine forall_congr' fun U ↦ ?_
  rw [ommObj_one_add_smul_one_frobenius, ommObj_one_add_smul_one_frobenius]
  constructor <;> intro h <;> linarith

open scoped Matrix.Norms.Frobenius in
/-- If `V V^T` is an orthogonal projection of trace `k = |κ|`, then `\|V^T V - I_k\|_F^2 = 0`
and hence `V^T V = I_k`. -/
theorem trace_transpose_mul_sub_one_sq_eq_zero_of_proj {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι κ ℝ) (hproj : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ)
    (htr : (V * Vᵀ).trace = (Fintype.card κ : ℝ)) :
    ((Vᵀ * V - 1)ᵀ * (Vᵀ * V - 1)).trace = 0 ∧ Vᵀ * V = 1 := by
  have htr1 : (Vᵀ * V).trace = (Fintype.card κ : ℝ) := by
    rw [Matrix.trace_mul_comm Vᵀ V, htr]
  have htr2 : ((Vᵀ * V) * (Vᵀ * V)).trace = (Fintype.card κ : ℝ) := by
    calc
      ((Vᵀ * V) * (Vᵀ * V)).trace
        = (Vᵀ * (V * Vᵀ * V)).trace := by simp only [Matrix.mul_assoc]
      _ = ((V * Vᵀ * V) * Vᵀ).trace := Matrix.trace_mul_comm Vᵀ (V * Vᵀ * V)
      _ = ((V * Vᵀ) * (V * Vᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (V * Vᵀ).trace := by rw [hproj]
      _ = (Fintype.card κ : ℝ) := htr
  have htrace_zero : ((Vᵀ * V - 1)ᵀ * (Vᵀ * V - 1)).trace = 0 := by
    rw [gram_sub_one_sq]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, htr1, htr2]
    ring
  refine ⟨htrace_zero, ?_⟩
  have hnorm_sq : ‖Vᵀ * V - 1‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    exact htrace_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

open scoped Matrix.Norms.Frobenius in
/-- When `ommObj 1 A` admits an orthonormal global minimizer (`V_0^T V_0 = I_k`), shifting `A` to
`A + c I_d` for `c > 0` preserves the exact set of global minimizers. -/
theorem isMinOn_ommObj_one_add_smul_one_iff_of_exists_orth_min {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hmin : ∃ V₀ : Matrix ι κ ℝ, IsMinOn (ommObj 1 A) Set.univ V₀ ∧ V₀ᵀ * V₀ = 1)
    (V : Matrix ι κ ℝ) :
    IsMinOn (ommObj 1 (A + c • (1 : Matrix ι ι ℝ))) Set.univ V ↔
      IsMinOn (ommObj 1 A) Set.univ V ∧ Vᵀ * V = 1 := by
  obtain ⟨V₀, hV₀_min, hV₀_orth⟩ := hmin
  rw [isMinOn_ommObj_one_shift_frobenius_iff]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_const]
  constructor
  · intro hV
    have hle_V₀ : ommObj 1 A V + c * ‖Vᵀ * V - 1‖ ^ 2 ≤ ommObj 1 A V₀ := by
      simpa [hV₀_orth] using hV V₀
    have hpen_nonneg : 0 ≤ c * ‖Vᵀ * V - 1‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hV₀_le : ommObj 1 A V₀ ≤ ommObj 1 A V := hV₀_min (Set.mem_univ V)
    have hpen_zero : c * ‖Vᵀ * V - 1‖ ^ 2 = 0 := by linarith
    have hnorm_sq_zero : ‖Vᵀ * V - 1‖ ^ 2 = 0 := (mul_eq_zero.mp hpen_zero).resolve_left hc.ne'
    have hV_orth : Vᵀ * V = 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq_zero))
    refine ⟨fun U ↦ ?_, hV_orth⟩
    exact (by linarith : ommObj 1 A V ≤ ommObj 1 A V₀).trans (hV₀_min (Set.mem_univ U))
  · rintro ⟨hV_min, hV_orth⟩ U
    have hVU : ommObj 1 A V ≤ ommObj 1 A U := hV_min U
    have hpen_nonneg : 0 ≤ c * ‖Uᵀ * U - 1‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    rw [hV_orth, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    linarith

end Regularization

/-! ### 5. Connection to PCA -/

section PCA

/-- PCA reconstruction identity: for any square-integrable random vector
`X : Ω → EuclideanSpace ℝ ι`, the expected squared reconstruction error
`\int \|X \omega - V V^T X \omega\|^2 \, d\mu` equals
`\mathrm{tr}((I_d - V V^T)^2 M)` where `M = ProbabilityTheory.secondMomentMatrix \mu X`. -/
theorem integral_norm_sub_proj_sq_eq_trace {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Fintype κ] {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (V : Matrix ι κ ℝ) :
    ∫ ω : Ω, ‖X ω - WithLp.toLp 2 ((V * Vᵀ) *ᵥ (X ω).ofLp)‖ ^ 2 ∂μ =
      (((1 : Matrix ι ι ℝ) - V * Vᵀ) ^ 2 * ProbabilityTheory.secondMomentMatrix μ X).trace := by
  let R : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - V * Vᵀ
  have hR_sym : Rᵀ = R := by
    simp [R, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpt (ω : Ω) :
      X ω - WithLp.toLp 2 ((V * Vᵀ) *ᵥ (X ω).ofLp) = R.toEuclideanLin (X ω) := by
    ext i
    simp [R, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp_rw [hpt]
  rw [ProbabilityTheory.integral_norm_mulVec_sq hX R, hR_sym, ← sq]

/-- Measure-on-`EuclideanSpace` specialization of `integral_norm_sub_proj_sq_eq_trace`:
when `\int \|x\|^2 \, d\mu < \infty`, the expected squared reconstruction error equals
`\mathrm{tr}((I_d - V V^T)^2 M)` with `M = ProbabilityTheory.secondMomentMatrix \mu id`. -/
theorem integral_norm_sub_proj_sq_id_eq_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ)
    (V : Matrix ι κ ℝ) :
    ∫ x : EuclideanSpace ℝ ι, ‖x - WithLp.toLp 2 ((V * Vᵀ) *ᵥ x.ofLp)‖ ^ 2 ∂μ =
      (((1 : Matrix ι ι ℝ) - V * Vᵀ) ^ 2 *
        ProbabilityTheory.secondMomentMatrix μ id).trace := by
  have hid : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 μ :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 hμ
  simpa using integral_norm_sub_proj_sq_eq_trace hid V

/-- Mean-zero covariance PCA identity: for a mean-zero square-integrable random vector `X` on a
probability space, `\int \|X - V V^T X\|^2 \, d\mu = \mathrm{tr}((I_d - V V^T)^2 \mathrm{Cov}(X))`.
-/
theorem integral_norm_sub_proj_sq_eq_trace_covMatrix {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (V : Matrix ι κ ℝ) :
    ∫ ω : Ω, ‖X ω - WithLp.toLp 2 ((V * Vᵀ) *ᵥ (X ω).ofLp)‖ ^ 2 ∂μ =
      (((1 : Matrix ι ι ℝ) - V * Vᵀ) ^ 2 * TauCeti.covMatrix (μ.map X)).trace := by
  rw [integral_norm_sub_proj_sq_eq_trace hX V,
    ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hX, hmean]
  simp

end PCA

/-! ### 6. Canonical Dependence Kernel (CDK) PSD Property -/

section CDK

/-- Joint augmentation density `p(t_1, t_2) = \sum_x p(x) q(t_1 | x) q(t_2 | x)`. -/
def jointDensity {χ τ : Type*} [Fintype χ] (pX : χ → ℝ) (q : χ → τ → ℝ) (t₁ t₂ : τ) : ℝ :=
  ∑ x : χ, pX x * q x t₁ * q x t₂

/-- Definitional unfolding for `jointDensity`. -/
theorem jointDensity_def {χ τ : Type*} [Fintype χ] (pX : χ → ℝ) (q : χ → τ → ℝ)
    (t₁ t₂ : τ) :
    jointDensity pX q t₁ t₂ = ∑ x : χ, pX x * q x t₁ * q x t₂ :=
  (rfl)

/-- Marginal augmentation density `p(t) = \sum_x p(x) q(t | x)`. -/
def marginalDensity {χ τ : Type*} [Fintype χ] (pX : χ → ℝ) (q : χ → τ → ℝ) (t : τ) : ℝ :=
  ∑ x : χ, pX x * q x t

/-- Definitional unfolding for `marginalDensity`. -/
theorem marginalDensity_def {χ τ : Type*} [Fintype χ] (pX : χ → ℝ) (q : χ → τ → ℝ) (t : τ) :
    marginalDensity pX q t = ∑ x : χ, pX x * q x t :=
  (rfl)

/-- The canonical dependence kernel (CDK) matrix `k(t_1, t_2) = p(t_1, t_2) / (p(t_1) p(t_2))`. -/
def cdkMatrix {χ τ : Type*} [Fintype χ] (pX : χ → ℝ) (q : χ → τ → ℝ) : Matrix τ τ ℝ :=
  Matrix.of fun t₁ t₂ ↦
    jointDensity pX q t₁ t₂ / (marginalDensity pX q t₁ * marginalDensity pX q t₂)

/-- Definitional unfolding for `cdkMatrix`. -/
theorem cdkMatrix_def {χ τ : Type*} [Fintype χ] (pX : χ → ℝ) (q : χ → τ → ℝ) :
    cdkMatrix pX q =
      Matrix.of fun t₁ t₂ ↦
        jointDensity pX q t₁ t₂ / (marginalDensity pX q t₁ * marginalDensity pX q t₂) :=
  (rfl)

@[simp]
theorem cdkMatrix_apply {χ τ : Type*} [Fintype χ] (pX : χ → ℝ) (q : χ → τ → ℝ) (t₁ t₂ : τ) :
    cdkMatrix pX q t₁ t₂ =
      jointDensity pX q t₁ t₂ / (marginalDensity pX q t₁ * marginalDensity pX q t₂) :=
  (rfl)

/-- When `p(x) \ge 0` and `q(t | x) \ge 0`, vanishing of the marginal `p(t_1) = 0` forces
`p(t_1, t_2) = 0`. -/
theorem jointDensity_eq_zero_of_marginalDensity_eq_zero_left {χ τ : Type*} [Fintype χ]
    {pX : χ → ℝ} {q : χ → τ → ℝ} (hpX : ∀ x, 0 ≤ pX x) (hq : ∀ x t, 0 ≤ q x t)
    {t₁ : τ} (ht₁ : marginalDensity pX q t₁ = 0) (t₂ : τ) :
    jointDensity pX q t₁ t₂ = 0 := by
  rw [marginalDensity_def, Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
    mul_nonneg (hpX x) (hq x t₁))] at ht₁
  rw [jointDensity_def]
  exact Finset.sum_eq_zero fun x hx ↦ by simp [ht₁ x hx]

/-- The canonical dependence kernel matrix is symmetric. -/
theorem cdkMatrix_isSymm {χ τ : Type*} [Fintype χ] (pX : χ → ℝ) (q : χ → τ → ℝ) :
    (cdkMatrix pX q).IsSymm := by
  ext t₁ t₂
  simp only [Matrix.transpose_apply, cdkMatrix_apply, jointDensity_def]
  rw [mul_comm (marginalDensity pX q t₂) (marginalDensity pX q t₁)]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ by ring

private theorem posSemidef_vecMulVec_self {τ : Type*} (a : τ → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have hsum :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec a a i j * xj) =
          (x.sum fun i xi ↦ xi * a i) ^ 2 := by
      simp only [star_trivial, Matrix.vecMulVec_apply, sq, Finsupp.sum_mul, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ by ring
    rw [hsum]
    exact sq_nonneg _

/-- The canonical dependence kernel matrix is positive semidefinite whenever `p(x) \ge 0` and
`q(t | x) \ge 0`. -/
theorem cdkMatrix_posSemidef {χ τ : Type*} [Fintype χ]
    {pX : χ → ℝ} {q : χ → τ → ℝ} (hpX : ∀ x, 0 ≤ pX x) (hq : ∀ x t, 0 ≤ q x t) :
    (cdkMatrix pX q).PosSemidef := by
  let φ (x : χ) (t : τ) : ℝ :=
    if marginalDensity pX q t = 0 then 0 else q x t / marginalDensity pX q t
  have heq : cdkMatrix pX q = ∑ x : χ, pX x • Matrix.vecMulVec (φ x) (φ x) := by
    ext t₁ t₂
    simp only [cdkMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    by_cases hm₁ : marginalDensity pX q t₁ = 0
    · have hz := jointDensity_eq_zero_of_marginalDensity_eq_zero_left hpX hq hm₁ t₂
      simp [φ, hm₁, hz]
    · by_cases hm₂ : marginalDensity pX q t₂ = 0
      · have hz := jointDensity_eq_zero_of_marginalDensity_eq_zero_left hpX hq hm₂ t₁
        have hz' : jointDensity pX q t₁ t₂ = 0 := by
          rw [jointDensity_def] at hz ⊢
          rw [← hz]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        simp [φ, hm₂, hz']
      · simp only [φ, hm₁, hm₂, ↓reduceIte, jointDensity_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        field_simp [hm₁, hm₂]
  rw [heq]
  exact Matrix.posSemidef_sum Finset.univ fun x _ ↦
    (posSemidef_vecMulVec_self (φ x)).smul (hpX x)

/-- The canonical dependence kernel matrix is positive semidefinite whenever `p(x) \ge 0` and
every marginal density `p(t) > 0` is strictly positive, avoiding division by zero. -/
theorem cdkMatrix_posSemidef_of_pos {χ τ : Type*} [Fintype χ]
    {pX : χ → ℝ} {q : χ → τ → ℝ} (hpX : ∀ x, 0 ≤ pX x)
    (hm : ∀ t, 0 < marginalDensity pX q t) :
    (cdkMatrix pX q).PosSemidef := by
  let φ (x : χ) (t : τ) : ℝ := q x t / marginalDensity pX q t
  have heq : cdkMatrix pX q = ∑ x : χ, pX x • Matrix.vecMulVec (φ x) (φ x) := by
    ext t₁ t₂
    simp only [cdkMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, jointDensity_def, Finset.sum_div, φ]
    have hm₁ : marginalDensity pX q t₁ ≠ 0 := (hm t₁).ne'
    have hm₂ : marginalDensity pX q t₂ ≠ 0 := (hm t₂).ne'
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    field_simp [hm₁, hm₂]
  rw [heq]
  exact Matrix.posSemidef_sum Finset.univ fun x _ ↦
    (posSemidef_vecMulVec_self (φ x)).smul (hpX x)

end CDK

/-! ### 7. Inverse-Operator Identity -/

section InverseOperator

/-- For an invertible linear operator `L : H \simeq_{\mathbb{R}} H`, the inverse-operator OMM-1
objective `opOmmInvObj L g` equals the standard operator OMM-1 objective `opOmmOneObj L^{-1}
(L \circ g)`. -/
theorem opOmmInvObj_eq_opOmmOneObj_symm {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype κ] (L : H ≃ₗ[ℝ] H) (g : κ → H) :
    opOmmInvObj (L : H →ₗ[ℝ] H) g = opOmmOneObj (L.symm : H →ₗ[ℝ] H) (L ∘ g) := by
  rw [opOmmInvObj_def, opOmmOneObj_def]
  have hcomp : (L.symm : H →ₗ[ℝ] H) ∘ ((L : H →ₗ[ℝ] H) ∘ g) = g := by
    ext i
    simp
  have hLg : ((L : H →ₗ[ℝ] H) ∘ g) = L ∘ g := rfl
  rw [← hLg, hcomp]

end InverseOperator

end Papers.arxiv_2510_21952
