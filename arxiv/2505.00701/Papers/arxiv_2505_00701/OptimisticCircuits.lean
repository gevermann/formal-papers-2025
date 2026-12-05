module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Register
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimistic Quantum Circuits and Worst-Case Reductions

Formalization of Section 2 (`sec-opt-circuits`) of Kahanamoku-Meyer, Blue, Bergamaschi, Gidney,
and Chuang, *"A log-depth in-place quantum Fourier transform that rarely needs ancillas"*
(`arXiv:2505.00701`).

## Main definitions

* `Papers.arxiv_2505_00701.avgBasisError`: average squared error over an orthonormal basis.
* `Papers.arxiv_2505_00701.frobeniusErrorSq`: normalized squared Frobenius error
  `‖Ũ - U‖_F² / dim H`.
* `Papers.arxiv_2505_00701.IsOptimisticUnitary`: basis-independent optimistic unitary
  approximation (Definition 2, `def:opt-circuits-basis-independent`).
* `Papers.arxiv_2505_00701.IsOptimisticUnitaryBasis`: basis-sum optimistic unitary
  approximation (Definition 1, `def:opt-circuits`).
* `Papers.arxiv_2505_00701.IsOptimisticCircuit`: specialization to `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2505_00701.IsUnitaryOneDesign`,
  `Papers.arxiv_2505_00701.IsUniformUnitaryOneDesign`: unitary 1-designs (general probability
  measures and finite uniform ensembles).
* `Papers.arxiv_2505_00701.controlledUnitary`: block-diagonal controlled unitary
  `∑_i |i⟩⟨i| ⊗ V_i`.

## Main results

* `Papers.arxiv_2505_00701.avgBasisError_eq_frobeniusErrorSq`: exact basis-independence of
  average squared error.
* `Papers.arxiv_2505_00701.isOptimisticUnitaryBasis_iff`: equivalence of Definitions 1 and 2.
* `Papers.arxiv_2505_00701.large_error_subspace_finrank_le`: Lemma 1
  (`lem:large-error-subspaces`), bounding `dim H_bad ≤ dim H · ε / μ`.
* `Papers.arxiv_2505_00701.randomized_reduction`,
  `Papers.arxiv_2505_00701.randomized_reduction_uniform`: Theorem 1
  (`thm:randomized-reduction`), worst-case expected error via a unitary 1-design.
* `Papers.arxiv_2505_00701.derandomized_reduction`: Theorem 2 (`thm:purification`),
  worst-case deterministic error via purification of a uniform unitary 1-design.
-/

public section

namespace Papers.arxiv_2505_00701

open Module Matrix Finset MeasureTheory
open scoped InnerProductSpace

/-! ### Definitions 1 & 2: Optimistic Quantum Circuits -/

section OptimisticDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The average squared error `(dim H)⁻¹ ∑_i ‖Ũ (b i) - U (b i)‖²` of an approximating unitary
`Ũ` against a target unitary `U` over an orthonormal basis `b` of `H`
(`def:opt-circuits`). -/
noncomputable def avgBasisError {ι : Type*} [Fintype ι]
    (U U_tilde : H ≃ₗᵢ[ℂ] H) (b : OrthonormalBasis ι ℂ H) : ℝ :=
  (∑ i, ‖U_tilde (b i) - U (b i)‖ ^ 2) / (finrank ℂ H : ℝ)

/-- The basis-independent normalized squared Frobenius error `‖Ũ - U‖_F² / dim H`
(`def:opt-circuits-basis-independent`), using `TauCeti.UnitarilyInvariantSeminorm.frobenius`. -/
noncomputable def frobeniusErrorSq (U U_tilde : H ≃ₗᵢ[ℂ] H) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H
      (U_tilde.toLinearMap - U.toLinearMap) ^ 2 /
    (finrank ℂ H : ℝ)

/-- Exact basis-independence: the average squared error over any orthonormal basis equals the
normalized squared Frobenius error. -/
theorem avgBasisError_eq_frobeniusErrorSq {ι : Type*} [Fintype ι]
    (U U_tilde : H ≃ₗᵢ[ℂ] H) (b : OrthonormalBasis ι ℂ H) :
    avgBasisError U U_tilde b = frobeniusErrorSq U U_tilde := by
  unfold avgBasisError frobeniusErrorSq
  congr 1
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  rfl

/-- Trace formula for the squared Frobenius error:
`‖Ũ - U‖_F² / dim H = Re(Tr[(Ũ - U)† (Ũ - U)]) / dim H`. -/
theorem frobeniusErrorSq_eq_trace_div_finrank (U U_tilde : H ≃ₗᵢ[ℂ] H) :
    frobeniusErrorSq U U_tilde =
      (LinearMap.trace ℂ H
          (LinearMap.adjoint (U_tilde.toLinearMap - U.toLinearMap) ∘ₗ
            (U_tilde.toLinearMap - U.toLinearMap))).re /
        (finrank ℂ H : ℝ) := by
  let b := stdOrthonormalBasis ℂ H
  rw [← avgBasisError_eq_frobeniusErrorSq U U_tilde b, avgBasisError]
  congr 1
  have htr := LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq
    (U_tilde.toLinearMap - U.toLinearMap) b
  rw [htr]
  change ∑ i, ‖U_tilde (b i) - U (b i)‖ ^ 2 =
    ((∑ i, ‖(U_tilde.toLinearMap - U.toLinearMap) (b i)‖ ^ 2 : ℝ) : ℂ).re
  rw [Complex.ofReal_re]
  rfl

/-- Nonnegativity of `frobeniusErrorSq`. -/
theorem frobeniusErrorSq_nonneg (U U_tilde : H ≃ₗᵢ[ℂ] H) :
    0 ≤ frobeniusErrorSq U U_tilde := by
  unfold frobeniusErrorSq
  positivity

/-- The normalized squared Frobenius error between two unitaries is at most `4`. -/
theorem frobeniusErrorSq_le_four (U U_tilde : H ≃ₗᵢ[ℂ] H) :
    frobeniusErrorSq U U_tilde ≤ 4 := by
  by_cases hdim : finrank ℂ H = 0
  · simp [frobeniusErrorSq, hdim]
  · let b := stdOrthonormalBasis ℂ H
    rw [← avgBasisError_eq_frobeniusErrorSq U U_tilde b, avgBasisError]
    have hpos : (0 : ℝ) < (finrank ℂ H : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdim)
    rw [div_le_iff₀ hpos]
    have hterm : ∀ i : Fin (finrank ℂ H), ‖U_tilde (b i) - U (b i)‖ ^ 2 ≤ 4 := fun i => by
      have h1 : ‖U_tilde (b i) - U (b i)‖ ≤ 2 := by
        calc ‖U_tilde (b i) - U (b i)‖
            ≤ ‖U_tilde (b i)‖ + ‖U (b i)‖ := norm_sub_le _ _
          _ = ‖b i‖ + ‖b i‖ := by rw [U_tilde.norm_map, U.norm_map]
          _ = 1 + 1 := by rw [b.orthonormal.1 i]
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (U_tilde (b i) - U (b i))]
    calc ∑ i : Fin (finrank ℂ H), ‖U_tilde (b i) - U (b i)‖ ^ 2
        ≤ ∑ _i : Fin (finrank ℂ H), (4 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * (finrank ℂ H : ℝ) := by simp [mul_comm]

/-- Symmetry of `frobeniusErrorSq`. -/
theorem frobeniusErrorSq_comm (U U_tilde : H ≃ₗᵢ[ℂ] H) :
    frobeniusErrorSq U U_tilde = frobeniusErrorSq U_tilde U := by
  let b := stdOrthonormalBasis ℂ H
  rw [← avgBasisError_eq_frobeniusErrorSq U U_tilde b,
    ← avgBasisError_eq_frobeniusErrorSq U_tilde U b, avgBasisError, avgBasisError]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sub_rev]

/-- `frobeniusErrorSq` vanishes on equal unitaries. -/
@[simp] theorem frobeniusErrorSq_self (U : H ≃ₗᵢ[ℂ] H) :
    frobeniusErrorSq U U = 0 := by
  let b := stdOrthonormalBasis ℂ H
  rw [← avgBasisError_eq_frobeniusErrorSq U U b, avgBasisError]
  simp

/-- Left-multiplication unitary invariance of `frobeniusErrorSq` (note `U.trans W` applies `U`
then `W`). -/
theorem frobeniusErrorSq_trans_left (W U U_tilde : H ≃ₗᵢ[ℂ] H) :
    frobeniusErrorSq (U.trans W) (U_tilde.trans W) = frobeniusErrorSq U U_tilde := by
  let b := stdOrthonormalBasis ℂ H
  rw [← avgBasisError_eq_frobeniusErrorSq (U.trans W) (U_tilde.trans W) b,
    ← avgBasisError_eq_frobeniusErrorSq U U_tilde b, avgBasisError, avgBasisError]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearIsometryEquiv.trans_apply, ← map_sub, W.norm_map]

/-- Right-multiplication unitary invariance of `frobeniusErrorSq`. -/
theorem frobeniusErrorSq_trans_right (W U U_tilde : H ≃ₗᵢ[ℂ] H) :
    frobeniusErrorSq (W.trans U) (W.trans U_tilde) = frobeniusErrorSq U U_tilde := by
  let b := stdOrthonormalBasis ℂ H
  let b' := b.map W
  rw [← avgBasisError_eq_frobeniusErrorSq (W.trans U) (W.trans U_tilde) b,
    ← avgBasisError_eq_frobeniusErrorSq U U_tilde b', avgBasisError, avgBasisError]
  rfl

/-- Triangle inequality for the root-mean-square Frobenius error `√(frobeniusErrorSq U W)`. -/
theorem sqrt_frobeniusErrorSq_triangle (U V W : H ≃ₗᵢ[ℂ] H) :
    Real.sqrt (frobeniusErrorSq U W) ≤
      Real.sqrt (frobeniusErrorSq U V) + Real.sqrt (frobeniusErrorSq V W) := by
  unfold frobeniusErrorSq
  have hd : (0 : ℝ) ≤ (finrank ℂ H : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (apply_nonneg _ _), Real.sqrt_sq (apply_nonneg _ _),
    Real.sqrt_sq (apply_nonneg _ _), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hsplit : W.toLinearMap - U.toLinearMap =
      (V.toLinearMap - U.toLinearMap) + (W.toLinearMap - V.toLinearMap) := by
    ext x; simp
  rw [hsplit]
  exact map_add_le_add (TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H) _ _

/-- Bound `frobeniusErrorSq` from a bound on the unnormalized squared Frobenius norm. -/
theorem frobeniusErrorSq_le_of_frobenius_sq_le (U U_tilde : H ≃ₗᵢ[ℂ] H) {B : ℝ}
    (hB : TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H
        (U_tilde.toLinearMap - U.toLinearMap) ^ 2 ≤ B) :
    frobeniusErrorSq U U_tilde ≤ B / (finrank ℂ H : ℝ) := by
  unfold frobeniusErrorSq
  exact div_le_div_of_nonneg_right hB (Nat.cast_nonneg _)

/-- Matrix-entry expansion of `frobeniusErrorSq` for `n`-qubit gates. -/
theorem frobeniusErrorSq_unitaryEquiv_eq_sum {n : ℕ}
    (U V : Cslib.Quantum.Gate n) :
    frobeniusErrorSq (Cslib.Quantum.unitaryEquiv U) (Cslib.Quantum.unitaryEquiv V) =
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        ‖(V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x -
          (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x‖ ^ 2) /
        ((2 ^ n : ℕ) : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n → Bool) ℂ
  rw [← avgBasisError_eq_frobeniusErrorSq _ _ b, avgBasisError]
  have hdim : finrank ℂ (Cslib.Quantum.Qubits n) = 2 ^ n := by
    change finrank ℂ (EuclideanSpace ℂ (Fin n → Bool)) = 2 ^ n
    rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hdim]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hV : (Cslib.Quantum.unitaryEquiv V (b x)).ofLp y =
      (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x := by
    change Matrix.mulVec (V : Matrix _ _ ℂ) (b x).ofLp y = _
    simp [b, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  have hU : (Cslib.Quantum.unitaryEquiv U (b x)).ofLp y =
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x := by
    change Matrix.mulVec (U : Matrix _ _ ℂ) (b x).ofLp y = _
    simp [b, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  simp only [PiLp.sub_apply, hV, hU]

/-- Definition 2 (`def:opt-circuits-basis-independent`): `U_tilde` is an optimistic approximation
of `U` with error parameter `ε` if `‖Ũ - U‖_F² / dim H ≤ ε`. -/
@[expose] def IsOptimisticUnitary (U U_tilde : H ≃ₗᵢ[ℂ] H) (ε : ℝ) : Prop :=
  frobeniusErrorSq U U_tilde ≤ ε

/-- Definition 1 (`def:opt-circuits`, non-strict form): for every orthonormal basis `(b_i)` of
`H`, `(dim H)⁻¹ ∑_i ‖Ũ (b_i) - U (b_i)‖² ≤ ε`. -/
def IsOptimisticUnitaryBasis (U U_tilde : H ≃ₗᵢ[ℂ] H) (ε : ℝ) : Prop :=
  ∀ (b : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H), avgBasisError U U_tilde b ≤ ε

/-- Literal strict-inequality reading of Definition 1 (`def:opt-circuits`, line 156 of
`main.tex`), where `< ε` is written instead of `≤ ε`. -/
def IsOptimisticUnitaryBasisStrict (U U_tilde : H ≃ₗᵢ[ℂ] H) (ε : ℝ) : Prop :=
  ∀ (b : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H), avgBasisError U U_tilde b < ε

/-- Equivalence of Definition 1 (non-strict) and Definition 2 (`def:opt-circuits` and
`def:opt-circuits-basis-independent`). -/
theorem isOptimisticUnitaryBasis_iff (U U_tilde : H ≃ₗᵢ[ℂ] H) (ε : ℝ) :
    IsOptimisticUnitaryBasis U U_tilde ε ↔ IsOptimisticUnitary U U_tilde ε := by
  constructor
  · intro h
    have h0 := h (stdOrthonormalBasis ℂ H)
    rwa [avgBasisError_eq_frobeniusErrorSq] at h0
  · intro h b
    rwa [avgBasisError_eq_frobeniusErrorSq]

/-- The strict form of Definition 1 implies Definition 2. -/
theorem isOptimisticUnitary_of_strict {U U_tilde : H ≃ₗᵢ[ℂ] H} {ε : ℝ}
    (h : IsOptimisticUnitaryBasisStrict U U_tilde ε) :
    IsOptimisticUnitary U U_tilde ε := by
  have h0 := h (stdOrthonormalBasis ℂ H)
  rw [avgBasisError_eq_frobeniusErrorSq] at h0
  exact h0.le

/-- Counterexample witnessing that the literal strict `<` in Definition 1 (line 156) and the
non-strict `≤` in Definition 2 (line 171) are not equivalent at boundary `ε = 0` with `Ũ = U`
(see `README.md`, Formalization Notes). -/
theorem strict_def_not_equiv_nonStrict_counterexample :
    IsOptimisticUnitary (LinearIsometryEquiv.refl ℂ ℂ) (LinearIsometryEquiv.refl ℂ ℂ) 0 ∧
      ¬ IsOptimisticUnitaryBasisStrict
        (LinearIsometryEquiv.refl ℂ ℂ) (LinearIsometryEquiv.refl ℂ ℂ) 0 := by
  constructor
  · simp [IsOptimisticUnitary]
  · intro h
    have h0 := h (stdOrthonormalBasis ℂ ℂ)
    rw [avgBasisError_eq_frobeniusErrorSq, frobeniusErrorSq_self] at h0
    exact lt_irrefl 0 h0

/-- Specialization of Definition 2 to a `Cslib.Quantum.Circuit n` approximating a unitary
`U : unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose] def IsOptimisticCircuit {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (C : Cslib.Quantum.Circuit n) (ε : ℝ) : Prop :=
  IsOptimisticUnitary (Cslib.Quantum.unitaryEquiv U) C.eval ε

/-- In computational basis `|x⟩` on `n` qubits, the normalized squared Frobenius error between
unitaries `U, U_tilde : unitaryGroup (Fin n → Bool) ℂ` is
`(2 ^ n)⁻¹ ∑_x ‖(U_tilde - U) |x⟩‖²`. -/
theorem frobeniusErrorSq_unitaryGroup_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U U_tilde : unitaryGroup ι ℂ) :
    frobeniusErrorSq (Cslib.Quantum.unitaryEquiv U) (Cslib.Quantum.unitaryEquiv U_tilde) =
      (∑ x : ι, ‖Cslib.Quantum.unitaryEquiv U_tilde (Cslib.Quantum.ket x) -
          Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x)‖ ^ 2) /
        (Fintype.card ι : ℝ) := by
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := EuclideanSpace.basisFun ι ℂ
  rw [← avgBasisError_eq_frobeniusErrorSq _ _ b, avgBasisError, finrank_euclideanSpace]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hb : b x = Cslib.Quantum.ket x := by
    ext y
    simp only [b, EuclideanSpace.basisFun_apply, Cslib.Quantum.ket_apply, PiLp.ofLp_single]
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  rw [hb]

/-- Matrix Frobenius norm formula for `frobeniusErrorSq` on `unitaryGroup ι ℂ`:
`frobeniusErrorSq U Ũ = (∑_x ∑_y ‖Ũ y x - U y x‖²) / |ι|`. -/
theorem frobeniusErrorSq_unitaryGroup_eq_sum_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U U_tilde : unitaryGroup ι ℂ) :
    frobeniusErrorSq (Cslib.Quantum.unitaryEquiv U) (Cslib.Quantum.unitaryEquiv U_tilde) =
      (∑ x : ι, ∑ y : ι, ‖(U_tilde : Matrix ι ι ℂ) y x - (U : Matrix ι ι ℂ) y x‖ ^ 2) /
        (Fintype.card ι : ℝ) := by
  rw [frobeniusErrorSq_unitaryGroup_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (Cslib.Quantum.unitaryEquiv U_tilde (Cslib.Quantum.ket x)).ofLp y =
      (U_tilde : Matrix ι ι ℂ) y x := by
    simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
  have h2 : (Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket x)).ofLp y =
      (U : Matrix ι ι ℂ) y x := by
    simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
  simp [h1, h2]

end OptimisticDefinitions

/-! ### Lemma 1: Size of Large-Error Subspaces -/

section LargeErrorSubspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The Frobenius error of `U_tilde - U` restricted to a subspace `Hbad` via its orthogonal
projector `Π_{Hbad}` is bounded above by the total Frobenius error on `H`. -/
theorem sq_frobenius_comp_starProjection_le (U U_tilde : H ≃ₗᵢ[ℂ] H)
    (Hbad : Submodule ℂ H) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H
        ((U_tilde.toLinearMap - U.toLinearMap) ∘ₗ
          Hbad.starProjection.toLinearMap) ^ 2 ≤
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H
        (U_tilde.toLinearMap - U.toLinearMap) ^ 2 := by
  classical
  have : Hbad.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Hbad
  let E : H →ₗ[ℂ] H := U_tilde.toLinearMap - U.toLinearMap
  let b1 : OrthonormalBasis (Fin (finrank ℂ Hbad)) ℂ Hbad := stdOrthonormalBasis ℂ Hbad
  let b2 : OrthonormalBasis (Fin (finrank ℂ Hbadᗮ)) ℂ Hbadᗮ := stdOrthonormalBasis ℂ Hbadᗮ
  let w : Fin (finrank ℂ Hbad) ⊕ Fin (finrank ℂ Hbadᗮ) → H :=
    Sum.elim (fun i => (b1 i : H)) (fun j => (b2 j : H))
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simpa [w] using (orthonormal_iff_ite.mp b1.orthonormal) i j
      | inr j =>
        simp only [w, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact (Submodule.mem_orthogonal Hbad (b2 j : H)).mp (b2 j).2 (b1 i) (b1 i).2
    | inr i =>
      cases y with
      | inl j =>
        simp only [w, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        rw [← inner_conj_symm]
        have h0 : ⟪(b1 j : H), (b2 i : H)⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal Hbad (b2 i : H)).mp (b2 i).2 (b1 j) (b1 j).2
        simp [h0]
      | inr j =>
        simpa [w] using (orthonormal_iff_ite.mp b2.orthonormal) i j
  have hcard : Fintype.card (Fin (finrank ℂ Hbad) ⊕ Fin (finrank ℂ Hbadᗮ)) = finrank ℂ H := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact Submodule.finrank_add_finrank_orthogonal Hbad
  let b : OrthonormalBasis (Fin (finrank ℂ Hbad) ⊕ Fin (finrank ℂ Hbadᗮ)) ℂ H :=
    OrthonormalBasis.mkOfOrthogonalEqBot (v := w) hw_orth (by
      have hli := hw_orth.linearIndependent
      have hsp : finrank ℂ (Submodule.span ℂ (Set.range w)) = finrank ℂ H := by
        rw [finrank_span_eq_card hli, hcard]
      have htop : Submodule.span ℂ (Set.range w) = ⊤ :=
        Submodule.eq_top_of_finrank_eq hsp
      rw [htop, Submodule.top_orthogonal_eq_bot])
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  refine Finset.sum_le_sum fun k _ => ?_
  have hbk : b k = w k := by
    simp [b]
  rw [hbk]
  cases k with
  | inl i =>
    simp only [w, Sum.elim_inl, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [Submodule.starProjection_eq_self_iff.mpr (b1 i).2]
  | inr j =>
    simp only [w, Sum.elim_inr, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    have horth_self : Hbadᗮ.starProjection (b2 j : H) = (b2 j : H) :=
      Submodule.starProjection_eq_self_iff.mpr (b2 j).2
    have h0 : Hbad.starProjection (b2 j : H) = 0 := by
      have hsub := congrArg (fun f : H →L[ℂ] H => f (b2 j : H))
        (Submodule.starProjection_orthogonal Hbad)
      simp only [sub_apply, ContinuousLinearMap.id_apply, horth_self] at hsub
      exact sub_eq_self.mp hsub.symm
    rw [h0, map_zero, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Subspace error parameter `μ = ‖(Ũ - U) Π_{Hbad}‖_F² / dim Hbad` from Lemma 1
(`lem:large-error-subspaces`). -/
noncomputable def subspaceErrorSq (U U_tilde : H ≃ₗᵢ[ℂ] H) (Hbad : Submodule ℂ H) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H
      ((U_tilde.toLinearMap - U.toLinearMap) ∘ₗ Hbad.starProjection.toLinearMap) ^ 2 /
    (finrank ℂ Hbad : ℝ)

/-- Product form of Lemma 1 (`lem:large-error-subspaces`):
`dim Hbad · μ ≤ dim H · ε` whenever `0 < dim Hbad` and `U_tilde` is optimistic with error `ε`. -/
theorem large_error_subspace_finrank_mul_le {U U_tilde : H ≃ₗᵢ[ℂ] H} {ε : ℝ}
    (hopt : IsOptimisticUnitary U U_tilde ε) (Hbad : Submodule ℂ H)
    (hbad_pos : 0 < finrank ℂ Hbad) :
    (finrank ℂ Hbad : ℝ) * subspaceErrorSq U U_tilde Hbad ≤ (finrank ℂ H : ℝ) * ε := by
  have hH_pos : (0 : ℝ) < (finrank ℂ H : ℝ) := by
    have : finrank ℂ Hbad ≤ finrank ℂ H := Submodule.finrank_le Hbad
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hbad_pos this)
  have hbad_ne : (finrank ℂ Hbad : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbad_pos.ne'
  rw [subspaceErrorSq, mul_div_cancel₀ _ hbad_ne]
  have hle := sq_frobenius_comp_starProjection_le U U_tilde Hbad
  have hopt' : TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ H H
      (U_tilde.toLinearMap - U.toLinearMap) ^ 2 ≤ (finrank ℂ H : ℝ) * ε := by
    unfold IsOptimisticUnitary frobeniusErrorSq at hopt
    rwa [div_le_iff₀ hH_pos, mul_comm] at hopt
  exact hle.trans hopt'

/-- **Lemma 1 (Size of large-error subspaces, `lem:large-error-subspaces`)**:
If `U_tilde` is an optimistic approximation of `U` with error parameter `ε`, and `Hbad ⊆ H` is a
nonzero subspace with subspace error `μ = ‖(Ũ - U) Π_{Hbad}‖_F² / dim Hbad > 0`, then
`dim Hbad ≤ dim H · ε / μ`. -/
theorem large_error_subspace_finrank_le {U U_tilde : H ≃ₗᵢ[ℂ] H} {ε : ℝ}
    (hopt : IsOptimisticUnitary U U_tilde ε) (Hbad : Submodule ℂ H)
    (hbad_pos : 0 < finrank ℂ Hbad) (hμ : 0 < subspaceErrorSq U U_tilde Hbad) :
    (finrank ℂ Hbad : ℝ) ≤ (finrank ℂ H : ℝ) * ε / subspaceErrorSq U U_tilde Hbad := by
  rw [le_div_iff₀ hμ]
  exact large_error_subspace_finrank_mul_le hopt Hbad hbad_pos

end LargeErrorSubspaces

/-! ### Unitary 1-Designs and Theorem 1 (Randomized Reduction) -/

section RandomizedReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Rank-one operator `|ψ⟩⟨ψ| : H →ₗ[ℂ] H`, mapping `x ↦ ⟪ψ, x⟫_ℂ • ψ`. -/
noncomputable def ketBra (ψ : H) : H →ₗ[ℂ] H :=
  (innerSL ℂ ψ).toLinearMap.smulRight ψ

omit [FiniteDimensional ℂ H] in
@[simp] theorem ketBra_apply (ψ x : H) : ketBra ψ x = ⟪ψ, x⟫_ℂ • ψ := by rfl

/-- Continuous rank-one operator `|ψ⟩⟨ψ| : H →L[ℂ] H`. -/
noncomputable def ketBraCLM (ψ : H) : H →L[ℂ] H :=
  (innerSL ℂ ψ).smulRight ψ

omit [FiniteDimensional ℂ H] in
@[simp] theorem ketBraCLM_toLinearMap (ψ : H) : (ketBraCLM ψ).toLinearMap = ketBra ψ := by
  ext x; rfl

/-- The trace of `|ψ⟩⟨ψ|` is `‖ψ‖²`. -/
theorem trace_ketBra (ψ : H) : LinearMap.trace ℂ H (ketBra ψ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  let b := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ketBra_apply, inner_smul_right]
  have hsum : ∑ i, ⟪ψ, b i⟫_ℂ * ⟪b i, ψ⟫_ℂ = ∑ i, ((‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_conj_symm (b i) ψ, RCLike.mul_conj, norm_inner_symm]
    simp [Complex.ofReal_pow]
  rw [hsum, ← Complex.ofReal_sum, b.sum_sq_norm_inner_right ψ]

omit [FiniteDimensional ℂ H] in
/-- Conjugating `|ψ⟩⟨ψ|` by a unitary `V` produces `|V ψ⟩⟨V ψ|`. -/
theorem conj_ketBra (V : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    V.toLinearMap ∘ₗ ketBra ψ ∘ₗ V.symm.toLinearMap = ketBra (V ψ) := by
  ext x
  change V (⟪ψ, V.symm x⟫_ℂ • ψ) = ⟪V ψ, x⟫_ℂ • V ψ
  rw [map_smul]
  congr 1
  rw [← V.inner_map_map ψ (V.symm x), V.apply_symm_apply]

/-- For any operator `E : H →ₗ[ℂ] H` and vector `φ : H`,
`Tr(E† E |φ⟩⟨φ|) = ‖E φ‖²`. -/
theorem trace_adjoint_comp_self_comp_ketBra (E : H →ₗ[ℂ] H) (φ : H) :
    LinearMap.trace ℂ H ((LinearMap.adjoint E ∘ₗ E) ∘ₗ ketBra φ) = ((‖E φ‖ ^ 2 : ℝ) : ℂ) := by
  let b := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_sum_inner _ b]
  have h1 : ∀ i, ⟪b i, ((LinearMap.adjoint E ∘ₗ E) ∘ₗ ketBra φ) (b i)⟫_ℂ =
      ⟪φ, b i⟫_ℂ * ⟪b i, (LinearMap.adjoint E ∘ₗ E) φ⟫_ℂ := fun i => by
    simp only [LinearMap.comp_apply, ketBra_apply, map_smul, inner_smul_right]
  simp_rw [h1]
  have h2 := b.sum_inner_mul_inner φ ((LinearMap.adjoint E ∘ₗ E) φ)
  have h3 : ∑ i, ⟪φ, b i⟫_ℂ * ⟪b i, (LinearMap.adjoint E ∘ₗ E) φ⟫_ℂ =
      ⟪φ, (LinearMap.adjoint E ∘ₗ E) φ⟫_ℂ := by
    simpa only [mul_comm] using h2
  rw [h3, LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.ofReal_pow]

/-- A **unitary 1-design** on `H` (general probability measure form): a probability measure `μ`
with measurable unitary-valued random variable `V : Ω → (H ≃ₗᵢ[ℂ] H)` such that for every
continuous linear operator `A : H →L[ℂ] H`, the Bochner integral `∫ V(ω) A V(ω)† dμ` equals
`(Tr(A) / dim H) · I`. -/
structure IsUnitaryOneDesign {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : Ω → (H ≃ₗᵢ[ℂ] H)) : Prop where
  isProb : IsProbabilityMeasure μ
  integrable_conj : ∀ A : H →L[ℂ] H,
    Integrable
      (fun ω =>
        (V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (A.comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap)) μ
  twirl_eq : ∀ A : H →L[ℂ] H,
    ∫ ω,
        ((V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (A.comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap)) ∂μ =
      (LinearMap.trace ℂ H A.toLinearMap / (finrank ℂ H : ℂ)) • ContinuousLinearMap.id ℂ H

/-- A **finite uniform unitary 1-design** on `H`: a finite family `{V_i}_{i ∈ ι}` of
unitaries whose uniform twirl `(1 / |ι|) ∑_i V_i A V_i†` equals `(Tr(A) / dim H) · I`. -/
def IsUniformUnitaryOneDesign {ι : Type*} [Fintype ι]
    (V : ι → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ A : H →ₗ[ℂ] H,
    ((Fintype.card ι : ℂ)⁻¹) • ∑ i : ι, ((V i).toLinearMap ∘ₗ A ∘ₗ (V i).symm.toLinearMap) =
      (LinearMap.trace ℂ H A / (finrank ℂ H : ℂ)) • (LinearMap.id : H →ₗ[ℂ] H)

omit [FiniteDimensional ℂ H] in
/-- Characterization of `IsUniformUnitaryOneDesign`. -/
theorem isUniformUnitaryOneDesign_iff {ι : Type*} [Fintype ι]
    (V : ι → (H ≃ₗᵢ[ℂ] H)) :
    IsUniformUnitaryOneDesign V ↔
      ∀ A : H →ₗ[ℂ] H,
        ((Fintype.card ι : ℂ)⁻¹) • ∑ i : ι, ((V i).toLinearMap ∘ₗ A ∘ₗ (V i).symm.toLinearMap) =
          (LinearMap.trace ℂ H A / (finrank ℂ H : ℂ)) • (LinearMap.id : H →ₗ[ℂ] H) := by
  exact Iff.rfl

/-- Conjugated unitary `Vhat = U V U†` as a linear isometric equivalence:
`conjugateUnitary U V ψ = U (V (U.symm ψ))`. -/
noncomputable def conjugateUnitary (U V : H ≃ₗᵢ[ℂ] H) : H ≃ₗᵢ[ℂ] H :=
  (U.symm.trans V).trans U

omit [FiniteDimensional ℂ H] in
@[simp] theorem conjugateUnitary_apply (U V : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    conjugateUnitary U V ψ = U (V (U.symm ψ)) := by
  rfl

omit [FiniteDimensional ℂ H] in
@[simp] theorem conjugateUnitary_symm_apply (U V : H ≃ₗᵢ[ℂ] H) (ψ : H) :
    (conjugateUnitary U V).symm ψ = U (V.symm (U.symm ψ)) := by
  rfl

/-- **Theorem 1 (Randomized reduction, exact expectation identity)**:
For any unitary 1-design `(μ, V)` on `H`, unitaries `U, U_tilde`, and unit state `ψ ∈ H`,
letting `Vhat(ω) = U V(ω) U†`, we have
`𝔼_{V ∼ d}[‖Vhat† Ũ V ψ - U ψ‖²] = ‖Ũ - U‖_F² / dim H`. -/
theorem randomized_reduction_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Ω → (H ≃ₗᵢ[ℂ] H)} (hd : IsUnitaryOneDesign μ V)
    (U U_tilde : H ≃ₗᵢ[ℂ] H) {ψ : H} (hψ : ‖ψ‖ = 1) :
    ∫ ω, ‖(conjugateUnitary U (V ω)).symm (U_tilde (V ω ψ)) - U ψ‖ ^ 2 ∂μ =
      frobeniusErrorSq U U_tilde := by
  let E : H →ₗ[ℂ] H := U_tilde.toLinearMap - U.toLinearMap
  have hpoint : ∀ ω,
      ‖(conjugateUnitary U (V ω)).symm (U_tilde (V ω ψ)) - U ψ‖ ^ 2 =
        ‖E (V ω ψ)‖ ^ 2 := fun ω => by
    let Vhat := conjugateUnitary U (V ω)
    have hVhat : Vhat.symm (U (V ω ψ)) = U ψ := by
      simp [Vhat]
    have hsub : Vhat.symm (U_tilde (V ω ψ)) - U ψ =
        Vhat.symm (U_tilde (V ω ψ) - U (V ω ψ)) := by
      rw [map_sub, hVhat]
    rw [hsub, Vhat.symm.norm_map]
    rfl
  simp_rw [hpoint]
  -- Express `‖E (V ω ψ)‖²` as the trace of `(E† E) (V ω |ψ⟩⟨ψ| V ω†)` and commute trace with `∫`.
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let Llin : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun B => LinearMap.trace ℂ H ((LinearMap.adjoint E ∘ₗ E) ∘ₗ B.toLinearMap)
      map_add' := fun B₁ B₂ => by
        simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.comp_add, map_add]
      map_smul' := fun c B => by
        simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.comp_smul, map_smul,
          RingHom.id_apply] }
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap Llin
  have hL_apply : ∀ B : H →L[ℂ] H,
      L B = LinearMap.trace ℂ H ((LinearMap.adjoint E ∘ₗ E) ∘ₗ B.toLinearMap) := fun _ => rfl
  have hint := hd.integrable_conj (ketBraCLM ψ)
  have hcomm := L.integral_comp_comm hint
  have htr_point : ∀ ω,
      L ((V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ketBraCLM ψ).comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap)) =
        ((‖E (V ω ψ)‖ ^ 2 : ℝ) : ℂ) := fun ω => by
    rw [hL_apply]
    have hlin : ((V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ketBraCLM ψ).comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap =
        (V ω).toLinearMap ∘ₗ ketBra ψ ∘ₗ (V ω).symm.toLinearMap := by
      ext x; rfl
    rw [hlin, conj_ketBra, trace_adjoint_comp_self_comp_ketBra]
  have htwirl := hd.twirl_eq (ketBraCLM ψ)
  have htr_rhs :
      L (∫ ω, ((V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ketBraCLM ψ).comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap)) ∂μ) =
      (frobeniusErrorSq U U_tilde : ℂ) := by
    rw [htwirl, map_smul, hL_apply, ContinuousLinearMap.coe_id, LinearMap.comp_id,
      ketBraCLM_toLinearMap, trace_ketBra, hψ, one_pow, Complex.ofReal_one, smul_eq_mul]
    rw [frobeniusErrorSq_eq_trace_div_finrank]
    have htr_real := LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq
      E (stdOrthonormalBasis ℂ H)
    change 1 / (finrank ℂ H : ℂ) * LinearMap.trace ℂ H (LinearMap.adjoint E ∘ₗ E) =
      (((LinearMap.trace ℂ H (LinearMap.adjoint E ∘ₗ E)).re / (finrank ℂ H : ℝ) : ℝ) : ℂ)
    rw [htr_real]
    set s : ℝ := ∑ i, ‖E (stdOrthonormalBasis ℂ H i)‖ ^ 2
    change 1 / (finrank ℂ H : ℂ) * (s : ℂ) = (((s : ℂ).re / (finrank ℂ H : ℝ) : ℝ) : ℂ)
    rw [Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have hint_c : ∫ ω, ((‖E (V ω ψ)‖ ^ 2 : ℝ) : ℂ) ∂μ = (frobeniusErrorSq U U_tilde : ℂ) := by
    calc ∫ ω, ((‖E (V ω ψ)‖ ^ 2 : ℝ) : ℂ) ∂μ
        = ∫ ω, L ((V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ketBraCLM ψ).comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap)) ∂μ := by
            simp_rw [htr_point]
      _ = L (∫ ω, ((V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ketBraCLM ψ).comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap)) ∂μ) :=
            hcomm
      _ = (frobeniusErrorSq U U_tilde : ℂ) := htr_rhs
  have hre := congrArg Complex.re hint_c
  rw [Complex.ofReal_re] at hre
  rw [← hre]
  have hcoe := Complex.reCLM.integral_comp_comm (L.integrable_comp hint)
  have hcoe' : (∫ ω, ((‖E (V ω ψ)‖ ^ 2 : ℝ) : ℂ) ∂μ).re =
      ∫ ω, (((‖E (V ω ψ)‖ ^ 2 : ℝ) : ℂ)).re ∂μ := by
    have hrew : (fun ω => ((‖E (V ω ψ)‖ ^ 2 : ℝ) : ℂ)) =
        (fun ω => L ((V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ketBraCLM ψ).comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap))) :=
      funext fun ω => (htr_point ω).symm
    calc (∫ ω, ((‖E (V ω ψ)‖ ^ 2 : ℝ) : ℂ) ∂μ).re
        = Complex.reCLM (∫ ω, L ((V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ketBraCLM ψ).comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap)) ∂μ) := by
          rw [hrew]; rfl
      _ = ∫ ω, Complex.reCLM (L ((V ω).toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ketBraCLM ψ).comp (V ω).symm.toContinuousLinearEquiv.toContinuousLinearMap))) ∂μ :=
          hcoe.symm
      _ = ∫ ω, (((‖E (V ω ψ)‖ ^ 2 : ℝ) : ℂ)).re ∂μ := by
          simp_rw [Complex.reCLM_apply, htr_point]
  rw [hcoe']
  simp only [Complex.ofReal_re]

/-- **Theorem 1 (Randomized reduction, `thm:randomized-reduction`)**:
If `U_tilde` is an optimistic approximation of `U` with error parameter `ε` and `(μ, V)` is a
unitary 1-design on `H`, then for every unit state `ψ ∈ H`,
`𝔼_{V ∼ d}[‖Vhat† Ũ V ψ - U ψ‖²] ≤ ε`, where `Vhat = U V U†`. -/
theorem randomized_reduction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Ω → (H ≃ₗᵢ[ℂ] H)} (hd : IsUnitaryOneDesign μ V)
    {U U_tilde : H ≃ₗᵢ[ℂ] H} {ε : ℝ} (hopt : IsOptimisticUnitary U U_tilde ε)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    ∫ ω, ‖(conjugateUnitary U (V ω)).symm (U_tilde (V ω ψ)) - U ψ‖ ^ 2 ∂μ ≤ ε := by
  rw [randomized_reduction_eq hd U U_tilde hψ]
  exact hopt

/-- Exact finite-sum expectation identity for a uniform unitary 1-design `{V_i}_{i ∈ ι}`. -/
theorem randomized_reduction_uniform_eq {ι : Type*} [Fintype ι]
    {V : ι → (H ≃ₗᵢ[ℂ] H)} (hd : IsUniformUnitaryOneDesign V)
    (U U_tilde : H ≃ₗᵢ[ℂ] H) {ψ : H} (hψ : ‖ψ‖ = 1) :
    (∑ i : ι, ‖(conjugateUnitary U (V i)).symm (U_tilde (V i ψ)) - U ψ‖ ^ 2) /
        (Fintype.card ι : ℝ) =
      frobeniusErrorSq U U_tilde := by
  let E : H →ₗ[ℂ] H := U_tilde.toLinearMap - U.toLinearMap
  have hpoint : ∀ i : ι,
      ‖(conjugateUnitary U (V i)).symm (U_tilde (V i ψ)) - U ψ‖ ^ 2 =
        ‖E (V i ψ)‖ ^ 2 := fun i => by
    let Vhat := conjugateUnitary U (V i)
    have hVhat : Vhat.symm (U (V i ψ)) = U ψ := by
      simp [Vhat]
    have hsub : Vhat.symm (U_tilde (V i ψ)) - U ψ =
        Vhat.symm (U_tilde (V i ψ) - U (V i ψ)) := by
      rw [map_sub, hVhat]
    rw [hsub, Vhat.symm.norm_map]
    rfl
  simp_rw [hpoint]
  have htwirl := hd (ketBra ψ)
  have htr : LinearMap.trace ℂ H
      ((LinearMap.adjoint E ∘ₗ E) ∘ₗ
        (((Fintype.card ι : ℂ)⁻¹) •
          ∑ i : ι, ((V i).toLinearMap ∘ₗ ketBra ψ ∘ₗ (V i).symm.toLinearMap))) =
      LinearMap.trace ℂ H
        ((LinearMap.adjoint E ∘ₗ E) ∘ₗ
          ((LinearMap.trace ℂ H (ketBra ψ) / (finrank ℂ H : ℂ)) •
            (LinearMap.id : H →ₗ[ℂ] H))) := by
    rw [htwirl]
  rw [LinearMap.comp_smul, map_smul] at htr
  have hcsum : (LinearMap.adjoint E ∘ₗ E) ∘ₗ
      ∑ i : ι, ((V i).toLinearMap ∘ₗ ketBra ψ ∘ₗ (V i).symm.toLinearMap) =
      ∑ i : ι, (LinearMap.adjoint E ∘ₗ E) ∘ₗ
        ((V i).toLinearMap ∘ₗ ketBra ψ ∘ₗ (V i).symm.toLinearMap) :=
    map_sum (LinearMap.mulLeft ℂ (LinearMap.adjoint E ∘ₗ E)) _ _
  rw [hcsum, map_sum] at htr
  have hterm : ∀ i : ι,
      LinearMap.trace ℂ H
          ((LinearMap.adjoint E ∘ₗ E) ∘ₗ
            ((V i).toLinearMap ∘ₗ ketBra ψ ∘ₗ (V i).symm.toLinearMap)) =
        ((‖E (V i ψ)‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [conj_ketBra, trace_adjoint_comp_self_comp_ketBra]
  simp_rw [hterm] at htr
  rw [LinearMap.comp_smul, LinearMap.comp_id, map_smul, trace_ketBra, hψ, one_pow,
    Complex.ofReal_one, smul_eq_mul, smul_eq_mul] at htr
  have hre := congrArg Complex.re htr
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  rw [frobeniusErrorSq_eq_trace_div_finrank]
  have htr_real := LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq
    E (stdOrthonormalBasis ℂ H)
  rw [htr_real] at hre ⊢
  set s : ℝ := ∑ i, ‖E (stdOrthonormalBasis ℂ H i)‖ ^ 2
  have hre' : ((Fintype.card ι : ℝ))⁻¹ * ∑ i, ‖E (V i ψ)‖ ^ 2 =
      ((((finrank ℂ H : ℝ)⁻¹ : ℝ) : ℂ) * (s : ℂ)).re := by
    simpa [one_div, Complex.ofReal_inv, Complex.ofReal_natCast] using hre
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at hre'
  change (∑ i, ‖E (V i ψ)‖ ^ 2) / (Fintype.card ι : ℝ) = ((s : ℂ).re) / (finrank ℂ H : ℝ)
  rw [Complex.ofReal_re, div_eq_inv_mul, hre', div_eq_inv_mul]

/-- **Theorem 1 (Finite uniform specialization, `thm:randomized-reduction`)**:
For a uniform unitary 1-design `{V_i}_{i ∈ ι}` and optimistic `U_tilde` with error `ε`,
`(1 / |ι|) ∑_i ‖Vhat_i† Ũ V_i ψ - U ψ‖² ≤ ε` for every unit state `ψ`. -/
theorem randomized_reduction_uniform {ι : Type*} [Fintype ι]
    {V : ι → (H ≃ₗᵢ[ℂ] H)} (hd : IsUniformUnitaryOneDesign V)
    {U U_tilde : H ≃ₗᵢ[ℂ] H} {ε : ℝ} (hopt : IsOptimisticUnitary U U_tilde ε)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    (∑ i : ι, ‖(conjugateUnitary U (V i)).symm (U_tilde (V i ψ)) - U ψ‖ ^ 2) /
        (Fintype.card ι : ℝ) ≤ ε := by
  rw [randomized_reduction_uniform_eq hd U U_tilde hψ]
  exact hopt

end RandomizedReduction

/-! ### Theorem 2: Derandomized Reduction via Purification -/

section DerandomizedReduction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Block-diagonal controlled unitary `V' = ∑_i |i⟩⟨i| ⊗ V_i` on the composite register `ι × κ`. -/
noncomputable def controlledUnitary (V : ι → unitaryGroup κ ℂ) : unitaryGroup (ι × κ) ℂ :=
  ⟨Matrix.of fun p q => if p.1 = q.1 then (V p.1 : Matrix κ κ ℂ) p.2 q.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp only [Matrix.of_apply, Matrix.star_apply, Prod.mk.injEq]
    have hsum : ∀ x : ι,
        (∑ y : κ, (if i = x then (V i : Matrix κ κ ℂ) a y else 0) *
            star (if j = x then (V j : Matrix κ κ ℂ) b y else 0)) =
          if i = x ∧ j = x then
            ((V i : Matrix κ κ ℂ) * star (V i : Matrix κ κ ℂ)) a b
          else 0 := fun x => by
      by_cases hi : i = x <;> by_cases hj : j = x
      · subst hi; subst hj
        simp [Matrix.mul_apply, Matrix.star_apply]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    simp_rw [hsum]
    have hunit : ((V i : Matrix κ κ ℂ) * star (V i : Matrix κ κ ℂ)) a b =
        if a = b then 1 else 0 := by
      have hV := (Matrix.mem_unitaryGroup_iff.mp (V i).2)
      rw [hV, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [and_self, true_and, hunit]
      rw [Finset.sum_ite_eq Finset.univ i]
      simp
    · simp only [hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hij
      · rfl⟩

/-- Entries of `controlledUnitary V`. -/
theorem controlledUnitary_apply (V : ι → unitaryGroup κ ℂ) (p q : ι × κ) :
    (controlledUnitary V : Matrix (ι × κ) (ι × κ) ℂ) p q =
      if p.1 = q.1 then (V p.1 : Matrix κ κ ℂ) p.2 q.2 else 0 := by
  rfl

/-- Inverse of `controlledUnitary V` is `controlledUnitary (fun i => (V i)⁻¹)`. -/
theorem controlledUnitary_inv (V : ι → unitaryGroup κ ℂ) :
    (controlledUnitary V)⁻¹ = controlledUnitary (fun i => (V i)⁻¹) := by
  have hmul : controlledUnitary V * controlledUnitary (fun i => (V i)⁻¹) = 1 := by
    apply Subtype.ext
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, Submonoid.coe_one,
      Matrix.one_apply]
    simp only [controlledUnitary_apply, Prod.mk.injEq]
    by_cases h : i = j
    · subst h
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, true_and]
        have hVi : ((V i : Matrix κ κ ℂ) * star (V i : Matrix κ κ ℂ)) a b =
            if a = b then 1 else 0 := by
          rw [Matrix.mem_unitaryGroup_iff.mp (V i).2, Matrix.one_apply]
        simpa [Matrix.mul_apply, Matrix.star_apply] using hVi
      · intro x _ hx; simp [Ne.symm hx]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [h, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hix : i = x
      · subst hix; simp [h]
      · simp [hix]
  exact inv_eq_of_mul_eq_one_right hmul

/-- Multiplication of controlled unitaries acts fiberwise. -/
theorem controlledUnitary_mul (V W : ι → unitaryGroup κ ℂ) :
    controlledUnitary V * controlledUnitary W = controlledUnitary (fun i => V i * W i) := by
  apply Subtype.ext
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type, controlledUnitary_apply]
  simp only [controlledUnitary_apply]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, Submonoid.coe_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hix : i = x
    · subst hix; simp [h]
    · simp [hix]

/-- `onSecond U` is the constant controlled unitary `controlledUnitary (fun _ => U)`. -/
theorem onSecond_eq_controlledUnitary (U : unitaryGroup κ ℂ) :
    Cslib.Quantum.onSecond (ι := ι) U = controlledUnitary (fun _ => U) := by
  apply Subtype.ext
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Cslib.Quantum.onSecond_apply, controlledUnitary_apply]

/-- Action of `controlledUnitary V` on a product state `|i⟩ ⊗ |ψ⟩`. -/
theorem unitaryEquiv_controlledUnitary_prodState_ket (V : ι → unitaryGroup κ ℂ)
    (i : ι) (ψ : EuclideanSpace ℂ κ) :
    Cslib.Quantum.unitaryEquiv (controlledUnitary V)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket i) ψ) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket i)
        (Cslib.Quantum.unitaryEquiv (V i) ψ) := by
  ext ⟨j, a⟩
  rw [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  simp only [controlledUnitary_apply, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, one_mul, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp only [hji, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hxi : x = i
    · subst hxi; simp [hji]
    · simp [hxi]

/-- The uniform superposition state `(1 / √|α|) ∑_i |i⟩` on the control register `α`. -/
noncomputable def uniformControlState (α : Type*) [Fintype α] [DecidableEq α] :
    EuclideanSpace ℂ α :=
  ∑ i : α, (((Real.sqrt (Fintype.card α))⁻¹ : ℝ) : ℂ) • Cslib.Quantum.ket i

/-- Coordinate formula for `uniformControlState`. -/
theorem uniformControlState_apply (α : Type*) [Fintype α] [DecidableEq α] (i : α) :
    (uniformControlState α).ofLp i = (((Real.sqrt (Fintype.card α))⁻¹ : ℝ) : ℂ) := by
  unfold uniformControlState
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [Cslib.Quantum.ket_apply]
  · intro j _ hji; simp [Cslib.Quantum.ket_apply, Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- `uniformControlState α` has unit norm whenever `α` is nonempty. -/
theorem norm_uniformControlState (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    ‖uniformControlState α‖ = 1 := by
  have hsq : ‖uniformControlState α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [uniformControlState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  nlinarith [norm_nonneg (uniformControlState α)]

/-- The derandomized unitary `U' = Vhat'† (I ⊗ Ũ) V'` of Theorem 2 (`thm:purification`), where
`V' = ∑_i |i⟩⟨i| ⊗ V_i` and `Vhat' = (I ⊗ U) V' (I ⊗ U†)`. -/
noncomputable def derandomizedUnitary (U U_tilde : unitaryGroup κ ℂ)
    (V : ι → unitaryGroup κ ℂ) : unitaryGroup (ι × κ) ℂ :=
  let V' := controlledUnitary V
  let Vhat' := Cslib.Quantum.onSecond U * V' * (Cslib.Quantum.onSecond U)⁻¹
  Vhat'⁻¹ * Cslib.Quantum.onSecond U_tilde * V'

/-- Fiberwise formula for `derandomizedUnitary`: it is `∑_i |i⟩⟨i| ⊗ (Vhat_i† Ũ V_i)`. -/
theorem derandomizedUnitary_eq_controlledUnitary (U U_tilde : unitaryGroup κ ℂ)
    (V : ι → unitaryGroup κ ℂ) :
    derandomizedUnitary U U_tilde V =
      controlledUnitary (fun i => (U * V i * U⁻¹)⁻¹ * U_tilde * V i) := by
  unfold derandomizedUnitary
  dsimp only
  rw [onSecond_eq_controlledUnitary U, onSecond_eq_controlledUnitary U_tilde,
    controlledUnitary_inv, controlledUnitary_mul, controlledUnitary_mul,
    controlledUnitary_inv, controlledUnitary_mul, controlledUnitary_mul]

/-- Exact squared error identity for Theorem 2 (`thm:purification`):
`‖(U' - I ⊗ U) (unif ⊗ ψ)‖² = (1 / |ι|) ∑_i ‖Vhat_i† Ũ V_i ψ - U ψ‖²`. -/
theorem derandomized_reduction_sq_eq
    (U U_tilde : unitaryGroup κ ℂ) (V : ι → unitaryGroup κ ℂ)
    (ψ : EuclideanSpace ℂ κ) :
    ‖Cslib.Quantum.unitaryEquiv (derandomizedUnitary U U_tilde V)
        (Cslib.Quantum.prodState (uniformControlState ι) ψ) -
      Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onSecond U)
        (Cslib.Quantum.prodState (uniformControlState ι) ψ)‖ ^ 2 =
      (∑ i : ι, ‖Cslib.Quantum.unitaryEquiv ((U * V i * U⁻¹)⁻¹ * U_tilde * V i) ψ -
          Cslib.Quantum.unitaryEquiv U ψ‖ ^ 2) /
        (Fintype.card ι : ℝ) := by
  rw [derandomizedUnitary_eq_controlledUnitary, onSecond_eq_controlledUnitary U]
  have hprod : Cslib.Quantum.prodState (uniformControlState ι) ψ =
      ∑ i : ι, (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) •
        Cslib.Quantum.prodState (Cslib.Quantum.ket i) ψ := by
    ext ⟨j, a⟩
    simp only [uniformControlState, Cslib.Quantum.prodState_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hprod, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : ι,
      Cslib.Quantum.unitaryEquiv
          (controlledUnitary (fun j => (U * V j * U⁻¹)⁻¹ * U_tilde * V j))
          ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket i) ψ) -
        Cslib.Quantum.unitaryEquiv (controlledUnitary (fun _ => U))
          ((((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket i) ψ) =
        (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) •
          Cslib.Quantum.prodState (Cslib.Quantum.ket i)
            (Cslib.Quantum.unitaryEquiv ((U * V i * U⁻¹)⁻¹ * U_tilde * V i) ψ -
              Cslib.Quantum.unitaryEquiv U ψ) := fun i => by
    rw [map_smul, map_smul, unitaryEquiv_controlledUnitary_prodState_ket,
      unitaryEquiv_controlledUnitary_prodState_ket, ← smul_sub]
    congr 1
    ext ⟨j, a⟩
    simp [Cslib.Quantum.prodState_apply, mul_sub]
  simp_rw [hterm]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hval : ∀ i : ι, ∀ a : κ,
      (∑ x : ι, (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) •
          Cslib.Quantum.prodState (Cslib.Quantum.ket x)
            (Cslib.Quantum.unitaryEquiv ((U * V x * U⁻¹)⁻¹ * U_tilde * V x) ψ -
              Cslib.Quantum.unitaryEquiv U ψ)).ofLp (i, a) =
        (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) *
          (Cslib.Quantum.unitaryEquiv ((U * V i * U⁻¹)⁻¹ * U_tilde * V i) ψ -
            Cslib.Quantum.unitaryEquiv U ψ).ofLp a := fun i a => by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    · intro x _ hx
      simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Ne.symm hx]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  rw [div_eq_inv_mul]

/-- **Theorem 2 (Derandomized reduction, `thm:purification`)**:
If `U_tilde` is an optimistic approximation of `U` with error `ε` and `{V_i}_{i ∈ ι}` forms a
uniform unitary 1-design on `EuclideanSpace ℂ κ`, then for any unit state `ψ`, the derandomized
unitary `U' = Vhat'† (I ⊗ Ũ) V'` applied to `(1/√|ι| ∑_i |i⟩) ⊗ |ψ⟩` has squared error at most
`ε`. -/
theorem derandomized_reduction
    {U U_tilde : unitaryGroup κ ℂ} {ε : ℝ}
    (hopt : IsOptimisticUnitary (Cslib.Quantum.unitaryEquiv U)
      (Cslib.Quantum.unitaryEquiv U_tilde) ε)
    {V : ι → unitaryGroup κ ℂ}
    (hd : IsUniformUnitaryOneDesign (fun i => Cslib.Quantum.unitaryEquiv (V i)))
    {ψ : EuclideanSpace ℂ κ} (hψ : ‖ψ‖ = 1) :
    ‖Cslib.Quantum.unitaryEquiv (derandomizedUnitary U U_tilde V)
        (Cslib.Quantum.prodState (uniformControlState ι) ψ) -
      Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onSecond U)
        (Cslib.Quantum.prodState (uniformControlState ι) ψ)‖ ^ 2 ≤ ε := by
  rw [derandomized_reduction_sq_eq]
  have hmatch : ∀ i : ι,
      Cslib.Quantum.unitaryEquiv ((U * V i * U⁻¹)⁻¹ * U_tilde * V i) ψ =
        (conjugateUnitary (Cslib.Quantum.unitaryEquiv U) (Cslib.Quantum.unitaryEquiv (V i))).symm
          (Cslib.Quantum.unitaryEquiv U_tilde (Cslib.Quantum.unitaryEquiv (V i) ψ)) := fun i => by
    have hinv : ∀ W : unitaryGroup κ ℂ,
        Cslib.Quantum.unitaryEquiv W⁻¹ = (Cslib.Quantum.unitaryEquiv W).symm := fun W => by
      apply LinearIsometryEquiv.ext
      intro φ
      apply (Cslib.Quantum.unitaryEquiv W).injective
      rw [← Cslib.Quantum.unitaryEquiv_mul, mul_inv_cancel, Cslib.Quantum.unitaryEquiv_one,
        LinearIsometryEquiv.apply_symm_apply]
    simp only [Cslib.Quantum.unitaryEquiv_mul, conjugateUnitary_symm_apply]
    rw [hinv (U * V i * U⁻¹)]
    have hcomp : Cslib.Quantum.unitaryEquiv (U * V i * U⁻¹) =
        conjugateUnitary (Cslib.Quantum.unitaryEquiv U) (Cslib.Quantum.unitaryEquiv (V i)) := by
      apply LinearIsometryEquiv.ext
      intro φ
      simp [Cslib.Quantum.unitaryEquiv_mul, hinv U]
    rw [hcomp, conjugateUnitary_symm_apply]
  simp_rw [hmatch]
  exact randomized_reduction_uniform hd hopt hψ

end DerandomizedReduction

end Papers.arxiv_2505_00701
