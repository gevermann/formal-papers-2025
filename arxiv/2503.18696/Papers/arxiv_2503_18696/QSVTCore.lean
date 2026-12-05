module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_18696.BlockEncoding
public import Papers.arxiv_2503_18696.QSP
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projector-Controlled Phase Modulation and Core QSVT (`arXiv:2503.18696`)

Core Quantum Singular Value Transformation primitives (Gilyén–Su–Low–Wiebe 2019, Definitions 2
& 15 and Theorem 17) shared by Lemma 1 (`lemma: theorem56`) and Lemma 12 (`lemma: amp_amp`):

## Main definitions

* `Papers.«arxiv-2503.18696».IsOrthogonalProjector`: Hermitian idempotent matrix.
* `Papers.«arxiv-2503.18696».cPiNot`: projector-controlled NOT `X ⊗ Π + I ⊗ (I - Π)`
  (`main.tex:336`).
* `Papers.«arxiv-2503.18696».qsvtBaseSeq` and `Papers.«arxiv-2503.18696».qsvtAlternating`:
  alternating phase modulation sequence `U_Φ` (`main.tex:337`).

## Main results

* `qsvtBaseSeq_subspace_action`, `qsvtBaseSeq_zero_action`: 2D singular-value invariant subspace
  action for all `σ ∈ [-1, 1]`.
* `qsvtAlternating_plus_action_odd`, `qsvtAlternating_plus_action_even`: 1-ancilla `|+⟩`
  real-part QSVT action on singular triples.
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Polynomial Complex Finset
open scoped Kronecker

/-! ### Orthogonal Projectors, `C_Π NOT`, and Alternating Phase Modulation `U_Φ` -/

/-- A square complex matrix `Π` is an orthogonal projector if `Πᴴ = Π` and `Π * Π = Π`. -/
@[expose] def IsOrthogonalProjector {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- Projector-controlled NOT gate `C_Π NOT := X ⊗ Π + I ⊗ (I - Π)` (`main.tex:336`). -/
noncomputable def cPiNot {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Cslib.Quantum.pauliX ⊗ₖ P + (1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - P)

/-- Projector-controlled phase rotation `e^{iφ(2Π - I)} = e^{iφ} Π + e^{-iφ} (I - Π)`. -/
noncomputable def projPhase {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℂ) (φ : ℝ) : Matrix ι ι ℂ :=
  Complex.exp (Complex.I * (φ : ℂ)) • P + Complex.exp (-Complex.I * (φ : ℂ)) • (1 - P)

/-- 1-ancilla circuit implementing `|0⟩⟨0| ⊗ e^{iφ(2Π-I)} + |1⟩⟨1| ⊗ e^{-iφ(2Π-I)}` using two
`C_Π NOT` gates and one single-qubit phase gate `e^{-iφZ}`. -/
noncomputable def projPhaseGate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (φ : ℝ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  cPiNot P * (qspPhase (-φ) ⊗ₖ (1 : Matrix ι ι ℂ)) * cPiNot P

/-- Base alternating phase-modulation operator on the main Hilbert space `ι` without the control
qubit (corresponding to the `|0⟩` branch of `qsvtAlternating`). -/
noncomputable def qsvtBaseSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Pt U : Matrix ι ι ℂ) : List ℝ → Matrix ι ι ℂ
  | [] => 1
  | φ :: rest =>
    if rest.length % 2 = 0 then
      projPhase Pt φ * U * qsvtBaseSeq P Pt U rest
    else
      projPhase P φ * Uᴴ * qsvtBaseSeq P Pt U rest

/-- 1-ancilla alternating phase modulation sequence `U_Φ` (`main.tex:337`, GSLW19 Definition 15),
applying `U_Φ` on `|0⟩` and `U_{-Φ}` on `|1⟩` so conjugating by `|+⟩` extracts the real part of
the QSVT polynomial. -/
noncomputable def qsvtAlternating {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Pt U : Matrix ι ι ℂ) : List ℝ → Matrix (Bool × ι) (Bool × ι) ℂ
  | [] => 1
  | φ :: rest =>
    if rest.length % 2 = 0 then
      projPhaseGate Pt φ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ U) *
        qsvtAlternating P Pt U rest
    else
      projPhaseGate P φ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ Uᴴ) *
        qsvtAlternating P Pt U rest

theorem qsvtBaseSeq_nil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Pt U : Matrix ι ι ℂ) : qsvtBaseSeq P Pt U [] = 1 := by rfl

theorem qsvtBaseSeq_cons {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Pt U : Matrix ι ι ℂ) (φ : ℝ) (rest : List ℝ) :
    qsvtBaseSeq P Pt U (φ :: rest) =
      if rest.length % 2 = 0 then
        projPhase Pt φ * U * qsvtBaseSeq P Pt U rest
      else
        projPhase P φ * Uᴴ * qsvtBaseSeq P Pt U rest := by rfl

theorem IsOrthogonalProjector.compl_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.2, sub_self]

theorem IsOrthogonalProjector.mul_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.2, sub_self]

theorem IsOrthogonalProjector.compl_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) : (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP.2]; abel

theorem IsOrthogonalProjector.compl_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) : (1 - P).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, hP.1.eq]

theorem projPhase_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) (φ : ℝ) :
    projPhase P φ ∈ Matrix.unitaryGroup ι ℂ := by
  have hstar1 : star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
    simp [← Complex.exp_conj]
  have hstar2 : star (Complex.exp (-Complex.I * (φ : ℂ))) = Complex.exp (Complex.I * (φ : ℂ)) := by
    simp [← Complex.exp_conj]
  have hstar : (projPhase P φ)ᴴ = projPhase P (-φ) := by
    simp only [projPhase, conjTranspose_add, conjTranspose_smul, hP.1.eq,
      hP.compl_isHermitian.eq, hstar1, hstar2, Complex.ofReal_neg]
    congr 2 <;> congr 1 <;> ring
  have hmul : ∀ a : ℝ, projPhase P (-a) * projPhase P a = 1 := by
    intro a
    have ha1 : Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (Complex.I * ((-a : ℝ) : ℂ)) =
        1 := by
      rw [← Complex.exp_add]; push_cast; simp
    have ha2 : Complex.exp (-Complex.I * (a : ℂ)) *
        Complex.exp (-Complex.I * ((-a : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; push_cast; simp
    simp only [projPhase, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hP.2, hP.mul_compl, hP.compl_mul, hP.compl_sq, smul_zero, add_zero, zero_add]
    rw [ha1, ha2, one_smul, one_smul]
    abel
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, hstar]
  exact hmul φ

theorem cPiNot_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) :
    cPiNot P ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  have hH : (cPiNot P)ᴴ = cPiNot P := by
    simp only [cPiNot, conjTranspose_add, Matrix.conjTranspose_kronecker,
      Cslib.Quantum.pauliX_isHermitian.eq, hP.1.eq, conjTranspose_one, hP.compl_isHermitian.eq]
  have hsq : cPiNot P * cPiNot P = 1 := by
    simp only [cPiNot, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
      Cslib.Quantum.pauliX_mul_self, one_mul, mul_one, hP.2, hP.mul_compl, hP.compl_mul,
      hP.compl_sq, kronecker_zero, add_zero, zero_add, ← Matrix.kronecker_add, add_sub_cancel,
      one_kronecker_one]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH, hsq]

private theorem kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  have h : U ⊗ₖ V = (unitaryKronecker ⟨U, hU⟩ ⟨V, hV⟩).1 := by
    ext p q
    simp [unitaryKronecker_apply]
  rw [h]
  exact (unitaryKronecker ⟨U, hU⟩ ⟨V, hV⟩).2

theorem projPhaseGate_eq_blockDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) (φ : ℝ) :
    projPhaseGate P φ =
      Matrix.of fun p q : Bool × ι ↦
        if p.1 = q.1 then
          if p.1 = false then projPhase P φ p.2 q.2 else projPhase P (-φ) p.2 q.2
        else 0 := by
  have h1 : projPhaseGate P φ =
      (Cslib.Quantum.pauliX * qspPhase (-φ) * Cslib.Quantum.pauliX) ⊗ₖ P +
        qspPhase (-φ) ⊗ₖ (1 - P) := by
    simp only [projPhaseGate, cPiNot, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
      mul_one, one_mul, hP.2, hP.mul_compl, hP.compl_mul, hP.compl_sq, kronecker_zero,
      add_zero, zero_add]
  have hXZX : Cslib.Quantum.pauliX * qspPhase (-φ) * Cslib.Quantum.pauliX = qspPhase φ := by
    ext b c
    cases b <;> cases c <;>
      simp [Matrix.mul_apply, Cslib.Quantum.pauliX_apply,
        qspPhase_false_false, qspPhase_false_true, qspPhase_true_false, qspPhase_true_true]
  rw [h1, hXZX]
  ext ⟨b, i⟩ ⟨c, j⟩
  cases b <;> cases c <;>
    simp [projPhase, qspPhase_false_false, qspPhase_false_true, qspPhase_true_false,
      qspPhase_true_true]

private theorem qspPhase_mem_unitaryGroup (φ : ℝ) : qspPhase φ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, Matrix.star_apply, qspPhase_false_false,
      qspPhase_false_true, qspPhase_true_false, qspPhase_true_true,
      ← Complex.exp_conj, ← Complex.exp_add]

theorem projPhaseGate_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P) (φ : ℝ) :
    projPhaseGate P φ ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  have hX := cPiNot_mem_unitaryGroup hP
  have hZ1 : qspPhase (-φ) ⊗ₖ (1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup (Bool × ι) ℂ :=
    kronecker_mem_unitaryGroup (qspPhase_mem_unitaryGroup (-φ)) (Submonoid.one_mem _)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hX hZ1) hX

theorem qsvtBaseSeq_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pt U : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hPt : IsOrthogonalProjector Pt) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (Φ : List ℝ) :
    qsvtBaseSeq P Pt U Φ ∈ Matrix.unitaryGroup ι ℂ := by
  induction Φ with
  | nil => exact Submonoid.one_mem _
  | cons φ rest ih =>
    simp only [qsvtBaseSeq]
    split_ifs
    · exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ (projPhase_mem_unitaryGroup hPt φ) hU) ih
    · exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ (projPhase_mem_unitaryGroup hP φ)
          (Unitary.star_mem hU)) ih

theorem qsvtAlternating_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pt U : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hPt : IsOrthogonalProjector Pt) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (Φ : List ℝ) :
    qsvtAlternating P Pt U Φ ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  induction Φ with
  | nil => exact Submonoid.one_mem _
  | cons φ rest ih =>
    simp only [qsvtAlternating]
    split_ifs
    · have h1U : (1 : Matrix Bool Bool ℂ) ⊗ₖ U ∈ Matrix.unitaryGroup (Bool × ι) ℂ :=
        kronecker_mem_unitaryGroup (Submonoid.one_mem _) hU
      exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ (projPhaseGate_mem_unitaryGroup hPt φ) h1U) ih
    · have h1Us : (1 : Matrix Bool Bool ℂ) ⊗ₖ Uᴴ ∈ Matrix.unitaryGroup (Bool × ι) ℂ :=
        kronecker_mem_unitaryGroup (Submonoid.one_mem _) (Unitary.star_mem hU)
      exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ (projPhaseGate_mem_unitaryGroup hP φ) h1Us) ih

/-- `qsvtAlternating Π Πtilde U Φ` is block-diagonal in the ancilla qubit, applying
`qsvtBaseSeq Π Πtilde U Φ` on `false` (`|0⟩`) and `qsvtBaseSeq Π Πtilde U (Φ.map (-·))` on
`true` (`|1⟩`). -/
theorem qsvtAlternating_eq_blockDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pt U : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hPt : IsOrthogonalProjector Pt) (Φ : List ℝ) :
    qsvtAlternating P Pt U Φ =
      Matrix.of fun p q : Bool × ι ↦
        if p.1 = q.1 then
          if p.1 = false then qsvtBaseSeq P Pt U Φ p.2 q.2
          else qsvtBaseSeq P Pt U (Φ.map (-·)) p.2 q.2
        else 0 := by
  have hmul_bd : ∀ (A₀ A₁ B₀ B₁ : Matrix ι ι ℂ),
      (Matrix.of fun p q : Bool × ι ↦
          if p.1 = q.1 then if p.1 = false then A₀ p.2 q.2 else A₁ p.2 q.2 else 0) *
        (Matrix.of fun p q : Bool × ι ↦
          if p.1 = q.1 then if p.1 = false then B₀ p.2 q.2 else B₁ p.2 q.2 else 0) =
      Matrix.of fun p q : Bool × ι ↦
        if p.1 = q.1 then if p.1 = false then (A₀ * B₀) p.2 q.2 else (A₁ * B₁) p.2 q.2 else 0 := by
    intro A₀ A₁ B₀ B₁
    ext ⟨b, i⟩ ⟨c, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply]
    cases b <;> cases c <;> simp
  have h1K : ∀ (M : Matrix ι ι ℂ),
      (1 : Matrix Bool Bool ℂ) ⊗ₖ M =
      Matrix.of fun p q : Bool × ι ↦
        if p.1 = q.1 then if p.1 = false then M p.2 q.2 else M p.2 q.2 else 0 := by
    intro M
    ext ⟨b, i⟩ ⟨c, j⟩
    cases b <;> cases c <;> simp
  induction Φ with
  | nil =>
    ext ⟨b, i⟩ ⟨c, j⟩
    cases b <;> cases c <;> simp [qsvtAlternating, qsvtBaseSeq, Matrix.one_apply]
  | cons φ rest ih =>
    simp only [qsvtAlternating, List.map_cons, qsvtBaseSeq, List.length_map]
    split_ifs with hpar
    · rw [projPhaseGate_eq_blockDiag hPt φ, h1K U, ih, hmul_bd, hmul_bd]
    · rw [projPhaseGate_eq_blockDiag hP φ, h1K Uᴴ, ih, hmul_bd, hmul_bd]

/-- Conjugating `qsvtAlternating` by `H ⊗ I` (equivalently sandwiching between `⟨+|` and `|+⟩`)
extracts the average `(1/2)(qsvtBaseSeq Φ + qsvtBaseSeq (-Φ))` in its `(false, false)` block. -/
theorem blockTopLeft_hadamard_qsvtAlternating {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pt U : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hPt : IsOrthogonalProjector Pt) (Φ : List ℝ) :
    blockTopLeft false
      ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) *
        qsvtAlternating P Pt U Φ *
        (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))) =
      ((1 / 2 : ℂ)) • (qsvtBaseSeq P Pt U Φ + qsvtBaseSeq P Pt U (Φ.map (-·))) := by
  rw [qsvtAlternating_eq_blockDiag hP hPt Φ]
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext i j
  simp only [blockTopLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    kroneckerMap_apply, Matrix.one_apply, Cslib.Quantum.Gate.hadamardMatrix, Matrix.of_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Bool.true_eq_false, Bool.false_eq_true, Bool.and_false, Bool.false_and,
    Finset.sum_const_zero, add_zero, zero_add, Complex.ofReal_inv]
  calc
    (Real.sqrt 2 : ℂ)⁻¹ * qsvtBaseSeq P Pt U (List.map (fun x ↦ -x) Φ) i j *
        (Real.sqrt 2 : ℂ)⁻¹ +
      (Real.sqrt 2 : ℂ)⁻¹ * qsvtBaseSeq P Pt U Φ i j * (Real.sqrt 2 : ℂ)⁻¹
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (qsvtBaseSeq P Pt U Φ i j +
              qsvtBaseSeq P Pt U (List.map (fun x ↦ -x) Φ) i j) := by ring
    _ = 1 / 2 * (qsvtBaseSeq P Pt U Φ i j +
          qsvtBaseSeq P Pt U (List.map (fun x ↦ -x) Φ) i j) := by rw [h2]

/-! ### 2D Invariant Subspace Action for General QSVT (GSLW19 Theorem 17) -/

private theorem projPhase_mulVec_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} {v : ι → ℂ} (hv : P *ᵥ v = v) (φ : ℝ) :
    projPhase P φ *ᵥ v = Complex.exp (Complex.I * (φ : ℂ)) • v := by
  simp only [projPhase, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, hv, sub_self, smul_zero, add_zero]

private theorem projPhase_mulVec_of_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} {v : ι → ℂ} (hv : P *ᵥ v = 0) (φ : ℝ) :
    projPhase P φ *ᵥ v = Complex.exp (-Complex.I * (φ : ℂ)) • v := by
  simp only [projPhase, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, hv, smul_zero, sub_zero, zero_add]

/-- Core 2D invariant subspace action of `qsvtBaseSeq` on a singular triple `(σ, v, w)` with
`σ ∈ [-1, 1]` (covering both singular values `σ ∈ [0, 1]` and Hermitian eigenvalues `σ ∈ [-1,
  1]`). -/
theorem qsvtBaseSeq_subspace_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pt U : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hPt : IsOrthogonalProjector Pt) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (-1) 1) {v w : ι → ℂ}
    (hv_norm : star v ⬝ᵥ v = 1) (hw_norm : star w ⬝ᵥ w = 1)
    (hvP : P *ᵥ v = v) (hwPt : Pt *ᵥ w = w)
    (hUv : Pt *ᵥ (U *ᵥ v) = (σ : ℂ) • w)
    (hUhw : P *ᵥ (Uᴴ *ᵥ w) = (σ : ℂ) • v) (Φ : List ℝ) :
    (Φ.length % 2 = 0 →
      P *ᵥ (qsvtBaseSeq P Pt U Φ *ᵥ v) = ((qspReflectAlt Φ σ) false false) • v) ∧
    (Φ.length % 2 = 1 →
      Pt *ᵥ (qsvtBaseSeq P Pt U Φ *ᵥ v) = ((qspReflectAlt Φ σ) false false) • w) := by
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  set s : ℝ := Real.sqrt (1 - σ ^ 2)
  have hs_sq : (s : ℂ) * (s : ℂ) = 1 - (σ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1σ]; push_cast; ring
  have hU_mul_Uh : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff.mp hU)
    rwa [Matrix.star_eq_conjTranspose] at h
  have hUh_mul_U : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff'.mp hU)
    rwa [Matrix.star_eq_conjTranspose] at h
  -- Orthogonal complement vectors `vPerp`, `wPerp` (set to `0` when `s = 0`, i.e., `|σ| = 1`)
  let wPerp : ι → ℂ := if s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) • ((1 - Pt) *ᵥ (U *ᵥ v))
  let vPerp : ι → ℂ := if s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) • ((1 - P) *ᵥ (Uᴴ *ᵥ w))
  have hwPerp_ker : Pt *ᵥ wPerp = 0 := by
    dsimp only [wPerp]
    split_ifs
    · simp
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPt.mul_compl, Matrix.zero_mulVec, smul_zero]
  have hvPerp_ker : P *ᵥ vPerp = 0 := by
    dsimp only [vPerp]
    split_ifs
    · simp
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP.mul_compl, Matrix.zero_mulVec, smul_zero]
  have hUv_eq : U *ᵥ v = (σ : ℂ) • w + (s : ℂ) • wPerp := by
    dsimp only [wPerp]
    split_ifs with hs0
    · -- `s = 0` → `σ² = 1` → `‖(1 - Πtilde) (U v)‖² = 0` → `(1 - Πtilde) (U v) = 0`
      have hσ2 : σ ^ 2 = 1 := by
        have : s ^ 2 = 0 := by rw [hs0]; ring
        rw [Real.sq_sqrt h1σ] at this
        linarith
      have hrem0 : (1 - Pt) *ᵥ (U *ᵥ v) = 0 := by
        set r := (1 - Pt) *ᵥ (U *ᵥ v)
        have hr_norm : star r ⬝ᵥ r = 0 := by
          have h1 : star r ⬝ᵥ r =
              star (U *ᵥ v) ⬝ᵥ ((1 - Pt)ᴴ * (1 - Pt)) *ᵥ (U *ᵥ v) := by
            simp only [r, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              Matrix.mulVec_mulVec, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [h1, hPt.compl_isHermitian.eq, hPt.compl_sq, Matrix.sub_mulVec, Matrix.one_mulVec,
            hUv, dotProduct_sub]
          have hnormU : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = 1 := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUh_mul_U,
              Matrix.vecMul_one, hv_norm]
          have hproj : star (U *ᵥ v) ⬝ᵥ ((σ : ℂ) • w) = ((σ ^ 2 : ℝ) : ℂ) := by
            have hw1 : (σ : ℂ) • w = Pt *ᵥ ((σ : ℂ) • w) := by
              rw [Matrix.mulVec_smul, hwPt]
            rw [hw1, Matrix.dotProduct_mulVec, ← hPt.1.eq,
              ← Matrix.star_mulVec, hUv, star_smul, smul_dotProduct, dotProduct_smul, hw_norm]
            simp [sq]
          rw [hnormU, hproj, hσ2]; simp
        ext i
        have hsum0 : ∑ j : ι, ‖r j‖ ^ 2 = 0 := by
          have hre := congr_arg Complex.re hr_norm
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
          exact hre
        have hi0 : ‖r i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      have hdecomp : U *ᵥ v = Pt *ᵥ (U *ᵥ v) + (1 - Pt) *ᵥ (U *ᵥ v) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      rw [hdecomp, hUv, hrem0, add_zero, smul_zero, add_zero]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one, one_smul,
        Matrix.sub_mulVec, Matrix.one_mulVec, hUv]
      abel
  have hUhw_eq : Uᴴ *ᵥ w = (σ : ℂ) • v + (s : ℂ) • vPerp := by
    dsimp only [vPerp]
    split_ifs with hs0
    · have hσ2 : σ ^ 2 = 1 := by
        have : s ^ 2 = 0 := by rw [hs0]; ring
        rw [Real.sq_sqrt h1σ] at this
        linarith
      have hrem0 : (1 - P) *ᵥ (Uᴴ *ᵥ w) = 0 := by
        set r := (1 - P) *ᵥ (Uᴴ *ᵥ w)
        have hr_norm : star r ⬝ᵥ r = 0 := by
          have h1 : star r ⬝ᵥ r =
              star (Uᴴ *ᵥ w) ⬝ᵥ ((1 - P)ᴴ * (1 - P)) *ᵥ (Uᴴ *ᵥ w) := by
            simp only [r, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              Matrix.mulVec_mulVec, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [h1, hP.compl_isHermitian.eq, hP.compl_sq, Matrix.sub_mulVec, Matrix.one_mulVec,
            hUhw, dotProduct_sub]
          have hnormUh : star (Uᴴ *ᵥ w) ⬝ᵥ (Uᴴ *ᵥ w) = 1 := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              Matrix.conjTranspose_conjTranspose, hU_mul_Uh, Matrix.vecMul_one, hw_norm]
          have hproj : star (Uᴴ *ᵥ w) ⬝ᵥ ((σ : ℂ) • v) = ((σ ^ 2 : ℝ) : ℂ) := by
            have hv1 : (σ : ℂ) • v = P *ᵥ ((σ : ℂ) • v) := by
              rw [Matrix.mulVec_smul, hvP]
            rw [hv1, Matrix.dotProduct_mulVec, ← hP.1.eq,
              ← Matrix.star_mulVec, hUhw, star_smul, smul_dotProduct, dotProduct_smul, hv_norm]
            simp [sq]
          rw [hnormUh, hproj, hσ2]; simp
        ext i
        have hsum0 : ∑ j : ι, ‖r j‖ ^ 2 = 0 := by
          have hre := congr_arg Complex.re hr_norm
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
          exact hre
        have hi0 : ‖r i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      have hdecomp : Uᴴ *ᵥ w = P *ᵥ (Uᴴ *ᵥ w) + (1 - P) *ᵥ (Uᴴ *ᵥ w) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      rw [hdecomp, hUhw, hrem0, add_zero, smul_zero, add_zero]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one, one_smul,
        Matrix.sub_mulVec, Matrix.one_mulVec, hUhw]
      abel
  have hUvPerp_eq : U *ᵥ vPerp = (s : ℂ) • w - (σ : ℂ) • wPerp := by
    by_cases hs0 : s = 0
    · simp [vPerp, wPerp, hs0]
    · have h1 : (s : ℂ) • (U *ᵥ vPerp) = (s : ℂ) • ((s : ℂ) • w - (σ : ℂ) • wPerp) := by
        rw [← Matrix.mulVec_smul]
        have h2 : (s : ℂ) • vPerp = Uᴴ *ᵥ w - (σ : ℂ) • v := eq_sub_of_add_eq' hUhw_eq.symm
        rw [h2, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU_mul_Uh, Matrix.one_mulVec,
          Matrix.mulVec_smul, hUv_eq]
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(w i) * hs_sq
      exact smul_right_injective (ι → ℂ) (Complex.ofReal_ne_zero.mpr hs0) h1
  have hUhwPerp_eq : Uᴴ *ᵥ wPerp = (s : ℂ) • v - (σ : ℂ) • vPerp := by
    by_cases hs0 : s = 0
    · simp [vPerp, wPerp, hs0]
    · have h1 : (s : ℂ) • (Uᴴ *ᵥ wPerp) = (s : ℂ) • ((s : ℂ) • v - (σ : ℂ) • vPerp) := by
        rw [← Matrix.mulVec_smul]
        have h2 : (s : ℂ) • wPerp = U *ᵥ v - (σ : ℂ) • w := eq_sub_of_add_eq' hUv_eq.symm
        rw [h2, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hUh_mul_U, Matrix.one_mulVec,
          Matrix.mulVec_smul, hUhw_eq]
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(v i) * hs_sq
      exact smul_right_injective (ι → ℂ) (Complex.ofReal_ne_zero.mpr hs0) h1
  -- Stronger inductive statement tracking BOTH `false` and `true` 2D coordinates!
  have hind : ∀ L : List ℝ,
      (L.length % 2 = 0 →
        qsvtBaseSeq P Pt U L *ᵥ v =
          ((qspReflectAlt L σ) false false) • v + ((qspReflectAlt L σ) true false) • vPerp) ∧
      (L.length % 2 = 1 →
        qsvtBaseSeq P Pt U L *ᵥ v =
          ((qspReflectAlt L σ) false false) • w + ((qspReflectAlt L σ) true false) • wPerp) := by
    intro L
    induction L with
    | nil =>
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      simp [qsvtBaseSeq, qspReflectAlt_nil]
    | cons φ rest ih =>
      simp only [List.length_cons]
      by_cases hpar : rest.length % 2 = 0
      · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
        have hprev := ih.1 hpar
        simp only [qsvtBaseSeq, hpar, ↓reduceIte, ← Matrix.mulVec_mulVec, hprev,
          Matrix.mulVec_add, Matrix.mulVec_smul, hUv_eq, hUvPerp_eq, Matrix.mulVec_sub,
          projPhase_mulVec_of_eq hwPt, projPhase_mulVec_of_zero hwPerp_ker, qspReflectAlt_cons]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Fintype.sum_bool, qspPhase_false_false, qspPhase_false_true, qspPhase_true_false,
          qspPhase_true_true, qspReflect_false_false, qspReflect_false_true,
          qspReflect_true_false, qspReflect_true_true, zero_mul, add_zero, zero_add, s]
        ring
      · have hpar1 : rest.length % 2 = 1 := by omega
        refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
        have hprev := ih.2 hpar1
        simp only [qsvtBaseSeq, hpar, ↓reduceIte, ← Matrix.mulVec_mulVec, hprev,
          Matrix.mulVec_add, Matrix.mulVec_smul, hUhw_eq, hUhwPerp_eq, Matrix.mulVec_sub,
          projPhase_mulVec_of_eq hvP, projPhase_mulVec_of_zero hvPerp_ker, qspReflectAlt_cons]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Fintype.sum_bool, qspPhase_false_false, qspPhase_false_true, qspPhase_true_false,
          qspPhase_true_true, qspReflect_false_false, qspReflect_false_true,
          qspReflect_true_false, qspReflect_true_true, zero_mul, add_zero, zero_add, s]
        ring
  refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · rw [(hind Φ).1 heven, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hvP, hvPerp_ker, smul_zero, add_zero]
  · rw [(hind Φ).2 hodd, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hwPt, hwPerp_ker, smul_zero, add_zero]

/-- Kernel case (`σ = 0`) of `qsvtBaseSeq`: if `Π v = v` and `Πtilde (U v) = 0`, then `qsvtBaseSeq`
bounces cleanly between `v` and `U v`, returning `(qspReflectAlt Φ 0) false false • v` for even
length and `0` under `Πtilde` for odd length (without requiring a unit left singular vector `w`). -/
theorem qsvtBaseSeq_zero_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pt U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {v : ι → ℂ} (hvP : P *ᵥ v = v) (hUv : Pt *ᵥ (U *ᵥ v) = 0) (Φ : List ℝ) :
    (Φ.length % 2 = 0 →
      P *ᵥ (qsvtBaseSeq P Pt U Φ *ᵥ v) = ((qspReflectAlt Φ 0) false false) • v) ∧
    (Φ.length % 2 = 1 →
      Pt *ᵥ (qsvtBaseSeq P Pt U Φ *ᵥ v) = 0) := by
  have hUh_mul_U : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hzero_entries : ∀ L : List ℝ,
      (L.length % 2 = 0 → (qspReflectAlt L 0) true false = 0) ∧
      (L.length % 2 = 1 → (qspReflectAlt L 0) false false = 0) := by
    intro L
    induction L with
    | nil => exact ⟨fun _ ↦ by simp [qspReflectAlt_nil], fun h ↦ absurd h (by decide)⟩
    | cons φ rest ih =>
      simp only [List.length_cons, qspReflectAlt_cons]
      by_cases hpar : rest.length % 2 = 0
      · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
        simp [Matrix.mul_apply, qspPhase_false_false, qspPhase_false_true,
          qspReflect_false_false, qspReflect_false_true, ih.1 hpar]
      · refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
        simp [Matrix.mul_apply, qspPhase_true_false, qspPhase_true_true,
          qspReflect_true_false, qspReflect_true_true, ih.2 (by omega)]
  have hind : ∀ L : List ℝ,
      (L.length % 2 = 0 → qsvtBaseSeq P Pt U L *ᵥ v =
        ((qspReflectAlt L 0) false false) • v) ∧
      (L.length % 2 = 1 → qsvtBaseSeq P Pt U L *ᵥ v =
        ((qspReflectAlt L 0) true false) • (U *ᵥ v)) := by
    intro L
    induction L with
    | nil =>
      exact ⟨fun _ ↦ by simp [qsvtBaseSeq, qspReflectAlt_nil], fun h ↦ absurd h (by decide)⟩
    | cons φ rest ih =>
      simp only [List.length_cons]
      by_cases hpar : rest.length % 2 = 0
      · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
        simp only [qsvtBaseSeq, hpar, ↓reduceIte, ← Matrix.mulVec_mulVec, ih.1 hpar,
          Matrix.mulVec_smul, projPhase_mulVec_of_zero hUv, smul_smul, qspReflectAlt_cons]
        congr 1
        simp [Matrix.mul_apply, qspPhase_true_false, qspPhase_true_true,
          qspReflect_true_false, qspReflect_true_true, (hzero_entries rest).1 hpar]
        ring
      · have hpar1 : rest.length % 2 = 1 := by omega
        refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
        simp only [qsvtBaseSeq, hpar, ↓reduceIte]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih.2 hpar1,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUh_mul_U, Matrix.one_mulVec,
          Matrix.mulVec_smul, projPhase_mulVec_of_eq hvP, smul_smul, qspReflectAlt_cons]
        congr 1
        simp [Matrix.mul_apply, qspPhase_false_false, qspPhase_false_true,
          qspReflect_false_false, qspReflect_false_true, (hzero_entries rest).2 hpar1]
        ring
  refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · rw [(hind Φ).1 heven, Matrix.mulVec_smul, hvP]
  · rw [(hind Φ).2 hodd, Matrix.mulVec_smul, hUv, smul_zero]

/-- **Real-part odd QSVT action** on singular triple `(σ, v, w)` (`σ ∈ [-1, 1]`): conjugating
`qsvtAlternating` by `H ⊗ I` (equivalently applying `⟨+|` and `|+⟩` on the ancilla qubit) maps
`v` to `Re((qspReflectAlt Φ σ) false false) • w` under `Πtilde`. -/
theorem qsvtAlternating_plus_action_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pt U : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hPt : IsOrthogonalProjector Pt) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (-1) 1) {v w : ι → ℂ}
    (hv_norm : star v ⬝ᵥ v = 1) (hw_norm : star w ⬝ᵥ w = 1)
    (hvP : P *ᵥ v = v) (hwPt : Pt *ᵥ w = w)
    (hUv : Pt *ᵥ (U *ᵥ v) = (σ : ℂ) • w)
    (hUhw : P *ᵥ (Uᴴ *ᵥ w) = (σ : ℂ) • v) {Φ : List ℝ} (hodd : Φ.length % 2 = 1) :
    Pt *ᵥ (blockTopLeft false
      ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) *
        qsvtAlternating P Pt U Φ *
        (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))) *ᵥ v) =
      ((((qspReflectAlt Φ σ) false false).re : ℝ) : ℂ) • w := by
  rw [blockTopLeft_hadamard_qsvtAlternating hP hPt Φ, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_add]
  have h1 := (qsvtBaseSeq_subspace_action hP hPt hU hσ hv_norm hw_norm hvP hwPt hUv hUhw Φ).2 hodd
  have h2 := (qsvtBaseSeq_subspace_action hP hPt hU hσ hv_norm hw_norm hvP hwPt hUv hUhw
    (Φ.map (-·))).2 (by simpa using hodd)
  rw [h1, h2, qspReflectAlt_neg_apply, ← add_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.add_conj]
  push_cast; ring

/-- **Real-part even QSVT action** on singular triple `(σ, v, w)` (`σ ∈ [-1, 1]`). -/
theorem qsvtAlternating_plus_action_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Pt U : Matrix ι ι ℂ} (hP : IsOrthogonalProjector P)
    (hPt : IsOrthogonalProjector Pt) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (-1) 1) {v w : ι → ℂ}
    (hv_norm : star v ⬝ᵥ v = 1) (hw_norm : star w ⬝ᵥ w = 1)
    (hvP : P *ᵥ v = v) (hwPt : Pt *ᵥ w = w)
    (hUv : Pt *ᵥ (U *ᵥ v) = (σ : ℂ) • w)
    (hUhw : P *ᵥ (Uᴴ *ᵥ w) = (σ : ℂ) • v) {Φ : List ℝ} (heven : Φ.length % 2 = 0) :
    P *ᵥ (blockTopLeft false
      ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) *
        qsvtAlternating P Pt U Φ *
        (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))) *ᵥ v) =
      ((((qspReflectAlt Φ σ) false false).re : ℝ) : ℂ) • v := by
  rw [blockTopLeft_hadamard_qsvtAlternating hP hPt Φ, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_add]
  have h1 := (qsvtBaseSeq_subspace_action hP hPt hU hσ hv_norm hw_norm hvP hwPt hUv hUhw Φ).1 heven
  have h2 := (qsvtBaseSeq_subspace_action hP hPt hU hσ hv_norm hw_norm hvP hwPt hUv hUhw
    (Φ.map (-·))).1 (by simpa using heven)
  rw [h1, h2, qspReflectAlt_neg_apply, ← add_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.add_conj]
  push_cast; ring


end Papers.arxiv_2503_18696
