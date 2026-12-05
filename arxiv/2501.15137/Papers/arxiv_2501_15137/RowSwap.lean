module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hang Liu, Yuan-Hong Tao, jing-Run Lan,
   Shao-Ming Fei, "Quantum Algorithms for Matrix Operations Based on Unitary Transformations and
   Ancillary State Measurements", arXiv:2501.15137, https://arxiv.org/abs/2501.15137. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15137.CircuitCompiler
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantum Algorithm for Swapping Two Rows of a Matrix (Section 2.2 & Appendix 1)

Formalization of Section 2.2 ("Swapping two rows of a matrix", `main.tex:275-459`) and Appendix 1
(`main.tex:716-930`) of Yu-Hang Liu, Yuan-Hong Tao, Jing-Run Lan, and Shao-Ming Fei, *Quantum
Algorithms for Matrix Operations Based on Unitary Transformations and Ancillary State
Measurements* (`arXiv:2501.15137`).

Given a normalized `2^n × 2^m` complex matrix `A` and distinct row indices `k ≠ l`, Steps 1–7
apply five unitary transformations `W^{(1)}`, `W^{(2)}`, `W^{(3)}`, `W^{(4)}`, `W^{(5)}` to
`|Ψ₁⟩ ⊗ |Ψ₂⟩ ⊗ |0000⟩_{B₁ B₂ B₃}` and measure the 4-qubit ancilla `B₁ B₂ B₃` in `|0001⟩`.
The measurement succeeds with the dimension- and matrix-independent probability `1 / 24` and
produces the exact post-measurement state `|Ψ(rowSwap A k l)⟩ ⊗ |l⟩_{R₂} ⊗ |k⟩_{C₂}`.
The elementary `{H, NOT, CNOT, Toffoli}` circuit compilation is proved in `RowSwapCircuit.lean`.

We also verify the worked `4 × 4` example in Appendix 1 together with its exact Frobenius-norm
repair (`129 / 128` vs. `1`).

## Main definitions

* `rowSwap`: classical row-swap operation exchanging rows `k` and `l` of `A`.
* `rowSwapAuxMatrix`, `rowSwapAuxState`: the `2^n × 2^n` auxiliary matrix `Z` and pure state `|Ψ₂⟩`.
* `rowSwapW1`–`rowSwapW5`, `rowSwapPhi0`–`rowSwapPhi5`: the exact unitary operators and
  intermediate quantum states `|Φ₀⟩`–`|Φ₅⟩` of Steps 1–6.
* `appendixMatrix`, `appendixMatrixNormalized`: the literal `4 × 4` matrix from Appendix 1 and its
  unit-norm rescaling.

## Main results

* `rowSwap_measureProb`: exact measurement probability `1 / 24` on `|0001⟩_{B₁ B₂ B₃}`.
* `rowSwap_postMeasure`: exact post-measurement state
  `|Ψ(rowSwap A k l)⟩ ⊗ |l⟩_{R₂} ⊗ |k⟩_{C₂}`.
* `appendixMatrix_norm_sq`, `not_isNormalizedMatrix_appendixMatrix`,
  `appendixMatrix_unnormalized_measureProb`: exact verification of the `129 / 128` Frobenius norm
  and `43 / 1024 ≠ 1 / 24` conditional squared norm for the literal Appendix 1 matrix.
* `isNormalizedMatrix_appendixMatrixNormalized`, `appendixMatrixNormalized_measureProb`,
  `appendixMatrixNormalized_postMeasure`: exact `1 / 24` success probability and row-swapped output
  for the normalized Appendix 1 matrix.
-/

public section

namespace Papers.arxiv_2501_15137

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-! ### Classical row swapping -/

/-- Matrix obtained by swapping row `k` and row `l` of `A`. -/
def rowSwap {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ :=
  A.submatrix (Equiv.swap k l) id

/-- Entry formula for `rowSwap A k l`. -/
theorem rowSwap_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    rowSwap A k l i j = if i = k then A l j else if i = l then A k j else A i j := by
  simp only [rowSwap, Matrix.submatrix_apply, id_eq, Equiv.swap_apply_def]
  split_ifs <;> rfl

/-- Swapping two rows preserves the squared Frobenius norm. -/
theorem sum_norm_sq_rowSwap {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) :
    ∑ i, ∑ j, ‖rowSwap A k l i j‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
  Equiv.sum_comp (Equiv.swap k l) fun i ↦ ∑ j : Fin (2 ^ m), ‖A i j‖ ^ 2

/-- Swapping two rows preserves `IsNormalizedMatrix`. -/
theorem isNormalizedMatrix_rowSwap {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (hA : IsNormalizedMatrix A) (k l : Fin (2 ^ n)) :
    IsNormalizedMatrix (rowSwap A k l) := by
  rw [isNormalizedMatrix_iff, sum_norm_sq_rowSwap]
  exact (isNormalizedMatrix_iff A).mp hA

/-! ### Register structures and Steps 1–7 unitary evolution (Section 2.2) -/

/-- Primary system product basis `(R₁, C₁) × (R₂, C₂)` for the row-swapping algorithm. -/
abbrev RowSwapSys (n m : ℕ) := (BitString n × BitString m) × (BitString n × BitString n)

/-- Compact four-register record `(R₁, C₁, R₂, C₂)` equivalent to `RowSwapSys n m`, providing
constant-depth `DecidableEq` and `Fintype` synthesis for Steps 2–6 unitary operators. -/
@[ext]
structure RowSwapReg (n m : ℕ) where
  /-- Matrix row register `R₁`. -/
  r₁ : BitString n
  /-- Matrix column register `C₁`. -/
  c₁ : BitString m
  /-- Auxiliary row register `R₂`. -/
  r₂ : BitString n
  /-- Auxiliary column register `C₂`. -/
  c₂ : BitString n
deriving DecidableEq

/-- Canonical equivalence identifying `RowSwapReg n m` with `RowSwapSys n m`. -/
def rowSwapSysEquiv (n m : ℕ) : RowSwapReg n m ≃ RowSwapSys n m where
  toFun s := ((s.r₁, s.c₁), (s.r₂, s.c₂))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `rowSwapSysEquiv`. -/
theorem rowSwapSysEquiv_apply (n m : ℕ) (s : RowSwapReg n m) :
    rowSwapSysEquiv n m s = ((s.r₁, s.c₁), (s.r₂, s.c₂)) := by rfl

/-- Evaluation of `(rowSwapSysEquiv n m).symm`. -/
theorem rowSwapSysEquiv_symm_apply (n m : ℕ) (p : RowSwapSys n m) :
    (rowSwapSysEquiv n m).symm p = ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ := by rfl

noncomputable instance instFintypeRowSwapReg (n m : ℕ) : Fintype (RowSwapReg n m) :=
  Fintype.ofEquiv (RowSwapSys n m) (rowSwapSysEquiv n m).symm

/-- Spectator register record used to isolate the active qubits in Steps 3–4. -/
@[ext]
private structure RowSwapSpec (n m : ℕ) where
  c : BitString m
  r : BitString n
  b₁ : Bool
  b₂ : Bool
deriving DecidableEq

private def rowSwapSpecEquiv (n m : ℕ) :
    RowSwapSpec n m ≃ (BitString m × BitString n) × (Bool × Bool) where
  toFun s := ((s.c, s.r), (s.b₁, s.b₂))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeRowSwapSpec (n m : ℕ) : Fintype (RowSwapSpec n m) :=
  Fintype.ofEquiv _ (rowSwapSpecEquiv n m).symm

/-- Intermediate state basis `RowSwapReg × (B₁, B₂¹, B₂²)` after introducing `B₁` and `B₂`. -/
abbrev RowSwapMid (n m : ℕ) := RowSwapReg n m × BitString 3

/-- Full unitary state basis `RowSwapReg × ((B₁, B₂¹, B₂²) × B₃)` after introducing `B₃`. -/
abbrev RowSwapFull (n m : ℕ) := RowSwapReg n m × (BitString 3 × Bool)

/-- Auxiliary `2^n × 2^n` matrix `Z` (`main.tex:291-297`) with entries `1 / √3` at
`(l, k)`, `(k, k)`, and `(l, l)`, and `0` elsewhere. -/
noncomputable def rowSwapAuxMatrix (n : ℕ) (k l : Fin (2 ^ n)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦
    if (i = l ∧ j = k) ∨ (i = k ∧ j = k) ∨ (i = l ∧ j = l) then
      (((Real.sqrt 3)⁻¹ : ℝ) : ℂ)
    else 0

/-- For distinct `k ≠ l`, the auxiliary matrix `Z` is normalized (`‖Z‖_F^2 = 1`). -/
theorem isNormalizedMatrix_rowSwapAuxMatrix {n : ℕ} {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    IsNormalizedMatrix (rowSwapAuxMatrix n k l) := by
  rw [isNormalizedMatrix_iff]
  have hrow : ∀ i : Fin (2 ^ n),
      (∑ j : Fin (2 ^ n), ‖rowSwapAuxMatrix n k l i j‖ ^ 2) =
        if i = l then 2 / 3 else if i = k then 1 / 3 else 0 := fun i ↦ by
    by_cases hil : i = l
    · subst hil
      simp only [↓reduceIte]
      have hterm : ∀ j : Fin (2 ^ n),
          ‖rowSwapAuxMatrix n k i i j‖ ^ 2 =
            (if j = k then (1 / 3 : ℝ) else 0) + (if j = i then (1 / 3 : ℝ) else 0) := fun j ↦ by
        by_cases hjk : j = k <;> by_cases hji : j = i
        · exact (hkl (hjk.symm.trans hji)).elim
        · subst hjk; simp [rowSwapAuxMatrix, hji]
        · subst hji; simp [rowSwapAuxMatrix, hjk]
        · simp [rowSwapAuxMatrix, hjk, hji]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    · by_cases hik : i = k
      · subst hik
        simp only [hil, ↓reduceIte]
        have hterm : ∀ j : Fin (2 ^ n),
            ‖rowSwapAuxMatrix n i l i j‖ ^ 2 = if j = i then (1 / 3 : ℝ) else 0 := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [rowSwapAuxMatrix, hil]
          · simp [rowSwapAuxMatrix, hil, hji]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [hil, hik, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [rowSwapAuxMatrix, hil, hik]
  simp_rw [hrow]
  have hsplit : ∀ i : Fin (2 ^ n),
      (if i = l then (2 / 3 : ℝ) else if i = k then 1 / 3 else 0) =
        (if i = l then 2 / 3 else 0) + (if i = k then 1 / 3 else 0) := fun i ↦ by
    by_cases hil : i = l <;> by_cases hik : i = k
    · exact (hkl (hik.symm.trans hil)).elim
    · subst hil; simp [hkl.symm]
    · subst hik; simp [hkl]
    · simp [hil, hik]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

/-- Auxiliary pure state `|Ψ₂⟩ = (1 / √3) (|l⟩|k⟩ + |k⟩|k⟩ + |l⟩|l⟩)` (`main.tex:296`). -/
noncomputable def rowSwapAuxState (n : ℕ) (k l : Fin (2 ^ n)) :
    EuclideanSpace ℂ (BitString n × BitString n) :=
  encodeMatrix (rowSwapAuxMatrix n k l)

/-- Explicit three-ket expansion of `|Ψ₂⟩` (`main.tex:296`). -/
theorem rowSwapAuxState_eq {n : ℕ} {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    rowSwapAuxState n k l =
      (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) •
        (prodState (ket ((BitString.equivFin n).symm l))
            (ket ((BitString.equivFin n).symm k)) +
         prodState (ket ((BitString.equivFin n).symm k))
            (ket ((BitString.equivFin n).symm k)) +
         prodState (ket ((BitString.equivFin n).symm l))
            (ket ((BitString.equivFin n).symm l))) := by
  have hne : (BitString.equivFin n).symm k ≠ (BitString.equivFin n).symm l :=
    fun h ↦ hkl ((BitString.equivFin n).symm.injective h)
  ext ⟨r₂, c₂⟩
  simp only [rowSwapAuxState, encodeMatrix_apply, rowSwapAuxMatrix, Matrix.of_apply,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, prodState_apply,
    ket_apply]
  have hrk : BitString.equivFin n r₂ = k ↔ r₂ = (BitString.equivFin n).symm k :=
    ((BitString.equivFin n).eq_symm_apply).symm
  have hrl : BitString.equivFin n r₂ = l ↔ r₂ = (BitString.equivFin n).symm l :=
    ((BitString.equivFin n).eq_symm_apply).symm
  have hck : BitString.equivFin n c₂ = k ↔ c₂ = (BitString.equivFin n).symm k :=
    ((BitString.equivFin n).eq_symm_apply).symm
  have hcl : BitString.equivFin n c₂ = l ↔ c₂ = (BitString.equivFin n).symm l :=
    ((BitString.equivFin n).eq_symm_apply).symm
  simp only [hrk, hrl, hck, hcl]
  by_cases h1 : r₂ = (BitString.equivFin n).symm l <;>
    by_cases h2 : r₂ = (BitString.equivFin n).symm k <;>
    by_cases h3 : c₂ = (BitString.equivFin n).symm k <;>
    by_cases h4 : c₂ = (BitString.equivFin n).symm l <;>
    simp_all

/-- Step 1 initial state `|Φ₀⟩ = |Ψ₁⟩ ⊗ |Ψ₂⟩` (`main.tex:300-302`). -/
noncomputable def rowSwapPhi0 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowSwapSys n m) :=
  prodState (encodeMatrix A) (rowSwapAuxState n k l)

/-- `|Φ₀⟩` has unit norm whenever `A` is normalized and `k ≠ l`. -/
theorem norm_rowSwapPhi0 {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    {k l : Fin (2 ^ n)} (hA : IsNormalizedMatrix A) (hkl : k ≠ l) :
    ‖rowSwapPhi0 A k l‖ = 1 := by
  rw [rowSwapPhi0, rowSwapAuxState, norm_prodState, norm_encodeMatrix_eq_one hA,
    norm_encodeMatrix_eq_one (isNormalizedMatrix_rowSwapAuxMatrix hkl), mul_one]

/-- Basis reindexing isolating `(R₂, C₂, B₁)` for Step 2 operator `W^{(1)}_{R₂ C₂ B₁}`. -/
def rowSwapW1Equiv (n m : ℕ) :
    (RowSwapReg n m × Bool) ≃
      (BitString n × BitString m) × ((BitString n × BitString n) × Bool) where
  toFun x := ((x.1.r₁, x.1.c₁), ((x.1.r₂, x.1.c₂), x.2))
  invFun y := (⟨y.1.1, y.1.2, y.2.1.1, y.2.1.2⟩, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 2 unitary `W^{(1)}_{R₂ C₂ B₁} = |l⟩|k⟩⟨l|⟨k| ⊗ σ_x + (I - P) ⊗ I` (`main.tex:309`). -/
noncomputable def rowSwapW1 (n m : ℕ) (k l : Fin (2 ^ n)) :
    Matrix.unitaryGroup (RowSwapReg n m × Bool) ℂ :=
  reindexUnitary (rowSwapW1Equiv n m)
    (kronUnitary 1 (projCtrlNot fun p : BitString n × BitString n ↦
      p = ((BitString.equivFin n).symm l, (BitString.equivFin n).symm k)))

/-- Step 2 state `|Φ₁⟩ = W^{(1)}_{R₂ C₂ B₁} (|Φ₀⟩ ⊗ |0⟩_{B₁})` (`main.tex:314-318`). -/
noncomputable def rowSwapPhi1 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowSwapReg n m × Bool) :=
  unitaryEquiv (rowSwapW1 n m k l)
    (prodState (stateEquiv (rowSwapSysEquiv n m).symm (rowSwapPhi0 A k l)) (ket false))

private lemma rowSwapPhi1_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) (s : RowSwapReg n m) (b₁ : Bool) :
    (rowSwapPhi1 A k l).ofLp (s, b₁) =
      if b₁ = decide (s.r₂ = (BitString.equivFin n).symm l ∧ s.c₂ = (BitString.equivFin n).symm k)
      then (rowSwapPhi0 A k l).ofLp ((s.r₁, s.c₁), (s.r₂, s.c₂))
      else 0 := by
  have he : rowSwapW1Equiv n m (s, b₁) = ((s.r₁, s.c₁), ((s.r₂, s.c₂), b₁)) := rfl
  rw [rowSwapPhi1, rowSwapW1, unitaryEquiv_reindexUnitary_apply, he, unitaryEquiv_oneKron_apply]
  have hp := unitaryEquiv_projCtrlNot_apply
    (fun p : BitString n × BitString n ↦
      p = ((BitString.equivFin n).symm l, (BitString.equivFin n).symm k))
    (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
      (stateEquiv (rowSwapW1Equiv n m)
        (prodState (stateEquiv (rowSwapSysEquiv n m).symm (rowSwapPhi0 A k l)) (ket false))).ofLp
        ((s.r₁, s.c₁), x))
    (s.r₂, s.c₂) b₁
  rw [show ((projCtrlNot fun p : BitString n × BitString n ↦
        p = ((BitString.equivFin n).symm l, (BitString.equivFin n).symm k) : Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (stateEquiv (rowSwapW1Equiv n m)
          (prodState (stateEquiv (rowSwapSysEquiv n m).symm (rowSwapPhi0 A k l)) (ket false))).ofLp
          ((s.r₁, s.c₁), k')) ((s.r₂, s.c₂), b₁) =
      (unitaryEquiv (projCtrlNot fun p : BitString n × BitString n ↦
          p = ((BitString.equivFin n).symm l, (BitString.equivFin n).symm k))
        (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
          (stateEquiv (rowSwapW1Equiv n m)
            (prodState (stateEquiv (rowSwapSysEquiv n m).symm (rowSwapPhi0 A k l))
              (ket false))).ofLp
            ((s.r₁, s.c₁), x))).ofLp ((s.r₂, s.c₂), b₁) from rfl, hp]
  simp only [stateEquiv_apply, rowSwapW1Equiv, rowSwapSysEquiv, Equiv.coe_fn_symm_mk,
    Equiv.symm_symm, Equiv.coe_fn_mk, prodState_apply, ket_apply, Prod.mk.injEq]
  by_cases h : s.r₂ = (BitString.equivFin n).symm l ∧ s.c₂ = (BitString.equivFin n).symm k <;>
    cases b₁ <;> simp [h]

/-- Equivalence combining `(RowSwapReg × B₁) × B₂` into `RowSwapMid = RowSwapReg × BitString 3`. -/
def rowSwapAppendB2Equiv (n m : ℕ) :
    (RowSwapReg n m × Bool) × BitString 2 ≃ RowSwapMid n m where
  toFun x := (x.1.1, ![x.1.2, x.2 0, x.2 1])
  invFun y := ((y.1, y.2 0), ![y.2 1, y.2 2])
  left_inv x := by
    rcases x with ⟨⟨s, b₁⟩, b₂⟩
    refine Prod.ext (Prod.ext rfl rfl) ?_
    funext i; fin_cases i <;> rfl
  right_inv y := by
    rcases y with ⟨s, b⟩
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl

private def rowSwapW2_1Equiv (n m : ℕ) :
    RowSwapMid n m ≃ RowSwapSpec n m × ((BitString n × BitString n) × Bool) where
  toFun x := (⟨x.1.c₁, x.1.c₂, x.2 0, x.2 2⟩, ((x.1.r₁, x.1.r₂), x.2 1))
  invFun y := (⟨y.2.1.1, y.1.c, y.2.1.2, y.1.r⟩, ![y.1.b₁, y.2.2, y.1.b₂])
  left_inv x := by
    rcases x with ⟨⟨r₁, c₁, r₂, c₂⟩, b⟩
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl
  right_inv y := by
    rcases y with ⟨⟨c₁, c₂, b₀, b₂⟩, ⟨⟨r₁, r₂⟩, b₁⟩⟩
    rfl

private def rowSwapW2_2Equiv (n m : ℕ) :
    RowSwapMid n m ≃ RowSwapSpec n m × ((BitString n × BitString n) × Bool) where
  toFun x := (⟨x.1.c₁, x.1.r₂, x.2 0, x.2 1⟩, ((x.1.r₁, x.1.c₂), x.2 2))
  invFun y := (⟨y.2.1.1, y.1.c, y.1.r, y.2.1.2⟩, ![y.1.b₁, y.1.b₂, y.2.2])
  left_inv x := by
    rcases x with ⟨⟨r₁, c₁, r₂, c₂⟩, b⟩
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl
  right_inv y := by
    rcases y with ⟨⟨c₁, r₂, b₀, b₁⟩, ⟨⟨r₁, c₂⟩, b₂⟩⟩
    rfl

/-- Step 3 first factor `W^{(1)} = |k⟩_{R₁}|l⟩_{R₂}⟨k|⟨l| ⊗ σ^{(x)}_{B₂¹} + (I - P) ⊗ I`
(`main.tex:343`). -/
noncomputable def rowSwapW2_1 (n m : ℕ) (k l : Fin (2 ^ n)) :
    Matrix.unitaryGroup (RowSwapMid n m) ℂ :=
  reindexUnitary (rowSwapW2_1Equiv n m)
    (kronUnitary 1 (projCtrlNot fun p : BitString n × BitString n ↦
      p = ((BitString.equivFin n).symm k, (BitString.equivFin n).symm l)))

/-- Step 3 second factor `W^{(2)} = |l⟩_{R₁}|k⟩_{C₂}⟨l|⟨k| ⊗ σ^{(x)}_{B₂²} + (I - P) ⊗ I`
(`main.tex:344`). -/
noncomputable def rowSwapW2_2 (n m : ℕ) (k l : Fin (2 ^ n)) :
    Matrix.unitaryGroup (RowSwapMid n m) ℂ :=
  reindexUnitary (rowSwapW2_2Equiv n m)
    (kronUnitary 1 (projCtrlNot fun p : BitString n × BitString n ↦
      p = ((BitString.equivFin n).symm l, (BitString.equivFin n).symm k)))

/-- Step 3 composite unitary `W^{(2)}_{R₁ R₂ C₂ B₂} = W^{(2)} W^{(1)}` (`main.tex:350`). -/
noncomputable def rowSwapW2 (n m : ℕ) (k l : Fin (2 ^ n)) :
    Matrix.unitaryGroup (RowSwapMid n m) ℂ :=
  rowSwapW2_2 n m k l * rowSwapW2_1 n m k l

/-- Step 3 state `|Φ₂⟩ = W^{(2)}_{R₁ R₂ C₂ B₂} (|Φ₁⟩ ⊗ |00⟩_{B₂})` (`main.tex:352-358`). -/
noncomputable def rowSwapPhi2 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowSwapMid n m) :=
  unitaryEquiv (rowSwapW2 n m k l)
    (stateEquiv (rowSwapAppendB2Equiv n m) (prodState (rowSwapPhi1 A k l) (ket (allZeros 2))))

private lemma unitaryEquiv_rowSwapW2_1_apply {n m : ℕ} (k l : Fin (2 ^ n))
    (ψ : EuclideanSpace ℂ (RowSwapMid n m)) (s : RowSwapReg n m) (b : BitString 3) :
    (unitaryEquiv (rowSwapW2_1 n m k l) ψ).ofLp (s, b) =
      ψ.ofLp (s,
        ![b 0, if s.r₁ = (BitString.equivFin n).symm k ∧ s.r₂ = (BitString.equivFin n).symm l
               then !b 1 else b 1, b 2]) := by
  have he : rowSwapW2_1Equiv n m (s, b) = (⟨s.c₁, s.c₂, b 0, b 2⟩, ((s.r₁, s.r₂), b 1)) := rfl
  rw [rowSwapW2_1, unitaryEquiv_reindexUnitary_apply, he, unitaryEquiv_oneKron_apply]
  have hp := unitaryEquiv_projCtrlNot_apply
    (fun p : BitString n × BitString n ↦
      p = ((BitString.equivFin n).symm k, (BitString.equivFin n).symm l))
    (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
      (stateEquiv (rowSwapW2_1Equiv n m) ψ).ofLp (⟨s.c₁, s.c₂, b 0, b 2⟩, x))
    (s.r₁, s.r₂) (b 1)
  rw [show ((projCtrlNot fun p : BitString n × BitString n ↦
        p = ((BitString.equivFin n).symm k, (BitString.equivFin n).symm l) : Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (stateEquiv (rowSwapW2_1Equiv n m) ψ).ofLp (⟨s.c₁, s.c₂, b 0, b 2⟩, k'))
        ((s.r₁, s.r₂), b 1) =
      (unitaryEquiv (projCtrlNot fun p : BitString n × BitString n ↦
          p = ((BitString.equivFin n).symm k, (BitString.equivFin n).symm l))
        (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
          (stateEquiv (rowSwapW2_1Equiv n m) ψ).ofLp (⟨s.c₁, s.c₂, b 0, b 2⟩, x))).ofLp
        ((s.r₁, s.r₂), b 1) from rfl, hp]
  simp [stateEquiv_apply, rowSwapW2_1Equiv]

private lemma unitaryEquiv_rowSwapW2_2_apply {n m : ℕ} (k l : Fin (2 ^ n))
    (ψ : EuclideanSpace ℂ (RowSwapMid n m)) (s : RowSwapReg n m) (b : BitString 3) :
    (unitaryEquiv (rowSwapW2_2 n m k l) ψ).ofLp (s, b) =
      ψ.ofLp (s,
        ![b 0, b 1, if s.r₁ = (BitString.equivFin n).symm l ∧ s.c₂ = (BitString.equivFin n).symm k
                    then !b 2 else b 2]) := by
  have he : rowSwapW2_2Equiv n m (s, b) = (⟨s.c₁, s.r₂, b 0, b 1⟩, ((s.r₁, s.c₂), b 2)) := rfl
  rw [rowSwapW2_2, unitaryEquiv_reindexUnitary_apply, he, unitaryEquiv_oneKron_apply]
  have hp := unitaryEquiv_projCtrlNot_apply
    (fun p : BitString n × BitString n ↦
      p = ((BitString.equivFin n).symm l, (BitString.equivFin n).symm k))
    (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
      (stateEquiv (rowSwapW2_2Equiv n m) ψ).ofLp (⟨s.c₁, s.r₂, b 0, b 1⟩, x))
    (s.r₁, s.c₂) (b 2)
  rw [show ((projCtrlNot fun p : BitString n × BitString n ↦
        p = ((BitString.equivFin n).symm l, (BitString.equivFin n).symm k) : Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (stateEquiv (rowSwapW2_2Equiv n m) ψ).ofLp (⟨s.c₁, s.r₂, b 0, b 1⟩, k'))
        ((s.r₁, s.c₂), b 2) =
      (unitaryEquiv (projCtrlNot fun p : BitString n × BitString n ↦
          p = ((BitString.equivFin n).symm l, (BitString.equivFin n).symm k))
        (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
          (stateEquiv (rowSwapW2_2Equiv n m) ψ).ofLp (⟨s.c₁, s.r₂, b 0, b 1⟩, x))).ofLp
        ((s.r₁, s.c₂), b 2) from rfl, hp]
  simp [stateEquiv_apply, rowSwapW2_2Equiv]

/-- Amplitude formula for the Step 3 state `|Φ₂⟩` (`main.tex:352-358`). -/
theorem rowSwapPhi2_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) (s : RowSwapReg n m) (b : BitString 3) :
    (rowSwapPhi2 A k l).ofLp (s, b) =
      if b 0 = decide (s.r₂ = (BitString.equivFin n).symm l ∧
              s.c₂ = (BitString.equivFin n).symm k) ∧
         b 1 = decide (s.r₁ = (BitString.equivFin n).symm k ∧
              s.r₂ = (BitString.equivFin n).symm l) ∧
         b 2 = decide (s.r₁ = (BitString.equivFin n).symm l ∧
              s.c₂ = (BitString.equivFin n).symm k)
      then (rowSwapPhi0 A k l).ofLp ((s.r₁, s.c₁), (s.r₂, s.c₂))
      else 0 := by
  rw [rowSwapPhi2, rowSwapW2, unitaryEquiv_mul, unitaryEquiv_rowSwapW2_2_apply,
    unitaryEquiv_rowSwapW2_1_apply]
  simp only [stateEquiv_apply, rowSwapAppendB2Equiv, Equiv.coe_fn_symm_mk, prodState_apply,
    ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, rowSwapPhi1_apply]
  have hall : ∀ x y : Bool, (![x, y] : BitString 2) = allZeros 2 ↔ x = false ∧ y = false := by
    intro x y
    constructor
    · intro h
      exact ⟨by simpa [allZeros_apply] using congrFun h 0,
        by simpa [allZeros_apply] using congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      funext i; fin_cases i <;> simp [allZeros_apply]
  simp only [hall]
  by_cases h0 : s.r₂ = (BitString.equivFin n).symm l ∧ s.c₂ = (BitString.equivFin n).symm k <;>
    by_cases h1 : s.r₁ = (BitString.equivFin n).symm k ∧ s.r₂ = (BitString.equivFin n).symm l <;>
    by_cases h2 : s.r₁ = (BitString.equivFin n).symm l ∧ s.c₂ = (BitString.equivFin n).symm k <;>
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
    (split_ifs; simp_all)

private def rowSwapW3_1Equiv (n m : ℕ) :
    RowSwapMid n m ≃ RowSwapSpec n m × ((BitString n × BitString n) × Bool) where
  toFun x := (⟨x.1.c₁, x.1.r₂, x.2 0, x.2 2⟩, ((x.1.r₁, x.1.c₂), x.2 1))
  invFun y := (⟨y.2.1.1, y.1.c, y.1.r, y.2.1.2⟩, ![y.1.b₁, y.2.2, y.1.b₂])
  left_inv x := by
    rcases x with ⟨⟨r₁, c₁, r₂, c₂⟩, b⟩
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl
  right_inv y := by
    rcases y with ⟨⟨c₁, r₂, b₀, b₂⟩, ⟨⟨r₁, c₂⟩, b₁⟩⟩
    rfl

private def rowSwapW3_2Equiv (n m : ℕ) :
    RowSwapMid n m ≃ RowSwapSpec n m × ((BitString n × BitString n) × Bool) where
  toFun x := (⟨x.1.c₁, x.1.c₂, x.2 0, x.2 1⟩, ((x.1.r₁, x.1.r₂), x.2 2))
  invFun y := (⟨y.2.1.1, y.1.c, y.2.1.2, y.1.r⟩, ![y.1.b₁, y.1.b₂, y.2.2])
  left_inv x := by
    rcases x with ⟨⟨r₁, c₁, r₂, c₂⟩, b⟩
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl
  right_inv y := by
    rcases y with ⟨⟨c₁, c₂, b₀, b₁⟩, ⟨⟨r₁, r₂⟩, b₂⟩⟩
    rfl

/-- Step 4 first factor `SWAP_{R₁, C₂} ⊗ |1⟩⟨1|_{B₂¹} + I ⊗ |0⟩⟨0|_{B₂¹}` (`main.tex:369`). -/
noncomputable def rowSwapW3_1 (n m : ℕ) : Matrix.unitaryGroup (RowSwapMid n m) ℂ :=
  reindexUnitary (rowSwapW3_1Equiv n m) (kronUnitary 1 (cswapRegUnitary (BitString n)))

/-- Step 4 second factor `SWAP_{R₁, R₂} ⊗ |1⟩⟨1|_{B₂²} + I ⊗ |0⟩⟨0|_{B₂²}` (`main.tex:371`). -/
noncomputable def rowSwapW3_2 (n m : ℕ) : Matrix.unitaryGroup (RowSwapMid n m) ℂ :=
  reindexUnitary (rowSwapW3_2Equiv n m) (kronUnitary 1 (cswapRegUnitary (BitString n)))

/-- Step 4 composite unitary `W^{(3)}_{R₁ R₂ C₂ B₂} = W^{(2)} W^{(1)}` (`main.tex:376`). -/
noncomputable def rowSwapW3 (n m : ℕ) : Matrix.unitaryGroup (RowSwapMid n m) ℂ :=
  rowSwapW3_2 n m * rowSwapW3_1 n m

/-- Step 4 state `|Φ₃⟩ = W^{(3)}_{R₁ R₂ C₂ B₂} |Φ₂⟩` (`main.tex:378-382`). -/
noncomputable def rowSwapPhi3 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowSwapMid n m) :=
  unitaryEquiv (rowSwapW3 n m) (rowSwapPhi2 A k l)

/-- Action of `rowSwapW3_1 n m` on state amplitudes. -/
theorem unitaryEquiv_rowSwapW3_1_apply {n m : ℕ} (ψ : EuclideanSpace ℂ (RowSwapMid n m))
    (s : RowSwapReg n m) (b : BitString 3) :
    (unitaryEquiv (rowSwapW3_1 n m) ψ).ofLp (s, b) =
      ψ.ofLp (⟨if b 1 then s.c₂ else s.r₁, s.c₁, s.r₂, if b 1 then s.r₁ else s.c₂⟩, b) := by
  have he : rowSwapW3_1Equiv n m (s, b) = (⟨s.c₁, s.r₂, b 0, b 2⟩, ((s.r₁, s.c₂), b 1)) := rfl
  rw [rowSwapW3_1, unitaryEquiv_reindexUnitary_apply, he, unitaryEquiv_oneKron_apply]
  have hp := unitaryEquiv_cswapRegUnitary_apply
    (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
      (stateEquiv (rowSwapW3_1Equiv n m) ψ).ofLp (⟨s.c₁, s.r₂, b 0, b 2⟩, x))
    (s.r₁, s.c₂) (b 1)
  rw [show ((cswapRegUnitary (BitString n) : Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (stateEquiv (rowSwapW3_1Equiv n m) ψ).ofLp (⟨s.c₁, s.r₂, b 0, b 2⟩, k'))
        ((s.r₁, s.c₂), b 1) =
      (unitaryEquiv (cswapRegUnitary (BitString n))
        (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
          (stateEquiv (rowSwapW3_1Equiv n m) ψ).ofLp (⟨s.c₁, s.r₂, b 0, b 2⟩, x))).ofLp
        ((s.r₁, s.c₂), b 1) from rfl, hp]
  have hb : ![b 0, b 1, b 2] = b := by funext i; fin_cases i <;> rfl
  cases hb1 : b 1
  · have hb' : ![b 0, false, b 2] = b := hb1 ▸ hb
    simp [stateEquiv_apply, rowSwapW3_1Equiv, hb']
  · have hb' : ![b 0, true, b 2] = b := hb1 ▸ hb
    simp [stateEquiv_apply, rowSwapW3_1Equiv, hb']

/-- Action of `rowSwapW3_2 n m` on state amplitudes. -/
theorem unitaryEquiv_rowSwapW3_2_apply {n m : ℕ} (ψ : EuclideanSpace ℂ (RowSwapMid n m))
    (s : RowSwapReg n m) (b : BitString 3) :
    (unitaryEquiv (rowSwapW3_2 n m) ψ).ofLp (s, b) =
      ψ.ofLp (⟨if b 2 then s.r₂ else s.r₁, s.c₁, if b 2 then s.r₁ else s.r₂, s.c₂⟩, b) := by
  have he : rowSwapW3_2Equiv n m (s, b) = (⟨s.c₁, s.c₂, b 0, b 1⟩, ((s.r₁, s.r₂), b 2)) := rfl
  rw [rowSwapW3_2, unitaryEquiv_reindexUnitary_apply, he, unitaryEquiv_oneKron_apply]
  have hp := unitaryEquiv_cswapRegUnitary_apply
    (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
      (stateEquiv (rowSwapW3_2Equiv n m) ψ).ofLp (⟨s.c₁, s.c₂, b 0, b 1⟩, x))
    (s.r₁, s.r₂) (b 2)
  rw [show ((cswapRegUnitary (BitString n) : Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (stateEquiv (rowSwapW3_2Equiv n m) ψ).ofLp (⟨s.c₁, s.c₂, b 0, b 1⟩, k'))
        ((s.r₁, s.r₂), b 2) =
      (unitaryEquiv (cswapRegUnitary (BitString n))
        (WithLp.toLp 2 fun x : (BitString n × BitString n) × Bool ↦
          (stateEquiv (rowSwapW3_2Equiv n m) ψ).ofLp (⟨s.c₁, s.c₂, b 0, b 1⟩, x))).ofLp
        ((s.r₁, s.r₂), b 2) from rfl, hp]
  have hb : ![b 0, b 1, b 2] = b := by funext i; fin_cases i <;> rfl
  cases hb2 : b 2
  · have hb' : ![b 0, b 1, false] = b := hb2 ▸ hb
    simp [stateEquiv_apply, rowSwapW3_2Equiv, hb']
  · have hb' : ![b 0, b 1, true] = b := hb2 ▸ hb
    simp [stateEquiv_apply, rowSwapW3_2Equiv, hb']

/-- Exact entry formula for `|Φ₃⟩` in terms of `|Φ₂⟩` after both controlled swaps `W^{(3)}`. -/
theorem rowSwapPhi3_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) (s : RowSwapReg n m) (b : BitString 3) :
    (rowSwapPhi3 A k l).ofLp (s, b) =
      (rowSwapPhi2 A k l).ofLp
        (⟨if b 1 then s.c₂ else if b 2 then s.r₂ else s.r₁, s.c₁,
          if b 2 then s.r₁ else s.r₂,
          if b 1 then (if b 2 then s.r₂ else s.r₁) else s.c₂⟩, b) := by
  rw [rowSwapPhi3, rowSwapW3, unitaryEquiv_mul, unitaryEquiv_rowSwapW3_2_apply,
    unitaryEquiv_rowSwapW3_1_apply]

/-- Step 5 factor `V^{(1)} = |100⟩⟨100|_{B₁ B₂} ⊗ σ_x + (I - P^{(1)}) ⊗ I` (`main.tex:399`). -/
noncomputable def rowSwapV1 : Matrix.unitaryGroup (BitString 3 × Bool) ℂ :=
  projCtrlNot fun b : BitString 3 ↦ b = ![true, false, false]

/-- Step 5 factor `V^{(2)} = |001⟩⟨001|_{B₁ B₂} ⊗ σ_x + (I - P^{(2)}) ⊗ I` (`main.tex:400`). -/
noncomputable def rowSwapV2 : Matrix.unitaryGroup (BitString 3 × Bool) ℂ :=
  projCtrlNot fun b : BitString 3 ↦ b = ![false, false, true]

/-- Step 5 factor `V^{(3)} = |010⟩⟨010|_{B₁ B₂} ⊗ σ_x + (I - P^{(3)}) ⊗ I` (`main.tex:401`). -/
noncomputable def rowSwapV3 : Matrix.unitaryGroup (BitString 3 × Bool) ℂ :=
  projCtrlNot fun b : BitString 3 ↦ b = ![false, true, false]

/-- Step 5 unitary `W^{(4)}_{B₁ B₂ B₃} = V^{(1)} V^{(2)} V^{(3)}` (`main.tex:394`). -/
noncomputable def rowSwapW4 (n m : ℕ) : Matrix.unitaryGroup (RowSwapFull n m) ℂ :=
  kronUnitary 1 (rowSwapV1 * rowSwapV2 * rowSwapV3)

/-- Step 5 state `|Φ₄⟩ = W^{(4)}_{B₁ B₂ B₃} (|Φ₃⟩ ⊗ |0⟩_{B₃})` (`main.tex:406-413`). -/
noncomputable def rowSwapPhi4 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowSwapFull n m) :=
  unitaryEquiv (rowSwapW4 n m)
    (stateEquiv (Equiv.prodAssoc (RowSwapReg n m) (BitString 3) Bool)
      (prodState (rowSwapPhi3 A k l) (ket false)))

/-- Amplitude formula for the Step 5 state `|Φ₄⟩` (`main.tex:406-413`). -/
theorem rowSwapPhi4_apply {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) (s : RowSwapReg n m) (b : BitString 3) (b₃ : Bool) :
    (rowSwapPhi4 A k l).ofLp (s, (b, b₃)) =
      (rowSwapPhi3 A k l).ofLp (s, b) *
        if b₃ = decide (b = ![true, false, false] ∨ b = ![false, false, true] ∨
            b = ![false, true, false]) then 1 else 0 := by
  rw [rowSwapPhi4, rowSwapW4, unitaryEquiv_oneKron_apply]
  rw [show ((rowSwapV1 * rowSwapV2 * rowSwapV3 : Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (stateEquiv (Equiv.prodAssoc (RowSwapReg n m) (BitString 3) Bool)
          (prodState (rowSwapPhi3 A k l) (ket false))).ofLp (s, k')) (b, b₃) =
      (unitaryEquiv (rowSwapV1 * rowSwapV2 * rowSwapV3)
        (WithLp.toLp 2 fun k' : BitString 3 × Bool ↦
          (stateEquiv (Equiv.prodAssoc (RowSwapReg n m) (BitString 3) Bool)
            (prodState (rowSwapPhi3 A k l) (ket false))).ofLp (s, k'))).ofLp (b, b₃) from rfl]
  rw [unitaryEquiv_mul, unitaryEquiv_mul]
  simp only [rowSwapV1, rowSwapV2, rowSwapV3, unitaryEquiv_projCtrlNot_apply, stateEquiv_apply,
    Equiv.prodAssoc_symm_apply, prodState_apply, ket_apply]
  by_cases h1 : b = ![true, false, false]
  · subst h1
    have h12 : (![true, false, false] : BitString 3) ≠ ![false, false, true] := by
      intro h; exact Bool.noConfusion (congrFun h 0)
    have h13 : (![true, false, false] : BitString 3) ≠ ![false, true, false] := by
      intro h; exact Bool.noConfusion (congrFun h 0)
    cases b₃ <;> simp [h12, h13]
  · by_cases h2 : b = ![false, false, true]
    · subst h2
      have h23 : (![false, false, true] : BitString 3) ≠ ![false, true, false] := by
        intro h; exact Bool.noConfusion (congrFun h 1)
      cases b₃ <;> simp [h1, h23]
    · by_cases h3 : b = ![false, true, false]
      · subst h3; cases b₃ <;> simp [h1, h2]
      · cases b₃ <;> simp [h1, h2, h3]

private lemma rowSwapPhi4_apply_true {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) (s : RowSwapReg n m) (b : BitString 3) :
    (rowSwapPhi4 A k l).ofLp (s, (b, true)) =
      if s.r₂ = (BitString.equivFin n).symm l ∧ s.c₂ = (BitString.equivFin n).symm k then
        if b = ![true, false, false] ∧
            s.r₁ ≠ (BitString.equivFin n).symm k ∧ s.r₁ ≠ (BitString.equivFin n).symm l then
          (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * A (BitString.equivFin n s.r₁) (BitString.equivFin m s.c₁)
        else if b = ![false, false, true] ∧ s.r₁ = (BitString.equivFin n).symm k then
          (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * A l (BitString.equivFin m s.c₁)
        else if b = ![false, true, false] ∧ s.r₁ = (BitString.equivFin n).symm l then
          (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * A k (BitString.equivFin m s.c₁)
        else 0
      else 0 := by
  have hne : (BitString.equivFin n).symm k ≠ (BitString.equivFin n).symm l :=
    fun h ↦ hkl ((BitString.equivFin n).symm.injective h)
  rw [rowSwapPhi4_apply, rowSwapPhi3, rowSwapW3, unitaryEquiv_mul,
    unitaryEquiv_rowSwapW3_2_apply, unitaryEquiv_rowSwapW3_1_apply, rowSwapPhi2_apply]
  rcases s with ⟨r₁, c₁, r₂, c₂⟩
  by_cases h1 : b = ![true, false, false]
  · subst h1
    have h12 : (![true, false, false] : BitString 3) ≠ ![false, false, true] := by
      intro h; exact Bool.noConfusion (congrFun h 0)
    have h13 : (![true, false, false] : BitString 3) ≠ ![false, true, false] := by
      intro h; exact Bool.noConfusion (congrFun h 0)
    simp only [true_or, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true,
      h12, h13, false_and]
    by_cases hrc : r₂ = (BitString.equivFin n).symm l ∧ c₂ = (BitString.equivFin n).symm k
    · rcases hrc with ⟨rfl, rfl⟩
      simp only [and_self, true_and, ↓reduceIte, rowSwapPhi0,
        prodState_apply, encodeMatrix_apply, rowSwapAuxState_eq hkl, WithLp.ofLp_smul,
        WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply, hne, hne.symm]
      by_cases hrk : r₁ = (BitString.equivFin n).symm k <;>
        by_cases hrl : r₁ = (BitString.equivFin n).symm l <;>
        simp [hrk, hrl, mul_comm]
    · simp [hrc]
  · by_cases h2 : b = ![false, false, true]
    · subst h2
      have h23 : (![false, false, true] : BitString 3) ≠ ![false, true, false] := by
        intro h; exact Bool.noConfusion (congrFun h 1)
      simp only [h1, h23, true_or, or_true, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Bool.false_eq_true, false_and]
      by_cases hrc : r₂ = (BitString.equivFin n).symm l ∧ c₂ = (BitString.equivFin n).symm k
      · rcases hrc with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, true_and, rowSwapPhi0, prodState_apply, encodeMatrix_apply,
          rowSwapAuxState_eq hkl, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, ket_apply, hne, hne.symm]
        by_cases hrk : r₁ = (BitString.equivFin n).symm k
        · subst hrk
          simp [hne, mul_comm]
        · by_cases hrl : r₁ = (BitString.equivFin n).symm l <;> simp [hrk, hrl, hne.symm]
      · simp [hrc]
    · by_cases h3 : b = ![false, true, false]
      · subst h3
        simp only [h1, h2, or_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, false_and]
        by_cases hrc : r₂ = (BitString.equivFin n).symm l ∧ c₂ = (BitString.equivFin n).symm k
        · rcases hrc with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, true_and, rowSwapPhi0, prodState_apply,
            encodeMatrix_apply, rowSwapAuxState_eq hkl, WithLp.ofLp_smul, WithLp.ofLp_add,
            Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply, hne, hne.symm]
          by_cases hrl : r₁ = (BitString.equivFin n).symm l
          · subst hrl
            simp [hne.symm, mul_comm]
          · by_cases hrk : r₁ = (BitString.equivFin n).symm k <;> simp [hrk, hrl, hne]
        · simp only [hrc, ↓reduceIte]
          split_ifs with hc <;>
            first
            | (have hck := of_decide_eq_true hc.2.1.symm; exact (hrc ⟨hck.2, hck.1⟩).elim)
            | simp
      · simp [h1, h2, h3]

/-- Step 6 Hadamard unitary `W^{(5)}_{B₁ B₂} = H^{⊗ 3}` acting on `(B₁, B₂)` (`main.tex:422`). -/
noncomputable def rowSwapW5 (n m : ℕ) : Matrix.unitaryGroup (RowSwapFull n m) ℂ :=
  kronUnitary 1 (kronUnitary (hadamardTensorUnitary 3) 1)

/-- Step 6 state `|Φ₅⟩ = W^{(5)}_{B₁ B₂} |Φ₄⟩` (`main.tex:424-428`), presented on the product
basis `RowSwapSys n m × (BitString 3 × Bool)` for direct measurement of `B₁ B₂ B₃`. -/
noncomputable def rowSwapPhi5 {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) : EuclideanSpace ℂ (RowSwapSys n m × (BitString 3 × Bool)) :=
  stateEquiv (Equiv.prodCongr (rowSwapSysEquiv n m) (Equiv.refl (BitString 3 × Bool)))
    (unitaryEquiv (rowSwapW5 n m) (rowSwapPhi4 A k l))

/-- `|Φ₅⟩` has unit norm whenever `A` is normalized and `k ≠ l`. -/
theorem norm_rowSwapPhi5 {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    {k l : Fin (2 ^ n)} (hA : IsNormalizedMatrix A) (hkl : k ≠ l) :
    ‖rowSwapPhi5 A k l‖ = 1 := by
  simp only [rowSwapPhi5, rowSwapPhi4, rowSwapPhi3, rowSwapPhi2, rowSwapPhi1,
    LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, mul_one, norm_rowSwapPhi0 hA hkl]

/-- Amplitude of `|Φ₅⟩` on the `|000⟩_{B₁ B₂} |b₃⟩_{B₃}` measurement slice as the Hadamard sum over
`b : BitString 3` of `|Φ₄⟩`. -/
theorem rowSwapPhi5_apply_allZeros {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    (k l : Fin (2 ^ n)) (r₁ : BitString n) (c₁ : BitString m) (r₂ c₂ : BitString n) (b₃ : Bool) :
    (ancillaCondState (allZeros 3, b₃) (rowSwapPhi5 A k l)).ofLp ((r₁, c₁), (r₂, c₂)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 *
        ∑ b : BitString 3, (rowSwapPhi4 A k l).ofLp (⟨r₁, c₁, r₂, c₂⟩, (b, b₃)) := by
  rw [ancillaCondState_apply, rowSwapPhi5, stateEquiv_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, rowSwapW5,
    unitaryEquiv_oneKron_apply]
  have hhad := unitaryEquiv_hadamardTensor_kronOne_apply_allZeros (β := Bool) 3
    (WithLp.toLp 2 fun x : BitString 3 × Bool ↦
      (rowSwapPhi4 A k l).ofLp (⟨r₁, c₁, r₂, c₂⟩, x)) b₃
  rw [show ((kronUnitary (hadamardTensorUnitary 3) (1 : Matrix.unitaryGroup Bool ℂ) :
        Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (rowSwapPhi4 A k l).ofLp ((rowSwapSysEquiv n m).symm ((r₁, c₁), (r₂, c₂)), k'))
        (allZeros 3, b₃) =
      (unitaryEquiv (kronUnitary (hadamardTensorUnitary 3) 1)
        (WithLp.toLp 2 fun x : BitString 3 × Bool ↦
          (rowSwapPhi4 A k l).ofLp (⟨r₁, c₁, r₂, c₂⟩, x))).ofLp (allZeros 3, b₃) from rfl, hhad]

/-- Exact unnormalized conditional state of `(R₁, C₁, R₂, C₂)` on observing `|0001⟩_{B₁ B₂ B₃}`
(`main.tex:424-428`): it equals `(2^{-3/2} · 3^{-1/2}) • |Ψ(rowSwap A k l)⟩ ⊗ |l⟩_{R₂} ⊗ |k⟩_{C₂}`
for every matrix `A` and distinct `k ≠ l`. -/
theorem rowSwap_condState {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    ancillaCondState (allZeros 3, true) (rowSwapPhi5 A k l) =
      ((((Real.sqrt 2)⁻¹ : ℝ) ^ 3 * (Real.sqrt 3)⁻¹ : ℝ) : ℂ) •
        prodState (encodeMatrix (rowSwap A k l))
          (prodState (ket ((BitString.equivFin n).symm l))
            (ket ((BitString.equivFin n).symm k))) := by
  have hne : (BitString.equivFin n).symm k ≠ (BitString.equivFin n).symm l :=
    fun h ↦ hkl ((BitString.equivFin n).symm.injective h)
  ext ⟨⟨r₁, c₁⟩, ⟨r₂, c₂⟩⟩
  rw [ancillaCondState_apply, rowSwapPhi5, stateEquiv_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, rowSwapW5,
    unitaryEquiv_oneKron_apply]
  have hhad := unitaryEquiv_hadamardTensor_kronOne_apply_allZeros (β := Bool) 3
    (WithLp.toLp 2 fun x : BitString 3 × Bool ↦
      (rowSwapPhi4 A k l).ofLp (⟨r₁, c₁, r₂, c₂⟩, x)) true
  rw [show ((kronUnitary (hadamardTensorUnitary 3) (1 : Matrix.unitaryGroup Bool ℂ) :
        Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (rowSwapPhi4 A k l).ofLp ((rowSwapSysEquiv n m).symm ((r₁, c₁), (r₂, c₂)), k'))
        (allZeros 3, true) =
      (unitaryEquiv (kronUnitary (hadamardTensorUnitary 3) 1)
        (WithLp.toLp 2 fun x : BitString 3 × Bool ↦
          (rowSwapPhi4 A k l).ofLp (⟨r₁, c₁, r₂, c₂⟩, x))).ofLp (allZeros 3, true) from rfl, hhad]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply, encodeMatrix_apply,
    rowSwap_apply, ket_apply]
  have hrk : BitString.equivFin n r₁ = k ↔ r₁ = (BitString.equivFin n).symm k :=
    ((BitString.equivFin n).eq_symm_apply).symm
  have hrl : BitString.equivFin n r₁ = l ↔ r₁ = (BitString.equivFin n).symm l :=
    ((BitString.equivFin n).eq_symm_apply).symm
  simp only [hrk, hrl]
  by_cases hrc : r₂ = (BitString.equivFin n).symm l ∧ c₂ = (BitString.equivFin n).symm k
  · rcases hrc with ⟨rfl, rfl⟩
    simp only [↓reduceIte, mul_one, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
    congr 1
    simp_rw [rowSwapPhi4_apply_true A hkl]
    by_cases h1 : r₁ = (BitString.equivFin n).symm k
    · subst h1
      rw [Finset.sum_eq_single ![false, false, true]]
      · simp [hne]
      · intro b _ hb; simp [hne, hb]
      · simp
    · by_cases h2 : r₁ = (BitString.equivFin n).symm l
      · subst h2
        rw [Finset.sum_eq_single ![false, true, false]]
        · simp [hne.symm]
        · intro b _ hb; simp [hne.symm, hb]
        · simp
      · rw [Finset.sum_eq_single ![true, false, false]]
        · simp [h1, h2]
        · intro b _ hb; simp [h1, h2, hb]
        · simp
  · have hzero : (if r₂ = (BitString.equivFin n).symm l then (1 : ℂ) else 0) *
        (if c₂ = (BitString.equivFin n).symm k then 1 else 0) = 0 := by
      by_cases h1 : r₂ = (BitString.equivFin n).symm l
      · have h2 : c₂ ≠ (BitString.equivFin n).symm k := fun hc ↦ hrc ⟨h1, hc⟩
        simp [h1, h2]
      · simp [h1]
    rw [hzero, mul_zero, mul_zero]
    have hsum : (∑ b : BitString 3, (rowSwapPhi4 A k l).ofLp (⟨r₁, c₁, r₂, c₂⟩, (b, true))) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [rowSwapPhi4_apply_true A hkl]; simp [hrc]
    rw [hsum, mul_zero]

/-- General squared norm of the `|0001⟩_{B₁ B₂ B₃}` slice for an arbitrary (not necessarily
normalized) matrix `A`: `(∑_{i,j} |a_{ij}|^2) / 24`. -/
theorem rowSwap_measureProb_general {n m : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ)
    {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    ancillaMeasureProb (allZeros 3, true) (rowSwapPhi5 A k l) =
      (∑ i, ∑ j, ‖A i j‖ ^ 2) / 24 := by
  rw [ancillaMeasureProb_eq_norm_sq, rowSwap_condState A hkl, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul, inv_pow, inv_pow,
    show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), norm_prodState, norm_prodState, norm_ket, norm_ket,
    mul_one, mul_one, norm_sq_encodeMatrix, sum_norm_sq_rowSwap]
  ring

/-- **Step 7 measurement probability (Section 2.2, `main.tex:452`)**: for every normalized
`2^n × 2^m` matrix `A` and distinct rows `k ≠ l`, measuring `B₁ B₂ B₃` in `|0001⟩` succeeds with
exact constant probability `1 / 24`, independent of the matrix entries and dimensions. -/
theorem rowSwap_measureProb {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    {k l : Fin (2 ^ n)} (hA : IsNormalizedMatrix A) (hkl : k ≠ l) :
    ancillaMeasureProb (allZeros 3, true) (rowSwapPhi5 A k l) = 1 / 24 := by
  rw [rowSwap_measureProb_general A hkl, (isNormalizedMatrix_iff A).mp hA]

/-- Marginal measurement distribution via `Cslib.Quantum.measure`: the ancillary outcome `|0001⟩`
has exact `PMF` weight `ENNReal.ofReal (1 / 24)`. -/
theorem rowSwap_measure_map_snd {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    {k l : Fin (2 ^ n)} (hA : IsNormalizedMatrix A) (hkl : k ≠ l) :
    (Cslib.Quantum.measure (rowSwapPhi5 A k l) (norm_rowSwapPhi5 hA hkl)).map Prod.snd
        (allZeros 3, true) =
      ENNReal.ofReal (1 / 24) := by
  rw [measure_map_snd_apply, rowSwap_measureProb hA hkl]

/-- **Step 7 post-measurement state (Section 2.2, `main.tex:442-450`)**: conditioned on observing
`|0001⟩_{B₁ B₂ B₃}`, the primary system collapses to
`|Ψ(rowSwap A k l)⟩ ⊗ |l⟩_{R₂} ⊗ |k⟩_{C₂}`. -/
theorem rowSwap_postMeasure {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    {k l : Fin (2 ^ n)} (hA : IsNormalizedMatrix A) (hkl : k ≠ l) :
    ancillaPostMeasure (allZeros 3, true) (rowSwapPhi5 A k l) =
      prodState (encodeMatrix (rowSwap A k l))
        (prodState (ket ((BitString.equivFin n).symm l))
          (ket ((BitString.equivFin n).symm k))) := by
  rw [ancillaPostMeasure_eq, rowSwap_condState A hkl]
  set c : ℝ := ((Real.sqrt 2)⁻¹) ^ 3 * (Real.sqrt 3)⁻¹
  have hc_pos : 0 < c := by positivity
  have hnorm : ‖(c : ℂ) • prodState (encodeMatrix (rowSwap A k l))
      (prodState (ket ((BitString.equivFin n).symm l))
        (ket ((BitString.equivFin n).symm k)))‖ = c := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, norm_prodState, norm_prodState,
      norm_encodeMatrix_eq_one (isNormalizedMatrix_rowSwap hA k l), norm_ket, norm_ket, mul_one,
      mul_one, mul_one]
  rw [hnorm, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one,
    one_smul]

/-- The post-measurement state `|Φ₆⟩` has unit norm. -/
theorem norm_rowSwap_postMeasure {n m : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    {k l : Fin (2 ^ n)} (hA : IsNormalizedMatrix A) (hkl : k ≠ l) :
    ‖ancillaPostMeasure (allZeros 3, true) (rowSwapPhi5 A k l)‖ = 1 := by
  rw [rowSwap_postMeasure hA hkl, norm_prodState, norm_prodState,
    norm_encodeMatrix_eq_one (isNormalizedMatrix_rowSwap hA k l), norm_ket, norm_ket, mul_one,
    mul_one]

/-! ### Appendix 1: Worked `4 × 4` row-swap example and Frobenius-norm repair -/

/-- The literal `4 × 4` real matrix displayed in Appendix 1 (`main.tex:719-728`) for swapping the
4th and 2nd rows (`k = 3`, `l = 1` in 0-based indexing). -/
noncomputable def appendixMatrix : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 4
    | 0, 1 => 1 / 16
    | 0, 2 => 3 / 16
    | 0, 3 => 3 / 16
    | 1, 0 => 0
    | 1, 1 => 1 / 2
    | 1, 2 => 1 / 8
    | 1, 3 => 1 / 8
    | 2, 0 => 7 / 16
    | 2, 1 => 0
    | 2, 2 => 1 / 4
    | 2, 3 => 0
    | 3, 0 => 3 / 16
    | 3, 1 => 3 / 16
    | 3, 2 => 1 / 8
    | 3, 3 => 1 / 2
    | _, _ => 0

/-- Exact squared Frobenius norm of the literal Appendix 1 matrix (`main.tex:719-728`):
`35/256 + 72/256 + 65/256 + 86/256 = 258/256 = 129/128`. -/
theorem appendixMatrix_norm_sq :
    ∑ i : Fin (2 ^ 2), ∑ j : Fin (2 ^ 2), ‖appendixMatrix i j‖ ^ 2 = 129 / 128 := by
  change ∑ i : Fin 4, ∑ j : Fin 4, ‖appendixMatrix i j‖ ^ 2 = 129 / 128
  simp only [Fin.sum_univ_four, appendixMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num

/-- The literal Appendix 1 matrix (`main.tex:719-728`) is not normalized (`129 / 128 ≠ 1`). -/
theorem not_isNormalizedMatrix_appendixMatrix : ¬ IsNormalizedMatrix appendixMatrix := by
  rw [isNormalizedMatrix_iff, appendixMatrix_norm_sq]
  norm_num

/-- Applying the Section 2.2 unitaries literally to the unnormalized Appendix 1 matrix yields
`|0001⟩` slice squared norm `(129 / 128) / 24 = 43 / 1024`, not `1 / 24` (`main.tex:929`). -/
theorem appendixMatrix_unnormalized_measureProb :
    ancillaMeasureProb (allZeros 3, true)
        (rowSwapPhi5 appendixMatrix (3 : Fin (2 ^ 2)) (1 : Fin (2 ^ 2))) =
      43 / 1024 := by
  rw [rowSwap_measureProb_general appendixMatrix (by decide : (3 : Fin (2 ^ 2)) ≠ 1),
    appendixMatrix_norm_sq]
  norm_num

/-- Refutation of the literal `1 / 24` value in Appendix 1 (`main.tex:929`) without normalizing
`appendixMatrix`. -/
theorem appendixMatrix_unnormalized_measureProb_ne :
    ancillaMeasureProb (allZeros 3, true)
        (rowSwapPhi5 appendixMatrix (3 : Fin (2 ^ 2)) (1 : Fin (2 ^ 2))) ≠
      1 / 24 := by
  rw [appendixMatrix_unnormalized_measureProb]
  norm_num

/-- Sharp normalization repair for Appendix 1: rescaling `appendixMatrix` by `√(128 / 129)`
restores unit Frobenius norm while preserving all entry ratios. -/
noncomputable def appendixMatrixNormalized : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  ((Real.sqrt (128 / 129) : ℝ) : ℂ) • appendixMatrix

/-- `appendixMatrixNormalized` satisfies `IsNormalizedMatrix`. -/
theorem isNormalizedMatrix_appendixMatrixNormalized :
    IsNormalizedMatrix appendixMatrixNormalized := by
  rw [isNormalizedMatrix_iff]
  have hterm : ∀ i j : Fin (2 ^ 2),
      ‖appendixMatrixNormalized i j‖ ^ 2 = (128 / 129 : ℝ) * ‖appendixMatrix i j‖ ^ 2 :=
    fun i j ↦ by
      simp only [appendixMatrixNormalized, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 128 / 129)]
  simp_rw [hterm, ← Finset.mul_sum, appendixMatrix_norm_sq]
  norm_num

/-- On the normalized Appendix 1 matrix, measuring `B₁ B₂ B₃` in `|0001⟩` succeeds with exact
probability `1 / 24` (`main.tex:929`). -/
theorem appendixMatrixNormalized_measureProb :
    ancillaMeasureProb (allZeros 3, true)
        (rowSwapPhi5 appendixMatrixNormalized (3 : Fin (2 ^ 2)) (1 : Fin (2 ^ 2))) =
      1 / 24 :=
  rowSwap_measureProb isNormalizedMatrix_appendixMatrixNormalized (by decide)

/-- On the normalized Appendix 1 matrix, the Step 7 post-measurement state is the exact encoding
of `rowSwap appendixMatrixNormalized 3 1` tensored with `|01⟩_{R₂} |11⟩_{C₂}`
(`main.tex:921-928`). -/
theorem appendixMatrixNormalized_postMeasure :
    ancillaPostMeasure (allZeros 3, true)
        (rowSwapPhi5 appendixMatrixNormalized (3 : Fin (2 ^ 2)) (1 : Fin (2 ^ 2))) =
      prodState (encodeMatrix (rowSwap appendixMatrixNormalized 3 1))
        (prodState (ket ((BitString.equivFin 2).symm 1))
          (ket ((BitString.equivFin 2).symm 3))) :=
  rowSwap_postMeasure isNormalizedMatrix_appendixMatrixNormalized (by decide)

/-- The swapped rows of `appendixMatrix` match the four displayed row kets `|ψ₁⟩`–`|ψ₄⟩` in
Appendix 1 (`main.tex:859-877`). -/
theorem rowSwap_appendixMatrix_entries :
    rowSwap appendixMatrix 3 1 0 0 = 1 / 4 ∧
    rowSwap appendixMatrix 3 1 1 0 = 3 / 16 ∧
    rowSwap appendixMatrix 3 1 1 3 = 1 / 2 ∧
    rowSwap appendixMatrix 3 1 2 0 = 7 / 16 ∧
    rowSwap appendixMatrix 3 1 3 0 = 0 ∧
    rowSwap appendixMatrix 3 1 3 1 = 1 / 2 := by
  simp [rowSwap_apply, appendixMatrix]

end Papers.arxiv_2501_15137
