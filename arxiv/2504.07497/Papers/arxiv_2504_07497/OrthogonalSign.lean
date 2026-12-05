module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Agerskov, K. Splittorff, "Quantum
   Determinant Estimation", arXiv:2504.07497, https://arxiv.org/abs/2504.07497. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07497.QDEAlgorithm
public import TauCeti.Topology.Algebra.OrthogonalGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Determining the Sign of `det(O)` for Orthogonal Matrices `O ∈ O(N)`

This module formalizes Section 5 (`sec:detO`, `main.tex` lines 231–273, including the step-by-step
table on lines 246–256 and Figure 2 `Fig:QDE-for-O` on lines 263–272) of *Quantum Determinant
Estimation* (`arXiv:2504.07497`):

1. Every real orthogonal matrix $O \in O(N)$ satisfies $\det(O) \in \{1, -1\}$ and embeds into
   $U(N)$ via $\mathbb{R} \hookrightarrow \mathbb{C}$.
2. Topologically (`main.tex:235`), $O \in O(N)$ can be continuously deformed to the identity in
   $O(N)$ if and only if $\det(O) = 1$; if $\det(O) = -1$ ($N \ge 1$), no path to $I$ exists, but
   composing with a hyperplane reflection $R \in O(N)$ yields $R O$ continuously deformable to $I$
   (via `TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq`).
3. Running the QDE algorithm with $t = 1$ qubit (`qft 2 = H`) prepares
   $$(\tfrac{1 + \det(O)}{2}|0\rangle + \tfrac{1 - \det(O)}{2}|1\rangle) \otimes
   |\mathrm{ASYM}\rangle,$$
   determining $\det(O) \in \{1, -1\}$ with certainty (probability $1$) from a single measurement
   using $N$ controlled applications of $O$.

## Main definitions

* `Papers.arxiv_2504_07497.orthogonalToUnitary`: canonical inclusion $O(N) \hookrightarrow U(N)$.
* `Papers.arxiv_2504_07497.firstCoordReflection`: hyperplane reflection in the first coordinate
  for $N \ge 1$.

## Main results

* `Papers.arxiv_2504_07497.det_orthogonal_eq_one_or_neg_one`: $\det(O) = 1 \lor \det(O) = -1$.
* `Papers.arxiv_2504_07497.joined_one_iff_det_eq_one` and
  `Papers.arxiv_2504_07497.exists_reflection_mul_joined_one`: topological path-component
  characterization of $O(N)$ (`main.tex:235`).
* `Papers.arxiv_2504_07497.qft_two_apply` and `qft_two_inv_eq_self`: `qft 2` is the Hadamard
  gate.
* `Papers.arxiv_2504_07497.orthogonalQDE_afterAsym`, `orthogonalQDE_afterCtrlO`, and
  `orthogonalQDE_finalState`: exact verification of every row of the Section 5 table
  (`main.tex:246–256`).
* `Papers.arxiv_2504_07497.orthogonalQDE_prob_zero_eq_one_iff`,
  `Papers.arxiv_2504_07497.orthogonalQDE_prob_one_eq_one_iff`, and
  `Papers.arxiv_2504_07497.orthogonalQDE_deterministic`: exact certainty of the sign of $\det(O)$
  (`main.tex:260,271`).
-/

public section

namespace Papers.arxiv_2504_07497

open Matrix Finset
open scoped BigOperators Real

/-! ### Orthogonal determinants and path components (`main.tex:235`) -/

/-- Every real orthogonal matrix `O ∈ O(N)` has determinant `1` or `-1` (`main.tex:235`). -/
theorem det_orthogonal_eq_one_or_neg_one {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    (O : Matrix (Fin N) (Fin N) ℝ).det = 1 ∨ (O : Matrix (Fin N) (Fin N) ℝ).det = -1 := by
  have hmul : (O : Matrix (Fin N) (Fin N) ℝ)ᵀ * (O : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp O.2
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have hsq : (O : Matrix (Fin N) (Fin N) ℝ).det ^ 2 = 1 := by
    rw [sq]
    exact hdet
  exact sq_eq_one_iff.mp hsq

/-- **Section 5 (`main.tex:235`)**: an orthogonal matrix `O ∈ O(N)` can be continuously deformed
to the identity inside `O(N)` if and only if `det(O) = 1`. -/
theorem joined_one_iff_det_eq_one {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    Joined O 1 ↔ (O : Matrix (Fin N) (Fin N) ℝ).det = 1 := by
  rw [TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq]
  simp

/-- The reflection flipping the first coordinate of `ℝ^N` (for `N ≥ 1`). -/
def firstCoordReflection (N : ℕ) [NeZero N] : Matrix.orthogonalGroup (Fin N) ℝ :=
  ⟨Matrix.diagonal fun i : Fin N ↦ if i = 0 then (-1 : ℝ) else 1, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0 <;> simp [hi]
    · simp [hij]⟩

/-- `firstCoordReflection N` is an involution (`R * R = 1`). -/
theorem firstCoordReflection_mul_self (N : ℕ) [NeZero N] :
    firstCoordReflection N * firstCoordReflection N = 1 := by
  apply Subtype.ext
  ext i j
  change (Matrix.diagonal (fun k : Fin N ↦ if k = 0 then (-1 : ℝ) else 1) *
      Matrix.diagonal (fun k : Fin N ↦ if k = 0 then (-1 : ℝ) else 1)) i j =
    (1 : Matrix (Fin N) (Fin N) ℝ) i j
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0 <;> simp [hi]
  · simp [hij]

/-- `firstCoordReflection N` has determinant `-1`. -/
theorem det_firstCoordReflection (N : ℕ) [NeZero N] :
    (firstCoordReflection N : Matrix (Fin N) (Fin N) ℝ).det = -1 := by
  change (Matrix.diagonal fun i : Fin N ↦ if i = 0 then (-1 : ℝ) else 1).det = -1
  rw [Matrix.det_diagonal, Finset.prod_eq_single (0 : Fin N)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hnot
    exact (hnot (Finset.mem_univ 0)).elim

/-- **Section 5 (`main.tex:235`)**: if `det(O) = -1` (for `N ≥ 1`), then `O` cannot be
continuously deformed to `1` in `O(N)`, whereas multiplying by a reflection `R ∈ O(N)` yields
`R * O` continuously deformable to `1` in `O(N)`. -/
theorem exists_reflection_mul_joined_one {N : ℕ} [NeZero N]
    (O : Matrix.orthogonalGroup (Fin N) ℝ)
    (hO : (O : Matrix (Fin N) (Fin N) ℝ).det = -1) :
    ¬ Joined O 1 ∧
      ∃ R : Matrix.orthogonalGroup (Fin N) ℝ,
        (R : Matrix (Fin N) (Fin N) ℝ).det = -1 ∧ R * R = 1 ∧ Joined (R * O) 1 := by
  refine ⟨?_, firstCoordReflection N, det_firstCoordReflection N,
    firstCoordReflection_mul_self N, ?_⟩
  · rw [joined_one_iff_det_eq_one, hO]
    norm_num
  · rw [joined_one_iff_det_eq_one]
    have hdet : ((firstCoordReflection N * O : Matrix.orthogonalGroup (Fin N) ℝ) :
        Matrix (Fin N) (Fin N) ℝ).det =
        (firstCoordReflection N : Matrix (Fin N) (Fin N) ℝ).det *
          (O : Matrix (Fin N) (Fin N) ℝ).det := by
      exact Matrix.det_mul _ _
    rw [hdet, det_firstCoordReflection, hO]
    norm_num

/-! ### Inclusion `O(N) ↪ U(N)` (`main.tex:237`) -/

/-- Canonical group homomorphism embedding `O(N)` into `U(N)` via `ℝ ↪ ℂ` (`main.tex:237`). -/
def orthogonalToUnitary {N : ℕ} :
    Matrix.orthogonalGroup (Fin N) ℝ →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun O :=
    ⟨(O : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hconj : ((O : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal)ᴴ =
          ((O : Matrix (Fin N) (Fin N) ℝ)ᵀ).map Complex.ofReal := by
        ext i j
        simp [Matrix.conjTranspose_apply]
      rw [hconj]
      change ((O : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)) *
          (((O : Matrix (Fin N) (Fin N) ℝ)ᵀ).map (algebraMap ℝ ℂ)) = 1
      rw [← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp O.2]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' O₁ O₂ := by
    apply Subtype.ext
    change ((O₁.1 * O₂.1).map (algebraMap ℝ ℂ)) =
      O₁.1.map (algebraMap ℝ ℂ) * O₂.1.map (algebraMap ℝ ℂ)
    exact Matrix.map_mul (f := algebraMap ℝ ℂ)

/-- The determinant of `orthogonalToUnitary O` is the complex cast of `det(O)`. -/
theorem det_orthogonalToUnitary {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    (orthogonalToUnitary O : Matrix (Fin N) (Fin N) ℂ).det =
      ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ) := by
  exact (RingHom.map_det (algebraMap ℝ ℂ) (O : Matrix (Fin N) (Fin N) ℝ)).symm

/-! ### Hadamard characterization of `qft 2` and Section 5 Table (`main.tex:246-272`) -/

private theorem zmod2_eq_zero_or_one (j : ZMod 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For `t = 1` (`2^1 = 2`), `Cslib.Quantum.qft 2` is the Hadamard matrix
`(1 / √2) [[1, 1], [1, -1]]`. -/
theorem qft_two_apply (j k : ZMod 2) :
    (Cslib.Quantum.qft 2 : Matrix (ZMod 2) (ZMod 2) ℂ) j k =
      (if j = 1 ∧ k = 1 then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [Cslib.Quantum.qft_apply_eq_exp]
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_one j with rfl | rfl <;> rcases zmod2_eq_zero_or_one k with rfl | rfl
  · simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero,
      one_div, h01, and_self, ↓reduceIte, one_mul, Nat.cast_ofNat, hinv]
  · simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul,
      zero_div, Complex.exp_zero, one_div, h01, false_and, ↓reduceIte, one_mul, Nat.cast_ofNat,
      hinv]
  · simp only [ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, one_div, h01, and_false, ↓reduceIte, one_mul, Nat.cast_ofNat, hinv]
  · have hexp : Complex.exp (2 * π * Complex.I * (1 : ℕ) * (1 : ℕ) / (2 : ℕ)) = -1 := by
      have harg : (2 * (π : ℂ) * Complex.I * (1 : ℕ) * (1 : ℕ) / (2 : ℕ)) = π * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [ZMod.val_one, hexp, div_eq_mul_inv]
    simp only [and_self, ↓reduceIte, Nat.cast_ofNat, hinv]

/-- `Cslib.Quantum.qft 2` is self-inverse (Hermitian Hadamard gate): `(qft 2)⁻¹ = qft 2`. -/
theorem qft_two_inv_eq_self : (Cslib.Quantum.qft 2)⁻¹ = Cslib.Quantum.qft 2 := by
  apply Subtype.ext
  ext j k
  change star ((Cslib.Quantum.qft 2 : Matrix (ZMod 2) (ZMod 2) ℂ) k j) =
    (Cslib.Quantum.qft 2 : Matrix (ZMod 2) (ZMod 2) ℂ) j k
  rw [qft_two_apply, qft_two_apply]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_one j with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one k with rfl | rfl <;> simp [h01]

/-- **Section 5 Table, Row 3 (`H ⊗ Asym`, `main.tex:251`)**:
`qdeAfterAsym N 1 = (1 / √2) (|0⟩ + |1⟩) ⊗ |ASYM⟩`. -/
theorem orthogonalQDE_afterAsym (N : ℕ) :
    qdeAfterAsym N 1 =
      Cslib.Quantum.prodState
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Cslib.Quantum.ket (0 : ZMod 2) + Cslib.Quantum.ket 1))
        (asymState N) := by
  rw [qdeAfterAsym_eq_prodState]
  congr 1
  ext j
  rw [qft_ket_zero_apply]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one j with rfl | rfl <;> simp [Cslib.Quantum.ket_apply, h01, h10]

/-- **Section 5 Table, Row 4 (`cO^{⊗ N}`, `main.tex:252-253`)**:
`qdeAfterCtrlU (orthogonalToUnitary O) 1 = (1 / √2) (|0⟩ + det(O) |1⟩) ⊗ |ASYM⟩`. -/
theorem orthogonalQDE_afterCtrlO {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    qdeAfterCtrlU (orthogonalToUnitary O) 1 =
      Cslib.Quantum.prodState
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (Cslib.Quantum.ket (0 : ZMod 2) +
            ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ) • Cslib.Quantum.ket 1))
        (asymState N) := by
  rw [qdeAfterCtrlU_eq]
  ext ⟨j, w⟩
  have hdet : Complex.exp (Complex.I * (detPhase (orthogonalToUnitary O) : ℂ)) =
      ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ) := by
    rw [← det_eq_exp_I_mul_detPhase, det_orthogonalToUnitary]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_add, Pi.smul_apply, Finset.sum_apply,
    Pi.add_apply, smul_eq_mul, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  have hsum2 : ∀ f : ZMod (2 ^ 1) → ℂ, ∑ x : ZMod (2 ^ 1), f x = f 0 + f 1 := fun f ↦ by
    rw [show (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod (2 ^ 1)) ≠ 1)]
  rw [hsum2]
  have hpow1 : ((2 : ℝ) ^ (1 : ℕ)) = 2 := by norm_num
  have h01 : (0 : ZMod (2 ^ 1)) ≠ 1 := by decide
  have h10 : (1 : ZMod (2 ^ 1)) ≠ 0 := by decide
  have hv1 : (1 : ZMod (2 ^ 1)).val = 1 := rfl
  rcases zmod2_eq_zero_or_one j with rfl | rfl
  · simp [hpow1, h01]
  · simp only [hpow1, ZMod.val_zero, Nat.cast_zero, mul_zero, Complex.exp_zero, one_mul,
      h10, ↓reduceIte, zero_mul, hv1, Nat.cast_one, mul_one, hdet, zero_add]
    ring

/-- **Section 5 Table, Row 5 (`H`, `main.tex:254`)**:
`qdeFinalState (orthogonalToUnitary O) 1 =
  (((1 + det O) / 2) |0⟩ + ((1 - det O) / 2) |1⟩) ⊗ |ASYM⟩`. -/
theorem orthogonalQDE_finalState {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    qdeFinalState (orthogonalToUnitary O) 1 =
      Cslib.Quantum.prodState
        (((((1 + (O : Matrix (Fin N) (Fin N) ℝ).det) / 2 : ℝ) : ℂ) •
            Cslib.Quantum.ket (0 : ZMod 2)) +
          ((((1 - (O : Matrix (Fin N) (Fin N) ℝ).det) / 2 : ℝ) : ℂ) •
            Cslib.Quantum.ket (1 : ZMod 2)))
        (asymState N) := by
  rw [qdeFinalState_eq_qftInv_afterCtrlU, orthogonalQDE_afterCtrlO, onFirst_prodState]
  have hqft1 : (Cslib.Quantum.qft (2 ^ 1))⁻¹ = Cslib.Quantum.qft (2 ^ 1) := qft_two_inv_eq_self
  rw [hqft1]
  congr 1
  ext k
  rw [Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct]
  have hsum2 : ∀ f : ZMod 2 → ℂ, ∑ x : ZMod 2, f x = f 0 + f 1 := fun f ↦ by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  change (∑ j : ZMod 2,
      (Cslib.Quantum.qft 2 : Matrix (ZMod 2) (ZMod 2) ℂ) k j *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (Cslib.Quantum.ket (0 : ZMod 2) +
            ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ) • Cslib.Quantum.ket 1)).ofLp j) = _
  rw [hsum2]
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one k with rfl | rfl
  · simp only [qft_two_apply, h01, h10, false_and, and_self, ↓reduceIte, one_mul,
      WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply, mul_zero, add_zero, zero_add, mul_one]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (1 + ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ)) := by ring
      _ = (2 : ℂ)⁻¹ * (1 + ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ)) := by rw [hsqrt]
      _ = ((((1 + (O : Matrix (Fin N) (Fin N) ℝ).det) / 2 : ℝ) : ℂ)) := by push_cast; ring
  · simp only [qft_two_apply, h01, h10, and_false, and_self, ↓reduceIte, one_mul,
      neg_mul, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply, mul_zero, add_zero, zero_add, mul_one]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
          -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ)))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (1 - ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ)) := by ring
      _ = (2 : ℂ)⁻¹ * (1 - ((O : Matrix (Fin N) (Fin N) ℝ).det : ℂ)) := by rw [hsqrt]
      _ = ((((1 - (O : Matrix (Fin N) (Fin N) ℝ).det) / 2 : ℝ) : ℂ)) := by push_cast; ring

/-- When `det(O) = 1`, the final state of QDE (`t = 1`) is `|0⟩ ⊗ |ASYM⟩` (`main.tex:260`). -/
theorem orthogonalQDE_finalState_of_det_one {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ)
    (hO : (O : Matrix (Fin N) (Fin N) ℝ).det = 1) :
    qdeFinalState (orthogonalToUnitary O) 1 =
      Cslib.Quantum.prodState (Cslib.Quantum.ket 0) (asymState N) := by
  rw [orthogonalQDE_finalState, hO]
  norm_num

/-- When `det(O) = -1`, the final state of QDE (`t = 1`) is `|1⟩ ⊗ |ASYM⟩` (`main.tex:260`). -/
theorem orthogonalQDE_finalState_of_det_neg_one {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ)
    (hO : (O : Matrix (Fin N) (Fin N) ℝ).det = -1) :
    qdeFinalState (orthogonalToUnitary O) 1 =
      Cslib.Quantum.prodState (Cslib.Quantum.ket 1) (asymState N) := by
  rw [orthogonalQDE_finalState, hO]
  norm_num

/-- **Section 5 Main Result (`main.tex:260,271`)**: for every `O ∈ O(N)`, running QDE with `t = 1`
determines the sign of `det(O)` with certainty: outcome `0` occurs with probability `1` if
`det(O) = 1`, and outcome `1` occurs with probability `1` if `det(O) = -1`. -/
theorem orthogonalQDE_deterministic {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    ((O : Matrix (Fin N) (Fin N) ℝ).det = 1 →
      qdeMeasureProb (orthogonalToUnitary O) 1 0 = 1 ∧
        qdeMeasureProb (orthogonalToUnitary O) 1 1 = 0) ∧
    ((O : Matrix (Fin N) (Fin N) ℝ).det = -1 →
      qdeMeasureProb (orthogonalToUnitary O) 1 0 = 0 ∧
        qdeMeasureProb (orthogonalToUnitary O) 1 1 = 1) := by
  have hreg : ∀ k : ZMod 2,
      qdeMeasureProb (orthogonalToUnitary O) 1 k =
        ‖Cslib.Quantum.condState k (qdeFinalState (orthogonalToUnitary O) 1)‖ ^ 2 := by
    intro k
    rw [qdeFinalState_eq, Cslib.Quantum.condState_prodState, norm_smul, norm_asymState, mul_one,
      qdeMeasureProb_eq_norm_sq]
  constructor
  · intro h1
    constructor
    · rw [hreg, orthogonalQDE_finalState_of_det_one O h1, Cslib.Quantum.condState_prodState]
      simp
    · rw [hreg, orthogonalQDE_finalState_of_det_one O h1, Cslib.Quantum.condState_prodState]
      simp [show (1 : ZMod 2) ≠ 0 by decide]
  · intro hm1
    constructor
    · rw [hreg, orthogonalQDE_finalState_of_det_neg_one O hm1, Cslib.Quantum.condState_prodState]
      simp [show (0 : ZMod 2) ≠ 1 by decide]
    · rw [hreg, orthogonalQDE_finalState_of_det_neg_one O hm1, Cslib.Quantum.condState_prodState]
      simp

/-- Measurement outcome `0` occurs with probability `1` iff `det(O) = 1` (`main.tex:260`). -/
theorem orthogonalQDE_prob_zero_eq_one_iff {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    qdeMeasureProb (orthogonalToUnitary O) 1 0 = 1 ↔
      (O : Matrix (Fin N) (Fin N) ℝ).det = 1 := by
  constructor
  · intro h0
    rcases det_orthogonal_eq_one_or_neg_one O with h1 | hm1
    · exact h1
    · have hzero := ((orthogonalQDE_deterministic O).2 hm1).1
      linarith
  · intro h1
    exact ((orthogonalQDE_deterministic O).1 h1).1

/-- Measurement outcome `1` occurs with probability `1` iff `det(O) = -1` (`main.tex:260`). -/
theorem orthogonalQDE_prob_one_eq_one_iff {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    qdeMeasureProb (orthogonalToUnitary O) 1 1 = 1 ↔
      (O : Matrix (Fin N) (Fin N) ℝ).det = -1 := by
  constructor
  · intro h1
    rcases det_orthogonal_eq_one_or_neg_one O with hpos | hneg
    · have hzero := ((orthogonalQDE_deterministic O).1 hpos).2
      linarith
    · exact hneg
  · intro hm1
    exact ((orthogonalQDE_deterministic O).2 hm1).2

/-! ### Non-degenerate `2 × 2` orthogonal witnesses -/

/-- A non-identity `90°` rotation in `SO(2) ⊂ O(2)` with determinant `1`. -/
def rot90Orthogonal : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 0
      else if i = 0 ∧ j = 1 then -1
      else if i = 1 ∧ j = 0 then 1
      else 0, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp⟩

/-- Concrete witness: `rot90Orthogonal` has determinant `1`, is continuously deformable to `1`,
and QDE (`t = 1`) outputs `0` with probability `1`. -/
theorem rot90Orthogonal_witness :
    (rot90Orthogonal : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      Joined rot90Orthogonal 1 ∧
      qdeMeasureProb (orthogonalToUnitary rot90Orthogonal) 1 0 = 1 := by
  have hdet : (rot90Orthogonal : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [rot90Orthogonal]
  exact ⟨hdet, (joined_one_iff_det_eq_one rot90Orthogonal).mpr hdet,
    (orthogonalQDE_prob_zero_eq_one_iff rot90Orthogonal).mpr hdet⟩

/-- Concrete witness: `firstCoordReflection 2 ∈ O(2)` has determinant `-1`, cannot be continuously
deformed to `1`, and QDE (`t = 1`) outputs `1` with probability `1`. -/
theorem firstCoordReflection_two_witness :
    (firstCoordReflection 2 : Matrix (Fin 2) (Fin 2) ℝ).det = -1 ∧
      ¬ Joined (firstCoordReflection 2) 1 ∧
      qdeMeasureProb (orthogonalToUnitary (firstCoordReflection 2)) 1 1 = 1 := by
  have hdet := det_firstCoordReflection 2
  exact ⟨hdet, (exists_reflection_mul_joined_one (firstCoordReflection 2) hdet).1,
    (orthogonalQDE_prob_one_eq_one_iff (firstCoordReflection 2)).mpr hdet⟩

end Papers.arxiv_2504_07497
