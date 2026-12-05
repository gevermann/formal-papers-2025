module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Anand, Dinesh Valluri, Jack Davis,
   Shohini Ghose, "Quantum recurrences and the arithmetic of Floquet dynamics", arXiv:2508.09933
   (v3), https://arxiv.org/abs/2508.09933, DOI: https://doi.org/10.22331/q-2026-04-20-2074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2508_09933.Defs
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Virtual-Qubit Entanglement Criterion for Spin-3/2 Quasi-Periodicity

Formalization of the three-virtual-qubit entanglement criterion for ruling out candidate
quasi-periods in spin-3/2 quantum kicked top dynamics (`arXiv:2508.09933v3`, Section 2 and
Section 3).

A spin-3/2 state in `ℂ⁴` embeds isometrically into the symmetric subspace of three virtual qubits
`(ℂ²)⊗³` via the Dicke basis isometry `dickeIsometry`. Symmetric product states (spin coherent
states) `(a |0⟩ + b |1⟩)^⊗3` map to separable product states across the `1 : (2, 3)` qubit
bipartition and hence have zero single-qubit von Neumann entropy (equivalently, single-qubit
purity `1`). Any exact recurrence `U ^ n = τ • 1` (`τ ∈ unitary ℂ`) preserves spin coherence up to
global phase and thus preserves vanishing single-qubit entropy; conversely, strictly positive
single-qubit entropy—or strictly sub-unit single-qubit purity `purity < 1`—for `U ^ n *ᵥ |ψ_prod⟩`
rules out `IsQuasiPeriodicWith U n τ` for every `τ`. When the single-qubit entropy vanishes, exact
quasi-periodicity can be confirmed by checking `U ^ n` on a complete basis.

## Main declarations

* `pureVecDensity_mulVec`, `sum_norm_sq_mulVec_eq_of_conjTranspose_mul_self`: isometric norm and
  rank-one density matrix transformation under `W` with `Wᴴ * W = 1`.
* `eq_smul_one_of_mulVec_basis`, `isQuasiPeriodicWith_of_mulVec_basis`: basis verification
  criterion for `U ^ n = τ • 1` when entanglement entropy vanishes.
* `dickeIsometry`, `dickeIsometry_conjTranspose_mul_self`, `dickeIsometry_sum_norm_sq`: the
  `8 × 4` symmetric three-qubit Dicke embedding and its isometry properties.
* `singleQubitReducedDensity`, `singleQubitEntropy`, `isDensityMatrix_singleQubitReducedDensity`,
  `singleQubitEntropy_nonneg`, `singleQubitEntropy_smul_of_mem_unitary`: single-qubit reduced
  density matrix, entropy positivity, and invariance under unit-modulus global phases.
* `symmetricProductDicke`, `dickeIsometry_mulVec_symmetricProductDicke`,
  `sum_norm_sq_symmetricProductDicke`, `singleQubitEntropy_symmetricProductDicke`: spin-coherent
  symmetric product states and vanishing of their single-qubit entanglement entropy.
* `singleQubitEntropy_pow_mulVec_eq_zero_of_isQuasiPeriodicWith`,
  `not_isQuasiPeriodicWith_of_singleQubitEntropy_ne_zero`,
  `vonNeumannEntropy_pos_of_isDensityMatrix_of_purity_lt_one`,
  `not_isQuasiPeriodicWith_of_purity_lt_one`: periodicity obstruction via single-qubit entropy
  and purity.

## Source correspondence

* `main.tex` lines 173–175, 270, and 281 (Section 2 and Section 3).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_09933

open scoped Matrix

/-! ### Isometric Preservation and Basis Verification -/

section IsometricPreservation

/-- Conjugating a rank-one outer product `pureVecDensity ψ` by `W` produces the outer product of
`W *ᵥ ψ`. -/
theorem pureVecDensity_mulVec {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] (W : Matrix m n 𝕜)
    (ψ : n → 𝕜) :
    Matrix.pureVecDensity (W *ᵥ ψ) = W * Matrix.pureVecDensity ψ * Wᴴ := by
  ext p q
  calc Matrix.pureVecDensity (W *ᵥ ψ) p q
      = (∑ i, W p i * ψ i) * (∑ j, star (ψ j) * star (W q j)) := by
        simp only [Matrix.pureVecDensity_apply, Matrix.mulVec, dotProduct, star_sum, star_mul]
    _ = ∑ i, ∑ j, (W p i * ψ i) * (star (ψ j) * star (W q j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, (W p i * (ψ i * star (ψ j))) * star (W q j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (W * Matrix.pureVecDensity ψ * Wᴴ) p q := by
        simp only [Matrix.mul_apply, Matrix.pureVecDensity_apply, Matrix.conjTranspose_apply,
          Finset.sum_mul]

/-- Any matrix `W` satisfying `Wᴴ * W = 1` preserves the squared Euclidean norm `∑ i, ‖ψ i‖ ^ 2`.
-/
theorem sum_norm_sq_mulVec_eq_of_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] {W : Matrix m n 𝕜} (hW : Wᴴ * W = 1) (ψ : n → 𝕜) :
    ∑ p, ‖(W *ᵥ ψ) p‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  rw [← Matrix.re_trace_pureVecDensity, pureVecDensity_mulVec,
    Matrix.trace_conj_of_conjTranspose_mul_self hW, Matrix.re_trace_pureVecDensity]

/-- Rank-one outer products are invariant under scaling by a unit-modulus scalar `τ ∈ unitary 𝕜`.
-/
theorem pureVecDensity_smul_of_mem_unitary {𝕜 m : Type*} [RCLike 𝕜] {τ : 𝕜}
    (hτ : τ ∈ unitary 𝕜) (v : m → 𝕜) :
    Matrix.pureVecDensity (τ • v) = Matrix.pureVecDensity v := by
  have hmul : τ * star τ = 1 := (Unitary.mem_iff.mp hτ).2
  ext i j
  simp only [Matrix.pureVecDensity_apply, Pi.smul_apply, smul_eq_mul, star_mul]
  calc (τ * v i) * (star (v j) * star τ) = (τ * star τ) * (v i * star (v j)) := by ring
    _ = v i * star (v j) := by rw [hmul, one_mul]

/-- If `M` acts by scalar multiplication by `τ` on every standard basis vector `Pi.single i 1`,
then `M = τ • 1`. -/
theorem eq_smul_one_of_mulVec_single {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} {τ : ℂ}
    (hbasis : ∀ i : Fin d, M *ᵥ Pi.single i 1 = τ • Pi.single i 1) :
    M = τ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext j i
  have hj := congrFun (hbasis i) j
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, smul_eq_mul, mul_boole,
    eq_comm] using hj

/-- If `M` acts by scalar multiplication by `τ` on every element of a basis `b` of `Fin d → ℂ`,
then `M = τ • 1`. -/
theorem eq_smul_one_of_mulVec_basis {ι : Type*} {d : ℕ} (b : Module.Basis ι ℂ (Fin d → ℂ))
    {M : Matrix (Fin d) (Fin d) ℂ} {τ : ℂ} (hbasis : ∀ k : ι, M *ᵥ b k = τ • b k) :
    M = τ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hlin : M.mulVecLin = (τ • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin := by
    refine b.ext fun k ↦ ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hbasis k, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  exact eq_smul_one_of_mulVec_single fun i ↦ by
    have hi := LinearMap.congr_fun hlin (Pi.single i 1)
    rwa [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hi

/-- Basis verification criterion (`main.tex:174, 281`): if `0 < n`, `τ ∈ unitary ℂ`, and
`U ^ n` acts by scalar multiplication by `τ` on every vector of a basis `b`, then
`IsQuasiPeriodicWith U n τ`. -/
theorem isQuasiPeriodicWith_of_mulVec_basis {ι : Type*} {d : ℕ}
    (b : Module.Basis ι ℂ (Fin d → ℂ)) {U : Matrix (Fin d) (Fin d) ℂ} {n : ℕ} (hn : 0 < n)
    {τ : ℂ} (hτ : τ ∈ unitary ℂ) (hbasis : ∀ k : ι, (U ^ n) *ᵥ b k = τ • b k) :
    IsQuasiPeriodicWith U n τ :=
  isQuasiPeriodicWith_iff.mpr ⟨hn, hτ, eq_smul_one_of_mulVec_basis b hbasis⟩

end IsometricPreservation

/-! ### Dicke 3-Qubit Symmetric Subspace Isometry -/

section DickeIsometry

/-- The isometric embedding from the 4-dimensional spin-3/2 Dicke basis (`Fin 4`) into the
symmetric subspace of three virtual qubits (`Fin 2 × (Fin 2 × Fin 2)`), mapping `|3/2, m⟩`
(`i = 0, 1, 2, 3`) to the uniform superposition over bitstrings of Hamming weight `i`. -/
def dickeIsometry : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 4) ℂ :=
  Matrix.of fun p i ↦
    if p.1.val + p.2.1.val + p.2.2.val = i.val then
      if i = 0 ∨ i = 3 then 1 else (Real.sqrt 3 : ℂ)⁻¹
    else 0

theorem dickeIsometry_def :
    dickeIsometry = Matrix.of fun (p : Fin 2 × (Fin 2 × Fin 2)) (i : Fin 4) ↦
      if p.1.val + p.2.1.val + p.2.2.val = i.val then
        if i = 0 ∨ i = 3 then 1 else (Real.sqrt 3 : ℂ)⁻¹
      else 0 := by
  rfl

@[simp]
theorem dickeIsometry_apply (p : Fin 2 × (Fin 2 × Fin 2)) (i : Fin 4) :
    dickeIsometry p i =
      if p.1.val + p.2.1.val + p.2.2.val = i.val then
        if i = 0 ∨ i = 3 then 1 else (Real.sqrt 3 : ℂ)⁻¹
      else 0 := by
  rfl

private lemma inv_ofReal_sqrt_three_mul_self :
    (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = (3 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_ofReal_sqrt_three_mul_self_cancel :
    (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ) = 1 := by
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  exact inv_mul_cancel₀ hne

/-- The Dicke embedding is an isometry: `dickeIsometryᴴ * dickeIsometry = 1`. -/
theorem dickeIsometry_conjTranspose_mul_self : dickeIsometryᴴ * dickeIsometry = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.one_apply_eq]
    fin_cases i
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, inv_ofReal_sqrt_three_mul_self]
      norm_num
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, inv_ofReal_sqrt_three_mul_self]
      norm_num
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  · rw [Matrix.one_apply_ne hij]
    have hijval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Matrix.conjTranspose_apply, dickeIsometry_apply, dickeIsometry_apply]
    by_cases hi : p.1.val + p.2.1.val + p.2.2.val = i.val
    · have hj : p.1.val + p.2.1.val + p.2.2.val ≠ j.val := fun h ↦ hijval (hi.symm.trans h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), star_zero, zero_mul]

/-- The Dicke embedding preserves squared Euclidean norm for every `ψ : Fin 4 → ℂ`. -/
theorem sum_norm_sq_dickeIsometry_mulVec (ψ : Fin 4 → ℂ) :
    ∑ p : Fin 2 × (Fin 2 × Fin 2), ‖(dickeIsometry *ᵥ ψ) p‖ ^ 2 = ∑ i : Fin 4, ‖ψ i‖ ^ 2 :=
  sum_norm_sq_mulVec_eq_of_conjTranspose_mul_self dickeIsometry_conjTranspose_mul_self ψ

/-- The Dicke embedding maps every normalized spin-3/2 state to a normalized three-qubit state. -/
theorem dickeIsometry_sum_norm_sq {ψ : Fin 4 → ℂ} (hψ : ∑ i : Fin 4, ‖ψ i‖ ^ 2 = 1) :
    ∑ p : Fin 2 × (Fin 2 × Fin 2), ‖(dickeIsometry *ᵥ ψ) p‖ ^ 2 = 1 := by
  rw [sum_norm_sq_dickeIsometry_mulVec, hψ]

end DickeIsometry

/-! ### Single-Qubit Reduced Density Matrix and Entanglement Entropy -/

section SingleQubitEntropy

/-- The single-qubit reduced density matrix `Tr₂₃ |ψ⟩⟨ψ|` obtained by embedding `ψ : Fin 4 → ℂ`
into three virtual qubits via `dickeIsometry` and tracing out the last two qubits. -/
def singleQubitReducedDensity (ψ : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.pureVecDensity (dickeIsometry *ᵥ ψ)).partialTraceRight

theorem singleQubitReducedDensity_def (ψ : Fin 4 → ℂ) :
    singleQubitReducedDensity ψ =
      (Matrix.pureVecDensity (dickeIsometry *ᵥ ψ)).partialTraceRight := by
  rfl

/-- The single-qubit von Neumann entanglement entropy `S(Tr₂₃ |ψ⟩⟨ψ|)` of a spin-3/2 state
`ψ : Fin 4 → ℂ`. -/
def singleQubitEntropy (ψ : Fin 4 → ℂ) : ℝ :=
  (singleQubitReducedDensity ψ).vonNeumannEntropy

theorem singleQubitEntropy_def (ψ : Fin 4 → ℂ) :
    singleQubitEntropy ψ = (singleQubitReducedDensity ψ).vonNeumannEntropy := by
  rfl

/-- For every normalized state `ψ : Fin 4 → ℂ`, `singleQubitReducedDensity ψ` is a density matrix.
-/
theorem isDensityMatrix_singleQubitReducedDensity {ψ : Fin 4 → ℂ}
    (hψ : ∑ i : Fin 4, ‖ψ i‖ ^ 2 = 1) :
    (singleQubitReducedDensity ψ).IsDensityMatrix := by
  rw [singleQubitReducedDensity_def]
  exact (Matrix.isDensityMatrix_pureVecDensity
    (dickeIsometry_sum_norm_sq hψ)).partialTraceRight

/-- For every normalized state `ψ : Fin 4 → ℂ`, `0 ≤ singleQubitEntropy ψ`. -/
theorem singleQubitEntropy_nonneg {ψ : Fin 4 → ℂ} (hψ : ∑ i : Fin 4, ‖ψ i‖ ^ 2 = 1) :
    0 ≤ singleQubitEntropy ψ := by
  rw [singleQubitEntropy_def]
  exact (isDensityMatrix_singleQubitReducedDensity hψ).vonNeumannEntropy_nonneg

/-- Global unit-modulus phase factors `τ ∈ unitary ℂ` leave `singleQubitReducedDensity` unchanged.
-/
theorem singleQubitReducedDensity_smul_of_mem_unitary {τ : ℂ} (hτ : τ ∈ unitary ℂ)
    (ψ : Fin 4 → ℂ) :
    singleQubitReducedDensity (τ • ψ) = singleQubitReducedDensity ψ := by
  rw [singleQubitReducedDensity_def, singleQubitReducedDensity_def, Matrix.mulVec_smul,
    pureVecDensity_smul_of_mem_unitary hτ]

/-- Global unit-modulus phase factors `τ ∈ unitary ℂ` leave `singleQubitEntropy` unchanged. -/
theorem singleQubitEntropy_smul_of_mem_unitary {τ : ℂ} (hτ : τ ∈ unitary ℂ) (ψ : Fin 4 → ℂ) :
    singleQubitEntropy (τ • ψ) = singleQubitEntropy ψ := by
  rw [singleQubitEntropy_def, singleQubitEntropy_def,
    singleQubitReducedDensity_smul_of_mem_unitary hτ ψ]

end SingleQubitEntropy

/-! ### Symmetric Product States (Spin Coherent States) -/

section SymmetricProductStates

/-- The Dicke-basis representation of the three-qubit symmetric product state
`(a |0⟩ + b |1⟩)^⊗3` (`|ψ_prod⟩` in `main.tex:281`). -/
def symmetricProductDicke (a b : ℂ) : Fin 4 → ℂ :=
  ![a ^ 3, (Real.sqrt 3 : ℂ) * a ^ 2 * b, (Real.sqrt 3 : ℂ) * a * b ^ 2, b ^ 3]

theorem symmetricProductDicke_def (a b : ℂ) :
    symmetricProductDicke a b =
      ![a ^ 3, (Real.sqrt 3 : ℂ) * a ^ 2 * b, (Real.sqrt 3 : ℂ) * a * b ^ 2, b ^ 3] := by
  rfl

@[simp]
theorem symmetricProductDicke_apply (a b : ℂ) (i : Fin 4) :
    symmetricProductDicke a b i =
      ![a ^ 3, (Real.sqrt 3 : ℂ) * a ^ 2 * b, (Real.sqrt 3 : ℂ) * a * b ^ 2, b ^ 3] i := by
  rfl

/-- Under `dickeIsometry`, `symmetricProductDicke a b` maps to the three-qubit product state
`(a |0⟩ + b |1⟩)^⊗3`. -/
theorem dickeIsometry_mulVec_symmetricProductDicke (a b : ℂ) :
    dickeIsometry *ᵥ symmetricProductDicke a b =
      fun p ↦ ![a, b] p.1 * (![a, b] p.2.1 * ![a, b] p.2.2) := by
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  ext ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, dickeIsometry_apply,
        symmetricProductDicke_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
      field_simp [hne]

/-- If `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1`, then `symmetricProductDicke a b` is normalized in `ℂ⁴`. -/
theorem sum_norm_sq_symmetricProductDicke {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∑ i : Fin 4, ‖symmetricProductDicke a b i‖ ^ 2 = 1 := by
  have hsqrt : ‖(Real.sqrt 3 : ℂ)‖ ^ 2 = 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3),
      Real.sq_sqrt (by norm_num)]
  simp only [Fin.sum_univ_four, symmetricProductDicke_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, norm_mul, norm_pow, mul_pow, hsqrt]
  have hnorm :
      (‖a‖ ^ 3) ^ 2 + 3 * (‖a‖ ^ 2) ^ 2 * ‖b‖ ^ 2 + 3 * ‖a‖ ^ 2 * (‖b‖ ^ 2) ^ 2 +
          (‖b‖ ^ 3) ^ 2 =
        (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 3 := by
    ring
  rw [hnorm, hab, one_pow]

/-- The single-qubit reduced density matrix of a normalized symmetric product state
`symmetricProductDicke a b` equals the pure qubit state `|v⟩⟨v|` for `v = ![a, b]`. -/
theorem singleQubitReducedDensity_symmetricProductDicke {a b : ℂ}
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    singleQubitReducedDensity (symmetricProductDicke a b) = Matrix.pureVecDensity ![a, b] := by
  rw [singleQubitReducedDensity_def, dickeIsometry_mulVec_symmetricProductDicke]
  have hw : ∑ q : Fin 2 × Fin 2, ‖![a, b] q.1 * ![a, b] q.2‖ ^ 2 = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_mul, mul_pow]
    have hsq :
        ‖a‖ ^ 2 * ‖a‖ ^ 2 + ‖a‖ ^ 2 * ‖b‖ ^ 2 +
            (‖b‖ ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 * ‖b‖ ^ 2) =
          (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 := by
      ring
    rw [hsq, hab, one_pow]
  exact Matrix.partialTraceRight_pureVecDensity_prod
    (fun q : Fin 2 × Fin 2 ↦ ![a, b] q.1 * ![a, b] q.2) hw

/-- Every normalized symmetric product state `symmetricProductDicke a b` has zero single-qubit
von Neumann entanglement entropy (`main.tex:281`). -/
theorem singleQubitEntropy_symmetricProductDicke {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    singleQubitEntropy (symmetricProductDicke a b) = 0 := by
  rw [singleQubitEntropy_def, singleQubitReducedDensity_def,
    dickeIsometry_mulVec_symmetricProductDicke]
  have hv : ∑ i : Fin 2, ‖![a, b] i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hab]
  have hw : ∑ q : Fin 2 × Fin 2, ‖![a, b] q.1 * ![a, b] q.2‖ ^ 2 = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_mul, mul_pow]
    have hsq :
        ‖a‖ ^ 2 * ‖a‖ ^ 2 + ‖a‖ ^ 2 * ‖b‖ ^ 2 +
            (‖b‖ ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 * ‖b‖ ^ 2) =
          (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 := by
      ring
    rw [hsq, hab, one_pow]
  exact Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity_prod hv hw

end SymmetricProductStates

/-! ### Periodicity Obstruction via Entanglement Entropy and Purity -/

section EntanglementObstruction

/-- A state `ψ : Fin 4 → ℂ` with non-vanishing single-qubit entanglement entropy cannot equal any
symmetric product state up to a unit-modulus phase (`main.tex:281`). -/
theorem ne_smul_symmetricProductDicke_of_singleQubitEntropy_ne_zero {ψ : Fin 4 → ℂ}
    (hne : singleQubitEntropy ψ ≠ 0) {τ a' b' : ℂ} (hτ : τ ∈ unitary ℂ)
    (hab' : ‖a'‖ ^ 2 + ‖b'‖ ^ 2 = 1) :
    ψ ≠ τ • symmetricProductDicke a' b' := by
  rintro rfl
  exact hne (by rw [singleQubitEntropy_smul_of_mem_unitary hτ,
    singleQubitEntropy_symmetricProductDicke hab'])

/-- If `U` is quasi-periodic with period candidate `n` and global phase `τ`, then `U ^ n` maps any
normalized symmetric product state to a state of zero single-qubit entanglement entropy. -/
theorem singleQubitEntropy_pow_mulVec_eq_zero_of_isQuasiPeriodicWith
    {U : Matrix (Fin 4) (Fin 4) ℂ} {n : ℕ} {τ : ℂ} (hqp : IsQuasiPeriodicWith U n τ)
    {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    singleQubitEntropy (U ^ n *ᵥ symmetricProductDicke a b) = 0 := by
  rcases isQuasiPeriodicWith_iff.mp hqp with ⟨_, hτ, hpow⟩
  rw [hpow, Matrix.smul_mulVec, Matrix.one_mulVec,
    singleQubitEntropy_smul_of_mem_unitary hτ, singleQubitEntropy_symmetricProductDicke hab]

/-- **Entanglement entropy obstruction (`main.tex:281`)**: if `U ^ n *ᵥ symmetricProductDicke a b`
has non-zero single-qubit von Neumann entropy for some normalized `a, b`, then `n` is not a
quasi-period of `U`. -/
theorem not_isQuasiPeriodicWith_of_singleQubitEntropy_ne_zero
    {U : Matrix (Fin 4) (Fin 4) ℂ} {n : ℕ} {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hne : singleQubitEntropy (U ^ n *ᵥ symmetricProductDicke a b) ≠ 0) :
    ¬ ∃ τ, IsQuasiPeriodicWith U n τ := by
  rintro ⟨τ, hqp⟩
  exact hne (singleQubitEntropy_pow_mulVec_eq_zero_of_isQuasiPeriodicWith hqp hab)

private lemma negMulLog_eq_zero_iff_zero_or_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.negMulLog x = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne.1)
    have hlt : x < 1 := lt_of_le_of_ne hx1 hne.2
    have hneg : x * Real.log x < 0 := Real.mul_log_neg hpos hlt
    have hnpos : 0 < Real.negMulLog x := by
      rw [Real.negMulLog_eq_neg]
      exact neg_pos.mpr hneg
    exact hnpos.ne' h
  · rintro (rfl | rfl) <;> simp

/-- A density matrix `ρ` has zero von Neumann entropy if and only if its purity equals `1`. -/
theorem vonNeumannEntropy_eq_zero_iff_purity_eq_one {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy = 0 ↔ ρ.purity = 1 := by
  have hsum : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.re_trace, map_sum] at htr
    simpa only [RCLike.ofReal_re] using htr.symm
  have heig0 : ∀ i, 0 ≤ hρ.isHermitian.eigenvalues i := fun i ↦
    hρ.posSemidef.eigenvalues_nonneg i
  have heig1 : ∀ i, hρ.isHermitian.eigenvalues i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ heig0 j) (Finset.mem_univ i)).trans_eq hsum
  constructor
  · intro hS
    rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog] at hS
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Real.negMulLog_nonneg (heig0 i) (heig1 i)).mp hS
    have hsq : ∀ i, hρ.isHermitian.eigenvalues i ^ 2 = hρ.isHermitian.eigenvalues i := by
      intro i
      rcases (negMulLog_eq_zero_iff_zero_or_one (heig0 i) (heig1 i)).mp
          (hzero i (Finset.mem_univ i)) with h | h <;> simp [h]
    rw [hρ.isHermitian.purity_eq_sum_sq_eigenvalues]
    simp_rw [hsq]
    exact hsum
  · intro hp
    rw [hρ.isHermitian.purity_eq_sum_sq_eigenvalues] at hp
    have hdiff : ∑ i, (hρ.isHermitian.eigenvalues i - hρ.isHermitian.eigenvalues i ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, hp, sub_self]
    have hnn : ∀ i, 0 ≤ hρ.isHermitian.eigenvalues i - hρ.isHermitian.eigenvalues i ^ 2 := by
      intro i
      nlinarith [heig0 i, heig1 i]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hdiff
    rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : hρ.isHermitian.eigenvalues i * (1 - hρ.isHermitian.eigenvalues i) = 0 := by
      linarith [hzero i (Finset.mem_univ i)]
    rcases mul_eq_zero.mp hi with h | h
    · simp [h]
    · have : hρ.isHermitian.eigenvalues i = 1 := by linarith
      simp [this]

/-- Every density matrix `ρ` with purity strictly less than `1` has strictly positive von Neumann
entropy. -/
theorem vonNeumannEntropy_pos_of_isDensityMatrix_of_purity_lt_one {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hp : ρ.purity < 1) :
    0 < ρ.vonNeumannEntropy := by
  refine lt_of_le_of_ne hρ.vonNeumannEntropy_nonneg ?_
  intro hS
  have hp1 : ρ.purity = 1 := (vonNeumannEntropy_eq_zero_iff_purity_eq_one hρ).mp hS.symm
  exact hp.ne hp1

/-- **Purity obstruction (`main.tex:281`)**: if `U` is unitary and the single-qubit reduced density
matrix of `U ^ n *ᵥ symmetricProductDicke a b` has purity strictly less than `1`, then `n` is not a
quasi-period of `U`. -/
theorem not_isQuasiPeriodicWith_of_purity_lt_one {U : Matrix (Fin 4) (Fin 4) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ) {n : ℕ} {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hp : (singleQubitReducedDensity (U ^ n *ᵥ symmetricProductDicke a b)).purity < 1) :
    ¬ ∃ τ, IsQuasiPeriodicWith U n τ := by
  have hUn : U ^ n ∈ Matrix.unitaryGroup (Fin 4) ℂ := Submonoid.pow_mem _ hU n
  have hunit : (U ^ n)ᴴ * U ^ n = 1 := Matrix.mem_unitaryGroup_iff'.mp hUn
  have hnorm : ∑ i : Fin 4, ‖(U ^ n *ᵥ symmetricProductDicke a b) i‖ ^ 2 = 1 := by
    rw [sum_norm_sq_mulVec_eq_of_conjTranspose_mul_self hunit,
      sum_norm_sq_symmetricProductDicke hab]
  have hρ : (singleQubitReducedDensity (U ^ n *ᵥ symmetricProductDicke a b)).IsDensityMatrix :=
    isDensityMatrix_singleQubitReducedDensity hnorm
  have hpos : 0 < singleQubitEntropy (U ^ n *ᵥ symmetricProductDicke a b) := by
    rw [singleQubitEntropy_def]
    exact vonNeumannEntropy_pos_of_isDensityMatrix_of_purity_lt_one hρ hp
  exact not_isQuasiPeriodicWith_of_singleQubitEntropy_ne_zero hab hpos.ne'

/-- Non-vacuity witness: the symmetric GHZ Dicke state `(|3/2, 3/2⟩ + |3/2, -3/2⟩) / √2` is a
normalized spin-3/2 state whose single-qubit reduced density matrix is `(2 : ℝ)⁻¹ • 1`, with
purity `1 / 2 < 1` and single-qubit entanglement entropy `Real.log 2 > 0`. -/
theorem exists_unit_dickeState_purity_lt_one :
    ∃ ψ : Fin 4 → ℂ, (∑ i : Fin 4, ‖ψ i‖ ^ 2 = 1) ∧
      (singleQubitReducedDensity ψ).IsDensityMatrix ∧
      (singleQubitReducedDensity ψ).purity < 1 ∧ 0 < singleQubitEntropy ψ := by
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let ψ : Fin 4 → ℂ := ![s, 0, 0, s]
  have hs2 : s * s = (2⁻¹ : ℂ) := by
    dsimp [s]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsnorm : ‖s‖ ^ 2 = 2⁻¹ := by
    dsimp [s]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : ∑ i : Fin 4, ‖ψ i‖ ^ 2 = 1 := by
    simp only [ψ, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, hsnorm]
    norm_num
  have hred : singleQubitReducedDensity ψ = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [singleQubitReducedDensity_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ψ, s, Matrix.partialTraceRight_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul, hs2]
  have hp : (singleQubitReducedDensity ψ).purity < 1 := by
    rw [hred]
    have hpur := Matrix.purity_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hpur
    rw [hpur]
    norm_num
  have hS : 0 < singleQubitEntropy ψ := by
    rw [singleQubitEntropy_def]
    exact vonNeumannEntropy_pos_of_isDensityMatrix_of_purity_lt_one
      (isDensityMatrix_singleQubitReducedDensity hnorm) hp
  exact ⟨ψ, hnorm, isDensityMatrix_singleQubitReducedDensity hnorm, hp, hS⟩

end EntanglementObstruction

end Papers.arxiv_2508_09933

end
