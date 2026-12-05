module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2509_16777.Discretization
public import Papers.arxiv_2509_16777.Mottonen
public import Papers.arxiv_2509_16777.QSP
public import Papers.arxiv_2509_16777.StatePrep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Encoding of `D`, `R` (QFT-Adder), and `θ F_h` (Section 4.2, Algorithm 2)

Formalization of the first half of Section 4.2 of Seonggeun Park, *Explicit Quantum Circuits for
Simulating Linear Differential Equations via Dilation* (`arXiv:2509.16777`, `main.tex:930-1072`).

## Main definitions

* `Papers.arxiv_2509_16777.opD`, `rightShiftR`, `opFhPow`: diagonal operator
  `D = θ · diag(1, 3, ..., 2M + 1)`, right-shift `R = ∑_{i=0}^{M-1} |i⟩⟨i+1|`, and `F_h` on
  `Fin (2^m)` (`eq:Fh-comm`, `eq:D`).
* `Papers.arxiv_2509_16777.alphaD`, `dWeights`, `prepDCircuit`, `prepD`, `uD`: LCU
  block-encoding of `D` with Möttönen state preparation (`main.tex:949-973`).
* `Papers.arxiv_2509_16777.msbEquivZMod`, `qftPhaseLayer`, `uShiftZMod`, `uShiftQFT`: QFT-adder
  circuit on `m + 1` qubits reusing `Cslib.Quantum.qft (2^(m + 1))` (`fig:block-encoding-R`).
* `Papers.arxiv_2509_16777.ThetaFhAncilla`, `thetaFhAnc0`, `alphaThetaFh`, `uThetaFh`:
  Figure 4(b) `(2a + 3)`-ancilla SWAP LCU block-encoding of `θ F_h` (`fig:block-encoding-Fh`,
  `alg:block-encode-thetaFh`).

## Main results

* `Papers.arxiv_2509_16777.opFh_commutator_decomp`, `opD_pauli_decomp`: Equations
  `eq:Fh-comm` and `eq:D`.
* `Papers.arxiv_2509_16777.prepDCircuit_ryCount`, `prepDCircuit_cnotCount`,
  `uD_isBlockEncoding`: exact `(α_D, a, 0)` block-encoding of `D`.
* `Papers.arxiv_2509_16777.qftPhaseLayer_eq_tensor_phaseGate`,
  `qftPhaseLayer_eq_globalPhase_mul_tensor_rzGate`, `uShiftZMod_apply`,
  `uShiftQFT_isBlockEncoding`: exact QFT-adder `(1, 1, 0)` block-encoding of `R`
  (`fig:block-encoding-R`).
* `Papers.arxiv_2509_16777.card_thetaFhAncilla`, `uThetaFh_mem_unitaryGroup`,
  `uThetaFh_isBlockEncoding`: exact `((θ / 2)(2M + 1), 2a + 3, 0)` block-encoding of `θ F_h`
  (`alg:block-encode-thetaFh`).
-/

public section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_16777

section OpDAndShift

/-- Diagonal operator `D = θ · diag(1, 3, ..., 2M + 1)` on `Fin (2^m)` (`main.tex:937`). -/
noncomputable def opD (m : ℕ) (θ : ℝ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.diagonal fun i ↦ ((θ * (2 * (i.val : ℝ) + 1) : ℝ) : ℂ)

/-- Entrywise formula for `opD`. -/
theorem opD_apply (m : ℕ) (θ : ℝ) (i j : Fin (2 ^ m)) :
    opD m θ i j = if i = j then ((θ * (2 * (i.val : ℝ) + 1) : ℝ) : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp [opD]
  · simp [opD, hij]

/-- Relation `D = θ (2 M Ĥ_init + I)` (`main.tex:937`) for `m ≥ 1`, `M = 2^m - 1`. -/
theorem opD_eq_hInit {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    opD m θ = (θ : ℂ) •
      (((2 * ((2 ^ m - 1 : ℕ) : ℝ) : ℝ) : ℂ) • opHInit m +
        (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) := by
  have hMpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have hMne : ((2 ^ m - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  ext i j
  simp only [opD_apply, Matrix.smul_apply, Matrix.add_apply, opHInit_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    push_cast
    field_simp [hMne]
  · simp [hij]

/-- **Equation (17)** (`eq:D`, `main.tex:952`): Pauli-`Z` decomposition
`D = θ (M + 1) I - ∑_{k=0}^{m-1} θ 2^k Z_k` with `M + 1 = 2^m`. -/
theorem opD_pauli_decomp {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    opD m θ = ((θ * (2 ^ m : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) -
      ∑ k : Fin m, ((θ * (2 ^ k.val : ℝ) : ℝ) : ℂ) • pauliZOn m k := by
  have hMpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have hMne : ((2 ^ m - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  rw [opD_eq_hInit hm θ, opHInit_pauli_decomp hm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.one_apply, pauliZOn_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have hsum :
        (∑ k : Fin m, (θ : ℂ) * (((2 * ((2 ^ m - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          ((((2 ^ k.val : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ))) : ℂ) *
            (if i.val.testBit k.val then (-1 : ℂ) else 1)))) =
        ∑ k : Fin m, ((θ * (2 ^ k.val : ℝ) : ℝ) : ℂ) *
          (if i.val.testBit k.val then (-1 : ℂ) else 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      field_simp [hMne]
    rw [mul_add, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, hsum]
    have hM1 : (((2 ^ m - 1 : ℕ) : ℂ)) + 1 = (2 ^ m : ℂ) := by
      have : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
      exact_mod_cast this
    push_cast
    linear_combination (θ : ℂ) * hM1
  · simp [hij]

/-- Right-shift operator `R = ∑_{i=0}^{M-1} |i⟩⟨i+1|` on `Fin (2^m)` (`main.tex:941`). -/
def rightShiftR (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.of fun i j ↦ if j.val = i.val + 1 then 1 else 0

/-- Entrywise formula for `rightShiftR`. -/
theorem rightShiftR_apply (m : ℕ) (i j : Fin (2 ^ m)) :
    rightShiftR m i j = if j.val = i.val + 1 then 1 else 0 := by
  unfold rightShiftR; rfl

/-- The discretized skew-Hermitian stencil `F_h` on `Fin (2^m)` (identifying `2^m = (2^m - 1) + 1`).
-/
noncomputable def opFhPow (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.reindex (finCongr (Nat.sub_add_cancel Nat.one_le_two_pow))
    (finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)) (opFh (2 ^ m - 1))

/-- Entrywise formula for `opFhPow`. -/
theorem opFhPow_apply (m : ℕ) (i j : Fin (2 ^ m)) :
    opFhPow m i j =
      if j.val = i.val + 1 then ((2 * (i.val : ℂ) + 1) / 4)
      else if i.val = j.val + 1 then -((2 * (j.val : ℂ) + 1) / 4)
      else 0 := by
  simp [opFhPow, opFh_apply]

/-- **Equation (16)** (`eq:Fh-comm`, `main.tex:943`): commutator decomposition
`θ F_h = (1 / 4) (D R - Rᴴ D)`. -/
theorem opFh_commutator_decomp (m : ℕ) (θ : ℝ) :
    (θ : ℂ) • opFhPow m =
      (1 / 4 : ℂ) • (opD m θ * rightShiftR m - (rightShiftR m)ᴴ * opD m θ) := by
  ext i j
  rw [Matrix.smul_apply, opFhPow_apply, Matrix.smul_apply, Matrix.sub_apply,
    opD, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    rightShiftR_apply, rightShiftR_apply, smul_eq_mul, smul_eq_mul]
  split_ifs with h1 h2
  · omega
  · simp only [star_zero, zero_mul, sub_zero, mul_one]; push_cast; ring
  · simp only [star_one, one_mul, mul_zero, zero_sub]; push_cast; ring
  · simp

/-- Normalization constant `α_D = θ (2 M + 1)` with `M = 2^m - 1` (`eq:D`, `main.tex:956`). -/
noncomputable def alphaD (m : ℕ) (θ : ℝ) : ℝ :=
  θ * (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1)

/-- Explicit formula `α_D = θ (2 (2^m - 1) + 1)` (`eq:D`, `main.tex:956`). -/
theorem alphaD_eq (m : ℕ) (θ : ℝ) : alphaD m θ = θ * (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1) := by
  unfold alphaD; rfl

theorem alphaD_pos (m : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < alphaD m θ := by
  unfold alphaD; positivity

/-- Nonnegative normalized LCU weights `{ω_j}` for `opD m θ` (`eq:D`, `main.tex:953-959`),
independent of `θ > 0` and padded with zeros for `m < j < 2^a`. -/
noncomputable def dWeights (m a : ℕ) (j : Fin (2 ^ a)) : ℝ :=
  if j.val = 0 then (2 ^ m : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1)
  else if j.val ≤ m then (2 ^ (j.val - 1) : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1)
  else 0

theorem dWeights_nonneg (m a : ℕ) (j : Fin (2 ^ a)) : 0 ≤ dWeights m a j := by
  unfold dWeights
  split_ifs <;> positivity

theorem sum_dWeights_eq_one {m a : ℕ} (ha : m + 1 ≤ 2 ^ a) :
    ∑ j : Fin (2 ^ a), dWeights m a j = 1 := by
  have hden : (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  unfold dWeights
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    if j = 0 then (2 ^ m : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1)
    else if j ≤ m then (2 ^ (j - 1) : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1)
    else 0)]
  have hsplit :
      (∑ j ∈ Finset.range (2 ^ a),
        if j = 0 then (2 ^ m : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1)
        else if j ≤ m then (2 ^ (j - 1) : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1) else 0) =
      ∑ j ∈ Finset.range (m + 1),
        if j = 0 then (2 ^ m : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1)
        else if j ≤ m then (2 ^ (j - 1) : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1) else 0 := by
    refine (Finset.sum_subset (Finset.range_mono ha) fun j hj hjm ↦ ?_).symm
    have := Finset.mem_range.mp hj
    have := mt Finset.mem_range.mpr hjm
    simp [show j ≠ 0 by omega, show ¬(j ≤ m) by omega]
  rw [hsplit, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  have htail :
      (∑ k ∈ Finset.range m, if k + 1 ≤ m then
        (2 ^ k : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1) else 0) =
      ((2 ^ m - 1 : ℕ) : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1) := by
    have h1 : (∑ k ∈ Finset.range m, if k + 1 ≤ m then
        (2 ^ k : ℝ) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1) else 0) =
        (∑ k : Fin m, (2 ^ k.val : ℝ)) / (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 ^ k : ℝ)) m, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      simp [hkm]
    rw [h1]
    have hgeom : (∑ k : Fin m, (2 ^ k.val : ℝ)) = ((2 ^ m - 1 : ℕ) : ℝ) := by
      have hc := congrArg (fun n : ℕ ↦ (n : ℝ)) (sum_two_pow_fin m)
      simpa [Nat.cast_sum] using hc
    rw [hgeom]
  rw [htail]
  have hM1 : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = (2 ^ m : ℝ) := by
    have : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
    exact_mod_cast this
  field_simp [hden]
  linarith

/-- Möttönen preparation circuit `Prep_D` (`main.tex:960-972`). -/
noncomputable def prepDCircuit (m a : ℕ) : List (MottonenGate a) :=
  mottonenPrep fun j ↦ Real.sqrt (dWeights m a j)

/-- Unitary `Prep_D` matrix. -/
noncomputable def prepD (m a : ℕ) : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ :=
  mottonenCircuitMatrix (prepDCircuit m a)

/-- `Prep_D` uses exactly `2^a - 1` `R_Y` rotations (`main.tex:972`). -/
theorem prepDCircuit_ryCount (m a : ℕ) : ryCount (prepDCircuit m a) = 2 ^ a - 1 :=
  mottonenPrep_ryCount _

/-- `Prep_D` uses exactly `2^a - 2` CNOT gates for `a ≥ 1` (`main.tex:972`). -/
theorem prepDCircuit_cnotCount (m : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    cnotCount (prepDCircuit m a) = 2 ^ a - 2 :=
  mottonenPrep_cnotCount ha _

theorem prepD_mem_unitaryGroup (m a : ℕ) :
    prepD m a ∈ Matrix.unitaryGroup (Fin (2 ^ a)) ℂ :=
  mottonenPrep_mem_unitaryGroup _

theorem prepD_apply_zero {m a : ℕ} (ha : m + 1 ≤ 2 ^ a) (j : Fin (2 ^ a)) :
    prepD m a j 0 = ((Real.sqrt (dWeights m a j) : ℝ) : ℂ) := by
  have hprep := mottonenPrep_prepares (fun j ↦ Real.sqrt (dWeights m a j))
    (fun j ↦ Real.sqrt_nonneg _) (by
      simp_rw [Real.sq_sqrt (dWeights_nonneg m a _)]
      exact sum_dWeights_eq_one ha)
  have hj := congrFun hprep j
  simpa [prepD, prepDCircuit, Matrix.mulVec, dotProduct, Pi.single_apply] using hj

/-- LCU block-encoding unitary `U_D = (Prep_Dᴴ ⊗ I) Select_D (Prep_D ⊗ I)` (`main.tex:969`). -/
noncomputable def uD (m a : ℕ) :
    Matrix (Fin (2 ^ a) × Fin (2 ^ m)) (Fin (2 ^ a) × Fin (2 ^ m)) ℂ :=
  ((prepD m a)ᴴ ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) *
    selectInit m a *
    (prepD m a ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))

theorem uD_mem_unitaryGroup (m a : ℕ) :
    uD m a ∈ Matrix.unitaryGroup (Fin (2 ^ a) × Fin (2 ^ m)) ℂ := by
  have hp := kronecker_mem_unitaryGroup (prepD_mem_unitaryGroup m a)
    (one_mem (Matrix.unitaryGroup (Fin (2 ^ m)) ℂ))
  have hpH : (prepD m a)ᴴ ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) ∈
      Matrix.unitaryGroup (Fin (2 ^ a) × Fin (2 ^ m)) ℂ := by
    have : (prepD m a)ᴴ ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) =
        star (prepD m a ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [this]
    exact Unitary.star_mem hp
  exact mul_mem (mul_mem hpH (selectInit_mem_unitaryGroup m a)) hp

/-- Exact `(0, 0)`-ancilla block of `U_D`: `ancillaBlock 0 (uD m a) = (alphaD m θ)⁻¹ • opD m θ`
(`main.tex:969-971`). -/
theorem uD_ancillaBlock {m a : ℕ} (hm : 1 ≤ m) (ha : m + 1 ≤ 2 ^ a) {θ : ℝ} (hθ : 0 < θ) :
    ancillaBlock (0 : Fin (2 ^ a)) (uD m a) = (((alphaD m θ)⁻¹ : ℝ) : ℂ) • opD m θ := by
  rw [opD_pauli_decomp hm θ]
  have hθne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  ext i₁ i₂
  rw [ancillaBlock_apply, uD, Matrix.mul_apply, Fintype.sum_prod_type]
  have hcol : ∀ j : Fin (2 ^ a),
      (∑ i : Fin (2 ^ m),
        (((prepD m a)ᴴ ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) * selectInit m a)
          (0, i₁) (j, i) *
        (prepD m a ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) (j, i) (0, i₂)) =
      star (prepD m a j 0) * selectInitUnitary m a j i₁ i₂ * prepD m a j 0 := by
    intro j
    rw [Finset.sum_eq_single i₂]
    · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
      congr 1
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i₁]
        · simp [selectInit_apply, Matrix.conjTranspose_apply]
        · intro i _ hi; simp [Matrix.one_apply_ne (Ne.symm hi)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j' _ hjj; refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [selectInit_apply, hjj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; simp [Matrix.one_apply_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcol, prepD_apply_zero ha]
  have hsq_w : ∀ j : Fin (2 ^ a),
      star ((Real.sqrt (dWeights m a j) : ℝ) : ℂ) * selectInitUnitary m a j i₁ i₂ *
        ((Real.sqrt (dWeights m a j) : ℝ) : ℂ) =
      ((dWeights m a j : ℝ) : ℂ) * selectInitUnitary m a j i₁ i₂ := by
    intro j
    have hmul : star ((Real.sqrt (dWeights m a j) : ℝ) : ℂ) *
        ((Real.sqrt (dWeights m a j) : ℝ) : ℂ) = ((dWeights m a j : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (dWeights_nonneg m a j)]
    linear_combination selectInitUnitary m a j i₁ i₂ * hmul
  simp_rw [hsq_w]
  have hrange :
      (∑ j : Fin (2 ^ a), ((dWeights m a j : ℝ) : ℂ) * selectInitUnitary m a j i₁ i₂) =
      ∑ j ∈ Finset.range (2 ^ a), if hj : j < 2 ^ a then
        ((dWeights m a ⟨j, hj⟩ : ℝ) : ℂ) * selectInitUnitary m a ⟨j, hj⟩ i₁ i₂ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < 2 ^ a then
      ((dWeights m a ⟨j, hj⟩ : ℝ) : ℂ) * selectInitUnitary m a ⟨j, hj⟩ i₁ i₂ else 0)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hrange]
  have htrunc :
      (∑ j ∈ Finset.range (2 ^ a), if hj : j < 2 ^ a then
        ((dWeights m a ⟨j, hj⟩ : ℝ) : ℂ) * selectInitUnitary m a ⟨j, hj⟩ i₁ i₂ else 0) =
      ∑ j ∈ Finset.range (m + 1), if hj : j < 2 ^ a then
        ((dWeights m a ⟨j, hj⟩ : ℝ) : ℂ) * selectInitUnitary m a ⟨j, hj⟩ i₁ i₂ else 0 := by
    refine (Finset.sum_subset (Finset.range_mono ha) fun j hj hjm ↦ ?_).symm
    have hlt := Finset.mem_range.mp hj
    have hgt : m < j := by
      have := mt Finset.mem_range.mpr hjm
      omega
    simp [hlt, dWeights, show j ≠ 0 by omega, show ¬(j ≤ m) by omega]
  rw [htrunc, Finset.sum_range_succ']
  have h0lt : 0 < 2 ^ a := by omega
  simp only [h0lt, ↓reduceDIte, dWeights, ↓reduceIte, selectInitUnitary_zero m a h0lt,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul, mul_sub]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  · unfold alphaD
    push_cast
    field_simp [hθne]
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hrk :
        (∑ k : Fin m, -((((alphaD m θ)⁻¹ : ℝ) : ℂ) *
          (((θ * (2 ^ k.val : ℝ) : ℝ) : ℂ) * pauliZOn m k i₁ i₂))) =
        ∑ k ∈ Finset.range m, if hk : k < m then
          -((((alphaD m θ)⁻¹ : ℝ) : ℂ) *
            (((θ * (2 ^ k : ℝ) : ℝ) : ℂ) * pauliZOn m ⟨k, hk⟩ i₁ i₂)) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < m then
        -((((alphaD m θ)⁻¹ : ℝ) : ℂ) *
          (((θ * (2 ^ k : ℝ) : ℝ) : ℂ) * pauliZOn m ⟨k, hk⟩ i₁ i₂)) else 0)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
    rw [hrk]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have hklt : k + 1 < 2 ^ a := by omega
    simp only [hklt, hkm, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show k + 1 ≤ m by omega, Nat.add_sub_cancel, selectInitUnitary_succ m a hkm hklt,
      Matrix.neg_apply, mul_neg]
    congr 1
    unfold alphaD
    push_cast
    field_simp [hθne]

/-- `U_D` is an `(α_D, a, 0)` block-encoding of `D` (`main.tex:971`). -/
theorem uD_isBlockEncoding {m a : ℕ} (hm : 1 ≤ m) (ha : m + 1 ≤ 2 ^ a) {θ : ℝ} (hθ : 0 < θ) :
    IsBlockEncoding (0 : Fin (2 ^ a)) (uD m a) (opD m θ) (alphaD m θ) 0 := by
  rw [isBlockEncoding_zero_iff]
  exact ⟨uD_mem_unitaryGroup m a, alphaD_pos m hθ, uD_ancillaBlock hm ha hθ⟩

end OpDAndShift

section QFTAdder

/-- Canonical MSB-ancilla bijection `Bool × Fin (2^m) ≃ ZMod (2^(m + 1))` mapping
`(false, i) ↦ i` and `(true, i) ↦ i + 2^m`. -/
def msbEquivZMod (m : ℕ) : Bool × Fin (2 ^ m) ≃ ZMod (2 ^ (m + 1)) where
  toFun p := ((if p.1 then p.2.val + 2 ^ m else p.2.val : ℕ) : ZMod (2 ^ (m + 1)))
  invFun z := (decide (2 ^ m ≤ z.val), ⟨z.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩)
  left_inv := by
    have : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
    rintro ⟨b, i⟩
    have hi := i.isLt
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    cases b
    · have hval : ((i.val : ZMod (2 ^ (m + 1)))).val = i.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      ext
      · simp [hval, show ¬(2 ^ m ≤ i.val) by omega]
      · simp [hval, Nat.mod_eq_of_lt hi]
    · have hval : (((i.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))).val = i.val + 2 ^ m := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      ext
      · simp only [↓reduceIte, decide_eq_true_eq]
        rw [hval]; omega
      · simp only [↓reduceIte]
        rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv := by
    have : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
    intro z
    have hz : z.val < 2 ^ (m + 1) := ZMod.val_lt z
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    by_cases hge : 2 ^ m ≤ z.val
    · have heq : z.val % 2 ^ m + 2 ^ m = z.val := by
        have hdiv : z.val / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hdm := Nat.div_add_mod z.val (2 ^ m)
        rw [hdiv, mul_one] at hdm
        omega
      simp only [hge, decide_true, ↓reduceIte, heq, ZMod.natCast_zmod_val]
    · have heq : z.val % 2 ^ m = z.val := Nat.mod_eq_of_lt (by omega)
      simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, heq, ZMod.natCast_zmod_val]

/-- Diagonal Fourier phase layer `diag(ω^0, ω^{-1}, ..., ω^{-(N - 1)})` with `N = 2^(m + 1)`
and `ω = exp(2πi / N)` (`main.tex:977`). -/
noncomputable def qftPhaseLayer (m : ℕ) :
    Matrix (ZMod (2 ^ (m + 1))) (ZMod (2 ^ (m + 1))) ℂ :=
  Matrix.diagonal fun k ↦
    Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) / ((2 ^ (m + 1) : ℕ) : ℂ))

/-- Exact parallel single-qubit factorization of `qftPhaseLayer m` into `(m + 1)` phase gates
`⨂_{r=0}^m P(-π / 2^{m - r})` (`main.tex:983-985`). -/
theorem qftPhaseLayer_eq_tensor_phaseGate (m : ℕ) (k : ZMod (2 ^ (m + 1))) :
    qftPhaseLayer m k k =
      ∏ r : Fin (m + 1),
        phaseGate (-(Real.pi / (2 ^ (m - r.val) : ℝ)))
          (k.val.testBit r.val) (k.val.testBit r.val) := by
  have : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
  have hbit : ∀ r : Fin (m + 1),
      phaseGate (-(Real.pi / (2 ^ (m - r.val) : ℝ)))
        (k.val.testBit r.val) (k.val.testBit r.val) =
      Complex.exp (if k.val.testBit r.val then
        Complex.I * (-(Real.pi / (2 ^ (m - r.val) : ℝ)) : ℂ) else 0) := by
    intro r
    cases k.val.testBit r.val <;> simp [phaseGate_apply]
  simp_rw [hbit, ← Complex.exp_sum]
  rw [qftPhaseLayer, Matrix.diagonal_apply_eq]
  congr 1
  have hk_lt : k.val < 2 ^ (m + 1) := ZMod.val_lt k
  have hbin := congrArg (fun n : ℕ ↦ (n : ℂ)) (nat_eq_sum_testBit hk_lt)
  simp only [Nat.cast_sum, apply_ite, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero] at hbin
  rw [hbin, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr : r.val ≤ m := Nat.lt_succ_iff.mp r.isLt
  have hpow : (2 : ℂ) ^ (m - r.val) * (2 : ℂ) ^ r.val = (2 : ℂ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have h2m : ((2 ^ (m + 1) : ℕ) : ℂ) = 2 * (2 : ℂ) ^ m := by
    push_cast; rw [pow_succ]; ring
  have hne1 : (2 : ℂ) ^ (m - r.val) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne2 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  cases k.val.testBit r.val
  · simp
  · simp only [↓reduceIte, h2m]
    push_cast
    field_simp [hne1, hne2]
    rw [← hpow]
    ring

/-- Exact global phase relation between the parallel `R_Z` layer `⨂_{r=0}^m R_Z(-π / 2^{m - r})`
written in `main.tex:984` and `qftPhaseLayer m = ⨂_{r=0}^m P(-π / 2^{m - r})`:
they differ by the `k`-independent global phase `exp(i π (1 - 2^{-(m + 1)}))`. -/
theorem qftPhaseLayer_eq_globalPhase_mul_tensor_rzGate (m : ℕ) (k : ZMod (2 ^ (m + 1))) :
    (∏ r : Fin (m + 1),
      rzGate (-(Real.pi / (2 ^ (m - r.val) : ℝ)))
        (k.val.testBit r.val) (k.val.testBit r.val)) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * (1 - ((2 ^ (m + 1) : ℕ) : ℂ)⁻¹)) *
        qftPhaseLayer m k k := by
  rw [qftPhaseLayer_eq_tensor_phaseGate m k]
  have hfac : ∀ r : Fin (m + 1),
      rzGate (-(Real.pi / (2 ^ (m - r.val) : ℝ)))
        (k.val.testBit r.val) (k.val.testBit r.val) =
      Complex.exp (Complex.I * ((Real.pi / (2 ^ (m - r.val) : ℝ) / 2 : ℝ) : ℂ)) *
        phaseGate (-(Real.pi / (2 ^ (m - r.val) : ℝ)))
          (k.val.testBit r.val) (k.val.testBit r.val) := by
    intro r
    have h := congrFun (congrFun (rzGate_eq_phase_smul_phaseGate
      (-(Real.pi / (2 ^ (m - r.val) : ℝ)))) (k.val.testBit r.val)) (k.val.testBit r.val)
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    rw [h]
    congr 2
    push_cast; ring
  simp_rw [hfac, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  have hgeom : (∑ r : Fin (m + 1), (2 ^ r.val : ℂ)) = ((2 ^ (m + 1) : ℕ) : ℂ) - 1 := by
    have hc := congrArg (fun n : ℕ ↦ (n : ℂ)) (sum_two_pow_fin (m + 1))
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub h1] at hc
    simpa [Nat.cast_sum] using hc
  have h2m1 : ((2 ^ (m + 1) : ℕ) : ℂ) ≠ 0 := by
    push_cast; exact pow_ne_zero _ (by norm_num)
  have hterm : ∀ r : Fin (m + 1),
      Complex.I * ((Real.pi / (2 ^ (m - r.val) : ℝ) / 2 : ℝ) : ℂ) =
      Complex.I * (Real.pi : ℂ) * ((2 ^ (m + 1) : ℕ) : ℂ)⁻¹ * (2 ^ r.val : ℂ) := by
    intro r
    have hr : r.val ≤ m := Nat.lt_succ_iff.mp r.isLt
    have hpow : (2 : ℂ) ^ (m - r.val) * (2 : ℂ) ^ r.val = (2 : ℂ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    have h2m : ((2 ^ (m + 1) : ℕ) : ℂ) = 2 * (2 : ℂ) ^ m := by
      push_cast; rw [pow_succ]; ring
    have hne1 : (2 : ℂ) ^ (m - r.val) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne2 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h2m]
    push_cast
    field_simp [hne1, hne2]
    rw [← hpow]
  simp_rw [hterm, ← Finset.mul_sum, hgeom]
  field_simp [h2m1]

/-- QFT-based cyclic-shift unitary `U_R = F_Nᴴ · diag(ω^{-k}) · F_N` on `ZMod (2^(m + 1))`
(`main.tex:977`), built directly from `Cslib.Quantum.qft (2^(m + 1))`. -/
noncomputable def uShiftZMod (m : ℕ) :
    Matrix (ZMod (2 ^ (m + 1))) (ZMod (2 ^ (m + 1))) ℂ :=
  have : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
  (Cslib.Quantum.qft (2 ^ (m + 1)) : Matrix (ZMod (2 ^ (m + 1))) (ZMod (2 ^ (m + 1))) ℂ)ᴴ *
    qftPhaseLayer m *
    (Cslib.Quantum.qft (2 ^ (m + 1)) : Matrix (ZMod (2 ^ (m + 1))) (ZMod (2 ^ (m + 1))) ℂ)

theorem uShiftZMod_mem_unitaryGroup (m : ℕ) :
    uShiftZMod m ∈ Matrix.unitaryGroup (ZMod (2 ^ (m + 1))) ℂ := by
  have : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
  have hF : (Cslib.Quantum.qft (2 ^ (m + 1)) :
      Matrix (ZMod (2 ^ (m + 1))) (ZMod (2 ^ (m + 1))) ℂ) ∈
      Matrix.unitaryGroup (ZMod (2 ^ (m + 1))) ℂ :=
    (Cslib.Quantum.qft (2 ^ (m + 1))).2
  have hFH : (Cslib.Quantum.qft (2 ^ (m + 1)) :
      Matrix (ZMod (2 ^ (m + 1))) (ZMod (2 ^ (m + 1))) ℂ)ᴴ ∈
      Matrix.unitaryGroup (ZMod (2 ^ (m + 1))) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hF
  have hP : qftPhaseLayer m ∈ Matrix.unitaryGroup (ZMod (2 ^ (m + 1))) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [qftPhaseLayer, Matrix.diagonal_apply_eq, Matrix.star_apply, Matrix.one_apply_eq,
          RCLike.star_def, ← Complex.exp_conj, map_div₀, map_mul, map_neg, map_ofNat,
          Complex.conj_ofReal, Complex.conj_natCast, Complex.conj_I, ← Complex.exp_add]
        have : -2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / ((2 ^ (m + 1) : ℕ) : ℂ) +
            -2 * (Real.pi : ℂ) * (-Complex.I) * (a.val : ℂ) / ((2 ^ (m + 1) : ℕ) : ℂ) = 0 := by
          ring
        rw [this, Complex.exp_zero]
      · intro c _ hc; simp [qftPhaseLayer, Matrix.diagonal_apply_ne _ (Ne.symm hc)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Matrix.one_apply_ne hab, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hac : a = c
      · subst hac; simp [qftPhaseLayer, Matrix.star_apply, Matrix.diagonal_apply_ne _ (Ne.symm hab)]
      · simp [qftPhaseLayer, Matrix.diagonal_apply_ne _ hac]
  exact mul_mem (mul_mem hFH hP) hF

/-- Exact matrix entries of the QFT-adder `U_R = F_Nᴴ diag(ω^{-k}) F_N`:
`(U_R)_{i, j} = 1` iff `i + 1 = j` in `ZMod (2^(m + 1))`, i.e., `U_R` implements the cyclic
decrement `|j⟩ ↦ |(j - 1) mod 2^(m + 1)⟩` whose `|0⟩`-MSB block equals `R = ∑ |i⟩⟨i+1|`. -/
theorem uShiftZMod_apply (m : ℕ) (i j : ZMod (2 ^ (m + 1))) :
    uShiftZMod m i j = if i + 1 = j then 1 else 0 := by
  have : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
  have h1lt : 1 < 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have : Fact (1 < 2 ^ (m + 1)) := ⟨h1lt⟩
  let F : Matrix (ZMod (2 ^ (m + 1))) (ZMod (2 ^ (m + 1))) ℂ :=
    (Cslib.Quantum.qft (2 ^ (m + 1)) : Matrix (ZMod (2 ^ (m + 1))) (ZMod (2 ^ (m + 1))) ℂ)
  have hF_unit : Fᴴ * F = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp (Cslib.Quantum.qft (2 ^ (m + 1))).2
    rwa [Matrix.star_eq_conjTranspose] at hu
  have hshift : ∀ k : ZMod (2 ^ (m + 1)), Fᴴ i k * qftPhaseLayer m k k = Fᴴ (i + 1) k := by
    intro k
    simp only [Matrix.conjTranspose_apply, F, Cslib.Quantum.qft_apply_eq_exp, qftPhaseLayer,
      Matrix.diagonal_apply_eq, RCLike.star_def, map_div₀, ← Complex.exp_conj, map_mul,
      map_ofNat, Complex.conj_ofReal, Complex.conj_natCast, Complex.conj_I]
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hmod : (i + 1).val = (i.val + 1) % (2 ^ (m + 1)) := by
      have h1 : (1 : ZMod (2 ^ (m + 1))).val = 1 := ZMod.val_one (2 ^ (m + 1))
      have hadd := ZMod.val_add i 1
      rw [h1] at hadd
      exact hadd
    set q : ℕ := (i.val + 1) / (2 ^ (m + 1))
    set r : ℕ := (i.val + 1) % (2 ^ (m + 1))
    have hdiv_mod : (2 ^ (m + 1)) * q + r = i.val + 1 := Nat.div_add_mod (i.val + 1) (2 ^ (m + 1))
    refine ⟨-((k.val * q : ℕ) : ℤ), ?_⟩
    have hnat : ((i.val : ℂ) + 1) = (2 : ℂ) ^ (m + 1) * (q : ℂ) + (r : ℂ) := by
      have hc : ((i.val + 1 : ℕ) : ℂ) = (((2 ^ (m + 1)) * q + r : ℕ) : ℂ) := by
        exact_mod_cast hdiv_mod.symm
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    rw [hmod]
    have hNne' : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp [hNne']
    have hrew : (i.val : ℂ) = (2 : ℂ) ^ (m + 1) * (q : ℂ) + (r : ℂ) - 1 := by
      linear_combination hnat
    rw [hrew]
    ring
  calc
    uShiftZMod m i j = ∑ k : ZMod (2 ^ (m + 1)), (Fᴴ * qftPhaseLayer m) i k * F k j := by
      rw [uShiftZMod, Matrix.mul_apply]
    _ = ∑ k : ZMod (2 ^ (m + 1)), (Fᴴ i k * qftPhaseLayer m k k) * F k j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [qftPhaseLayer, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
    _ = ∑ k : ZMod (2 ^ (m + 1)), Fᴴ (i + 1) k * F k j := by
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hshift k]
    _ = (Fᴴ * F) (i + 1) j := by rw [Matrix.mul_apply]
    _ = (1 : Matrix (ZMod (2 ^ (m + 1))) (ZMod (2 ^ (m + 1))) ℂ) (i + 1) j := by rw [hF_unit]
    _ = if i + 1 = j then 1 else 0 := by
      by_cases h : i + 1 = j <;> simp [h, Matrix.one_apply]

/-- QFT-adder block-encoding unitary `U_R` on `(1 ancilla) × (m data qubits)`
(`fig:block-encoding-R`, `main.tex:975-990`). -/
noncomputable def uShiftQFT (m : ℕ) :
    Matrix (Bool × Fin (2 ^ m)) (Bool × Fin (2 ^ m)) ℂ :=
  Matrix.reindex (msbEquivZMod m).symm (msbEquivZMod m).symm (uShiftZMod m)

theorem uShiftQFT_mem_unitaryGroup (m : ℕ) :
    uShiftQFT m ∈ Matrix.unitaryGroup (Bool × Fin (2 ^ m)) ℂ :=
  reindex_mem_unitaryGroup (msbEquivZMod m).symm (uShiftZMod_mem_unitaryGroup m)

/-- **Figure 4(a)** (`fig:block-encoding-R`, `main.tex:986-990`): `U_R` is an exact `(1, 1, 0)`
block-encoding of the right-shift operator `R = ∑_{i=0}^{M-1} |i⟩⟨i+1|`. -/
theorem uShiftQFT_isBlockEncoding (m : ℕ) :
    IsBlockEncoding false (uShiftQFT m) (rightShiftR m) 1 0 := by
  have : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
  rw [isBlockEncoding_zero_iff]
  refine ⟨uShiftQFT_mem_unitaryGroup m, zero_lt_one, ?_⟩
  ext i j
  simp only [ancillaBlock_apply, uShiftQFT, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, uShiftZMod_apply, Matrix.smul_apply, rightShiftR_apply, inv_one,
    Complex.ofReal_one, one_smul]
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hi := i.isLt
  have hj := j.isLt
  have hiff : msbEquivZMod m (false, i) + 1 = msbEquivZMod m (false, j) ↔ j.val = i.val + 1 := by
    simp only [msbEquivZMod, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
    have h1 : ((i.val : ZMod (2 ^ (m + 1))) + 1) = (((i.val + 1 : ℕ) : ZMod (2 ^ (m + 1)))) := by
      push_cast; rfl
    rw [h1]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv
      exact hv.symm
    · intro h; rw [h]
  by_cases h : j.val = i.val + 1
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

end QFTAdder

section BlockEncodeThetaFh

/-- The `(2a + 3)`-qubit ancilla register for Figure 4(b) (`fig:block-encoding-Fh`):
`1` LCU control qubit `ctrl` plus two copies `(r1, r2)` of the `(1 + a)`-qubit `(U_R, U_D)`
ancilla bundle (`main.tex:1012-1049`). -/
@[ext]
structure ThetaFhAncilla (a : ℕ) where
  /-- LCU control qubit selecting `U_D U_R` vs. `-U_Rᴴ U_D`. -/
  ctrl : Bool
  /-- First `(1 + a)`-qubit ancilla copy (`U_R` qubit and `U_D` register). -/
  r1 : Bool × Fin (2 ^ a)
  /-- Second `(1 + a)`-qubit ancilla copy swapped with `r1`. -/
  r2 : Bool × Fin (2 ^ a)
  deriving DecidableEq

/-- Equivalence between `ThetaFhAncilla a` and
`Bool × ((Bool × Fin (2 ^ a)) × (Bool × Fin (2 ^ a)))`. -/
def thetaFhAncillaEquiv (a : ℕ) :
    ThetaFhAncilla a ≃ Bool × ((Bool × Fin (2 ^ a)) × (Bool × Fin (2 ^ a))) where
  toFun x := (x.ctrl, (x.r1, x.r2))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeThetaFhAncilla (a : ℕ) : Fintype (ThetaFhAncilla a) :=
  Fintype.ofEquiv _ (thetaFhAncillaEquiv a).symm

/-- Cardinality `2^(2a + 3)` confirming exact `(2a + 3)`-qubit ancilla count. -/
theorem card_thetaFhAncilla (a : ℕ) : Fintype.card (ThetaFhAncilla a) = 2 ^ (2 * a + 3) := by
  rw [Fintype.card_congr (thetaFhAncillaEquiv a)]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- The all-zero state `|0⟩^{⊗(2a + 3)}` of `ThetaFhAncilla a`. -/
def thetaFhAnc0 (a : ℕ) : ThetaFhAncilla a :=
  ⟨false, (false, 0), (false, 0)⟩

private def equivUR (m a : ℕ) :
    (Bool × Fin (2 ^ a) × (Bool × Fin (2 ^ a))) × (Bool × Fin (2 ^ m)) ≃
      ThetaFhAncilla a × Fin (2 ^ m) where
  toFun p := (⟨p.1.1, (p.2.1, p.1.2.1), p.1.2.2⟩, p.2.2)
  invFun q := ((q.1.ctrl, q.1.r1.2, q.1.r2), (q.1.r1.1, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivUD (m a : ℕ) :
    (Bool × Bool × (Bool × Fin (2 ^ a))) × (Fin (2 ^ a) × Fin (2 ^ m)) ≃
      ThetaFhAncilla a × Fin (2 ^ m) where
  toFun p := (⟨p.1.1, (p.1.2.1, p.2.1), p.1.2.2⟩, p.2.2)
  invFun q := ((q.1.ctrl, q.1.r1.1, q.1.r2), (q.1.r1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivSwap (m a : ℕ) :
    ThetaFhAncilla a × Fin (2 ^ m) ≃ ThetaFhAncilla a × Fin (2 ^ m) where
  toFun q := (⟨q.1.ctrl, q.1.r2, q.1.r1⟩, q.2)
  invFun q := (⟨q.1.ctrl, q.1.r2, q.1.r1⟩, q.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def equivCtrl (m a : ℕ) :
    ThetaFhAncilla a × Fin (2 ^ m) ≃
      Bool × (((Bool × Fin (2 ^ a)) × (Bool × Fin (2 ^ a))) × Fin (2 ^ m)) where
  toFun q := (q.1.ctrl, ((q.1.r1, q.1.r2), q.2))
  invFun p := (⟨p.1, p.2.1.1, p.2.1.2⟩, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def ctrlLiftUR (m a : ℕ) (bCtrl adj : Bool) :
    Matrix (ThetaFhAncilla a × Fin (2 ^ m)) (ThetaFhAncilla a × Fin (2 ^ m)) ℂ :=
  let W := if adj then (uShiftQFT m)ᴴ else uShiftQFT m
  Matrix.reindex (equivUR m a) (equivUR m a)
    (Matrix.of fun p q ↦ if p.1 = q.1 then (if p.1.1 = bCtrl then W else 1) p.2 q.2 else 0)

private noncomputable def ctrlLiftUD (m a : ℕ) (bCtrl : Bool) :
    Matrix (ThetaFhAncilla a × Fin (2 ^ m)) (ThetaFhAncilla a × Fin (2 ^ m)) ℂ :=
  Matrix.reindex (equivUD m a) (equivUD m a)
    (Matrix.of fun p q ↦ if p.1 = q.1 then (if p.1.1 = bCtrl then uD m a else 1) p.2 q.2 else 0)

private def swapR1R2 (m a : ℕ) :
    Matrix (ThetaFhAncilla a × Fin (2 ^ m)) (ThetaFhAncilla a × Fin (2 ^ m)) ℂ :=
  Matrix.of fun p q ↦ if p = equivSwap m a q then 1 else 0

private theorem ctrlLiftUR_mem_unitaryGroup (m a : ℕ) (bCtrl adj : Bool) :
    ctrlLiftUR m a bCtrl adj ∈ Matrix.unitaryGroup (ThetaFhAncilla a × Fin (2 ^ m)) ℂ := by
  let W : Matrix (Bool × Fin (2 ^ m)) (Bool × Fin (2 ^ m)) ℂ :=
    if adj then (uShiftQFT m)ᴴ else uShiftQFT m
  have hWu : W ∈ Matrix.unitaryGroup (Bool × Fin (2 ^ m)) ℂ := by
    cases adj
    · exact uShiftQFT_mem_unitaryGroup m
    · change (uShiftQFT m)ᴴ ∈ _; rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem (uShiftQFT_mem_unitaryGroup m)
  refine reindex_mem_unitaryGroup (equivUR m a)
    (blockDiag_mem_unitaryGroup
      (fun k : Bool × Fin (2 ^ a) × (Bool × Fin (2 ^ a)) ↦ if k.1 = bCtrl then W else 1)
      fun k ↦ ?_)
  by_cases h : k.1 = bCtrl
  · simp only [h, ↓reduceIte]; exact hWu
  · simp only [h, ↓reduceIte]; exact one_mem _

private theorem ctrlLiftUD_mem_unitaryGroup (m a : ℕ) (bCtrl : Bool) :
    ctrlLiftUD m a bCtrl ∈ Matrix.unitaryGroup (ThetaFhAncilla a × Fin (2 ^ m)) ℂ := by
  refine reindex_mem_unitaryGroup (equivUD m a)
    (blockDiag_mem_unitaryGroup
      (fun k : Bool × Bool × (Bool × Fin (2 ^ a)) ↦ if k.1 = bCtrl then uD m a else 1)
      fun k ↦ ?_)
  by_cases h : k.1 = bCtrl
  · simp only [h, ↓reduceIte]; exact uD_mem_unitaryGroup m a
  · simp only [h, ↓reduceIte]; exact one_mem _

private theorem swapR1R2_mem_unitaryGroup (m a : ℕ) :
    swapR1R2 m a ∈ Matrix.unitaryGroup (ThetaFhAncilla a × Fin (2 ^ m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (equivSwap m a p)]
  · have hinv : equivSwap m a (equivSwap m a p) = p := rfl
    by_cases hpq : p = q
    · subst hpq; simp [swapR1R2, hinv]
    · simp [swapR1R2, Matrix.star_apply, Matrix.one_apply_ne hpq, hinv, Ne.symm hpq]
  · intro s _ hs
    have hne : p ≠ equivSwap m a s := fun h ↦ hs (by
      have h1 := congrArg (equivSwap m a) h
      exact h1.symm)
    simp [swapR1R2, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Figure 4(b)** (`fig:block-encoding-Fh`, `alg:block-encode-thetaFh`, `main.tex:1012-1049`):
explicit `(2a + 3)`-ancilla LCU block-encoding circuit for `θ F_h`:
1. `H` then `Z` on the control qubit (`|0⟩ ↦ (|0⟩ - |1⟩) / √2`);
2. `0`-controlled `U_R` then `0`-controlled `U_D` on `(r1, data)`;
3. unconditional `SWAP(r1, r2)`;
4. `1`-controlled `U_D` then `1`-controlled `U_Rᴴ` on `(r1, data)`;
5. `H` on the control qubit. -/
noncomputable def uThetaFh (m a : ℕ) :
    Matrix (ThetaFhAncilla a × Fin (2 ^ m)) (ThetaFhAncilla a × Fin (2 ^ m)) ℂ :=
  let liftCtrl : Matrix Bool Bool ℂ →
      Matrix (ThetaFhAncilla a × Fin (2 ^ m)) (ThetaFhAncilla a × Fin (2 ^ m)) ℂ :=
    fun G ↦ Matrix.reindex (equivCtrl m a).symm (equivCtrl m a).symm (G ⊗ₖ (1 : Matrix _ _ ℂ))
  liftCtrl Cslib.Quantum.Gate.hadamardMatrix *
    ctrlLiftUR m a true true *
    ctrlLiftUD m a true *
    swapR1R2 m a *
    ctrlLiftUD m a false *
    ctrlLiftUR m a false false *
    liftCtrl (Cslib.Quantum.pauliZ * Cslib.Quantum.Gate.hadamardMatrix)

/-- `U_{θF}` is unitary on `(2a + 3 + m)` qubits. -/
theorem uThetaFh_mem_unitaryGroup (m a : ℕ) :
    uThetaFh m a ∈ Matrix.unitaryGroup (ThetaFhAncilla a × Fin (2 ^ m)) ℂ := by
  have hlift : ∀ G : Matrix Bool Bool ℂ, G ∈ Matrix.unitaryGroup Bool ℂ →
      Matrix.reindex (equivCtrl m a).symm (equivCtrl m a).symm
        (G ⊗ₖ (1 : Matrix (((Bool × Fin (2 ^ a)) × (Bool × Fin (2 ^ a))) × Fin (2 ^ m)) _ ℂ)) ∈
        Matrix.unitaryGroup (ThetaFhAncilla a × Fin (2 ^ m)) ℂ := fun G hG ↦
    reindex_mem_unitaryGroup _ (kronecker_mem_unitaryGroup hG (one_mem _))
  have hZ : Cslib.Quantum.pauliZ ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Cslib.Quantum.pauliZ_apply]
  unfold uThetaFh
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
    (hlift _ hadamardMatrix_mem_unitaryGroup)
    (ctrlLiftUR_mem_unitaryGroup m a true true))
    (ctrlLiftUD_mem_unitaryGroup m a true))
    (swapR1R2_mem_unitaryGroup m a))
    (ctrlLiftUD_mem_unitaryGroup m a false))
    (ctrlLiftUR_mem_unitaryGroup m a false false))
    (hlift _ (mul_mem hZ hadamardMatrix_mem_unitaryGroup))

/-- Normalization constant `α_{θF} = α_D / 2 = (θ / 2) (2 M + 1)` (`main.tex:1046`). -/
noncomputable def alphaThetaFh (m : ℕ) (θ : ℝ) : ℝ :=
  alphaD m θ / 2

/-- Explicit formula `α_{θF} = (θ / 2) (2 (2^m - 1) + 1)` (`main.tex:1046`). -/
theorem alphaThetaFh_eq_half_mul (m : ℕ) (θ : ℝ) :
    alphaThetaFh m θ = (θ / 2) * (2 * ((2 ^ m - 1 : ℕ) : ℝ) + 1) := by
  unfold alphaThetaFh alphaD
  ring

theorem alphaThetaFh_pos (m : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < alphaThetaFh m θ := by
  unfold alphaThetaFh; linarith [alphaD_pos m hθ]

/-- **Algorithm 2 & Figure 4(b)** (`fig:block-encoding-Fh`, `alg:block-encode-thetaFh`,
`main.tex:1029-1072`): `uThetaFh m a` is an exact `((θ / 2) (2M + 1), 2a + 3, 0)` block-encoding
of `θ F_h` on `2a + 3` ancilla qubits. -/
theorem uThetaFh_isBlockEncoding {m a : ℕ} (hm : 1 ≤ m) (ha : m + 1 ≤ 2 ^ a) {θ : ℝ}
    (hθ : 0 < θ) :
    IsBlockEncoding (thetaFhAnc0 a) (uThetaFh m a) ((θ : ℂ) • opFhPow m) (alphaThetaFh m θ) 0 := by
  rw [isBlockEncoding_zero_iff]
  refine ⟨uThetaFh_mem_unitaryGroup m a, alphaThetaFh_pos m hθ, ?_⟩
  let liftCtrl : Matrix Bool Bool ℂ →
      Matrix (ThetaFhAncilla a × Fin (2 ^ m)) (ThetaFhAncilla a × Fin (2 ^ m)) ℂ :=
    fun G ↦ Matrix.reindex (equivCtrl m a).symm (equivCtrl m a).symm (G ⊗ₖ (1 : Matrix _ _ ℂ))
  let Mcore : Matrix (ThetaFhAncilla a × Fin (2 ^ m)) (ThetaFhAncilla a × Fin (2 ^ m)) ℂ :=
    ctrlLiftUR m a true true * ctrlLiftUD m a true * swapR1R2 m a *
      ctrlLiftUD m a false * ctrlLiftUR m a false false
  set r0 : Bool × Fin (2 ^ a) := (false, 0)
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have h : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
    have hc := congrArg Complex.ofReal h
    simpa using hc
  have hH_entry : ∀ b : Bool, Cslib.Quantum.Gate.hadamardMatrix false b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun b ↦ by
    cases b <;> simp [Cslib.Quantum.Gate.hadamardMatrix]
  have hZH_entry : ∀ b : Bool,
      (Cslib.Quantum.pauliZ * Cslib.Quantum.Gate.hadamardMatrix) b false =
      if b then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun b ↦ by
    cases b <;> simp [Matrix.mul_apply, Cslib.Quantum.pauliZ_apply,
      Cslib.Quantum.Gate.hadamardMatrix]
  have hlift_apply : ∀ (G : Matrix Bool Bool ℂ) (c₁ c₂ : Bool)
      (r1₁ r2₁ r1₂ r2₂ : Bool × Fin (2 ^ a)) (i₁ i₂ : Fin (2 ^ m)),
      liftCtrl G (⟨c₁, r1₁, r2₁⟩, i₁) (⟨c₂, r1₂, r2₂⟩, i₂) =
        if r1₁ = r1₂ ∧ r2₁ = r2₂ ∧ i₁ = i₂ then G c₁ c₂ else 0 := by
    intro G c₁ c₂ r1₁ r2₁ r1₂ r2₂ i₁ i₂
    simp only [liftCtrl, equivCtrl, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.coe_fn_mk, Matrix.kronecker_apply]
    by_cases h : r1₁ = r1₂ ∧ r2₁ = r2₂ ∧ i₁ = i₂
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · have hne : ((r1₁, r2₁), i₁) ≠ ((r1₂, r2₂), i₂) := fun h' ↦
        h ⟨by cases h'; rfl, by cases h'; rfl, by cases h'; rfl⟩
      simp [h, Matrix.one_apply_ne hne]
  have hsand : ∀ i j : Fin (2 ^ m),
      uThetaFh m a (thetaFhAnc0 a, i) (thetaFhAnc0 a, j) =
        (1 / 2 : ℂ) * (Mcore (⟨false, r0, r0⟩, i) (⟨false, r0, r0⟩, j) -
          Mcore (⟨true, r0, r0⟩, i) (⟨true, r0, r0⟩, j) +
          Mcore (⟨true, r0, r0⟩, i) (⟨false, r0, r0⟩, j) -
          Mcore (⟨false, r0, r0⟩, i) (⟨true, r0, r0⟩, j)) := by
    intro i j
    have hu_eq : uThetaFh m a = liftCtrl Cslib.Quantum.Gate.hadamardMatrix * Mcore *
        liftCtrl (Cslib.Quantum.pauliZ * Cslib.Quantum.Gate.hadamardMatrix) := by
      unfold uThetaFh; simp only [Matrix.mul_assoc, Mcore, liftCtrl]
    rw [hu_eq, thetaFhAnc0, Matrix.mul_apply]
    have hmul_r : ∀ (A : Matrix (ThetaFhAncilla a × Fin (2 ^ m)) _ ℂ),
        ∑ p : ThetaFhAncilla a × Fin (2 ^ m),
          A (⟨false, r0, r0⟩, i) p *
            liftCtrl (Cslib.Quantum.pauliZ * Cslib.Quantum.Gate.hadamardMatrix) p
              (⟨false, r0, r0⟩, j) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (A (⟨false, r0, r0⟩, i) (⟨false, r0, r0⟩, j) -
            A (⟨false, r0, r0⟩, i) (⟨true, r0, r0⟩, j)) := by
      intro A
      rw [← Finset.sum_subset (s₁ := {(⟨false, r0, r0⟩, j), (⟨true, r0, r0⟩, j)})
        (Finset.subset_univ _)]
      · rw [Finset.sum_pair (fun h ↦ by cases h)]
        simp only [hlift_apply, and_self, ↓reduceIte, hZH_entry, Bool.false_eq_true]
        ring
      · rintro ⟨⟨b, r1, r2⟩, k⟩ _ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        have hne : ¬(r1 = r0 ∧ r2 = r0 ∧ k = j) := by
          rintro ⟨rfl, rfl, rfl⟩
          cases b
          · exact hmem.1 rfl
          · exact hmem.2 rfl
        simp [hlift_apply, hne]
    rw [hmul_r]
    have hmul_l : ∀ c : Bool,
        (liftCtrl Cslib.Quantum.Gate.hadamardMatrix * Mcore)
          (⟨false, r0, r0⟩, i) (⟨c, r0, r0⟩, j) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (Mcore (⟨false, r0, r0⟩, i) (⟨c, r0, r0⟩, j) +
            Mcore (⟨true, r0, r0⟩, i) (⟨c, r0, r0⟩, j)) := by
      intro c
      rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {(⟨false, r0, r0⟩, i), (⟨true, r0, r0⟩, i)})
        (Finset.subset_univ _)]
      · rw [Finset.sum_pair (fun h ↦ by cases h)]
        simp only [hlift_apply, and_self, ↓reduceIte, hH_entry]
        ring
      · rintro ⟨⟨b, r1, r2⟩, k⟩ _ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        have hne : ¬(r0 = r1 ∧ r0 = r2 ∧ i = k) := by
          rintro ⟨rfl, rfl, rfl⟩
          cases b
          · exact hmem.1 rfl
          · exact hmem.2 rfl
        simp [hlift_apply, hne]
    rw [hmul_l false, hmul_l true]
    linear_combination
      (Mcore (⟨false, r0, r0⟩, i) (⟨false, r0, r0⟩, j) -
        Mcore (⟨true, r0, r0⟩, i) (⟨true, r0, r0⟩, j) +
        Mcore (⟨true, r0, r0⟩, i) (⟨false, r0, r0⟩, j) -
        Mcore (⟨false, r0, r0⟩, i) (⟨true, r0, r0⟩, j)) * hsq
  have hMcore_off : ∀ c₁ c₂ : Bool, c₁ ≠ c₂ → ∀ r1₁ r2₁ r1₂ r2₂ i j,
      Mcore (⟨c₁, r1₁, r2₁⟩, i) (⟨c₂, r1₂, r2₂⟩, j) = 0 := by
    have hdiag : ∀ (A B : Matrix (ThetaFhAncilla a × Fin (2 ^ m))
        (ThetaFhAncilla a × Fin (2 ^ m)) ℂ),
        (∀ c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j, c₁ ≠ c₂ →
          A (⟨c₁, r1₁, r2₁⟩, i) (⟨c₂, r1₂, r2₂⟩, j) = 0) →
        (∀ c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j, c₁ ≠ c₂ →
          B (⟨c₁, r1₁, r2₁⟩, i) (⟨c₂, r1₂, r2₂⟩, j) = 0) →
        ∀ c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j, c₁ ≠ c₂ →
          (A * B) (⟨c₁, r1₁, r2₁⟩, i) (⟨c₂, r1₂, r2₂⟩, j) = 0 := by
      intro A B hA hB c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j hc
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rcases p with ⟨⟨c, r1, r2⟩, k⟩
      by_cases h1 : c₁ = c
      · subst h1; simp [hB c₁ c₂ r1 r2 r1₂ r2₂ k j hc]
      · simp [hA c₁ c r1₁ r2₁ r1 r2 i k h1]
    have h1 : ∀ b adj c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j, c₁ ≠ c₂ →
        ctrlLiftUR m a b adj (⟨c₁, r1₁, r2₁⟩, i) (⟨c₂, r1₂, r2₂⟩, j) = 0 := by
      intro b adj c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j hc
      simp [ctrlLiftUR, equivUR, hc]
    have h2 : ∀ b c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j, c₁ ≠ c₂ →
        ctrlLiftUD m a b (⟨c₁, r1₁, r2₁⟩, i) (⟨c₂, r1₂, r2₂⟩, j) = 0 := by
      intro b c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j hc
      simp [ctrlLiftUD, equivUD, hc]
    have h3 : ∀ c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j, c₁ ≠ c₂ →
        swapR1R2 m a (⟨c₁, r1₁, r2₁⟩, i) (⟨c₂, r1₂, r2₂⟩, j) = 0 := by
      intro c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j hc
      have hne : (⟨c₁, r1₁, r2₁⟩, i) ≠ equivSwap m a (⟨c₂, r1₂, r2₂⟩, j) := fun h ↦
        hc (by cases h; rfl)
      simp [swapR1R2, hne]
    intro c₁ c₂ hc r1₁ r2₁ r1₂ r2₂ i j
    exact hdiag _ _ (hdiag _ _ (hdiag _ _ (hdiag _ _ (h1 true true) (h2 true)) h3)
      (h2 false)) (h1 false false) c₁ c₂ r1₁ r2₁ r1₂ r2₂ i j hc
  have hrow_id_UR : ∀ (p q : ThetaFhAncilla a × Fin (2 ^ m)) (bCtrl adj : Bool),
      p.1.ctrl ≠ bCtrl → ctrlLiftUR m a bCtrl adj p q = if p = q then 1 else 0 := by
    rintro ⟨⟨c₁, ⟨b₁, k₁⟩, r2₁⟩, i₁⟩ ⟨⟨c₂, ⟨b₂, k₂⟩, r2₂⟩, i₂⟩ bCtrl adj hc
    simp only [ctrlLiftUR, equivUR, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.coe_fn_symm_mk, Matrix.of_apply, hc, ↓reduceIte]
    by_cases h : ((⟨c₁, (b₁, k₁), r2₁⟩, i₁) : ThetaFhAncilla a × Fin (2 ^ m)) =
        (⟨c₂, (b₂, k₂), r2₂⟩, i₂)
    · cases h; simp
    · simp only [h, ↓reduceIte]
      by_cases h1 : (c₁, k₁, r2₁) = (c₂, k₂, r2₂)
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        have hne : (b₁, i₁) ≠ (b₂, i₂) := fun h' ↦ h (by cases h'; rfl)
        simp [Matrix.one_apply_ne hne]
      · simp [h1]
  have hrow_id_UD : ∀ (p q : ThetaFhAncilla a × Fin (2 ^ m)) (bCtrl : Bool),
      p.1.ctrl ≠ bCtrl → ctrlLiftUD m a bCtrl p q = if p = q then 1 else 0 := by
    rintro ⟨⟨c₁, ⟨b₁, k₁⟩, r2₁⟩, i₁⟩ ⟨⟨c₂, ⟨b₂, k₂⟩, r2₂⟩, i₂⟩ bCtrl hc
    simp only [ctrlLiftUD, equivUD, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.coe_fn_symm_mk, Matrix.of_apply, hc, ↓reduceIte]
    by_cases h : ((⟨c₁, (b₁, k₁), r2₁⟩, i₁) : ThetaFhAncilla a × Fin (2 ^ m)) =
        (⟨c₂, (b₂, k₂), r2₂⟩, i₂)
    · cases h; simp
    · simp only [h, ↓reduceIte]
      by_cases h1 : (c₁, b₁, r2₁) = (c₂, b₂, r2₂)
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        have hne : (k₁, i₁) ≠ (k₂, i₂) := fun h' ↦ h (by cases h'; rfl)
        simp [Matrix.one_apply_ne hne]
      · simp [h1]
  have hmul_row_single : ∀ (A B : Matrix (ThetaFhAncilla a × Fin (2 ^ m)) _ ℂ)
      (p₀ q : ThetaFhAncilla a × Fin (2 ^ m)),
      (∀ s, A p₀ s = if p₀ = s then 1 else 0) → (A * B) p₀ q = B p₀ q := by
    intro A B p₀ q hA
    rw [Matrix.mul_apply]
    simp_rw [hA]
    rw [Finset.sum_eq_single p₀]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul_col_single : ∀ (A B : Matrix (ThetaFhAncilla a × Fin (2 ^ m)) _ ℂ)
      (p q₀ : ThetaFhAncilla a × Fin (2 ^ m)),
      (∀ s, B s q₀ = if s = q₀ then 1 else 0) → (A * B) p q₀ = A p q₀ := by
    intro A B p q₀ hB
    rw [Matrix.mul_apply]
    simp_rw [hB]
    rw [Finset.sum_eq_single q₀]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hMcore_false : ∀ i j : Fin (2 ^ m),
      Mcore (⟨false, r0, r0⟩, i) (⟨false, r0, r0⟩, j) =
        (ancillaBlock 0 (uD m a) * ancillaBlock false (uShiftQFT m)) i j := by
    intro i j
    dsimp only [Mcore]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      hmul_row_single _ _ (⟨false, r0, r0⟩, i) (⟨false, r0, r0⟩, j)
        (fun s ↦ hrow_id_UR _ s true true (fun h ↦ by cases h)),
      hmul_row_single _ _ (⟨false, r0, r0⟩, i) (⟨false, r0, r0⟩, j)
        (fun s ↦ hrow_id_UD _ s true (fun h ↦ by cases h)),
      hmul_row_single _ _ (⟨false, r0, r0⟩, i) (⟨false, r0, r0⟩, j) (fun s ↦ by
        simp only [swapR1R2, Matrix.of_apply]
        have hfix : equivSwap m a (⟨false, r0, r0⟩, i) = (⟨false, r0, r0⟩, i) := rfl
        by_cases hs : (⟨false, r0, r0⟩, i) = s
        · subst hs; simp [hfix]
        · have hne : (⟨false, r0, r0⟩, i) ≠ equivSwap m a s := fun h ↦ hs (by
            exact congrArg (equivSwap m a) h)
          simp [hs, hne])]
    rw [Matrix.mul_apply]
    have hsupp : ∀ p : ThetaFhAncilla a × Fin (2 ^ m),
        ctrlLiftUD m a false (⟨false, r0, r0⟩, i) p *
          ctrlLiftUR m a false false p (⟨false, r0, r0⟩, j) ≠ 0 →
        ∃ l : Fin (2 ^ m), p = (⟨false, r0, r0⟩, l) := by
      rintro ⟨⟨c, ⟨b, k⟩, r2⟩, l⟩ hne
      by_contra hnot
      apply hne
      by_cases h1 : (false, false, r0) = (c, b, r2)
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        by_cases hk : k = 0
        · subst hk; exact absurd ⟨l, rfl⟩ hnot
        · have hne' : (false, k, r0) ≠ (false, (0 : Fin (2 ^ a)), r0) :=
            fun h ↦ hk (by cases h; rfl)
          simp [ctrlLiftUR, equivUR, r0, hne']
      · simp [ctrlLiftUD, equivUD, r0, h1]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image fun l : Fin (2 ^ m) ↦ (⟨false, r0, r0⟩, l))
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (by intro l₁ _ l₂ _ h; cases h; rfl), Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [ctrlLiftUD, ctrlLiftUR, equivUD, equivUR, r0, ancillaBlock_apply]
    · intro p _ hp
      by_contra hne
      obtain ⟨l, rfl⟩ := hsupp p hne
      exact hp (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
  have hMcore_true : ∀ i j : Fin (2 ^ m),
      Mcore (⟨true, r0, r0⟩, i) (⟨true, r0, r0⟩, j) =
        ((ancillaBlock false (uShiftQFT m))ᴴ * ancillaBlock 0 (uD m a)) i j := by
    intro i j
    dsimp only [Mcore]
    rw [hmul_col_single _ _ (⟨true, r0, r0⟩, i) (⟨true, r0, r0⟩, j) (fun s ↦ by
        by_cases hs : s.1.ctrl = false
        · have hne : s ≠ (⟨true, r0, r0⟩, j) := fun h ↦ by rw [h] at hs; cases hs
          simp only [hne, ↓reduceIte, ctrlLiftUR, equivUR, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.coe_fn_symm_mk, Matrix.of_apply]
          have hne' : (s.1.ctrl, s.1.r1.2, s.1.r2) ≠ (true, 0, r0) := fun h ↦ by
            have h1 := congrArg Prod.fst h; rw [hs] at h1; cases h1
          simp [r0, hne']
        · exact hrow_id_UR s (⟨true, r0, r0⟩, j) false false hs),
      hmul_col_single _ _ (⟨true, r0, r0⟩, i) (⟨true, r0, r0⟩, j) (fun s ↦ by
        by_cases hs : s.1.ctrl = false
        · have hne : s ≠ (⟨true, r0, r0⟩, j) := fun h ↦ by rw [h] at hs; cases hs
          simp only [hne, ↓reduceIte, ctrlLiftUD, equivUD, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.coe_fn_symm_mk, Matrix.of_apply]
          have hne' : (s.1.ctrl, s.1.r1.1, s.1.r2) ≠ (true, false, r0) := fun h ↦ by
            have h1 := congrArg Prod.fst h; rw [hs] at h1; cases h1
          simp [r0, hne']
        · exact hrow_id_UD s (⟨true, r0, r0⟩, j) false hs),
      hmul_col_single _ _ (⟨true, r0, r0⟩, i) (⟨true, r0, r0⟩, j) (fun s ↦ rfl)]
    rw [Matrix.mul_apply]
    have hsupp : ∀ p : ThetaFhAncilla a × Fin (2 ^ m),
        ctrlLiftUR m a true true (⟨true, r0, r0⟩, i) p *
          ctrlLiftUD m a true p (⟨true, r0, r0⟩, j) ≠ 0 →
        ∃ l : Fin (2 ^ m), p = (⟨true, r0, r0⟩, l) := by
      rintro ⟨⟨c, ⟨b, k⟩, r2⟩, l⟩ hne
      by_contra hnot
      apply hne
      by_cases h1 : (true, (0 : Fin (2 ^ a)), r0) = (c, k, r2)
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        by_cases hb : b = false
        · subst hb; exact absurd ⟨l, rfl⟩ hnot
        · have hne' : (true, b, r0) ≠ (true, false, r0) :=
            fun h ↦ hb (by cases h; rfl)
          simp [ctrlLiftUD, equivUD, r0, hne']
      · simp [ctrlLiftUR, equivUR, r0, h1]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image fun l : Fin (2 ^ m) ↦ (⟨true, r0, r0⟩, l))
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (by intro l₁ _ l₂ _ h; cases h; rfl), Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [ctrlLiftUR, ctrlLiftUD, equivUR, equivUD, r0, ancillaBlock_apply,
        Matrix.conjTranspose_apply]
    · intro p _ hp
      by_contra hne
      obtain ⟨l, rfl⟩ := hsupp p hne
      exact hp (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
  have hD := uD_ancillaBlock hm ha hθ
  have hR := ((isBlockEncoding_zero_iff false (uShiftQFT m) (rightShiftR m) 1).mp
    (uShiftQFT_isBlockEncoding m)).2.2
  simp only [inv_one, Complex.ofReal_one, one_smul] at hR
  ext i j
  rw [ancillaBlock_apply, hsand i j, hMcore_off true false (by decide),
    hMcore_off false true (by decide), hMcore_false i j, hMcore_true i j, hD, hR]
  rw [opFh_commutator_decomp m θ]
  simp only [add_zero, sub_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, alphaThetaFh]
  push_cast
  ring

end BlockEncodeThetaFh

end Papers.arxiv_2509_16777
