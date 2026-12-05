module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "A Guaranteed-Stable Neural Network Approach for Optimal Control of Nonlinear
   Systems", arXiv:2501.17333, https://arxiv.org/abs/2501.17333. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17333.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Neural Optimization Machine (NOM) Structure, Loss, and Training Dataset

Formalization of the Neural Optimization Machine (NOM) architecture, constraint-penalized loss
function, multi-start selection, and grid-based training dataset construction from Sections 3
and 4 of "A Guaranteed-Stable Neural Network Approach for Optimal Control of Nonlinear Systems"
(`arXiv:2501.17333`):

1. **Symmetric upper-triangular parameterization**: `symmTriSize`, `symmTriIdx`,
   `symmMatrixOfVec`, `vecOfSymmMatrix`, and the bijection `symmMatrixEquiv` between
   `Fin (n * (n + 1) / 2) → ℝ` and `{P : Matrix (Fin n) (Fin n) ℝ // P.IsSymm}`.
2. **NOM affine input layers and random weight/bias perturbations**: `nomControlInput` and
   `nomLyapunovInput` (via `Matrix.hadamard`), identity recovery (`ω = 1, β = 0`), symmetry
   preservation, and entrywise and `ℓ₂` operator-norm perturbation bounds under
   `\eqref{eq:RandomnessWeights}`.
3. **NOM ReLU constraint neurons**: `nomConstraintDeltaV` ($G_1$, contractive Lyapunov decrease),
   `symmPartMinEigenvalue`, and `nomConstraintPosDef` ($G_2$, positive-definiteness penalty),
   including nonnegativity, zero-on-feasibility, and boundary vanishing at singular PSD matrices.
4. **NOM total loss, multi-start selection, and training dataset**: `nomLoss`
   (`\eqref{eq:NOMLoss}`), `nomMultiStartMinLoss`, `exists_nomMultiStart_attains_min`, and
   `nomTrainingDataset`.

## Main declarations

* `symmTriSize`, `symmTriIdx`, `symmTriIdx_val_lt`, `symmTriIdx_inj`, `symmMatrixOfVec`,
  `isSymm_symmMatrixOfVec`, `vecOfSymmMatrix`, `symmMatrixEquiv`.
* `nomControlInput`, `nomControlInput_one_zero`, `nomLyapunovInput`, `isSymm_nomLyapunovInput`,
  `nomLyapunovInput_ones_zero`, `l2OpNorm_nomLyapunovInput_sub_le`.
* `nomConstraintDeltaV`, `nomConstraintDeltaV_eq_c_mul_relu`, `nomConstraintDeltaV_nonneg`,
  `nomConstraintDeltaV_eq_zero_iff`, `symmPartMinEigenvalue`,
  `symmPartMinEigenvalue_eq_of_isSymm`, `nomConstraintPosDef`, `nomConstraintPosDef_nonneg`,
  `nomConstraintPosDef_eq_zero_of_posDef`, `nomConstraintPosDef_singular_psd_zero`.
* `nomLoss`, `nomLoss_ge_oneStepCost`, `nomLoss_eq_oneStepCost_of_feasible`,
  `nomMultiStartMinLoss`, `exists_nomMultiStart_attains_min`, `nomTrainingDataset`.

## Source correspondence

* `paper.tex`:
  - Section 3 (`\label{sec:NOM}`, lines 323–347): `symmTriSize`, `symmTriIdx`,
    `symmMatrixOfVec`, `symmMatrixEquiv`, `nomControlInput`, `nomLyapunovInput`.
  - Section 3 (lines 363–383): `nomConstraintDeltaV`, `symmPartMinEigenvalue`,
    `nomConstraintPosDef`.
  - Section 3 (`\eqref{eq:NOMLoss}`, lines 400–402): `nomLoss`.
  - Section 3 (`\eqref{eq:RandomnessWeights}`, lines 453–475): `l2OpNorm_nomLyapunovInput_sub_le`,
    `nomMultiStartMinLoss`, `exists_nomMultiStart_attains_min`.
  - Section 4 (`Collecting Data`, lines 492–496): `nomTrainingDataset`.

## Formalization notes

* On the boundary of the positive-definite cone (`P.PosSemidef` with `¬ P.PosDef`, such as
  `Matrix.diagonal ![1, 0]`), `λ_min(P) = 0` so `nomConstraintPosDef c P = 0` despite `¬ P.PosDef`
  (`nomConstraintPosDef_singular_psd_zero`, `Papers/arxiv_2501_17333/Errata.lean`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_17333

/-! ### Symmetric Upper-Triangular Parameterization -/

section SymmetricParameterization

/-- Number of independent upper-triangular entries `n * (n + 1) / 2` of an `n × n` symmetric
matrix. -/
@[expose] def symmTriSize (n : ℕ) : ℕ :=
  n * (n + 1) / 2

/-- Definitional unfolding of `symmTriSize`. -/
theorem symmTriSize_def (n : ℕ) : symmTriSize n = n * (n + 1) / 2 := rfl

/-- `symmTriSize 0 = 0`. -/
@[simp]
theorem symmTriSize_zero : symmTriSize 0 = 0 := rfl

/-- Row-peeling recurrence `symmTriSize (n + 1) = (n + 1) + symmTriSize n`. -/
theorem symmTriSize_succ (n : ℕ) : symmTriSize (n + 1) = (n + 1) + symmTriSize n := by
  simp only [symmTriSize_def]
  have h1 : (n + 1) * (n + 2) = 2 * (n + 1) + n * (n + 1) := by ring
  rw [h1, Nat.mul_add_div (by omega)]

private theorem symmTriSize_mono {a b : ℕ} (hab : a ≤ b) : symmTriSize a ≤ symmTriSize b := by
  simp only [symmTriSize_def]
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))

private def symmTriRaw (n i j : ℕ) : ℕ :=
  symmTriSize n - symmTriSize (n - i) + (j - i)

private theorem symmTriRaw_zero (n j : ℕ) : symmTriRaw (n + 1) 0 j = j := by
  simp [symmTriRaw]

private theorem symmTriRaw_succ {n i j : ℕ} (hi : i < n) :
    symmTriRaw (n + 1) (i + 1) (j + 1) = (n + 1) + symmTriRaw n i j := by
  have hle : symmTriSize (n - i) ≤ symmTriSize n := symmTriSize_mono (Nat.sub_le n i)
  have hsub : n + 1 - (i + 1) = n - i := by omega
  have hji : j + 1 - (i + 1) = j - i := by omega
  simp only [symmTriRaw, symmTriSize_succ, hsub, hji]
  omega

private theorem symmTriRaw_lt {n i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    symmTriRaw n i j < symmTriSize n := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [symmTriRaw_zero, symmTriSize_succ]
      omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [symmTriRaw_succ (by omega), symmTriSize_succ]
        have hlt := ih (i := i') (j := j') (by omega) (by omega)
        omega

private def symmTriPair : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | n + 1, k =>
    if k < n + 1 then (0, k)
    else
      let p := symmTriPair n (k - (n + 1))
      (p.1 + 1, p.2 + 1)

private theorem symmTriPair_spec :
    ∀ (n k : ℕ), k < symmTriSize n →
      (symmTriPair n k).1 ≤ (symmTriPair n k).2 ∧
        (symmTriPair n k).2 < n ∧
        symmTriRaw n (symmTriPair n k).1 (symmTriPair n k).2 = k
  | 0, k, hk => by
    simp at hk
  | n + 1, k, hk => by
    simp only [symmTriPair]
    split_ifs with hlt
    · exact ⟨Nat.zero_le k, hlt, symmTriRaw_zero n k⟩
    · rw [symmTriSize_succ] at hk
      obtain ⟨h1, h2, h3⟩ := symmTriPair_spec n (k - (n + 1)) (by omega)
      refine ⟨by dsimp; omega, by dsimp; omega, ?_⟩
      dsimp
      rw [symmTriRaw_succ (by omega), h3]
      omega

private theorem symmTriPair_symmTriRaw :
    ∀ {n i j : ℕ}, i ≤ j → j < n → symmTriPair n (symmTriRaw n i j) = (i, j)
  | 0, _, _, _, hj => by omega
  | n + 1, 0, j, _, hj => by
    rw [symmTriRaw_zero]
    simp [symmTriPair, hj]
  | n + 1, i + 1, 0, hij, _ => by omega
  | n + 1, i + 1, j + 1, hij, hj => by
    rw [symmTriRaw_succ (by omega)]
    have hnot : ¬ ((n + 1) + symmTriRaw n i j < n + 1) := by omega
    simp only [symmTriPair, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [symmTriPair_symmTriRaw (by omega) (by omega)]

/-- Row-by-row upper-triangular linear index in `Fin (n * (n + 1) / 2)` for `i ≤ j` in `Fin n`:
`n * (n + 1) / 2 - (n - i) * (n - i + 1) / 2 + (j - i)`. -/
def symmTriIdx {n : ℕ} (i j : Fin n) (hij : i ≤ j) : Fin (symmTriSize n) :=
  ⟨symmTriRaw n i.1 j.1, symmTriRaw_lt hij j.2⟩

/-- Definitional formula for `(symmTriIdx i j hij).1`. -/
theorem symmTriIdx_val_def {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    (symmTriIdx i j hij).1 =
      n * (n + 1) / 2 - (n - i.1) * (n - i.1 + 1) / 2 + (j.1 - i.1) := by
  unfold symmTriIdx symmTriRaw symmTriSize
  rfl

/-- Strict upper bound `(symmTriIdx i j hij).1 < symmTriSize n`. -/
theorem symmTriIdx_val_lt {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    (symmTriIdx i j hij).1 < symmTriSize n :=
  (symmTriIdx i j hij).2

/-- Injectivity of `symmTriIdx` on upper-triangular pairs `i ≤ j`. -/
theorem symmTriIdx_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
    (heq : symmTriIdx i₁ j₁ h₁ = symmTriIdx i₂ j₂ h₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  unfold symmTriIdx at heq
  have hval : symmTriRaw n i₁.1 j₁.1 = symmTriRaw n i₂.1 j₂.1 := congrArg Fin.val heq
  have hp := congrArg (symmTriPair n) hval
  rw [symmTriPair_symmTriRaw h₁ j₁.2, symmTriPair_symmTriRaw h₂ j₂.2] at hp
  exact ⟨Fin.ext (congrArg Prod.fst hp), Fin.ext (congrArg Prod.snd hp)⟩

/-- Construct an `n × n` symmetric matrix from a vector of `n * (n + 1) / 2` upper-triangular
entries. -/
def symmMatrixOfVec {n : ℕ} (v : Fin (symmTriSize n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (symmTriIdx (min i j) (max i j) min_le_max)

/-- Definitional unfolding of `symmMatrixOfVec`. -/
theorem symmMatrixOfVec_def {n : ℕ} (v : Fin (symmTriSize n) → ℝ) :
    symmMatrixOfVec v = Matrix.of fun i j ↦ v (symmTriIdx (min i j) (max i j) min_le_max) := by
  unfold symmMatrixOfVec
  rfl

/-- Entrywise evaluation of `symmMatrixOfVec`. -/
@[simp]
theorem symmMatrixOfVec_apply {n : ℕ} (v : Fin (symmTriSize n) → ℝ) (i j : Fin n) :
    symmMatrixOfVec v i j = v (symmTriIdx (min i j) (max i j) min_le_max) := by
  unfold symmMatrixOfVec
  rfl

/-- Every matrix constructed via `symmMatrixOfVec` is symmetric. -/
theorem isSymm_symmMatrixOfVec {n : ℕ} (v : Fin (symmTriSize n) → ℝ) :
    (symmMatrixOfVec v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmMatrixOfVec_apply, min_comm, max_comm]

/-- Extract the upper-triangular parameter vector of length `n * (n + 1) / 2` from an `n × n`
matrix. -/
def vecOfSymmMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Fin (symmTriSize n) → ℝ :=
  fun k ↦
    let p := symmTriPair n k.1
    have hp := symmTriPair_spec n k.1 k.2
    P ⟨p.1, Nat.lt_of_le_of_lt hp.1 hp.2.1⟩ ⟨p.2, hp.2.1⟩

/-- Evaluation of `vecOfSymmMatrix` at upper-triangular index `symmTriIdx i j hij` (`i ≤ j`). -/
@[simp]
theorem vecOfSymmMatrix_symmTriIdx {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (hij : i ≤ j) :
    vecOfSymmMatrix P (symmTriIdx i j hij) = P i j := by
  unfold vecOfSymmMatrix symmTriIdx
  dsimp only
  have hp : symmTriPair n (symmTriRaw n i.1 j.1) = (i.1, j.1) := symmTriPair_symmTriRaw hij j.2
  have h1 : (symmTriPair n (symmTriRaw n i.1 j.1)).1 = i.1 := congrArg Prod.fst hp
  have h2 : (symmTriPair n (symmTriRaw n i.1 j.1)).2 = j.1 := congrArg Prod.snd hp
  congr 1 <;> exact Fin.ext (by assumption)

/-- `vecOfSymmMatrix` is a left inverse to `symmMatrixOfVec`. -/
@[simp]
theorem vecOfSymmMatrix_symmMatrixOfVec {n : ℕ} (v : Fin (symmTriSize n) → ℝ) :
    vecOfSymmMatrix (symmMatrixOfVec v) = v := by
  funext k
  unfold vecOfSymmMatrix
  rw [symmMatrixOfVec_apply]
  have hp := symmTriPair_spec n k.1 k.2
  set p := symmTriPair n k.1
  let i : Fin n := ⟨p.1, Nat.lt_of_le_of_lt hp.1 hp.2.1⟩
  let j : Fin n := ⟨p.2, hp.2.1⟩
  have hij : i ≤ j := hp.1
  have hidx : symmTriIdx (min i j) (max i j) min_le_max = k := by
    apply Fin.ext
    simp only [min_eq_left hij, max_eq_right hij, symmTriIdx, symmTriRaw]
    exact hp.2.2
  rw [hidx]

/-- `symmMatrixOfVec` is a left inverse to `vecOfSymmMatrix` on symmetric matrices. -/
theorem symmMatrixOfVec_vecOfSymmMatrix {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) : symmMatrixOfVec (vecOfSymmMatrix P) = P := by
  ext i j
  rw [symmMatrixOfVec_apply, vecOfSymmMatrix_symmTriIdx]
  by_cases hij : i ≤ j
  · simp [min_eq_left hij, max_eq_right hij]
  · have hji : j ≤ i := le_of_not_ge hij
    simp only [min_eq_right hji, max_eq_left hji]
    exact hP.apply i j

/-- Equivalence between `n * (n + 1) / 2` real parameters and `n × n` real symmetric matrices. -/
def symmMatrixEquiv (n : ℕ) :
    (Fin (symmTriSize n) → ℝ) ≃ {P : Matrix (Fin n) (Fin n) ℝ // P.IsSymm} where
  toFun v := ⟨symmMatrixOfVec v, isSymm_symmMatrixOfVec v⟩
  invFun P := vecOfSymmMatrix P.1
  left_inv := vecOfSymmMatrix_symmMatrixOfVec
  right_inv P := Subtype.ext (symmMatrixOfVec_vecOfSymmMatrix P.2)

/-- Forward action of `symmMatrixEquiv` coerced to `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp]
theorem symmMatrixEquiv_coe_apply {n : ℕ} (v : Fin (symmTriSize n) → ℝ) :
    (symmMatrixEquiv n v : Matrix (Fin n) (Fin n) ℝ) = symmMatrixOfVec v := by
  unfold symmMatrixEquiv
  rfl

/-- Inverse action of `symmMatrixEquiv`. -/
@[simp]
theorem symmMatrixEquiv_symm_apply {n : ℕ} (P : {P : Matrix (Fin n) (Fin n) ℝ // P.IsSymm}) :
    (symmMatrixEquiv n).symm P = vecOfSymmMatrix P.1 := by
  unfold symmMatrixEquiv
  rfl

end SymmetricParameterization

/-! ### NOM Affine Input Layers and Random Perturbation Bounds -/

section NomInputLayers

/-- Affine control input layer `u = Ω_u ⊙ uHat + B_u` mapping a starting control vector `uHat` to
`EuclideanSpace ℝ (Fin q)`. -/
noncomputable def nomControlInput {q : ℕ} (uHat ωu βu : Fin q → ℝ) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun i ↦ ωu i * uHat i + βu i)

/-- Definitional unfolding of `nomControlInput`. -/
theorem nomControlInput_def {q : ℕ} (uHat ωu βu : Fin q → ℝ) :
    nomControlInput uHat ωu βu = WithLp.toLp 2 (fun i ↦ ωu i * uHat i + βu i) := by
  unfold nomControlInput
  rfl

/-- Coordinate evaluation of `nomControlInput`. -/
@[simp]
theorem nomControlInput_apply {q : ℕ} (uHat ωu βu : Fin q → ℝ) (i : Fin q) :
    nomControlInput uHat ωu βu i = ωu i * uHat i + βu i := by
  unfold nomControlInput
  rfl

/-- Unit weights `ωu = 1` and zero biases `βu = 0` recover the starting control vector `uHat`. -/
@[simp]
theorem nomControlInput_one_zero {q : ℕ} (uHat : Fin q → ℝ) :
    nomControlInput uHat 1 0 = WithLp.toLp 2 uHat := by
  ext i
  simp

/-- Coordinatewise perturbation bound on `nomControlInput` under `\eqref{eq:RandomnessWeights}`
(`|ωu i - 1| ≤ η`, `|βu i| ≤ η`). -/
theorem abs_nomControlInput_sub_apply_le {q : ℕ} {uHat ωu βu : Fin q → ℝ} {η : ℝ}
    (hω : ∀ i, |ωu i - 1| ≤ η) (hβ : ∀ i, |βu i| ≤ η) (i : Fin q) :
    |nomControlInput uHat ωu βu i - uHat i| ≤ η * |uHat i| + η := by
  have hdecomp : nomControlInput uHat ωu βu i - uHat i = (ωu i - 1) * uHat i + βu i := by
    simp only [nomControlInput_apply]
    ring
  rw [hdecomp]
  calc |(ωu i - 1) * uHat i + βu i|
      ≤ |(ωu i - 1) * uHat i| + |βu i| := abs_add_le _ _
    _ = |ωu i - 1| * |uHat i| + |βu i| := by rw [abs_mul]
    _ ≤ η * |uHat i| + η :=
        add_le_add (mul_le_mul_of_nonneg_right (hω i) (abs_nonneg _)) (hβ i)

/-- Affine Lyapunov-matrix input layer `P = Ω_P ⊙ PHat + B_P` using canonical Hadamard product
`Matrix.hadamard`. -/
def nomLyapunovInput {n : ℕ} (PHat ΩP BP : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.hadamard ΩP PHat + BP

/-- Definitional unfolding of `nomLyapunovInput`. -/
theorem nomLyapunovInput_def {n : ℕ} (PHat ΩP BP : Matrix (Fin n) (Fin n) ℝ) :
    nomLyapunovInput PHat ΩP BP = Matrix.hadamard ΩP PHat + BP := by
  unfold nomLyapunovInput
  rfl

/-- Entrywise evaluation of `nomLyapunovInput`. -/
@[simp]
theorem nomLyapunovInput_apply {n : ℕ} (PHat ΩP BP : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    nomLyapunovInput PHat ΩP BP i j = ΩP i j * PHat i j + BP i j := by
  unfold nomLyapunovInput
  rfl

/-- Symmetry preservation of `nomLyapunovInput` when `PHat`, `ΩP`, and `BP` are symmetric. -/
theorem isSymm_nomLyapunovInput {n : ℕ} {PHat ΩP BP : Matrix (Fin n) (Fin n) ℝ}
    (hP : PHat.IsSymm) (hΩ : ΩP.IsSymm) (hB : BP.IsSymm) :
    (nomLyapunovInput PHat ΩP BP).IsSymm := by
  rw [nomLyapunovInput_def]
  refine Matrix.IsSymm.add ?_ hB
  rw [← Matrix.isHermitian_iff_isSymm] at hP hΩ ⊢
  exact hΩ.hadamard hP

/-- All-ones weights `Matrix.of 1` and zero bias `0` recover `PHat`. -/
@[simp]
theorem nomLyapunovInput_ones_zero {n : ℕ} (PHat : Matrix (Fin n) (Fin n) ℝ) :
    nomLyapunovInput PHat (Matrix.of 1) 0 = PHat := by
  rw [nomLyapunovInput_def, Matrix.of_one_hadamard, add_zero]

/-- Entrywise perturbation bound on `nomLyapunovInput PHat ΩP BP - PHat` under
`\eqref{eq:RandomnessWeights}` (`|ΩP i j - 1| ≤ η`, `|BP i j| ≤ η`). -/
theorem abs_nomLyapunovInput_sub_apply_le {n : ℕ} {PHat ΩP BP : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (hΩ : ∀ i j, |ΩP i j - 1| ≤ η) (hB : ∀ i j, |BP i j| ≤ η) (i j : Fin n) :
    |nomLyapunovInput PHat ΩP BP i j - PHat i j| ≤ η * |PHat i j| + η := by
  have hdecomp : nomLyapunovInput PHat ΩP BP i j - PHat i j =
      (ΩP i j - 1) * PHat i j + BP i j := by
    simp only [nomLyapunovInput_apply]
    ring
  rw [hdecomp]
  calc |(ΩP i j - 1) * PHat i j + BP i j|
      ≤ |(ΩP i j - 1) * PHat i j| + |BP i j| := abs_add_le _ _
    _ = |ΩP i j - 1| * |PHat i j| + |BP i j| := by rw [abs_mul]
    _ ≤ η * |PHat i j| + η :=
        add_le_add (mul_le_mul_of_nonneg_right (hΩ i j) (abs_nonneg _)) (hB i j)

private theorem abs_entry_le_l2OpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ ‖A‖ := by
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
  have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
  have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
  have hinner : ⟪ei, A.toEuclideanLin ej⟫_ℝ = A i j := by
    simp [ei, ej, Matrix.toEuclideanLin, PiLp.inner_apply, Matrix.toLpLin_apply]
  calc |A i j| = |⟪ei, A.toEuclideanLin ej⟫_ℝ| := by rw [hinner]
    _ ≤ ‖ei‖ * ‖A.toEuclideanLin ej‖ := abs_real_inner_le_norm ei _
    _ ≤ ‖ei‖ * (‖A‖ * ‖ej‖) :=
        mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le A ej) (norm_nonneg ei)
    _ = ‖A‖ := by rw [hei, hej]; ring

/-- Euclidean `ℓ₂` operator-norm perturbation bound for `nomLyapunovInput` when
`|ΩP i j - 1| ≤ η` and `|BP i j| ≤ η`:
`‖nomLyapunovInput PHat ΩP BP - PHat‖ ≤ n * (η * ‖PHat‖ + η)`. -/
theorem l2OpNorm_nomLyapunovInput_sub_le {n : ℕ} {PHat ΩP BP : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hΩ : ∀ i j, |ΩP i j - 1| ≤ η) (hB : ∀ i j, |BP i j| ≤ η) :
    ‖nomLyapunovInput PHat ΩP BP - PHat‖ ≤ (n : ℝ) * (η * ‖PHat‖ + η) := by
  have hnonneg : 0 ≤ η * ‖PHat‖ + η := add_nonneg (mul_nonneg hη (norm_nonneg PHat)) hη
  have hentry : ∀ i j : Fin n, ‖(nomLyapunovInput PHat ΩP BP - PHat) i j‖ ≤ η * ‖PHat‖ + η := by
    intro i j
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    exact (abs_nomLyapunovInput_sub_apply_le hΩ hB i j).trans
      (add_le_add (mul_le_mul_of_nonneg_left (abs_entry_le_l2OpNorm PHat i j) hη) le_rfl)
  simpa only [Fintype.card_fin] using Matrix.l2_opNorm_le_card_mul_of_entry_le hnonneg hentry

end NomInputLayers

/-! ### NOM ReLU Constraint Neurons -/

section NomConstraintNeurons

/-- First NOM constraint neuron `G₁` penalizing violation of the contractive Lyapunov decrease
`ΔV + θ * ‖x - xBar‖ ≤ 0`, where
`ΔV = lyapunovV (oneStepState f g x u) xBar P - lyapunovV x xBar P`. -/
noncomputable def nomConstraintDeltaV {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let dV := lyapunovV (oneStepState f g x u) xBar P - lyapunovV x xBar P
  if dV + θ * ‖x - xBar‖ ≤ 0 then 0 else c * (dV + θ * ‖x - xBar‖)

/-- Definitional unfolding of `nomConstraintDeltaV`. -/
theorem nomConstraintDeltaV_def {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) :
    nomConstraintDeltaV f g c θ x xBar u P =
      let dV := lyapunovV (oneStepState f g x u) xBar P - lyapunovV x xBar P
      if dV + θ * ‖x - xBar‖ ≤ 0 then 0 else c * (dV + θ * ‖x - xBar‖) := by
  unfold nomConstraintDeltaV
  rfl

/-- ReLU representation of `nomConstraintDeltaV`:
`G₁ = c * max 0 (ΔV + θ * ‖x - xBar‖)`. -/
theorem nomConstraintDeltaV_eq_c_mul_relu {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) :
    nomConstraintDeltaV f g c θ x xBar u P =
      c * max 0
        ((lyapunovV (oneStepState f g x u) xBar P - lyapunovV x xBar P) + θ * ‖x - xBar‖) := by
  rw [nomConstraintDeltaV_def]
  dsimp only
  split_ifs with hle
  · rw [max_eq_left hle, mul_zero]
  · rw [max_eq_right (le_of_not_ge hle)]

/-- Nonnegativity of `nomConstraintDeltaV` for `0 ≤ c`. -/
theorem nomConstraintDeltaV_nonneg {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ nomConstraintDeltaV f g c θ x xBar u P := by
  rw [nomConstraintDeltaV_eq_c_mul_relu]
  exact mul_nonneg hc (le_max_left 0 _)

/-- Exact zero characterization of `nomConstraintDeltaV` when `0 < c`:
`G₁ = 0 ↔ ΔV ≤ -θ * ‖x - xBar‖`. -/
theorem nomConstraintDeltaV_eq_zero_iff {n q : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    {c : ℝ} (hc : 0 < c) (θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) :
    nomConstraintDeltaV f g c θ x xBar u P = 0 ↔
      lyapunovV (oneStepState f g x u) xBar P - lyapunovV x xBar P ≤ -θ * ‖x - xBar‖ := by
  rw [nomConstraintDeltaV_def]
  dsimp only
  split_ifs with hle
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩
  · constructor
    · intro hmul
      rcases mul_eq_zero.mp hmul with rfl | hzero
      · exact (lt_irrefl 0 hc).elim
      · exact absurd (le_of_eq hzero) hle
    · intro hcond
      exact absurd (by linarith) hle

private theorem isHermitian_symmPart {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (P + Pᵀ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact (Matrix.isSymm_add_transpose_self P).smul (1 / 2 : ℝ)

/-- Minimum eigenvalue of the symmetric part `(1 / 2 : ℝ) • (P + Pᵀ)` of a real `n × n` matrix `P`
(`n > 0`). -/
noncomputable def symmPartMinEigenvalue {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (isHermitian_symmPart P).minEigenvalue

/-- Definitional unfolding of `symmPartMinEigenvalue`. -/
theorem symmPartMinEigenvalue_def {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ) :
    symmPartMinEigenvalue P =
      (Matrix.isHermitian_iff_isSymm.mpr
        ((Matrix.isSymm_add_transpose_self P).smul (1 / 2 : ℝ))).minEigenvalue := by
  unfold symmPartMinEigenvalue
  rfl

/-- When `P` is symmetric, `symmPartMinEigenvalue P` coincides with `hP.minEigenvalue`. -/
theorem symmPartMinEigenvalue_eq_of_isSymm {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) :
    symmPartMinEigenvalue P = (Matrix.isHermitian_iff_isSymm.mpr hP).minEigenvalue := by
  have heq : (1 / 2 : ℝ) • (P + Pᵀ) = P := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
      hP.apply i j]
    ring
  unfold symmPartMinEigenvalue
  exact Matrix.IsHermitian.minEigenvalue_congr heq (isHermitian_symmPart P)
    (Matrix.isHermitian_iff_isSymm.mpr hP)

/-- Second NOM constraint neuron `G₂` penalizing non-positive-definiteness of `P`:
`0` if `P.PosDef`, and `c * |symmPartMinEigenvalue P|` otherwise. -/
noncomputable def nomConstraintPosDef {n : ℕ} [NeZero n] (c : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : ℝ := by
  classical
  exact if P.PosDef then 0 else c * |symmPartMinEigenvalue P|

/-- Definitional unfolding of `nomConstraintPosDef`. -/
theorem nomConstraintPosDef_def {n : ℕ} [NeZero n] (c : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    nomConstraintPosDef c P =
      by classical exact if P.PosDef then 0 else c * |symmPartMinEigenvalue P| := by
  unfold nomConstraintPosDef
  rfl

/-- Nonnegativity of `nomConstraintPosDef` for `0 ≤ c`. -/
theorem nomConstraintPosDef_nonneg {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 ≤ c)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ nomConstraintPosDef c P := by
  classical
  rw [nomConstraintPosDef_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hc (abs_nonneg _)

/-- `nomConstraintPosDef` vanishes whenever `P` is positive definite. -/
@[simp]
theorem nomConstraintPosDef_eq_zero_of_posDef {n : ℕ} [NeZero n] (c : ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    nomConstraintPosDef c P = 0 := by
  classical
  rw [nomConstraintPosDef_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hP hnot

/-- Boundary vanishing of `G₂`: on the singular positive-semidefinite matrix
`Matrix.diagonal ![1, 0]`, `¬ P.PosDef` and `P.PosSemidef` hold, yet
`nomConstraintPosDef c P = 0`. -/
theorem nomConstraintPosDef_singular_psd_zero (c : ℝ) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    ¬ P.PosDef ∧ P.PosSemidef ∧ nomConstraintPosDef c P = 0 := by
  classical
  intro P
  have hnot : ¬ P.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro hall
    have h1 := hall 1
    norm_num at h1
  have hpsd : P.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hsymm : P.IsSymm := Matrix.isSymm_diagonal _
  have hmin_eq :
      symmPartMinEigenvalue P = (Matrix.isHermitian_iff_isSymm.mpr hsymm).minEigenvalue :=
    symmPartMinEigenvalue_eq_of_isSymm hsymm
  have hmin_ge : 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hsymm).minEigenvalue :=
    (Matrix.isHermitian_iff_isSymm.mpr hsymm).posSemidef_iff_minEigenvalue_nonneg.mp hpsd
  have hmin_le : (Matrix.isHermitian_iff_isSymm.mpr hsymm).minEigenvalue ≤ 0 := by
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
    have hquad :=
      (Matrix.isHermitian_iff_isSymm.mpr hsymm).minEigenvalue_mul_norm_sq_le_re_inner e1
    have hzero : ⟪e1, P.toEuclideanLin e1⟫_ℝ = 0 := by
      simp [P, e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [RCLike.re_to_real, he1, one_pow, mul_one, hzero] at hquad
    exact hquad
  have hmin_zero : symmPartMinEigenvalue P = 0 := hmin_eq.trans (le_antisymm hmin_le hmin_ge)
  refine ⟨hnot, hpsd, ?_⟩
  rw [nomConstraintPosDef_def, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hnot, hmin_zero,
    abs_zero, mul_zero]

end NomConstraintNeurons

/-! ### NOM Total Loss, Multi-Start Selection, and Training Dataset -/

section NomLossAndDataset

/-- Total NOM loss function `\eqref{eq:NOMLoss}`:
`L_NOM(u, P) = J(x, r, u, P) + G₁ + G₂`. -/
noncomputable def nomLoss {n q : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  oneStepCost f g Qx Qu x xBar uBar u P +
    nomConstraintDeltaV f g c θ x xBar u P +
    nomConstraintPosDef c P

/-- Definitional unfolding of `nomLoss`. -/
theorem nomLoss_def {n q : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ) :
    nomLoss f g Qx Qu c θ x xBar uBar u P =
      oneStepCost f g Qx Qu x xBar uBar u P +
        nomConstraintDeltaV f g c θ x xBar u P +
        nomConstraintPosDef c P := by
  unfold nomLoss
  rfl

/-- Nonnegativity of `nomLoss` for `0 ≤ c`. -/
theorem nomLoss_nonneg {n q : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin q)) (u : EuclideanSpace ℝ (Fin q))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ nomLoss f g Qx Qu c θ x xBar uBar u P := by
  rw [nomLoss_def]
  exact add_nonneg
    (add_nonneg (oneStepCost_nonneg f g Qx Qu x xBar uBar u P)
      (nomConstraintDeltaV_nonneg f g hc θ x xBar u P))
    (nomConstraintPosDef_nonneg hc P)

/-- Lower bound `J(x, r, u, P) ≤ L_NOM(u, P)` for `0 ≤ c`. -/
theorem nomLoss_ge_oneStepCost {n q : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin q)) (u : EuclideanSpace ℝ (Fin q))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    oneStepCost f g Qx Qu x xBar uBar u P ≤ nomLoss f g Qx Qu c θ x xBar uBar u P := by
  rw [nomLoss_def]
  linarith [nomConstraintDeltaV_nonneg f g hc θ x xBar u P, nomConstraintPosDef_nonneg hc P]

/-- Exact recovery `L_NOM(u, P) = J(x, r, u, P)` whenever `(u, P)` is feasible for
`\eqref{eq:Constraint2}` and `\eqref{eq:Constraint3}`. -/
theorem nomLoss_eq_oneStepCost_of_feasible {n q : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin q)) (P : Matrix (Fin n) (Fin n) ℝ)
    (hfeas : IsOneStepFeasible f g θ x xBar u P) :
    nomLoss f g Qx Qu c θ x xBar uBar u P = oneStepCost f g Qx Qu x xBar uBar u P := by
  rw [nomLoss_def, nomConstraintPosDef_eq_zero_of_posDef c hfeas.1, nomConstraintDeltaV_def]
  dsimp only
  have hle :
      (lyapunovV (oneStepState f g x u) xBar P - lyapunovV x xBar P) + θ * ‖x - xBar‖ ≤ 0 := by
    linarith [hfeas.2]
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot, add_zero, add_zero]

/-- Minimum NOM loss over `S` starting-point candidates `(uCand j, PCand j)` (`j : Fin S`). -/
noncomputable def nomMultiStartMinLoss {n q S : ℕ} [NeZero n] [NeZero S]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (uCand : Fin S → EuclideanSpace ℝ (Fin q))
    (PCand : Fin S → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun j : Fin S ↦ nomLoss f g Qx Qu c θ x xBar uBar (uCand j) (PCand j))

/-- Definitional unfolding of `nomMultiStartMinLoss`. -/
theorem nomMultiStartMinLoss_def {n q S : ℕ} [NeZero n] [NeZero S]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (uCand : Fin S → EuclideanSpace ℝ (Fin q))
    (PCand : Fin S → Matrix (Fin n) (Fin n) ℝ) :
    nomMultiStartMinLoss f g Qx Qu c θ x xBar uBar uCand PCand =
      Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin S ↦ nomLoss f g Qx Qu c θ x xBar uBar (uCand j) (PCand j)) := by
  unfold nomMultiStartMinLoss
  rfl

/-- `nomMultiStartMinLoss` is at most the loss at every starting point `j : Fin S`. -/
theorem nomMultiStartMinLoss_le {n q S : ℕ} [NeZero n] [NeZero S]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (uCand : Fin S → EuclideanSpace ℝ (Fin q))
    (PCand : Fin S → Matrix (Fin n) (Fin n) ℝ) (j : Fin S) :
    nomMultiStartMinLoss f g Qx Qu c θ x xBar uBar uCand PCand ≤
      nomLoss f g Qx Qu c θ x xBar uBar (uCand j) (PCand j) := by
  rw [nomMultiStartMinLoss_def]
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- Existence of a starting point `j : Fin S` achieving `nomMultiStartMinLoss`. -/
theorem exists_nomMultiStart_attains_min {n q S : ℕ} [NeZero n] [NeZero S]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin q) ℝ)
    (Qx : Matrix (Fin n) (Fin n) ℝ) (Qu : Matrix (Fin q) (Fin q) ℝ)
    (c θ : ℝ) (x xBar : EuclideanSpace ℝ (Fin n)) (uBar : EuclideanSpace ℝ (Fin q))
    (uCand : Fin S → EuclideanSpace ℝ (Fin q))
    (PCand : Fin S → Matrix (Fin n) (Fin n) ℝ) :
    ∃ j : Fin S,
      nomLoss f g Qx Qu c θ x xBar uBar (uCand j) (PCand j) =
        nomMultiStartMinLoss f g Qx Qu c θ x xBar uBar uCand PCand := by
  rw [nomMultiStartMinLoss_def]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin S ↦ nomLoss f g Qx Qu c θ x xBar uBar (uCand j) (PCand j))
  exact ⟨j, hj.symm⟩

/-- Grid-based NOM training dataset mapping `Fin Nx × Fin Nr` grid indices `(i, j)` to training
tuples `(x^i, r^j, u^i, P^i)`. -/
def nomTrainingDataset {n q m Nx Nr : ℕ}
    (xGrid : Fin Nx → EuclideanSpace ℝ (Fin n))
    (rGrid : Fin Nr → EuclideanSpace ℝ (Fin m))
    (nomSolve : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin q) × Matrix (Fin n) (Fin n) ℝ)
    (p : Fin Nx × Fin Nr) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin q) × Matrix (Fin n) (Fin n) ℝ :=
  let sol := nomSolve (xGrid p.1) (rGrid p.2)
  (xGrid p.1, rGrid p.2, sol.1, sol.2)

/-- Definitional unfolding of `nomTrainingDataset`. -/
theorem nomTrainingDataset_def {n q m Nx Nr : ℕ}
    (xGrid : Fin Nx → EuclideanSpace ℝ (Fin n))
    (rGrid : Fin Nr → EuclideanSpace ℝ (Fin m))
    (nomSolve : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin q) × Matrix (Fin n) (Fin n) ℝ)
    (p : Fin Nx × Fin Nr) :
    nomTrainingDataset xGrid rGrid nomSolve p =
      let sol := nomSolve (xGrid p.1) (rGrid p.2)
      (xGrid p.1, rGrid p.2, sol.1, sol.2) := by
  unfold nomTrainingDataset
  rfl

/-- Evaluation of `nomTrainingDataset` on a grid pair `(i, j)`. -/
@[simp]
theorem nomTrainingDataset_apply {n q m Nx Nr : ℕ}
    (xGrid : Fin Nx → EuclideanSpace ℝ (Fin n))
    (rGrid : Fin Nr → EuclideanSpace ℝ (Fin m))
    (nomSolve : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin q) × Matrix (Fin n) (Fin n) ℝ)
    (i : Fin Nx) (j : Fin Nr) :
    nomTrainingDataset xGrid rGrid nomSolve (i, j) =
      (xGrid i, rGrid j, (nomSolve (xGrid i) (rGrid j)).1,
        (nomSolve (xGrid i) (rGrid j)).2) := by
  unfold nomTrainingDataset
  rfl

/-- Injectivity of `nomTrainingDataset` when the state and reference grids are injective. -/
theorem nomTrainingDataset_injective {n q m Nx Nr : ℕ}
    {xGrid : Fin Nx → EuclideanSpace ℝ (Fin n)}
    {rGrid : Fin Nr → EuclideanSpace ℝ (Fin m)}
    (hx : Function.Injective xGrid) (hr : Function.Injective rGrid)
    (nomSolve : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin q) × Matrix (Fin n) (Fin n) ℝ) :
    Function.Injective (nomTrainingDataset xGrid rGrid nomSolve) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [nomTrainingDataset_apply, Prod.mk.injEq] at h
  exact Prod.ext (hx h.1) (hr h.2.1)

/-- The image of the `Fin Nx × Fin Nr` grid under `nomTrainingDataset` has cardinality at most
`Nx * Nr`. -/
theorem card_image_nomTrainingDataset_le {n q m Nx Nr : ℕ}
    (xGrid : Fin Nx → EuclideanSpace ℝ (Fin n))
    (rGrid : Fin Nr → EuclideanSpace ℝ (Fin m))
    (nomSolve : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin q) × Matrix (Fin n) (Fin n) ℝ) :
    by classical
      exact (Finset.univ.image (nomTrainingDataset xGrid rGrid nomSolve)).card ≤ Nx * Nr := by
  classical
  calc (Finset.univ.image (nomTrainingDataset xGrid rGrid nomSolve)).card
      ≤ (Finset.univ : Finset (Fin Nx × Fin Nr)).card := Finset.card_image_le
    _ = Nx * Nr := by simp

/-- When `xGrid` and `rGrid` are injective, the image of `Fin Nx × Fin Nr` under
`nomTrainingDataset` contains exactly `Nx * Nr` distinct training tuples. -/
theorem card_image_nomTrainingDataset_eq {n q m Nx Nr : ℕ}
    {xGrid : Fin Nx → EuclideanSpace ℝ (Fin n)}
    {rGrid : Fin Nr → EuclideanSpace ℝ (Fin m)}
    (hx : Function.Injective xGrid) (hr : Function.Injective rGrid)
    (nomSolve : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin q) × Matrix (Fin n) (Fin n) ℝ) :
    by classical
      exact (Finset.univ.image (nomTrainingDataset xGrid rGrid nomSolve)).card = Nx * Nr := by
  classical
  rw [Finset.card_image_of_injective _ (nomTrainingDataset_injective hx hr nomSolve)]
  simp

end NomLossAndDataset

end Papers.arxiv_2501_17333
