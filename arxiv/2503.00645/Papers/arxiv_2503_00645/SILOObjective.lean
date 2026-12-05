module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LaxPair

/-!
# SILO Regularized Objective, Thresholded Sparsity, and Matrix Poisson Brackets

Formalization of the Sparse Identification of Lax Operators (SILO) optimization objective,
thresholded `ℓ⁰` sparsity ratio `R*(η)`, and 1-DOF / 2-DOF matrix Poisson bracket compatibility
relations from Sections 1–3 of Adriazola, Zhu, Kevrekidis, and Aceves (`arXiv:2503.00645v1`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`2×2` entrywise derivative and commutator helpers**: `hasEntryDerivAt_fin_two_iff` and
   `adCommutator_two_{zero_zero,zero_one,one_zero,one_one}`.
2. **SILO sparsity and regularized objective (`eq:SHOProb`, `eq:bestR`)**: `siloL0Norm`,
   `siloThresholdCount`, `siloThresholdSparsity` with `0 ≤ R*(η) ≤ 1` and sharp strict bounds
   `0 < R*(η)` and `R*(η) < 1`, `siloRelativeResidual`, and `siloLoss`.
3. **Matrix Poisson brackets (`eq:pointwise_relation`)**: `matrixPoissonBracket1D` and
   `matrixPoissonBracket2D` with Hamiltonian chain rules and `IsLaxPairAt` characterizations.

## Source correspondence

- `main.tex`, Section 1 (lines 94–108), Section 2
  (lines 232–260), and Section 3 (lines 380–387).

## Formalization Notes

None for the objective, sparsity ratio, and matrix Poisson bracket formulations in this module.
-/

public section

namespace Papers.arxiv_2503_00645

open scoped Matrix

/-! ### Entrywise Derivative and Commutator Helpers for 2×2 Matrices -/

/-- Equivalence between entrywise differentiability of a `2×2` real matrix function and
differentiability of each of its four entries. -/
theorem hasEntryDerivAt_fin_two_iff {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} :
    Matrix.HasEntryDerivAt A A' t ↔
      HasDerivAt (fun s ↦ A s 0 0) (A' 0 0) t ∧
        HasDerivAt (fun s ↦ A s 0 1) (A' 0 1) t ∧
        HasDerivAt (fun s ↦ A s 1 0) (A' 1 0) t ∧
        HasDerivAt (fun s ↦ A s 1 1) (A' 1 1) t := by
  rw [Matrix.hasEntryDerivAt_iff]
  constructor
  · intro h
    exact ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩
  · rintro ⟨h00, h01, h10, h11⟩ i j
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simpa using h10
    · simpa using h11

/-- Explicit `(0, 0)` entry of the commutator `adCommutator A B` for `2×2` real matrices. -/
theorem adCommutator_two_zero_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.adCommutator A B (0 : Fin 2) (0 : Fin 2) =
      (A 0 0 * B 0 0 + A 0 1 * B 1 0) - (B 0 0 * A 0 0 + B 0 1 * A 1 0) := by
  simp only [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `(0, 1)` entry of the commutator `adCommutator A B` for `2×2` real matrices. -/
theorem adCommutator_two_zero_one (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.adCommutator A B (0 : Fin 2) (1 : Fin 2) =
      (A 0 0 * B 0 1 + A 0 1 * B 1 1) - (B 0 0 * A 0 1 + B 0 1 * A 1 1) := by
  simp only [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `(1, 0)` entry of the commutator `adCommutator A B` for `2×2` real matrices. -/
theorem adCommutator_two_one_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.adCommutator A B (1 : Fin 2) (0 : Fin 2) =
      (A 1 0 * B 0 0 + A 1 1 * B 1 0) - (B 1 0 * A 0 0 + B 1 1 * A 1 0) := by
  simp only [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `(1, 1)` entry of the commutator `adCommutator A B` for `2×2` real matrices. -/
theorem adCommutator_two_one_one (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.adCommutator A B (1 : Fin 2) (1 : Fin 2) =
      (A 1 0 * B 0 1 + A 1 1 * B 1 1) - (B 1 0 * A 0 1 + B 1 1 * A 1 1) := by
  simp only [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### SILO Sparsity Ratio and Regularized Objective -/

/-- Number of nonzero entries `‖η‖_{ℓ⁰}` of a parameter vector `η : Fin n → ℝ`. -/
noncomputable def siloL0Norm {n : ℕ} (η : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ η i ≠ 0).card

/-- Function-level definitional equation for `siloL0Norm`. -/
theorem siloL0Norm_def {n : ℕ} :
    siloL0Norm (n := n) = fun η ↦ (Finset.univ.filter fun i ↦ η i ≠ 0).card := by
  rfl

/-- Entrywise expansion of `siloL0Norm`. -/
@[simp, grind =]
theorem siloL0Norm_apply {n : ℕ} (η : Fin n → ℝ) :
    siloL0Norm η = (Finset.univ.filter fun i ↦ η i ≠ 0).card := by
  rfl

/-- Sum-of-indicators expression for `siloL0Norm`. -/
theorem siloL0Norm_eq_sum {n : ℕ} (η : Fin n → ℝ) :
    siloL0Norm η = ∑ i : Fin n, if η i ≠ 0 then 1 else 0 := by
  rw [siloL0Norm_apply, Finset.card_filter]

/-- Additivity of `siloL0Norm` under concatenation `Fin.append` of parameter vectors. -/
theorem siloL0Norm_append {m n : ℕ} (ξ : Fin m → ℝ) (ζ : Fin n → ℝ) :
    siloL0Norm (Fin.append ξ ζ) = siloL0Norm ξ + siloL0Norm ζ := by
  rw [siloL0Norm_eq_sum, siloL0Norm_eq_sum, siloL0Norm_eq_sum, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.append_right]

/-- A nonzero vector `η ≠ 0` has strictly positive `ℓ⁰` norm `0 < siloL0Norm η`. -/
theorem siloL0Norm_pos_of_ne_zero {n : ℕ} {η : Fin n → ℝ} (hη : η ≠ 0) :
    0 < siloL0Norm η := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hη
  rw [siloL0Norm_apply]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Number of entries of `η : Fin n → ℝ` strictly exceeding the threshold `τ` in absolute
value (`‖η̃‖_{ℓ⁰}` in `eq:bestR`). -/
noncomputable def siloThresholdCount {n : ℕ} (τ : ℝ) (η : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ τ < |η i|).card

/-- Function-level definitional equation for `siloThresholdCount`. -/
theorem siloThresholdCount_def {n : ℕ} :
    siloThresholdCount (n := n) = fun τ η ↦ (Finset.univ.filter fun i ↦ τ < |η i|).card := by
  rfl

/-- Entrywise expansion of `siloThresholdCount`. -/
@[simp, grind =]
theorem siloThresholdCount_apply {n : ℕ} (τ : ℝ) (η : Fin n → ℝ) :
    siloThresholdCount τ η = (Finset.univ.filter fun i ↦ τ < |η i|).card := by
  rfl

/-- Scale-invariant thresholded `ℓ⁰` sparsity ratio `R*(η) = ‖η̃‖_{ℓ⁰} / ‖η‖_{ℓ⁰}`
(`eq:bestR`). -/
noncomputable def siloThresholdSparsity {n : ℕ} (τ : ℝ) (η : Fin n → ℝ) : ℝ :=
  (siloThresholdCount τ η : ℝ) / (siloL0Norm η : ℝ)

/-- Function-level definitional equation for `siloThresholdSparsity`. -/
theorem siloThresholdSparsity_def {n : ℕ} :
    siloThresholdSparsity (n := n) =
      fun τ η ↦ (siloThresholdCount τ η : ℝ) / (siloL0Norm η : ℝ) := by
  rfl

/-- Pointwise expansion of `siloThresholdSparsity`. -/
@[simp, grind =]
theorem siloThresholdSparsity_apply {n : ℕ} (τ : ℝ) (η : Fin n → ℝ) :
    siloThresholdSparsity τ η = (siloThresholdCount τ η : ℝ) / (siloL0Norm η : ℝ) := by
  rfl

/-- Nonnegativity `0 ≤ R*(η)` of the thresholded sparsity ratio for `η ≠ 0` (`eq:bestR`). -/
theorem siloThresholdSparsity_nonneg (τ : ℝ) {n : ℕ} {η : Fin n → ℝ} (hη : η ≠ 0) :
    0 ≤ siloThresholdSparsity τ η := by
  have hpos : (0 : ℝ) < siloL0Norm η := Nat.cast_pos.mpr (siloL0Norm_pos_of_ne_zero hη)
  rw [siloThresholdSparsity_apply]
  exact div_nonneg (Nat.cast_nonneg _) hpos.le

/-- Upper bound `R*(η) ≤ 1` for every nonnegative threshold `0 ≤ τ` and `η ≠ 0` (`eq:bestR`). -/
theorem siloThresholdSparsity_le_one {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} {η : Fin n → ℝ} (hη : η ≠ 0) :
    siloThresholdSparsity τ η ≤ 1 := by
  rw [siloThresholdSparsity_apply]
  have hle_nat : siloThresholdCount τ η ≤ siloL0Norm η := by
    simp only [siloThresholdCount_apply, siloL0Norm_apply]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact abs_pos.mp (lt_of_le_of_lt hτ hi)
  have hle : (siloThresholdCount τ η : ℝ) ≤ (siloL0Norm η : ℝ) := Nat.cast_le.mpr hle_nat
  have hpos : (0 : ℝ) < siloL0Norm η := Nat.cast_pos.mpr (siloL0Norm_pos_of_ne_zero hη)
  exact (div_le_one hpos).mpr hle

/-- Strict positivity `0 < R*(η)` whenever `0 ≤ τ` and at least one parameter entry satisfies
`τ < |η i|` (`main.tex:259`). -/
theorem siloThresholdSparsity_pos_of_exists {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} {η : Fin n → ℝ}
    (h : ∃ i, τ < |η i|) :
    0 < siloThresholdSparsity τ η := by
  rcases h with ⟨i, hi⟩
  have hne : η i ≠ 0 := abs_pos.mp (lt_of_le_of_lt hτ hi)
  have hcount : 0 < siloThresholdCount τ η := by
    rw [siloThresholdCount_apply]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hl0 : 0 < siloL0Norm η := by
    rw [siloL0Norm_apply]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
  rw [siloThresholdSparsity_apply]
  exact div_pos (Nat.cast_pos.mpr hcount) (Nat.cast_pos.mpr hl0)

/-- Strict upper bound `R*(η) < 1` whenever `0 ≤ τ` and at least one nonzero entry satisfies
`|η j| ≤ τ` (`main.tex:259`). -/
theorem siloThresholdSparsity_lt_one_of_exists {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} {η : Fin n → ℝ}
    (h : ∃ j, η j ≠ 0 ∧ |η j| ≤ τ) :
    siloThresholdSparsity τ η < 1 := by
  rcases h with ⟨j, hj0, hjτ⟩
  have hlt_nat : siloThresholdCount τ η < siloL0Norm η := by
    simp only [siloThresholdCount_apply, siloL0Norm_apply]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact abs_pos.mp (lt_of_le_of_lt hτ hi)
    · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact hjτ
  have hl0 : 0 < siloL0Norm η := Nat.zero_lt_of_lt hlt_nat
  rw [siloThresholdSparsity_apply, div_lt_one (Nat.cast_pos.mpr hl0)]
  exact Nat.cast_lt.mpr hlt_nat

/-- Relative Frobenius residual `∑_{i,j} R_{i,j}^2 / B_{i,j}^2` at a single phase-space
sample point (`eq:SHOProb`). -/
noncomputable def siloRelativeResidual {n : ℕ} (R B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (R i j) ^ 2 / (B i j) ^ 2

/-- Function-level definitional equation for `siloRelativeResidual`. -/
theorem siloRelativeResidual_def {n : ℕ} :
    siloRelativeResidual (n := n) =
      fun R B ↦ ∑ i : Fin n, ∑ j : Fin n, (R i j) ^ 2 / (B i j) ^ 2 := by
  rfl

/-- Pointwise expansion of `siloRelativeResidual`. -/
@[simp, grind =]
theorem siloRelativeResidual_apply {n : ℕ} (R B : Matrix (Fin n) (Fin n) ℝ) :
    siloRelativeResidual R B = ∑ i : Fin n, ∑ j : Fin n, (R i j) ^ 2 / (B i j) ^ 2 := by
  rfl

/-- Nonnegativity of `siloRelativeResidual` for nonzero normalization matrices `B`. -/
theorem siloRelativeResidual_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ i j, B i j ≠ 0) :
    0 ≤ siloRelativeResidual R B := by
  rw [siloRelativeResidual_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hBpos : 0 < (B i j) ^ 2 := sq_pos_of_ne_zero (hB i j)
  exact div_nonneg (sq_nonneg _) hBpos.le

/-- SILO regularized regression objective `J[η]` combining mean relative Lax residual over
`m` samples and thresholded sparsity `R*(η)` (`eq:SHOProb`). -/
noncomputable def siloLoss {N m n : ℕ} (r τ : ℝ) (η : Fin N → ℝ)
    (R B : Fin m → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((1 - r) / (m : ℝ)) * (∑ k : Fin m, siloRelativeResidual (R k) (B k)) +
    r * siloThresholdSparsity τ η

/-- Function-level definitional equation for `siloLoss`. -/
theorem siloLoss_def {N m n : ℕ} :
    siloLoss (N := N) (m := m) (n := n) = fun r τ η R B ↦
      ((1 - r) / (m : ℝ)) * (∑ k : Fin m, siloRelativeResidual (R k) (B k)) +
        r * siloThresholdSparsity τ η := by
  rfl

/-- Pointwise expansion of `siloLoss`. -/
@[simp, grind =]
theorem siloLoss_apply {N m n : ℕ} (r τ : ℝ) (η : Fin N → ℝ)
    (R B : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    siloLoss r τ η R B =
      ((1 - r) / (m : ℝ)) * (∑ k : Fin m, siloRelativeResidual (R k) (B k)) +
        r * siloThresholdSparsity τ η := by
  rfl

/-- Nonnegativity of the SILO objective `siloLoss` for `r ∈ [0, 1]`, `0 < m`, `η ≠ 0`, and
nonzero normalization matrices `B`. -/
theorem siloLoss_nonneg {r τ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {N m n : ℕ}
    (hm : 0 < m) {η : Fin N → ℝ} (hη : η ≠ 0)
    (R : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (hB : ∀ k i j, B k i j ≠ 0) :
    0 ≤ siloLoss r τ η R B := by
  rw [siloLoss_apply]
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hsum : 0 ≤ ∑ k : Fin m, siloRelativeResidual (R k) (B k) :=
    Finset.sum_nonneg fun k _ ↦ siloRelativeResidual_nonneg (R k) (hB k)
  have hterm1 : 0 ≤ ((1 - r) / (m : ℝ)) * (∑ k : Fin m, siloRelativeResidual (R k) (B k)) :=
    mul_nonneg (div_nonneg h1r hmpos.le) hsum
  have hterm2 : 0 ≤ r * siloThresholdSparsity τ η :=
    mul_nonneg hr0 (siloThresholdSparsity_nonneg τ hη)
  exact add_nonneg hterm1 hterm2

/-- When the residual matrices `R k` vanish on all `m > 0` sample points (`0 ≤ r ≤ 1`, `0 ≤ τ`,
`η ≠ 0`, `B` everywhere nonzero), `siloLoss` equals the sparsity penalty `r * R*(η)` and lies
in `[0, r]`. -/
theorem siloLoss_eq_r_mul_sparsity_of_exact {N m n : ℕ} (hm : 0 < m) {r τ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hτ : 0 ≤ τ) {η : Fin N → ℝ} (hη : η ≠ 0)
    {R B : Fin m → Matrix (Fin n) (Fin n) ℝ} (hB : ∀ k i j, B k i j ≠ 0) (hR : ∀ k, R k = 0) :
    siloLoss r τ η R B = r * siloThresholdSparsity τ η ∧
      0 ≤ siloLoss r τ η R B ∧ siloLoss r τ η R B ≤ r := by
  have hzero : ∑ k : Fin m, siloRelativeResidual (R k) (B k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [siloRelativeResidual_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [div_eq_iff (pow_ne_zero 2 (hB k i j)), zero_mul, hR k, Matrix.zero_apply, sq, mul_zero]
  have heq : siloLoss r τ η R B = r * siloThresholdSparsity τ η := by
    rw [siloLoss_apply, hzero, mul_zero, zero_add]
  refine ⟨heq, siloLoss_nonneg hr0 hr1 hm hη R hB, ?_⟩
  rw [heq]
  exact mul_le_of_le_one_right hr0 (siloThresholdSparsity_le_one hτ hη)

/-! ### Matrix Poisson Brackets and Pointwise Lax Compatibility -/

/-- Matrix Poisson bracket `{L, H} = (∂H/∂p) • (∂L/∂q) - (∂H/∂q) • (∂L/∂p)` for a
1-DOF phase-space matrix operator (`main.tex:233-239`). -/
def matrixPoissonBracket1D {ι : Type*} (dLdq dLdp : Matrix ι ι ℝ)
    (dHdq dHdp : ℝ) : Matrix ι ι ℝ :=
  dHdp • dLdq - dHdq • dLdp

/-- Function-level definitional equation for `matrixPoissonBracket1D`. -/
theorem matrixPoissonBracket1D_def {ι : Type*} :
    matrixPoissonBracket1D (ι := ι) =
      fun dLdq dLdp dHdq dHdp ↦ dHdp • dLdq - dHdq • dLdp := by
  rfl

/-- Entrywise expansion of `matrixPoissonBracket1D`. -/
@[simp, grind =]
theorem matrixPoissonBracket1D_apply {ι : Type*} (dLdq dLdp : Matrix ι ι ℝ)
    (dHdq dHdp : ℝ) (i j : ι) :
    matrixPoissonBracket1D dLdq dLdp dHdq dHdp i j =
      dHdp * dLdq i j - dHdq * dLdp i j := by
  rfl

/-- Chain rule for 1-DOF Hamiltonian flows: if `L(q, p)` has entrywise partial derivatives
`dLdq, dLdp` at `(q t, p t)` and `(q, p)` solves Hamilton's equations `q'(t) = dHdp`,
`p'(t) = -dHdq`, then `d/dt L(q t, p t) = {L, H}` entrywise (`main.tex:233-239`). -/
theorem hasEntryDerivAt_of_poissonBracket1D {ι : Type*} {L : ℝ → ℝ → Matrix ι ι ℝ}
    {dLdq dLdp : Matrix ι ι ℝ} {q p : ℝ → ℝ} {dHdq dHdp t : ℝ}
    (hL : ∀ i j, HasFDerivAt (fun z : ℝ × ℝ ↦ L z.1 z.2 i j)
      (dLdq i j • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dLdp i j • ContinuousLinearMap.snd ℝ ℝ ℝ) (q t, p t))
    (hq : HasDerivAt q dHdp t) (hp : HasDerivAt p (-dHdq) t) :
    Matrix.HasEntryDerivAt (fun s ↦ L (q s) (p s))
      (matrixPoissonBracket1D dLdq dLdp dHdq dHdp) t := by
  rw [Matrix.hasEntryDerivAt_iff]
  intro i j
  have hcurve : HasDerivAt (fun s ↦ (q s, p s)) (dHdp, -dHdq) t := hq.prodMk hp
  have hcomp := (hL i j).comp_hasDerivAt t hcurve
  refine hcomp.congr_deriv ?_
  simp [matrixPoissonBracket1D_apply]
  ring

/-- Along a 1-DOF Hamiltonian trajectory, `IsLaxPairAt` holds at `t` if and only if the
pointwise compatibility relation `{L, H} - [L, P] = 0` holds (`eq:pointwise_relation`). -/
theorem isLaxPairAt_iff_pointwiseRelation1D {ι : Type*} [Fintype ι]
    {L : ℝ → ℝ → Matrix ι ι ℝ} {dLdq dLdp : Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    {q p : ℝ → ℝ} {dHdq dHdp t : ℝ}
    (hL : ∀ i j, HasFDerivAt (fun z : ℝ × ℝ ↦ L z.1 z.2 i j)
      (dLdq i j • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dLdp i j • ContinuousLinearMap.snd ℝ ℝ ℝ) (q t, p t))
    (hq : HasDerivAt q dHdp t) (hp : HasDerivAt p (-dHdq) t) :
    Matrix.IsLaxPairAt (fun s ↦ L (q s) (p s)) (fun _ ↦ P) t ↔
      matrixPoissonBracket1D dLdq dLdp dHdq dHdp -
        Matrix.adCommutator (L (q t) (p t)) P = 0 := by
  have hed := (Matrix.hasEntryDerivAt_iff).mp (hasEntryDerivAt_of_poissonBracket1D hL hq hp)
  rw [Matrix.isLaxPairAt_iff, Matrix.hasEntryDerivAt_iff]
  constructor
  · intro hLP
    ext i j
    have heq := (hed i j).unique (hLP i j)
    simp only [Matrix.sub_apply, Matrix.zero_apply]
    linarith
  · intro hzero i j
    have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hzero
    simp only [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero] at hij
    exact hij ▸ hed i j

/-- Matrix Poisson bracket
`{L, H} = (∂H/∂px) • L_x + (∂H/∂py) • L_y - (∂H/∂x) • L_px - (∂H/∂y) • L_py`
for a 2-DOF phase-space matrix operator (`main.tex:381-387`). -/
def matrixPoissonBracket2D {ι : Type*} (dLdx dLdy dLdpx dLdpy : Matrix ι ι ℝ)
    (dHdx dHdy dHdpx dHdpy : ℝ) : Matrix ι ι ℝ :=
  dHdpx • dLdx + dHdpy • dLdy - dHdx • dLdpx - dHdy • dLdpy

/-- Function-level definitional equation for `matrixPoissonBracket2D`. -/
theorem matrixPoissonBracket2D_def {ι : Type*} :
    matrixPoissonBracket2D (ι := ι) = fun dLdx dLdy dLdpx dLdpy dHdx dHdy dHdpx dHdpy ↦
      dHdpx • dLdx + dHdpy • dLdy - dHdx • dLdpx - dHdy • dLdpy := by
  rfl

/-- Entrywise expansion of `matrixPoissonBracket2D`. -/
@[simp, grind =]
theorem matrixPoissonBracket2D_apply {ι : Type*} (dLdx dLdy dLdpx dLdpy : Matrix ι ι ℝ)
    (dHdx dHdy dHdpx dHdpy : ℝ) (i j : ι) :
    matrixPoissonBracket2D dLdx dLdy dLdpx dLdpy dHdx dHdy dHdpx dHdpy i j =
      dHdpx * dLdx i j + dHdpy * dLdy i j - dHdx * dLdpx i j - dHdy * dLdpy i j := by
  rfl

/-- Chain rule for 2-DOF Hamiltonian flows: if `L(x, y, px, py)` has entrywise partial
derivatives `dLdx, dLdy, dLdpx, dLdpy` at `(x t, y t, px t, py t)` and `(x, y, px, py)` solves
Hamilton's equations, then `d/dt L = {L, H}` entrywise (`main.tex:381-387`). -/
theorem hasEntryDerivAt_of_poissonBracket2D {ι : Type*}
    {L : ℝ → ℝ → ℝ → ℝ → Matrix ι ι ℝ}
    {dLdx dLdy dLdpx dLdpy : Matrix ι ι ℝ} {x y px py : ℝ → ℝ}
    {dHdx dHdy dHdpx dHdpy t : ℝ}
    (hL : ∀ i j, HasFDerivAt
      (fun z : ℝ × ℝ × ℝ × ℝ ↦ L z.1 z.2.1 z.2.2.1 z.2.2.2 i j)
      (dLdx i j • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ) +
        dLdy i j • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) +
        dLdpx i j • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) +
        dLdpy i j • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
      (x t, y t, px t, py t))
    (hx : HasDerivAt x dHdpx t) (hy : HasDerivAt y dHdpy t)
    (hpx : HasDerivAt px (-dHdx) t) (hpy : HasDerivAt py (-dHdy) t) :
    Matrix.HasEntryDerivAt (fun s ↦ L (x s) (y s) (px s) (py s))
      (matrixPoissonBracket2D dLdx dLdy dLdpx dLdpy dHdx dHdy dHdpx dHdpy) t := by
  rw [Matrix.hasEntryDerivAt_iff]
  intro i j
  have hcurve : HasDerivAt (fun s ↦ (x s, y s, px s, py s)) (dHdpx, dHdpy, -dHdx, -dHdy) t :=
    hx.prodMk (hy.prodMk (hpx.prodMk hpy))
  have hcomp := (hL i j).comp_hasDerivAt t hcurve
  refine hcomp.congr_deriv ?_
  simp [matrixPoissonBracket2D_apply]
  ring

/-- Along a 2-DOF Hamiltonian trajectory, `IsLaxPairAt` holds at `t` if and only if
`{L, H} - [L, P] = 0` (`main.tex:381-387`). -/
theorem isLaxPairAt_iff_pointwiseRelation2D {ι : Type*} [Fintype ι]
    {L : ℝ → ℝ → ℝ → ℝ → Matrix ι ι ℝ}
    {dLdx dLdy dLdpx dLdpy P : Matrix ι ι ℝ} {x y px py : ℝ → ℝ}
    {dHdx dHdy dHdpx dHdpy t : ℝ}
    (hL : ∀ i j, HasFDerivAt
      (fun z : ℝ × ℝ × ℝ × ℝ ↦ L z.1 z.2.1 z.2.2.1 z.2.2.2 i j)
      (dLdx i j • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ) +
        dLdy i j • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) +
        dLdpx i j • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) +
        dLdpy i j • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
      (x t, y t, px t, py t))
    (hx : HasDerivAt x dHdpx t) (hy : HasDerivAt y dHdpy t)
    (hpx : HasDerivAt px (-dHdx) t) (hpy : HasDerivAt py (-dHdy) t) :
    Matrix.IsLaxPairAt (fun s ↦ L (x s) (y s) (px s) (py s)) (fun _ ↦ P) t ↔
      matrixPoissonBracket2D dLdx dLdy dLdpx dLdpy dHdx dHdy dHdpx dHdpy -
        Matrix.adCommutator (L (x t) (y t) (px t) (py t)) P = 0 := by
  have hed := (Matrix.hasEntryDerivAt_iff).mp
    (hasEntryDerivAt_of_poissonBracket2D hL hx hy hpx hpy)
  rw [Matrix.isLaxPairAt_iff, Matrix.hasEntryDerivAt_iff]
  constructor
  · intro hLP
    ext i j
    have heq := (hed i j).unique (hLP i j)
    simp only [Matrix.sub_apply, Matrix.zero_apply]
    linarith
  · intro hzero i j
    have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hzero
    simp only [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero] at hij
    exact hij ▸ hed i j

end Papers.arxiv_2503_00645
