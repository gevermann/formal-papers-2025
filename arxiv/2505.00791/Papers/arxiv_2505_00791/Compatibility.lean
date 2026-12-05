module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Mutual
   compatibility/incompatibility of quasi-Hermitian quantum observables", arXiv:2505.00791 (v1),
   https://arxiv.org/abs/2505.00791v1, DOI: https://doi.org/10.3390/sym17050708. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Mutual Compatibility of Quasi-Hermitian Quantum Observables

Formalization of Sections 1–4 and the $K$-observable generalization in Section 5 of Miloslav
Znojil, *Mutual compatibility/incompatibility of quasi-Hermitian quantum observables*,
`arXiv:2505.00791v1` (`Symmetry` 17 (2025) 708).

## Main declarations

* `Papers.arxiv_2505_00791.MutuallyCompatible`,
  `Papers.arxiv_2505_00791.FamilyMutuallyCompatible`: existence of a shared positive-definite
  inner-product metric $\Theta$ making two (or $K$) operators simultaneously quasi-Hermitian.
* `Papers.arxiv_2505_00791.IsDysonDiagonalization`, `Papers.arxiv_2505_00791.dysonMetric`:
  Dyson similarity $\Omega A \Omega^{-1} = \mathrm{diag}(a)$ and the $N$-parametric metric family
  $\Theta(\mathfrak{c}) = \Omega^\dagger \mathfrak{c}^2 \Omega$.
* `Papers.arxiv_2505_00791.mutuallyCompatible_iff_exists_dysonMetric_eq`: metric-coincidence
  characterization $\Theta_1(\mathfrak{c}_1) = \Theta_2(\mathfrak{c}_2)$ for non-degenerate
  quasi-Hermitian observables.
* `Papers.arxiv_2505_00791.exists_dysonMetric_eq_iff_offDiag_eq_zero`: elimination of
  $\mathfrak{c}_2^2 = M^\dagger \mathfrak{c}_1^2 M$ ($M = \Omega_1 \Omega_2^{-1}$) to the
  $N(N-1)/2$ linear off-diagonal equations $(M^\dagger \mathfrak{c}_1^2 M)_{m,n} = 0$ ($m < n$).
* `Papers.arxiv_2505_00791.scaledIntertwiner`,
  `Papers.arxiv_2505_00791.mutuallyCompatible_iff_exists_scaledIntertwiner_mem_unitaryGroup`:
  unitarity criterion $\mathcal{U}(\mathfrak{c}_1, \mathfrak{c}_2) = \mathfrak{c}_1 M
  \mathfrak{c}_2^{-1} \in \mathrm{U}(N)$ and constructive synthesis from arbitrary unitary
  matrices.
* `Papers.arxiv_2505_00791.exp_twoByTwoUnitaryGenerator_mem_unitaryGroup`: four-parameter
  exponential unitary ansatz at $N = 2$.
* `Papers.arxiv_2505_00791.familyMutuallyCompatible_iff_exists_dysonMetric_eq`: $K$-observable
  generalization.

## Source correspondence

* `main.tex` (`arXiv:2505.00791v1`):
  * `\label{change}`, `\label{foral}`: `MutuallyCompatible`, `FamilyMutuallyCompatible`,
    `MutuallyCompatible.im_eigenvalue_eq_zero`.
  * `\label{dm}`, `\label{metr}`:
    `isUnit_conjTranspose_mul_self_posDef`, `dyson_inner_product_eq`,
    `isQuasiHermitianWith_conjTranspose_mul_self_iff`.
  * `\label{metternich}`, `\label{ternich}`: `IsDysonDiagonalization`,
    `isDysonDiagonalization_iff_conjTranspose_mul`,
    `isDysonDiagonalization_iff_conjTranspose_mulVec`.
  * `\label{[11]}`, `\label{veri}` (Lemma 1): `dysonMetric`, `dysonMetric_posDef`,
    `IsDysonDiagonalization.isQuasiHermitianWith_dysonMetric`,
    `IsDysonDiagonalization.isQuasiHermitianWith_iff_exists_dysonMetric`,
    `mutuallyCompatible_of_dysonMetric_eq`, `mutuallyCompatible_iff_exists_dysonMetric_eq`.
  * `\label{2veri}`, `\label{[15]}`: `intertwiningMatrix`,
    `dysonMetric_eq_iff_intertwiningMatrix`, `exists_dysonMetric_eq_iff_offDiag_eq_zero`.
  * `\label{lemmadva}` (Lemma 2), `\label{[16]}`: `scaledIntertwiner`,
    `dysonMetric_eq_iff_scaledIntertwiner_mem_unitaryGroup`,
    `mutuallyCompatible_iff_exists_scaledIntertwiner_mem_unitaryGroup`,
    `constructive_compatible_of_unitary`, `twoByTwoUnitaryGenerator`,
    `exp_twoByTwoUnitaryGenerator_mem_unitaryGroup`.
  * Section 5 ($K$-observable generalization):
    `familyMutuallyCompatible_iff_exists_dysonMetric_eq`,
    `familyMutuallyCompatible_iff_exists_offDiag_eq_zero`.

## Formalization Notes

None in the general theory of Sections 1–4; see `Papers.arxiv-2505.00791.ThreeByThreeExample` for
the explicit linear-system formulas in Section 5.
-/

@[expose] public section

open Matrix PaperLib.Matrix
open scoped ComplexOrder

namespace Matrix
export PaperLib.Matrix (IsQuasiHermitianWith kreinSesqForm)
end Matrix

namespace Papers.arxiv_2505_00791

/-! ### Section 1–2: Shared Metrics, Dyson Maps, and Inner-Product Equivalence -/

section SharedMetric

variable {n : Type*} [Fintype n]

/-- **Dyson inner-product equivalence**: under $|\psi\succ = \Omega |\psi\rangle$ and
$\Theta = \Omega^\dagger \Omega$, the standard inner product of mapped states equals the
physical Krein sesquilinear inner product $\langle \psi_a | \Theta | \psi_b \rangle$. -/
theorem dyson_inner_product_eq (Ω : Matrix n n ℂ) (ψ_a ψ_b : n → ℂ) :
    star (Ω *ᵥ ψ_a) ⬝ᵥ (Ω *ᵥ ψ_b) = (Ωᴴ * Ω).kreinSesqForm ψ_a ψ_b := by
  rw [kreinSesqForm_apply, star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec]

variable [DecidableEq n]

/-- Two matrices $A_1, A_2 \in M_n(\mathbb{C})$ are **mutually compatible** as quasi-Hermitian
observables if they share a single positive-definite inner-product metric $\Theta$ such that
$A_1^\dagger \Theta = \Theta A_1$ and $A_2^\dagger \Theta = \Theta A_2$. -/
def MutuallyCompatible (A₁ A₂ : Matrix n n ℂ) : Prop :=
  ∃ Θ : Matrix n n ℂ, A₁.IsQuasiHermitianWith Θ ∧ A₂.IsQuasiHermitianWith Θ

/-- Definitional expansion of `MutuallyCompatible`. -/
theorem mutuallyCompatible_def (A₁ A₂ : Matrix n n ℂ) :
    MutuallyCompatible A₁ A₂ =
      (∃ Θ : Matrix n n ℂ, A₁.IsQuasiHermitianWith Θ ∧ A₂.IsQuasiHermitianWith Θ) := rfl

/-- Characterization of `MutuallyCompatible` via positive definiteness and intertwining
$A_j^\dagger \Theta = \Theta A_j$. -/
@[simp, grind =]
theorem mutuallyCompatible_iff {A₁ A₂ : Matrix n n ℂ} :
    MutuallyCompatible A₁ A₂ ↔
      ∃ Θ : Matrix n n ℂ, Θ.PosDef ∧ A₁ᴴ * Θ = Θ * A₁ ∧ A₂ᴴ * Θ = Θ * A₂ := by
  simp only [MutuallyCompatible, isQuasiHermitianWith_iff_conjTranspose_mul_eq]
  exact ⟨fun ⟨Θ, ⟨hΘ, _, h1⟩, ⟨_, _, h2⟩⟩ ↦ ⟨Θ, hΘ, h1, h2⟩,
    fun ⟨Θ, hΘ, h1, h2⟩ ↦
      ⟨Θ, ⟨hΘ, (isUnit_iff_isUnit_det Θ).mpr (isUnit_iff_ne_zero.mpr hΘ.det_pos.ne'), h1⟩,
        ⟨hΘ, (isUnit_iff_isUnit_det Θ).mpr (isUnit_iff_ne_zero.mpr hΘ.det_pos.ne'), h2⟩⟩⟩

/-- Symmetry of mutual compatibility. -/
theorem MutuallyCompatible.symm {A₁ A₂ : Matrix n n ℂ} (h : MutuallyCompatible A₁ A₂) :
    MutuallyCompatible A₂ A₁ :=
  let ⟨Θ, h1, h2⟩ := h; ⟨Θ, h2, h1⟩

/-- If $A_1$ and $A_2$ are mutually compatible, every eigenvalue of either operator is real. -/
theorem MutuallyCompatible.im_eigenvalue_eq_zero {A₁ A₂ : Matrix n n ℂ}
    (h : MutuallyCompatible A₁ A₂) {v : n → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (heig : A₁ *ᵥ v = μ • v) : μ.im = 0 :=
  let ⟨_, h1, _⟩ := h; h1.im_eigenvalue_eq_zero_complex hv heig

/-- A family of matrices $\{A_j\}_{j \in \iota}$ in $M_n(\mathbb{C})$ is **mutually compatible**
if all members are quasi-Hermitian with respect to a single shared positive-definite metric
$\Theta$. -/
def FamilyMutuallyCompatible {ι : Type*} (A : ι → Matrix n n ℂ) : Prop :=
  ∃ Θ : Matrix n n ℂ, ∀ j : ι, (A j).IsQuasiHermitianWith Θ

/-- Definitional expansion of `FamilyMutuallyCompatible`. -/
theorem familyMutuallyCompatible_def {ι : Type*} (A : ι → Matrix n n ℂ) :
    FamilyMutuallyCompatible A =
      (∃ Θ : Matrix n n ℂ, ∀ j : ι, (A j).IsQuasiHermitianWith Θ) := rfl

/-- Characterization of `FamilyMutuallyCompatible` for a nonempty index type via positive
definiteness of $\Theta$ and $A_j^\dagger \Theta = \Theta A_j$ for all $j$. -/
theorem familyMutuallyCompatible_iff {ι : Type*} [Nonempty ι] {A : ι → Matrix n n ℂ} :
    FamilyMutuallyCompatible A ↔
      ∃ Θ : Matrix n n ℂ, Θ.PosDef ∧ ∀ j : ι, (A j)ᴴ * Θ = Θ * A j := by
  simp only [FamilyMutuallyCompatible, isQuasiHermitianWith_iff_conjTranspose_mul_eq]
  refine ⟨fun ⟨Θ, h⟩ ↦ ?_, fun ⟨Θ, hΘ, h⟩ ↦
    ⟨Θ, fun j ↦ ⟨hΘ, (isUnit_iff_isUnit_det Θ).mpr (isUnit_iff_ne_zero.mpr hΘ.det_pos.ne'),
      h j⟩⟩⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact ⟨Θ, (h j₀).1, fun j ↦ (h j).2.2⟩

/-- For any invertible matrix $\Omega \in M_n(\mathbb{C})$, the Dyson metric
$\Theta = \Omega^\dagger \Omega$ is positive definite. -/
theorem isUnit_conjTranspose_mul_self_posDef {Ω : Matrix n n ℂ} (hΩ : IsUnit Ω) :
    (Ωᴴ * Ω).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self Ω (Matrix.mulVec_injective_of_isUnit hΩ)

/-- **Dyson similarity criterion**: if $\Omega \in M_n(\mathbb{C})$ is invertible, then $H$ is
quasi-Hermitian with respect to $\Theta = \Omega^\dagger \Omega$ if and only if
$\mathfrak{h} = \Omega H \Omega^{-1}$ is Hermitian. -/
theorem isQuasiHermitianWith_conjTranspose_mul_self_iff {H Ω : Matrix n n ℂ} (hΩ : IsUnit Ω) :
    H.IsQuasiHermitianWith (Ωᴴ * Ω) ↔ (Ω * H * Ω⁻¹).IsHermitian := by
  rw [isQuasiHermitianWith_iff_conjTranspose_mul_eq]
  have hpos : (Ωᴴ * Ω).PosDef := isUnit_conjTranspose_mul_self_posDef hΩ
  have hpos_unit : IsUnit (Ωᴴ * Ω) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  have hd : IsUnit Ω.det := (isUnit_iff_isUnit_det Ω).mp hΩ
  have hHH : (Ω⁻¹)ᴴ * Ωᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv Ω hd, conjTranspose_one]
  have hHH' : Ωᴴ * (Ω⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul Ω hd, conjTranspose_one]
  refine ⟨fun ⟨_, _, hmul⟩ ↦ ?_, fun hherm ↦ ⟨hpos, hpos_unit, ?_⟩⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul]
    calc (Ω⁻¹)ᴴ * (Hᴴ * Ωᴴ)
        = (Ω⁻¹)ᴴ * (Hᴴ * (Ωᴴ * Ω)) * Ω⁻¹ := by
            simp only [Matrix.mul_assoc, mul_nonsing_inv Ω hd, Matrix.mul_one]
      _ = (Ω⁻¹)ᴴ * ((Ωᴴ * Ω) * H) * Ω⁻¹ := by rw [hmul]
      _ = ((Ω⁻¹)ᴴ * Ωᴴ) * (Ω * H * Ω⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Ω * H * Ω⁻¹ := by rw [hHH, Matrix.one_mul]
  · have hherm' : (Ω⁻¹)ᴴ * Hᴴ * Ωᴴ = Ω * H * Ω⁻¹ := by
      simpa only [IsHermitian, conjTranspose_mul, Matrix.mul_assoc] using hherm
    calc Hᴴ * (Ωᴴ * Ω)
        = (Ωᴴ * (Ω⁻¹)ᴴ) * (Hᴴ * (Ωᴴ * Ω)) := by rw [hHH', Matrix.one_mul]
      _ = Ωᴴ * ((Ω⁻¹)ᴴ * Hᴴ * Ωᴴ) * Ω := by simp only [Matrix.mul_assoc]
      _ = Ωᴴ * (Ω * H * Ω⁻¹) * Ω := by rw [hherm']
      _ = (Ωᴴ * Ω) * H := by
          simp only [Matrix.mul_assoc, nonsing_inv_mul Ω hd, Matrix.mul_one]

end SharedMetric

/-! ### Section 3–4: Dyson Diagonalizers and Metric-Coincidence Characterization -/

section DysonDiagonalization

variable {n : Type*} [DecidableEq n]

/-- Real diagonal embedding $\mathrm{diag}(a_1, \dots, a_N) \in M_n(\mathbb{C})$ for
$a : n \to \mathbb{R}$. -/
noncomputable def realDiag (a : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun i ↦ (a i : ℂ)

/-- Definitional expansion of `realDiag`. -/
theorem realDiag_def (a : n → ℝ) :
    realDiag a = Matrix.diagonal fun i ↦ (a i : ℂ) := rfl

@[simp, grind =]
theorem realDiag_apply (a : n → ℝ) (i j : n) :
    realDiag a i j = if i = j then (a i : ℂ) else 0 := by
  simp [realDiag_def, Matrix.diagonal_apply]

/-- `realDiag a` is Hermitian for any real vector $a : n \to \mathbb{R}$. -/
theorem realDiag_isHermitian (a : n → ℝ) : (realDiag a).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

@[simp]
theorem realDiag_conjTranspose (a : n → ℝ) : (realDiag a)ᴴ = realDiag a :=
  realDiag_isHermitian a

/-- `realDiag a` is positive definite whenever $a_i > 0$ for all $i$. -/
theorem realDiag_posDef {a : n → ℝ} (ha : ∀ i, 0 < a i) : (realDiag a).PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  rw [Complex.lt_def]
  exact ⟨by simpa using ha i, by simp⟩

variable [Fintype n]

/-- `realDiag a` is invertible whenever $a_i \neq 0$ for all $i$. -/
theorem realDiag_isUnit {a : n → ℝ} (ha : ∀ i, a i ≠ 0) : IsUnit (realDiag a) := by
  rw [Matrix.isUnit_iff_isUnit_det, realDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  exact fun i _ ↦ Complex.ofReal_ne_zero.mpr (ha i)

/-- Inverse of `realDiag a` when $a_i \neq 0$ for all $i$. -/
theorem realDiag_inv {a : n → ℝ} (ha : ∀ i, a i ≠ 0) :
    (realDiag a)⁻¹ = realDiag (fun i ↦ (a i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.mul_apply, ha i]
  · simp [Matrix.mul_apply, h]

/-- Multiplication of two real diagonal matrices is entrywise multiplication. -/
theorem realDiag_mul_realDiag (a b : n → ℝ) :
    realDiag a * realDiag b = realDiag (fun i ↦ a i * b i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, h]

/-- An invertible matrix $\Omega \in M_n(\mathbb{C})$ is a **Dyson diagonalizer** of $A$ with real
eigenvalues $a : n \to \mathbb{R}$ if $\Omega A \Omega^{-1} = \mathrm{diag}(a)$. -/
def IsDysonDiagonalization (A Ω : Matrix n n ℂ) (a : n → ℝ) : Prop :=
  IsUnit Ω ∧ Ω * A * Ω⁻¹ = realDiag a

/-- Definitional expansion of `IsDysonDiagonalization`. -/
theorem isDysonDiagonalization_def (A Ω : Matrix n n ℂ) (a : n → ℝ) :
    IsDysonDiagonalization A Ω a = (IsUnit Ω ∧ Ω * A * Ω⁻¹ = realDiag a) := rfl

/-- Equivalence between $\Omega A \Omega^{-1} = \mathrm{diag}(a)$ and the adjoint intertwining
identity $A^\dagger \Omega^\dagger = \Omega^\dagger \mathrm{diag}(a)$. -/
theorem isDysonDiagonalization_iff_conjTranspose_mul {A Ω : Matrix n n ℂ} {a : n → ℝ} :
    IsDysonDiagonalization A Ω a ↔ IsUnit Ω ∧ Aᴴ * Ωᴴ = Ωᴴ * realDiag a := by
  rw [isDysonDiagonalization_def]
  refine and_congr_right fun hΩ ↦ ?_
  have hd : IsUnit Ω.det := (isUnit_iff_isUnit_det Ω).mp hΩ
  have hHH : Ωᴴ * (Ω⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul Ω hd, conjTranspose_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hconj : (Ω⁻¹)ᴴ * Aᴴ * Ωᴴ = realDiag a := by
      simpa only [conjTranspose_mul, realDiag_conjTranspose, Matrix.mul_assoc]
        using congrArg Matrix.conjTranspose h
    calc Aᴴ * Ωᴴ = (Ωᴴ * (Ω⁻¹)ᴴ) * (Aᴴ * Ωᴴ) := by rw [hHH, Matrix.one_mul]
      _ = Ωᴴ * ((Ω⁻¹)ᴴ * Aᴴ * Ωᴴ) := by simp only [Matrix.mul_assoc]
      _ = Ωᴴ * realDiag a := by rw [hconj]
  · have h' : Ω * A = realDiag a * Ω := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, realDiag_conjTranspose]
        using congrArg Matrix.conjTranspose h
    calc Ω * A * Ω⁻¹ = (realDiag a * Ω) * Ω⁻¹ := by rw [h']
      _ = realDiag a * (Ω * Ω⁻¹) := by simp only [Matrix.mul_assoc]
      _ = realDiag a := by rw [mul_nonsing_inv Ω hd, Matrix.mul_one]

/-- Equivalence between $\Omega A \Omega^{-1} = \mathrm{diag}(a)$ and the column-wise
eigenvector equations $A^\dagger |\psi_m\rangle\!\rangle = a_m |\psi_m\rangle\!\rangle$ for the
columns of $\Omega^\dagger$. -/
theorem isDysonDiagonalization_iff_conjTranspose_mulVec {A Ω : Matrix n n ℂ} {a : n → ℝ} :
    IsDysonDiagonalization A Ω a ↔
      IsUnit Ω ∧ ∀ m : n, Aᴴ *ᵥ (Ωᴴ.col m) = (a m : ℂ) • (Ωᴴ.col m) := by
  rw [isDysonDiagonalization_iff_conjTranspose_mul]
  refine and_congr_right fun _ ↦ ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · ext i
    have hij := congrFun (congrFun h i) m
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, realDiag_apply, mul_comm] using hij
  · ext i j
    have hi := congrFun (h j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, realDiag_apply, mul_comm] using hi

/-- The $N$-parametric inner-product metric $\Theta(\mathfrak{c}) = \Omega^\dagger \mathfrak{c}^2
\Omega$ associated to a Dyson map $\Omega$ and real scaling weights $c : n \to \mathbb{R}$. -/
noncomputable def dysonMetric (Ω : Matrix n n ℂ) (c : n → ℝ) : Matrix n n ℂ :=
  Ωᴴ * realDiag (fun i ↦ c i ^ 2) * Ω

/-- Definitional expansion of `dysonMetric`. -/
theorem dysonMetric_def (Ω : Matrix n n ℂ) (c : n → ℝ) :
    dysonMetric Ω c = Ωᴴ * realDiag (fun i ↦ c i ^ 2) * Ω := rfl

/-- Factorization $\Theta(\mathfrak{c}) = (\mathfrak{c} \Omega)^\dagger (\mathfrak{c} \Omega)$. -/
theorem dysonMetric_eq_conjTranspose_mul_self (Ω : Matrix n n ℂ) (c : n → ℝ) :
    dysonMetric Ω c = (realDiag c * Ω)ᴴ * (realDiag c * Ω) := by
  calc dysonMetric Ω c
      = Ωᴴ * (realDiag c * realDiag c) * Ω := by
          rw [dysonMetric_def, realDiag_mul_realDiag]
          simp only [sq]
    _ = (Ωᴴ * realDiag c) * (realDiag c * Ω) := by simp only [Matrix.mul_assoc]
    _ = (realDiag c * Ω)ᴴ * (realDiag c * Ω) := by
          rw [conjTranspose_mul, realDiag_conjTranspose]

/-- For invertible $\Omega$ and strictly positive weights $c_i > 0$, `dysonMetric Ω c` is
positive definite. -/
theorem dysonMetric_posDef {Ω : Matrix n n ℂ} (hΩ : IsUnit Ω) {c : n → ℝ} (hc : ∀ i, 0 < c i) :
    (dysonMetric Ω c).PosDef := by
  rw [dysonMetric_eq_conjTranspose_mul_self]
  exact isUnit_conjTranspose_mul_self_posDef ((realDiag_isUnit fun i ↦ ne_of_gt (hc i)).mul hΩ)

/-- Every Dyson diagonalizer $\Omega$ makes $A$ quasi-Hermitian with respect to
$\Theta(\mathfrak{c}) = \Omega^\dagger \mathfrak{c}^2 \Omega$ for every strictly positive
$c : n \to \mathbb{R}$. -/
theorem IsDysonDiagonalization.isQuasiHermitianWith_dysonMetric {A Ω : Matrix n n ℂ} {a : n → ℝ}
    (hdiag : IsDysonDiagonalization A Ω a) {c : n → ℝ} (hc : ∀ i, 0 < c i) :
    A.IsQuasiHermitianWith (dysonMetric Ω c) := by
  rw [dysonMetric_eq_conjTranspose_mul_self]
  have hcUnit : IsUnit (realDiag c) := realDiag_isUnit fun i ↦ ne_of_gt (hc i)
  have hΩ' : IsUnit (realDiag c * Ω) := hcUnit.mul hdiag.1
  rw [isQuasiHermitianWith_conjTranspose_mul_self_iff hΩ']
  have hd_c : IsUnit (realDiag c).det := (isUnit_iff_isUnit_det _).mp hcUnit
  have hcomm : realDiag (fun i ↦ c i * a i) = realDiag (fun i ↦ a i * c i) := by
    congr 1; ext i; ring
  have hsim : (realDiag c * Ω) * A * (realDiag c * Ω)⁻¹ = realDiag a := by
    calc (realDiag c * Ω) * A * (realDiag c * Ω)⁻¹
        = realDiag c * (Ω * A * Ω⁻¹) * (realDiag c)⁻¹ := by
            rw [Matrix.mul_inv_rev]
            simp only [Matrix.mul_assoc]
      _ = (realDiag c * realDiag a) * (realDiag c)⁻¹ := by rw [hdiag.2]
      _ = realDiag a * (realDiag c * (realDiag c)⁻¹) := by
            rw [realDiag_mul_realDiag, hcomm, ← realDiag_mul_realDiag, Matrix.mul_assoc]
      _ = realDiag a := by rw [mul_nonsing_inv _ hd_c, Matrix.mul_one]
  rw [hsim]
  exact realDiag_isHermitian a

/-- **Exhaustiveness of the $N$-parametric metric family**: when $A$ has non-degenerate real
eigenvalues $a_1, \dots, a_N$ (`Function.Injective a`) diagonalized by $\Omega$, every
positive-definite metric $\Theta$ for which $A$ is $\Theta$-quasi-Hermitian has the form
$\Theta = \Omega^\dagger \mathfrak{c}^2 \Omega$ for some strictly positive
$c : n \to \mathbb{R}$. -/
theorem IsDysonDiagonalization.isQuasiHermitianWith_iff_exists_dysonMetric {A Ω : Matrix n n ℂ}
    {a : n → ℝ} (hdiag : IsDysonDiagonalization A Ω a) (hinj : Function.Injective a)
    {Θ : Matrix n n ℂ} :
    A.IsQuasiHermitianWith Θ ↔ ∃ c : n → ℝ, (∀ i, 0 < c i) ∧ Θ = dysonMetric Ω c := by
  refine ⟨fun hΘ ↦ ?_, fun ⟨c, hc, hΘ⟩ ↦ hΘ ▸ hdiag.isQuasiHermitianWith_dysonMetric hc⟩
  have hΩ := hdiag.1
  have hd : IsUnit Ω.det := (isUnit_iff_isUnit_det Ω).mp hΩ
  have hΩinv : IsUnit Ω⁻¹ := isUnit_nonsing_inv_iff.mpr hΩ
  let S : Matrix n n ℂ := (Ω⁻¹)ᴴ * Θ * Ω⁻¹
  have hSpos : S.PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hΩinv).mpr hΘ.posDef_metric
  have hHH : Ωᴴ * (Ω⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul Ω hd, conjTranspose_one]
  have hScomm : realDiag a * S = S * realDiag a := by
    have hconj : (Ω⁻¹)ᴴ * Aᴴ * Ωᴴ = realDiag a := by
      simpa only [conjTranspose_mul, realDiag_conjTranspose, Matrix.mul_assoc]
        using congrArg Matrix.conjTranspose hdiag.2
    calc realDiag a * S
        = ((Ω⁻¹)ᴴ * Aᴴ * Ωᴴ) * ((Ω⁻¹)ᴴ * Θ * Ω⁻¹) := by rw [hconj]
      _ = (Ω⁻¹)ᴴ * Aᴴ * (Ωᴴ * (Ω⁻¹)ᴴ) * Θ * Ω⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Ω⁻¹)ᴴ * (Aᴴ * Θ) * Ω⁻¹ := by rw [hHH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Ω⁻¹)ᴴ * (Θ * A) * Ω⁻¹ := by rw [hΘ.conjTranspose_mul_eq]
      _ = (Ω⁻¹)ᴴ * Θ * (Ω⁻¹ * Ω) * A * Ω⁻¹ := by
            rw [nonsing_inv_mul Ω hd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((Ω⁻¹)ᴴ * Θ * Ω⁻¹) * (Ω * A * Ω⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S * realDiag a := by rw [hdiag.2]
  have hSoff : ∀ i j : n, i ≠ j → S i j = 0 := by
    intro i j hij
    have heq := congrFun (congrFun hScomm i) j
    simp only [Matrix.mul_apply, realDiag_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq'] at heq
    have hne : (a i : ℂ) - (a j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hinj.ne hij))
    exact mul_left_cancel₀ hne (by linear_combination heq)
  have hSdiag_pos : ∀ i : n, 0 < (S i i).re := by
    intro i
    exact (Complex.lt_def.mp (hSpos.diag_pos (i := i))).1
  have hSdiag_im : ∀ i : n, (S i i).im = 0 := by
    intro i
    exact (Complex.lt_def.mp (hSpos.diag_pos (i := i))).2.symm
  refine ⟨fun i ↦ Real.sqrt (S i i).re, fun i ↦ Real.sqrt_pos.mpr (hSdiag_pos i), ?_⟩
  have hSeq : S = realDiag (fun i ↦ Real.sqrt (S i i).re ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [realDiag_apply, Real.sq_sqrt (le_of_lt (hSdiag_pos i)), Complex.ext_iff, hSdiag_im i]
    · simp [realDiag_apply, hij, hSoff i j hij]
  calc Θ = (Ωᴴ * (Ω⁻¹)ᴴ) * Θ * (Ω⁻¹ * Ω) := by
          rw [hHH, nonsing_inv_mul Ω hd, Matrix.one_mul, Matrix.mul_one]
    _ = Ωᴴ * ((Ω⁻¹)ᴴ * Θ * Ω⁻¹) * Ω := by simp only [Matrix.mul_assoc]
    _ = dysonMetric Ω (fun i ↦ Real.sqrt (S i i).re) := by rw [dysonMetric_def, ← hSeq]

/-- **Lemma 1 (sufficiency)**: if two Dyson diagonalizers $\Omega_1, \Omega_2$ of $A_1, A_2$ admit
strictly positive diagonal weights $\mathfrak{c}_1, \mathfrak{c}_2$ with
$\Theta_1(\mathfrak{c}_1) = \Theta_2(\mathfrak{c}_2)$, then $A_1$ and $A_2$ are mutually
compatible. -/
theorem mutuallyCompatible_of_dysonMetric_eq {A₁ A₂ Ω₁ Ω₂ : Matrix n n ℂ} {a₁ a₂ : n → ℝ}
    (hdiag₁ : IsDysonDiagonalization A₁ Ω₁ a₁) (hdiag₂ : IsDysonDiagonalization A₂ Ω₂ a₂)
    {c₁ c₂ : n → ℝ} (hc₁ : ∀ i, 0 < c₁ i) (hc₂ : ∀ i, 0 < c₂ i)
    (heq : dysonMetric Ω₁ c₁ = dysonMetric Ω₂ c₂) :
    MutuallyCompatible A₁ A₂ :=
  ⟨dysonMetric Ω₁ c₁, hdiag₁.isQuasiHermitianWith_dysonMetric hc₁,
    heq ▸ hdiag₂.isQuasiHermitianWith_dysonMetric hc₂⟩

/-- **Lemma 1 (full equivalence for non-degenerate spectra)**: given Dyson diagonalizations
$\Omega_j A_j \Omega_j^{-1} = \mathrm{diag}(a_j)$ with distinct real eigenvalues $a_j$, $A_1$ and
$A_2$ are mutually compatible if and only if there exist strictly positive scaling weights
$c_1, c_2 : n \to \mathbb{R}$ such that $\Theta_1(\mathfrak{c}_1) = \Theta_2(\mathfrak{c}_2)$. -/
theorem mutuallyCompatible_iff_exists_dysonMetric_eq {A₁ A₂ Ω₁ Ω₂ : Matrix n n ℂ} {a₁ a₂ : n → ℝ}
    (hdiag₁ : IsDysonDiagonalization A₁ Ω₁ a₁) (hdiag₂ : IsDysonDiagonalization A₂ Ω₂ a₂)
    (hinj₁ : Function.Injective a₁) (hinj₂ : Function.Injective a₂) :
    MutuallyCompatible A₁ A₂ ↔
      ∃ c₁ c₂ : n → ℝ, (∀ i, 0 < c₁ i) ∧ (∀ i, 0 < c₂ i) ∧
        dysonMetric Ω₁ c₁ = dysonMetric Ω₂ c₂ := by
  refine ⟨fun ⟨Θ, hΘ₁, hΘ₂⟩ ↦ ?_, fun ⟨c₁, c₂, hc₁, hc₂, heq⟩ ↦
    mutuallyCompatible_of_dysonMetric_eq hdiag₁ hdiag₂ hc₁ hc₂ heq⟩
  obtain ⟨c₁, hc₁, rfl⟩ :=
    (hdiag₁.isQuasiHermitianWith_iff_exists_dysonMetric hinj₁).mp hΘ₁
  obtain ⟨c₂, hc₂, heq⟩ :=
    (hdiag₂.isQuasiHermitianWith_iff_exists_dysonMetric hinj₂).mp hΘ₂
  exact ⟨c₁, c₂, hc₁, hc₂, heq⟩

end DysonDiagonalization

/-! ### Section 4.2: Elimination Criteria, Unitarity Criterion (Lemma 2), and Synthesis -/

section CriteriaAndUnitarity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The intertwining matrix $M = \Omega_1 \Omega_2^{-1}$ relating two Dyson diagonalizers. -/
noncomputable def intertwiningMatrix (Ω₁ Ω₂ : Matrix n n ℂ) : Matrix n n ℂ :=
  Ω₁ * Ω₂⁻¹

/-- Definitional expansion of `intertwiningMatrix`. -/
theorem intertwiningMatrix_def (Ω₁ Ω₂ : Matrix n n ℂ) :
    intertwiningMatrix Ω₁ Ω₂ = Ω₁ * Ω₂⁻¹ := rfl

/-- Invertibility of $M = \Omega_1 \Omega_2^{-1}$ when $\Omega_1, \Omega_2$ are invertible. -/
theorem intertwiningMatrix_isUnit {Ω₁ Ω₂ : Matrix n n ℂ} (hΩ₁ : IsUnit Ω₁) (hΩ₂ : IsUnit Ω₂) :
    IsUnit (intertwiningMatrix Ω₁ Ω₂) :=
  hΩ₁.mul (isUnit_nonsing_inv_iff.mpr hΩ₂)

/-- **Elimination identity**: for invertible $\Omega_1, \Omega_2$, metric coincidence
$\Omega_1^\dagger \mathfrak{c}_1^2 \Omega_1 = \Omega_2^\dagger \mathfrak{c}_2^2 \Omega_2$ is
equivalent to $\mathfrak{c}_2^2 = M^\dagger \mathfrak{c}_1^2 M$ with
$M = \Omega_1 \Omega_2^{-1}$. -/
theorem dysonMetric_eq_iff_intertwiningMatrix {Ω₁ Ω₂ : Matrix n n ℂ}
    (hΩ₂ : IsUnit Ω₂) (c₁ c₂ : n → ℝ) :
    dysonMetric Ω₁ c₁ = dysonMetric Ω₂ c₂ ↔
      realDiag (fun i ↦ c₂ i ^ 2) =
        (intertwiningMatrix Ω₁ Ω₂)ᴴ * realDiag (fun i ↦ c₁ i ^ 2) *
          intertwiningMatrix Ω₁ Ω₂ := by
  have hd₂ : IsUnit Ω₂.det := (isUnit_iff_isUnit_det Ω₂).mp hΩ₂
  have hHH : (Ω₂⁻¹)ᴴ * Ω₂ᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv Ω₂ hd₂, conjTranspose_one]
  have hHH' : Ω₂ᴴ * (Ω₂⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul Ω₂ hd₂, conjTranspose_one]
  simp only [dysonMetric_def, intertwiningMatrix_def, conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc realDiag (fun i ↦ c₂ i ^ 2)
        = ((Ω₂⁻¹)ᴴ * Ω₂ᴴ) * (realDiag (fun i ↦ c₂ i ^ 2) * (Ω₂ * Ω₂⁻¹)) := by
            rw [hHH, mul_nonsing_inv Ω₂ hd₂, Matrix.one_mul, Matrix.mul_one]
      _ = (Ω₂⁻¹)ᴴ * (Ω₂ᴴ * (realDiag (fun i ↦ c₂ i ^ 2) * Ω₂)) * Ω₂⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (Ω₂⁻¹)ᴴ * (Ω₁ᴴ * (realDiag (fun i ↦ c₁ i ^ 2) * Ω₁)) * Ω₂⁻¹ := by rw [h]
      _ = (Ω₂⁻¹)ᴴ * (Ω₁ᴴ * (realDiag (fun i ↦ c₁ i ^ 2) * (Ω₁ * Ω₂⁻¹))) := by
            simp only [Matrix.mul_assoc]
  · calc Ω₁ᴴ * (realDiag (fun i ↦ c₁ i ^ 2) * Ω₁)
        = (Ω₂ᴴ * (Ω₂⁻¹)ᴴ) * (Ω₁ᴴ * (realDiag (fun i ↦ c₁ i ^ 2) * (Ω₁ * (Ω₂⁻¹ * Ω₂)))) := by
            rw [hHH', nonsing_inv_mul Ω₂ hd₂, Matrix.one_mul, Matrix.mul_one]
      _ = Ω₂ᴴ * ((Ω₂⁻¹)ᴴ * (Ω₁ᴴ * (realDiag (fun i ↦ c₁ i ^ 2) * (Ω₁ * Ω₂⁻¹)))) * Ω₂ := by
            simp only [Matrix.mul_assoc]
      _ = Ω₂ᴴ * realDiag (fun i ↦ c₂ i ^ 2) * Ω₂ := by rw [← h]
      _ = Ω₂ᴴ * (realDiag (fun i ↦ c₂ i ^ 2) * Ω₂) := by simp only [Matrix.mul_assoc]

/-- **Off-diagonal linear elimination criterion**: for invertible $\Omega_1, \Omega_2$ and positive
squared weights $w_i = c_1(i)^2 > 0$, there exists positive $c_2 : n \to \mathbb{R}$ with
$\Theta_1(\mathfrak{c}_1) = \Theta_2(\mathfrak{c}_2)$ if and only if all strictly upper-triangular
entries $(M^\dagger \mathrm{diag}(w) M)_{m, n}$ vanish for $m < n$. -/
theorem exists_dysonMetric_eq_iff_offDiag_eq_zero [LinearOrder n] {Ω₁ Ω₂ : Matrix n n ℂ}
    (hΩ₁ : IsUnit Ω₁) (hΩ₂ : IsUnit Ω₂) {c₁ : n → ℝ} (hc₁ : ∀ i, 0 < c₁ i) :
    (∃ c₂ : n → ℝ, (∀ i, 0 < c₂ i) ∧ dysonMetric Ω₁ c₁ = dysonMetric Ω₂ c₂) ↔
      ∀ m k : n, m < k →
        ((intertwiningMatrix Ω₁ Ω₂)ᴴ * realDiag (fun i ↦ c₁ i ^ 2) *
          intertwiningMatrix Ω₁ Ω₂) m k = 0 := by
  set M := intertwiningMatrix Ω₁ Ω₂
  set W := realDiag (fun i ↦ c₁ i ^ 2)
  set H := Mᴴ * W * M
  have hHpos : H.PosDef := by
    have hWpos : W.PosDef := realDiag_posDef fun i ↦ sq_pos_of_pos (hc₁ i)
    exact hWpos.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (intertwiningMatrix_isUnit hΩ₁ hΩ₂))
  have hHherm : H.IsHermitian := hHpos.isHermitian
  refine ⟨fun ⟨c₂, _, heq⟩ m k hmk ↦ ?_, fun hoff ↦ ?_⟩
  · have hH : realDiag (fun i ↦ c₂ i ^ 2) = H :=
      (dysonMetric_eq_iff_intertwiningMatrix hΩ₂ c₁ c₂).mp heq
    rw [← hH, realDiag_apply, ite_eq_right]
    exact fun h ↦ absurd h (ne_of_lt hmk)
  · refine ⟨fun i ↦ Real.sqrt (H i i).re, fun i ↦ ?_, ?_⟩
    · exact Real.sqrt_pos.mpr (Complex.lt_def.mp (hHpos.diag_pos (i := i))).1
    · rw [dysonMetric_eq_iff_intertwiningMatrix hΩ₂]
      change realDiag (fun i ↦ Real.sqrt (H i i).re ^ 2) = H
      ext i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [realDiag_apply, ne_of_lt hij, hoff i j hij]
      · have hpos_i : (0 : ℂ) < H i i := hHpos.diag_pos
        simp [realDiag_apply, Real.sq_sqrt (le_of_lt (Complex.lt_def.mp hpos_i).1),
          Complex.ext_iff, (Complex.lt_def.mp hpos_i).2.symm]
      · have hji0 : H j i = 0 := hoff j i hji
        have hij0 : H i j = 0 := by
          have hsym := congrFun (congrFun hHherm.eq i) j
          simpa [conjTranspose_apply, hji0] using hsym.symm
        simp [realDiag_apply, ne_of_gt hji, hij0]

/-- The $2N$-parametric matrix
$\mathcal{U}(\mathfrak{c}_1, \mathfrak{c}_2) = \mathfrak{c}_1 M \mathfrak{c}_2^{-1}$. -/
noncomputable def scaledIntertwiner (Ω₁ Ω₂ : Matrix n n ℂ) (c₁ c₂ : n → ℝ) : Matrix n n ℂ :=
  realDiag c₁ * intertwiningMatrix Ω₁ Ω₂ * (realDiag c₂)⁻¹

/-- Definitional expansion of `scaledIntertwiner`. -/
theorem scaledIntertwiner_def (Ω₁ Ω₂ : Matrix n n ℂ) (c₁ c₂ : n → ℝ) :
    scaledIntertwiner Ω₁ Ω₂ c₁ c₂ =
      realDiag c₁ * intertwiningMatrix Ω₁ Ω₂ * (realDiag c₂)⁻¹ := rfl

/-- **Unitarity equivalence**: for invertible $\Omega_1, \Omega_2$, real weights $c_1$, and positive
weights $c_2$, metric coincidence $\Theta_1(\mathfrak{c}_1) = \Theta_2(\mathfrak{c}_2)$ holds if
and only if $\mathcal{U}(\mathfrak{c}_1, \mathfrak{c}_2) = \mathfrak{c}_1 M \mathfrak{c}_2^{-1}
\in \mathrm{U}(n)$. -/
theorem dysonMetric_eq_iff_scaledIntertwiner_mem_unitaryGroup {Ω₁ Ω₂ : Matrix n n ℂ}
    (hΩ₂ : IsUnit Ω₂) (c₁ : n → ℝ) {c₂ : n → ℝ} (hc₂ : ∀ i, 0 < c₂ i) :
    dysonMetric Ω₁ c₁ = dysonMetric Ω₂ c₂ ↔
      scaledIntertwiner Ω₁ Ω₂ c₁ c₂ ∈ Matrix.unitaryGroup n ℂ := by
  rw [dysonMetric_eq_iff_intertwiningMatrix hΩ₂, Matrix.mem_unitaryGroup_iff']
  set M := intertwiningMatrix Ω₁ Ω₂
  set C₁ := realDiag c₁
  set C₂ := realDiag c₂
  have hC₂unit : IsUnit C₂ := realDiag_isUnit fun i ↦ ne_of_gt (hc₂ i)
  have hd₂ : IsUnit C₂.det := (isUnit_iff_isUnit_det C₂).mp hC₂unit
  have hC₁sq : C₁ᴴ * C₁ = realDiag (fun i ↦ c₁ i ^ 2) := by
    rw [realDiag_conjTranspose, realDiag_mul_realDiag]
    congr 1; ext i; ring
  have hC₂sq : C₂ᴴ * C₂ = realDiag (fun i ↦ c₂ i ^ 2) := by
    rw [realDiag_conjTranspose, realDiag_mul_realDiag]
    congr 1; ext i; ring
  have hHH : (C₂⁻¹)ᴴ * C₂ᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv C₂ hd₂, conjTranspose_one]
  have hHH' : C₂ᴴ * (C₂⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul C₂ hd₂, conjTranspose_one]
  have hUstarU : star (scaledIntertwiner Ω₁ Ω₂ c₁ c₂) * scaledIntertwiner Ω₁ Ω₂ c₁ c₂ =
      (C₂⁻¹)ᴴ * (Mᴴ * realDiag (fun i ↦ c₁ i ^ 2) * M) * C₂⁻¹ := by
    simp only [scaledIntertwiner_def, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C₁ᴴ C₁, hC₁sq]
  rw [hUstarU]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← hC₂sq, ← Matrix.mul_assoc (C₂⁻¹)ᴴ C₂ᴴ C₂, hHH, Matrix.one_mul,
      mul_nonsing_inv C₂ hd₂]
  · calc realDiag (fun i ↦ c₂ i ^ 2) = C₂ᴴ * C₂ := hC₂sq.symm
      _ = C₂ᴴ * 1 * C₂ := by rw [Matrix.mul_one]
      _ = C₂ᴴ * ((C₂⁻¹)ᴴ * (Mᴴ * realDiag (fun i ↦ c₁ i ^ 2) * M) * C₂⁻¹) * C₂ := by rw [← h]
      _ = (C₂ᴴ * (C₂⁻¹)ᴴ) * (Mᴴ * realDiag (fun i ↦ c₁ i ^ 2) * M) * (C₂⁻¹ * C₂) := by
            simp only [Matrix.mul_assoc]
      _ = Mᴴ * realDiag (fun i ↦ c₁ i ^ 2) * M := by
            rw [hHH', nonsing_inv_mul C₂ hd₂, Matrix.one_mul, Matrix.mul_one]

/-- **Lemma 2 (unitarity criterion for mutual compatibility)**: for observables $A_1, A_2$ with
non-degenerate real spectra diagonalized by $\Omega_1, \Omega_2$, $A_1$ and $A_2$ are mutually
compatible if and only if there exist positive diagonal weights $c_1, c_2 : n \to \mathbb{R}$
such that $\mathcal{U}(\mathfrak{c}_1, \mathfrak{c}_2) = \mathfrak{c}_1 M \mathfrak{c}_2^{-1}$
is unitary. -/
theorem mutuallyCompatible_iff_exists_scaledIntertwiner_mem_unitaryGroup
    {A₁ A₂ Ω₁ Ω₂ : Matrix n n ℂ} {a₁ a₂ : n → ℝ}
    (hdiag₁ : IsDysonDiagonalization A₁ Ω₁ a₁) (hdiag₂ : IsDysonDiagonalization A₂ Ω₂ a₂)
    (hinj₁ : Function.Injective a₁) (hinj₂ : Function.Injective a₂) :
    MutuallyCompatible A₁ A₂ ↔
      ∃ c₁ c₂ : n → ℝ, (∀ i, 0 < c₁ i) ∧ (∀ i, 0 < c₂ i) ∧
        scaledIntertwiner Ω₁ Ω₂ c₁ c₂ ∈ Matrix.unitaryGroup n ℂ := by
  rw [mutuallyCompatible_iff_exists_dysonMetric_eq hdiag₁ hdiag₂ hinj₁ hinj₂]
  refine exists_congr fun c₁ ↦ exists_congr fun c₂ ↦
    and_congr_right fun _ ↦ and_congr_right fun hc₂ ↦ ?_
  exact dysonMetric_eq_iff_scaledIntertwiner_mem_unitaryGroup hdiag₂.1 c₁ hc₂

/-- **Constructive synthesis of compatible pairs**: given any unitary matrix
$\mathcal{U} \in \mathrm{U}(n)$, any invertible $\Omega_2 \in M_n(\mathbb{C})$, positive weights
$c_1, c_2 : n \to \mathbb{R}$, and real eigenvalue functions $a_1, a_2 : n \to \mathbb{R}$,
setting $\Omega_1 = \mathfrak{c}_1^{-1} \mathcal{U} \mathfrak{c}_2 \Omega_2$,
$A_1 = \Omega_1^{-1} \mathrm{diag}(a_1) \Omega_1$, and
$A_2 = \Omega_2^{-1} \mathrm{diag}(a_2) \Omega_2$ produces a mutually compatible pair $(A_1, A_2)$
sharing the physical metric $\Theta = \Omega_1^\dagger \mathfrak{c}_1^2 \Omega_1$. -/
theorem constructive_compatible_of_unitary {U Ω₂ : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hΩ₂ : IsUnit Ω₂)
    {c₁ c₂ : n → ℝ} (hc₁ : ∀ i, 0 < c₁ i) (hc₂ : ∀ i, 0 < c₂ i)
    (a₁ a₂ : n → ℝ) :
    let Ω₁ := (realDiag c₁)⁻¹ * U * realDiag c₂ * Ω₂
    let A₁ := Ω₁⁻¹ * realDiag a₁ * Ω₁
    let A₂ := Ω₂⁻¹ * realDiag a₂ * Ω₂
    MutuallyCompatible A₁ A₂ := by
  intro Ω₁ A₁ A₂
  have hC₁unit : IsUnit (realDiag c₁) := realDiag_isUnit fun i ↦ ne_of_gt (hc₁ i)
  have hC₂unit : IsUnit (realDiag c₂) := realDiag_isUnit fun i ↦ ne_of_gt (hc₂ i)
  have hUunit : IsUnit U := isUnit_iff_exists.mpr
    ⟨star U, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff'.mp hU⟩
  have hΩ₁ : IsUnit Ω₁ :=
    (((isUnit_nonsing_inv_iff.mpr hC₁unit).mul hUunit).mul hC₂unit).mul hΩ₂
  have hd₁ : IsUnit Ω₁.det := (isUnit_iff_isUnit_det Ω₁).mp hΩ₁
  have hd₂ : IsUnit Ω₂.det := (isUnit_iff_isUnit_det Ω₂).mp hΩ₂
  have hdC₁ : IsUnit (realDiag c₁).det := (isUnit_iff_isUnit_det _).mp hC₁unit
  have hdC₂ : IsUnit (realDiag c₂).det := (isUnit_iff_isUnit_det _).mp hC₂unit
  have hdiag₁ : IsDysonDiagonalization A₁ Ω₁ a₁ := by
    refine ⟨hΩ₁, ?_⟩
    calc Ω₁ * A₁ * Ω₁⁻¹
        = (Ω₁ * Ω₁⁻¹) * realDiag a₁ * (Ω₁ * Ω₁⁻¹) := by simp only [A₁, Matrix.mul_assoc]
      _ = realDiag a₁ := by rw [mul_nonsing_inv Ω₁ hd₁, Matrix.one_mul, Matrix.mul_one]
  have hdiag₂ : IsDysonDiagonalization A₂ Ω₂ a₂ := by
    refine ⟨hΩ₂, ?_⟩
    calc Ω₂ * A₂ * Ω₂⁻¹
        = (Ω₂ * Ω₂⁻¹) * realDiag a₂ * (Ω₂ * Ω₂⁻¹) := by simp only [A₂, Matrix.mul_assoc]
      _ = realDiag a₂ := by rw [mul_nonsing_inv Ω₂ hd₂, Matrix.one_mul, Matrix.mul_one]
  have hscaled : scaledIntertwiner Ω₁ Ω₂ c₁ c₂ = U := by
    calc scaledIntertwiner Ω₁ Ω₂ c₁ c₂
        = (realDiag c₁ * (realDiag c₁)⁻¹) * U *
            (realDiag c₂ * ((Ω₂ * Ω₂⁻¹) * (realDiag c₂)⁻¹)) := by
          simp only [scaledIntertwiner_def, intertwiningMatrix_def, Ω₁, Matrix.mul_assoc]
      _ = (realDiag c₁ * (realDiag c₁)⁻¹) * U * (realDiag c₂ * (realDiag c₂)⁻¹) := by
          rw [mul_nonsing_inv Ω₂ hd₂, Matrix.one_mul]
      _ = U := by
          rw [mul_nonsing_inv _ hdC₁, mul_nonsing_inv _ hdC₂, Matrix.one_mul, Matrix.mul_one]
  have heq : dysonMetric Ω₁ c₁ = dysonMetric Ω₂ c₂ :=
    (dysonMetric_eq_iff_scaledIntertwiner_mem_unitaryGroup hΩ₂ c₁ hc₂).mpr (hscaled ▸ hU)
  exact mutuallyCompatible_of_dysonMetric_eq hdiag₁ hdiag₂ hc₁ hc₂ heq

/-- Four-parameter skew-Hermitian $2 \times 2$ matrix generator
$\begin{pmatrix} i\alpha & i\gamma + \delta \\ i\gamma - \delta & i\beta \end{pmatrix}$. -/
noncomputable def twoByTwoUnitaryGenerator (α β γ δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => Complex.I * (α : ℂ)
    | 0, 1 => Complex.I * (γ : ℂ) + (δ : ℂ)
    | 1, 0 => Complex.I * (γ : ℂ) - (δ : ℂ)
    | 1, 1 => Complex.I * (β : ℂ)

/-- `twoByTwoUnitaryGenerator α β γ δ` is skew-Hermitian ($K^\dagger = -K$). -/
theorem twoByTwoUnitaryGenerator_conjTranspose (α β γ δ : ℝ) :
    (twoByTwoUnitaryGenerator α β γ δ)ᴴ = -twoByTwoUnitaryGenerator α β γ δ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoByTwoUnitaryGenerator, conjTranspose_apply, mul_comm, sub_eq_add_neg, add_comm]

/-- **Two-by-two unitary exponential ansatz**: for all real parameters $\alpha, \beta, \gamma,
\delta \in \mathbb{R}$, $\exp\begin{pmatrix} i\alpha & i\gamma + \delta \\ i\gamma - \delta &
i\beta \end{pmatrix}$ belongs to $\mathrm{U}(2)$. -/
theorem exp_twoByTwoUnitaryGenerator_mem_unitaryGroup (α β γ δ : ℝ) :
    NormedSpace.exp (twoByTwoUnitaryGenerator α β γ δ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  set K := twoByTwoUnitaryGenerator α β γ δ
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    twoByTwoUnitaryGenerator_conjTranspose,
    ← Matrix.exp_add_of_commute K (-K) (Commute.neg_right (Commute.refl K)),
    add_neg_cancel, NormedSpace.exp_zero]

end CriteriaAndUnitarity

/-! ### Section 5 (Conclusion): Generalization to $K$-Tuples of Observables -/

section MultiObservable

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- **$K$-observable metric-coincidence criterion**: for a family $\{A_j\}_{j \in \iota}$ with a
reference index $j_0 \in \iota$ and non-degenerate Dyson diagonalizations $(\Omega_j, a_j)$,
all $A_j$ are simultaneously quasi-Hermitian with respect to a single shared metric $\Theta$ if
and only if there exist positive diagonal weights $\{c_j\}_{j \in \iota}$ such that
$\Theta_j(\mathfrak{c}_j) = \Theta_{j_0}(\mathfrak{c}_{j_0})$ for all $j \in \iota$. -/
theorem familyMutuallyCompatible_iff_exists_dysonMetric_eq
    {A : ι → Matrix n n ℂ} {Ω : ι → Matrix n n ℂ} {a : ι → n → ℝ}
    (j₀ : ι)
    (hdiag : ∀ j : ι, IsDysonDiagonalization (A j) (Ω j) (a j))
    (hinj : ∀ j : ι, Function.Injective (a j)) :
    FamilyMutuallyCompatible A ↔
      ∃ c : ι → n → ℝ, (∀ j i, 0 < c j i) ∧
        ∀ j : ι, dysonMetric (Ω j) (c j) = dysonMetric (Ω j₀) (c j₀) := by
  refine ⟨fun ⟨Θ, hΘ⟩ ↦ ?_, fun ⟨c, hc, heq⟩ ↦ ?_⟩
  · have hex : ∀ j : ι, ∃ cj : n → ℝ, (∀ i, 0 < cj i) ∧ Θ = dysonMetric (Ω j) cj :=
      fun j ↦ ((hdiag j).isQuasiHermitianWith_iff_exists_dysonMetric (hinj j)).mp (hΘ j)
    choose c hc hΘeq using hex
    exact ⟨c, hc, fun j ↦ (hΘeq j).symm.trans (hΘeq j₀)⟩
  · refine ⟨dysonMetric (Ω j₀) (c j₀), fun j ↦ ?_⟩
    rw [← heq j]
    exact (hdiag j).isQuasiHermitianWith_dysonMetric (hc j)

/-- **$K$-observable off-diagonal linear criterion**: for a family $\{A_j\}_{j \in \iota}$ with
non-degenerate Dyson diagonalizations $(\Omega_j, a_j)$ and reference index $j_0 \in \iota$,
mutual compatibility holds if and only if there exist positive weights $c_{j_0} : n \to \mathbb{R}$
such that for every $j \neq j_0$, the $N(N-1)/2$ strictly upper-triangular entries of
$(M_{j, j_0}^\dagger \mathfrak{c}_{j_0}^2 M_{j, j_0})$ vanish, where
$M_{j, j_0} = \Omega_{j_0} \Omega_j^{-1}$. -/
theorem familyMutuallyCompatible_iff_exists_offDiag_eq_zero [LinearOrder n]
    {A : ι → Matrix n n ℂ} {Ω : ι → Matrix n n ℂ} {a : ι → n → ℝ}
    (j₀ : ι)
    (hdiag : ∀ j : ι, IsDysonDiagonalization (A j) (Ω j) (a j))
    (hinj : ∀ j : ι, Function.Injective (a j)) :
    FamilyMutuallyCompatible A ↔
      ∃ c₀ : n → ℝ, (∀ i, 0 < c₀ i) ∧
        ∀ j : ι, j ≠ j₀ → ∀ m k : n, m < k →
          ((intertwiningMatrix (Ω j₀) (Ω j))ᴴ * realDiag (fun i ↦ c₀ i ^ 2) *
            intertwiningMatrix (Ω j₀) (Ω j)) m k = 0 := by
  classical
  rw [familyMutuallyCompatible_iff_exists_dysonMetric_eq j₀ hdiag hinj]
  refine ⟨fun ⟨c, hc, heq⟩ ↦ ⟨c j₀, hc j₀, fun j _ m k hmk ↦ ?_⟩, fun ⟨c₀, hc₀, hoff⟩ ↦ ?_⟩
  · exact (exists_dysonMetric_eq_iff_offDiag_eq_zero (hdiag j₀).1 (hdiag j).1 (hc j₀)).mp
      ⟨c j, hc j, (heq j).symm⟩ m k hmk
  · have hex : ∀ j : ι, ∃ cj : n → ℝ, (∀ i, 0 < cj i) ∧
        dysonMetric (Ω j₀) c₀ = dysonMetric (Ω j) cj := by
      intro j
      by_cases hj : j = j₀
      · subst hj; exact ⟨c₀, hc₀, rfl⟩
      · exact (exists_dysonMetric_eq_iff_offDiag_eq_zero (hdiag j₀).1 (hdiag j).1 hc₀).mpr
          (hoff j hj)
    choose c hc heq using hex
    refine ⟨fun j ↦ if j = j₀ then c₀ else c j, fun j i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only
      split_ifs
      · exact hc₀ i
      · exact hc j i
    · dsimp only
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj, (heq j).symm]

end MultiObservable

end Papers.arxiv_2505_00791
