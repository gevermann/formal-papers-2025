module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multipartite `k`-Separable Quantum States and Entanglement Predicates

Foundational definitions, Frobenius-norm bounds, and convex-geometric properties of multipartite
`k`-separable pure and mixed quantum states for finite-dimensional multipartite entanglement
certification (`arXiv:2507.17435v3`), proved under standard Lean axioms.

## Main declarations

- **Pure state projectors and Frobenius norm bounds**: `pureProjector`,
  `isHermitian_pureProjector`, `posSemidef_pureProjector`, `trace_pureProjector`,
  `isDensityMatrix_pureProjector_iff`, `frobenius_norm_pureProjector`,
  `re_trace_mul_pureProjector`, `frobenius_norm_le_one_of_isDensityMatrix`, and
  `re_abs_trace_mul_le_frobenius_norm`.
- **Multipartite `k`-separable pure and mixed states**: `IsPartitionProductVec`,
  `IsKSeparablePure`, `kSeparablePureStates`, `kSeparableStates`, `convex_kSeparableStates`,
  `pureProjector_prod_eq_piKronecker`, `isKSeparablePure_card_iff`, `maximallyMixedState`,
  `maximallyMixedState_mem_kSeparableStates`, `isCompact_kSeparablePureStates`,
  `isCompact_kSeparableStates`, `isClosed_kSeparableStates`, and
  `extremePoints_kSeparableStates_subset_pure`.
- **Entanglement and genuine multipartite entanglement (GME)**: `IsKSeparable`, `IsKEntangled`,
  `IsMultipartiteEntangled`, `IsGME`, and `IsGME.isMultipartiteEntangled`.

## Source correspondence

Read against `LHPD25_v3.tex` (`arXiv:2507.17435v3`):
- Lines 171-177 and Appendix B (`\label{app:gme}`, lines 1146-1156): `pureProjector`,
  `IsPartitionProductVec`, `IsKSeparablePure`, `kSeparablePureStates`, `kSeparableStates`,
  `convex_kSeparableStates`, `isKSeparablePure_card_iff`, `IsKSeparable`, `IsKEntangled`,
  `IsMultipartiteEntangled`, `IsGME`, and `IsGME.isMultipartiteEntangled`.
- Lines 209-211 and 343-348: `extremePoints_kSeparableStates_subset_pure`, `maximallyMixedState`,
  and `maximallyMixedState_mem_kSeparableStates`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Pure state projectors and Frobenius norm bounds -/

section PureProjector

variable {m : Type*}

/-- Rank-one projector `|ψ⟩⟨ψ|` associated with a state vector `ψ : m → ℂ`, with `(x, y)` entry
`ψ x * star (ψ y)`. -/
def pureProjector (ψ : m → ℂ) : Matrix m m ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- Explicit outer-product formula for `pureProjector`. -/
theorem pureProjector_def (ψ : m → ℂ) : pureProjector ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

/-- Matrix entry `(x, y)` of `pureProjector ψ`. -/
@[simp] theorem pureProjector_apply (ψ : m → ℂ) (x y : m) :
    pureProjector ψ x y = ψ x * star (ψ y) := by rfl

/-- The rank-one projector of the zero vector is the zero matrix. -/
@[simp] theorem pureProjector_zero : pureProjector (0 : m → ℂ) = 0 := by
  ext x y; simp

/-- Every pure-state projector is invariant under conjugate transposition. -/
@[simp] theorem conjTranspose_pureProjector (ψ : m → ℂ) :
    (pureProjector ψ)ᴴ = pureProjector ψ := by
  ext x y; simp [mul_comm]

/-- Every pure-state projector `pureProjector ψ` is Hermitian. -/
theorem isHermitian_pureProjector (ψ : m → ℂ) : (pureProjector ψ).IsHermitian :=
  conjTranspose_pureProjector ψ

/-- Every pure-state projector `pureProjector ψ` is positive semidefinite. -/
theorem posSemidef_pureProjector (ψ : m → ℂ) : (pureProjector ψ).PosSemidef := by
  refine ⟨isHermitian_pureProjector ψ, fun x ↦ ?_⟩
  have hquad :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * pureProjector ψ i j * xj) =
        (x.sum fun i xi ↦ star xi * ψ i) * star (x.sum fun j xj ↦ star xj * ψ j) := by
    simp only [Finsupp.sum, pureProjector_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad, mul_comm]
  exact star_mul_self_nonneg _

variable [Fintype m]

/-- The trace of `pureProjector ψ` equals the squared `ℓ²` norm `∑ x, ‖ψ x‖ ^ 2` coerced to `ℂ`. -/
theorem trace_pureProjector (ψ : m → ℂ) :
    (pureProjector ψ).trace = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureProjector_apply, RCLike.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

/-- The real part of the trace of `pureProjector ψ` equals `∑ x, ‖ψ x‖ ^ 2`. -/
@[simp] theorem re_trace_pureProjector (ψ : m → ℂ) :
    ((pureProjector ψ).trace).re = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [trace_pureProjector, Complex.ofReal_re]

/-- `pureProjector ψ` is a quantum density matrix if and only if `∑ x, ‖ψ x‖ ^ 2 = 1`. -/
@[simp] theorem isDensityMatrix_pureProjector_iff {ψ : m → ℂ} :
    (pureProjector ψ).IsDensityMatrix ↔ ∑ x, ‖ψ x‖ ^ 2 = 1 := by
  rw [Matrix.isDensityMatrix_iff, trace_pureProjector, Complex.ofReal_eq_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨posSemidef_pureProjector ψ, h⟩⟩

/-- If `∑ x, ‖ψ x‖ ^ 2 = 1`, then `pureProjector ψ` is a density matrix. -/
theorem isDensityMatrix_pureProjector {ψ : m → ℂ} (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    (pureProjector ψ).IsDensityMatrix :=
  isDensityMatrix_pureProjector_iff.mpr hψ

/-- Squared Frobenius norm of `pureProjector ψ`. -/
theorem frobenius_norm_sq_pureProjector (ψ : m → ℂ) :
    ‖pureProjector ψ‖ ^ 2 = (∑ x, ‖ψ x‖ ^ 2) ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, sq, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [pureProjector_apply, Complex.normSq_eq_norm_sq, norm_mul, norm_star, mul_pow]

/-- Frobenius norm of `pureProjector ψ`. -/
theorem frobenius_norm_pureProjector (ψ : m → ℂ) :
    ‖pureProjector ψ‖ = ∑ x, ‖ψ x‖ ^ 2 := by
  have hsum : 0 ≤ ∑ x, ‖ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (sq_eq_sq₀ (norm_nonneg _) hsum).mp (frobenius_norm_sq_pureProjector ψ)

/-- Trace expectation identity `Tr(A |ψ⟩⟨ψ|) = ⟨ψ, A ψ⟩`. -/
theorem trace_mul_pureProjector (A : Matrix m m ℂ) (ψ : m → ℂ) :
    (A * pureProjector ψ).trace = star ψ ⬝ᵥ A.mulVec ψ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureProjector_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Trace expectation identity `Tr(|ψ⟩⟨ψ| A) = ⟨ψ, A ψ⟩`. -/
theorem trace_pureProjector_mul (ψ : m → ℂ) (A : Matrix m m ℂ) :
    (pureProjector ψ * A).trace = star ψ ⬝ᵥ A.mulVec ψ := by
  rw [Matrix.trace_mul_comm, trace_mul_pureProjector]

/-- Real-part trace expectation identity `Re Tr(A |ψ⟩⟨ψ|) = Re ⟨ψ, A ψ⟩`. -/
theorem re_trace_mul_pureProjector (A : Matrix m m ℂ) (ψ : m → ℂ) :
    ((A * pureProjector ψ).trace).re = (star ψ ⬝ᵥ A.mulVec ψ).re := by
  rw [trace_mul_pureProjector]

/-- Every quantum state (density matrix) has Frobenius norm at most `1`. -/
theorem frobenius_norm_le_one_of_isDensityMatrix {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ‖ρ‖ ≤ 1 := by
  classical
  have hsq : ‖ρ‖ ^ 2 ≤ 1 ^ 2 := by
    have hnorm : ‖ρ‖ ^ 2 = ((ρ ^ 2).trace).re := by
      have hre := norm_sq_eq_re_inner (𝕜 := ℂ) ρ
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hρ.isHermitian.eq, ← sq,
        RCLike.re_to_complex] at hre
      exact hre
    have htr2 : ((ρ ^ 2).trace).re = ∑ j, hρ.isHermitian.eigenvalues j ^ 2 := by
      have h2 := congrArg Complex.re (hρ.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2)
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        Complex.ofReal_re] at h2
      exact h2
    have htr1 : ∑ j, hρ.isHermitian.eigenvalues j = 1 := by
      have h1 := congrArg Complex.re (hρ.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1)
      rw [pow_one, hρ.trace, Complex.one_re] at h1
      simp only [pow_one, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum,
        Complex.ofReal_re] at h1
      exact h1.symm
    have hnn : ∀ j, 0 ≤ hρ.isHermitian.eigenvalues j := hρ.posSemidef.eigenvalues_nonneg
    rw [hnorm, htr2, one_pow, ← htr1]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hjle : hρ.isHermitian.eigenvalues j ≤ 1 := by
      rw [← htr1]
      exact Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)
    nlinarith [hnn j]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma frobenius_norm_conjTranspose (A : Matrix m m ℂ) : ‖Aᴴ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.normSq_conj]
  exact Finset.sum_comm

/-- For any operator `A` and density matrix `ρ`, `|Re Tr(A ρ)| ≤ ‖A‖` in Frobenius norm. -/
theorem re_abs_trace_mul_le_frobenius_norm (A : Matrix m m ℂ) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) :
    |((A * ρ).trace).re| ≤ ‖A‖ := by
  have htr : (A * ρ).trace = ⟪Aᴴ, ρ⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    |((A * ρ).trace).re| ≤ ‖(A * ρ).trace‖ := Complex.abs_re_le_norm _
    _ = ‖⟪Aᴴ, ρ⟫_ℂ‖ := by rw [htr]
    _ ≤ ‖Aᴴ‖ * ‖ρ‖ := norm_inner_le_norm Aᴴ ρ
    _ = ‖A‖ * ‖ρ‖ := by rw [frobenius_norm_conjTranspose]
    _ ≤ ‖A‖ * 1 :=
      mul_le_mul_of_nonneg_left (frobenius_norm_le_one_of_isDensityMatrix hρ) (norm_nonneg A)
    _ = ‖A‖ := mul_one ‖A‖

end PureProjector

/-! ### 2. Multipartite `k`-separable pure and mixed states -/

section KSeparable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def partitionPiEquiv (α : ι → Type*) (P : Finpartition (Finset.univ : Finset ι)) :
    (∀ i : ι, α i) ≃ ∀ B : P.parts, ∀ i : B.1, α i where
  toFun x B i := x i.1
  invFun y i :=
    y ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ ⟨i, P.mem_part (Finset.mem_univ i)⟩
  left_inv _ := rfl
  right_inv y := by
    funext ⟨B, hB⟩ ⟨i, hi⟩
    have hpart : P.part i = B := P.part_eq_of_mem hB hi
    subst hpart; rfl

/-- A multipartite state vector `ψ : (∀ i, α i) → ℂ` is a product vector with respect to a
partition `P` of `Finset.univ` if it factors into unit-norm block state vectors across `P.parts`. -/
def IsPartitionProductVec (α : ι → Type*) [∀ i, Fintype (α i)]
    (P : Finpartition (Finset.univ : Finset ι)) (ψ : (∀ i, α i) → ℂ) : Prop :=
  ∃ φ : ∀ B : P.parts, (∀ i : B.1, α i) → ℂ,
    (∀ B, ∑ y, ‖φ B y‖ ^ 2 = 1) ∧ ∀ x, ψ x = ∏ B : P.parts, φ B (fun i ↦ x i.1)

/-- Definitional equation for `IsPartitionProductVec`. -/
theorem isPartitionProductVec_def (α : ι → Type*) [∀ i, Fintype (α i)]
    (P : Finpartition (Finset.univ : Finset ι)) (ψ : (∀ i, α i) → ℂ) :
    IsPartitionProductVec α P ψ =
      (∃ φ : ∀ B : P.parts, (∀ i : B.1, α i) → ℂ,
        (∀ B, ∑ y, ‖φ B y‖ ^ 2 = 1) ∧ ∀ x, ψ x = ∏ B : P.parts, φ B (fun i ↦ x i.1)) := by rfl

/-- Characterization of `IsPartitionProductVec` in terms of normalized block state vectors. -/
theorem isPartitionProductVec_iff {α : ι → Type*} [∀ i, Fintype (α i)]
    {P : Finpartition (Finset.univ : Finset ι)} {ψ : (∀ i, α i) → ℂ} :
    IsPartitionProductVec α P ψ ↔
      ∃ φ : ∀ B : P.parts, (∀ i : B.1, α i) → ℂ,
        (∀ B, ∑ y, ‖φ B y‖ ^ 2 = 1) ∧ ∀ x, ψ x = ∏ B : P.parts, φ B (fun i ↦ x i.1) := by rfl

/-- Every partition-product vector with normalized block factors has unit global `ℓ²` norm. -/
theorem IsPartitionProductVec.sum_norm_sq_eq_one {α : ι → Type*} [∀ i, Fintype (α i)]
    {P : Finpartition (Finset.univ : Finset ι)} {ψ : (∀ i, α i) → ℂ}
    (hψ : IsPartitionProductVec α P ψ) :
    ∑ x, ‖ψ x‖ ^ 2 = 1 := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := hψ
  have hterm : ∀ x, ‖ψ x‖ ^ 2 = ∏ B : P.parts, ‖φ B ((partitionPiEquiv α P x) B)‖ ^ 2 := by
    intro x; rw [hφ_eq x, norm_prod, ← Finset.prod_pow]; rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp (partitionPiEquiv α P)
    (fun y : ∀ B : P.parts, ∀ i : B.1, α i ↦ ∏ B : P.parts, ‖φ B (y B)‖ ^ 2)]
  rw [← Fintype.prod_sum (fun (B : P.parts) y ↦ ‖φ B y‖ ^ 2)]
  exact Finset.prod_eq_one fun B _ ↦ hφ_norm B

/-- The rank-one projector of a partition-product vector is a density matrix. -/
theorem IsPartitionProductVec.isDensityMatrix_pureProjector {α : ι → Type*} [∀ i, Fintype (α i)]
    {P : Finpartition (Finset.univ : Finset ι)} {ψ : (∀ i, α i) → ℂ}
    (hψ : IsPartitionProductVec α P ψ) :
    (pureProjector ψ).IsDensityMatrix :=
  isDensityMatrix_pureProjector_iff.mpr hψ.sum_norm_sq_eq_one

/-- A density operator `ρ` is a *`k`-separable pure state* if `ρ = |ψ⟩⟨ψ|` for a state vector `ψ`
that factors across a partition of `Finset.univ` into at least `k` parts. -/
def IsKSeparablePure (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop :=
  ∃ (P : Finpartition (Finset.univ : Finset ι)) (ψ : (∀ i, α i) → ℂ),
    k ≤ P.parts.card ∧ IsPartitionProductVec α P ψ ∧ ρ = pureProjector ψ

/-- Definitional equation for `IsKSeparablePure`. -/
theorem isKSeparablePure_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    IsKSeparablePure α k ρ =
      (∃ (P : Finpartition (Finset.univ : Finset ι)) (ψ : (∀ i, α i) → ℂ),
        k ≤ P.parts.card ∧ IsPartitionProductVec α P ψ ∧ ρ = pureProjector ψ) := by rfl

/-- Characterization of `IsKSeparablePure` via partitions into at least `k` blocks. -/
theorem isKSeparablePure_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    IsKSeparablePure α k ρ ↔
      ∃ (P : Finpartition (Finset.univ : Finset ι)) (ψ : (∀ i, α i) → ℂ),
        k ≤ P.parts.card ∧ IsPartitionProductVec α P ψ ∧ ρ = pureProjector ψ := by rfl

/-- Every `k`-separable pure state is a density matrix. -/
theorem IsKSeparablePure.isDensityMatrix {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsKSeparablePure α k ρ) :
    ρ.IsDensityMatrix := by
  obtain ⟨_, _, -, hψ, rfl⟩ := hρ
  exact hψ.isDensityMatrix_pureProjector

/-- Antitonicity in `k`: if `k₁ ≤ k₂`, every `k₂`-separable pure state is `k₁`-separable. -/
theorem IsKSeparablePure.mono {α : ι → Type*} [∀ i, Fintype (α i)] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsKSeparablePure α k₂ ρ) :
    IsKSeparablePure α k₁ ρ := by
  obtain ⟨P, ψ, hcard, hψ, rfl⟩ := hρ
  exact ⟨P, ψ, hk.trans hcard, hψ, rfl⟩

/-- Set of `k`-separable pure quantum states on `∀ i, α i`. -/
def kSeparablePureStates (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    Set (Matrix (∀ i, α i) (∀ i, α i) ℂ) :=
  {ρ | IsKSeparablePure α k ρ}

/-- Definitional equation for `kSeparablePureStates`. -/
theorem kSeparablePureStates_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    kSeparablePureStates α k = {ρ | IsKSeparablePure α k ρ} := by rfl

/-- Membership in `kSeparablePureStates α k` is equivalent to `IsKSeparablePure α k`. -/
@[simp] theorem mem_kSeparablePureStates_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    ρ ∈ kSeparablePureStates α k ↔ IsKSeparablePure α k ρ := by rfl

/-- Set `𝒮_k` of `k`-separable mixed quantum states on `∀ i, α i`, defined as the real convex hull
of `kSeparablePureStates α k`. -/
def kSeparableStates (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    Set (Matrix (∀ i, α i) (∀ i, α i) ℂ) :=
  convexHull ℝ (kSeparablePureStates α k)

/-- Definitional equation for `kSeparableStates`. -/
theorem kSeparableStates_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    kSeparableStates α k = convexHull ℝ (kSeparablePureStates α k) := by rfl

/-- Membership characterization of `kSeparableStates α k` via `convexHull ℝ`. -/
theorem mem_kSeparableStates_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    ρ ∈ kSeparableStates α k ↔ ρ ∈ convexHull ℝ (kSeparablePureStates α k) := by rfl

/-- Every `k`-separable pure state belongs to `kSeparableStates α k`. -/
theorem kSeparablePureStates_subset_kSeparableStates (α : ι → Type*) [∀ i, Fintype (α i)]
    (k : ℕ) :
    kSeparablePureStates α k ⊆ kSeparableStates α k :=
  subset_convexHull ℝ (kSeparablePureStates α k)

/-- The set `𝒮_k` of `k`-separable mixed quantum states is convex over `ℝ`. -/
theorem convex_kSeparableStates (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    Convex ℝ (kSeparableStates α k) :=
  convex_convexHull ℝ (kSeparablePureStates α k)

/-- Every element of `kSeparablePureStates α k` is a density matrix. -/
theorem isDensityMatrix_of_mem_kSeparablePureStates {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ ∈ kSeparablePureStates α k) :
    ρ.IsDensityMatrix :=
  IsKSeparablePure.isDensityMatrix hρ

/-- Every `k`-separable mixed state in `kSeparableStates α k` is a density matrix. -/
theorem isDensityMatrix_of_mem_kSeparableStates {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ ∈ kSeparableStates α k) :
    ρ.IsDensityMatrix :=
  convexHull_min (fun _ h ↦ isDensityMatrix_of_mem_kSeparablePureStates h)
    Matrix.convex_setOf_isDensityMatrix hρ

/-- Inclusion hierarchy of pure `k`-separable state sets for `k₁ ≤ k₂`. -/
theorem kSeparablePureStates_subset_of_le (α : ι → Type*) [∀ i, Fintype (α i)] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    kSeparablePureStates α k₂ ⊆ kSeparablePureStates α k₁ :=
  fun _ hρ ↦ IsKSeparablePure.mono hk hρ

/-- Inclusion hierarchy of mixed `k`-separable state sets for `k₁ ≤ k₂`. -/
theorem kSeparableStates_subset_of_le (α : ι → Type*) [∀ i, Fintype (α i)] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    kSeparableStates α k₂ ⊆ kSeparableStates α k₁ :=
  convexHull_mono (kSeparablePureStates_subset_of_le α hk)

omit [DecidableEq ι] in
/-- The rank-one projector of a sitewise product vector equals the multi-factor Kronecker product
of the sitewise rank-one projectors. -/
theorem pureProjector_prod_eq_piKronecker {α : ι → Type*} (φ : ∀ i, α i → ℂ) :
    pureProjector (fun x : ∀ i, α i ↦ ∏ i, φ i (x i)) =
      Matrix.piKronecker (fun i ↦ pureProjector (φ i)) := by
  ext x y
  simp [pureProjector_apply, Matrix.piKronecker_apply, star_prod, Finset.prod_mul_distrib]

private lemma finpartition_eq_bot_of_card_le {P : Finpartition (Finset.univ : Finset ι)}
    (hcard : Fintype.card ι ≤ P.parts.card) :
    P = ⊥ := by
  have hle : P.parts.card ≤ Fintype.card ι := by simpa using P.card_parts_le_card
  have hce : P.parts.card = Fintype.card ι := le_antisymm hle hcard
  have hsum : ∑ B ∈ P.parts, B.card = ∑ _B ∈ P.parts, 1 := by
    rw [P.sum_card_parts, Finset.card_univ, Finset.sum_const, smul_eq_mul, mul_one, hce]
  have h1le : ∀ B ∈ P.parts, 1 ≤ B.card := fun B hB ↦ (P.nonempty_of_mem_parts hB).card_pos
  have hone : ∀ B ∈ P.parts, B.card = 1 :=
    fun B hB ↦ ((Finset.sum_eq_sum_iff_of_le h1le).mp hsum.symm B hB).symm
  have hsub : P.parts ⊆ (⊥ : Finpartition (Finset.univ : Finset ι)).parts := by
    intro B hB
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hone B hB)
    exact Finpartition.mem_bot_iff.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hbot_card : (⊥ : Finpartition (Finset.univ : Finset ι)).parts.card ≤ P.parts.card := by
    rw [Finpartition.card_bot, Finset.card_univ, hce]
  exact Finpartition.ext (Finset.eq_of_subset_of_card_le hsub hbot_card)

private def botPartsEquiv : ι ≃ (⊥ : Finpartition (Finset.univ : Finset ι)).parts :=
  Equiv.ofBijective
    (fun i ↦ ⟨{i}, Finpartition.mem_bot_iff.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun _ _ h ↦ Finset.singleton_injective (Subtype.mk.inj h), fun ⟨B, hB⟩ ↦ by
      obtain ⟨i, -, rfl⟩ := Finpartition.mem_bot_iff.mp hB
      exact ⟨i, rfl⟩⟩

private def singletonPiEquiv (α : ι → Type*) (i : ι) :
    (∀ j : ({i} : Finset ι), α j) ≃ α i where
  toFun y := y ⟨i, Finset.mem_singleton_self i⟩
  invFun a j := cast (congrArg α (Finset.mem_singleton.mp j.2).symm) a
  left_inv y := by
    funext ⟨j, hj⟩
    rcases Finset.mem_singleton.mp hj with rfl; rfl
  right_inv _ := rfl

/-- Full separability (`k = Fintype.card ι`) holds for a pure state `ρ` if and only if `ρ` is the
multi-factor Kronecker product of normalized local pure-state projectors. -/
theorem isKSeparablePure_card_iff (α : ι → Type*) [∀ i, Fintype (α i)]
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    IsKSeparablePure α (Fintype.card ι) ρ ↔
      ∃ φ : ∀ i, α i → ℂ,
        (∀ i, ∑ a, ‖φ i a‖ ^ 2 = 1) ∧ ρ = Matrix.piKronecker (fun i ↦ pureProjector (φ i)) := by
  rw [isKSeparablePure_iff]
  constructor
  · rintro ⟨P, ψ, hcard, hprod, rfl⟩
    rw [isPartitionProductVec_iff] at hprod
    rcases hprod with ⟨Φ, hΦ_norm, hΦ_eq⟩
    obtain rfl := finpartition_eq_bot_of_card_le hcard
    refine ⟨fun i a ↦ Φ (botPartsEquiv i) ((singletonPiEquiv α i).symm a), ?_, ?_⟩
    · intro i
      exact (Equiv.sum_comp (singletonPiEquiv α i).symm
        (fun y : ∀ j : (botPartsEquiv i).1, α j.1 ↦ ‖Φ (botPartsEquiv i) y‖ ^ 2)).trans
          (hΦ_norm (botPartsEquiv i))
    · rw [← pureProjector_prod_eq_piKronecker]
      congr 1; funext x
      rw [hΦ_eq x, ← Equiv.prod_comp botPartsEquiv]
      refine Finset.prod_congr rfl fun i _ ↦ congrArg (Φ (botPartsEquiv i)) ?_
      funext ⟨j, hj⟩
      change x j = (singletonPiEquiv α i).symm (x i) ⟨j, hj⟩
      have hji : j = i := Finset.mem_singleton.mp hj
      subst hji; rfl
  · rintro ⟨φ, hφ_norm, rfl⟩
    refine ⟨⊥, fun x ↦ ∏ i, φ i (x i), ?_, ?_, (pureProjector_prod_eq_piKronecker φ).symm⟩
    · rw [Finpartition.card_bot, Finset.card_univ]
    · rw [isPartitionProductVec_iff]
      refine ⟨fun B y ↦ ∏ j : B.1, φ j.1 (y j), fun B ↦ ?_, fun x ↦ ?_⟩
      · simp_rw [norm_prod, ← Finset.prod_pow]
        rw [← Fintype.prod_sum (fun (j : B.1) (a : α j.1) ↦ ‖φ j.1 a‖ ^ 2)]
        exact Finset.prod_eq_one fun j _ ↦ hφ_norm j.1
      · rw [← Equiv.prod_comp botPartsEquiv]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change φ i (x i) = ∏ j : ({i} : Finset ι), φ j.1 (x j.1)
        rw [Finset.prod_coe_sort ({i} : Finset ι) (fun j ↦ φ j (x j)), Finset.prod_singleton]

/-- Every computational basis pure state `pureProjector (Pi.single z 1)` is `k`-separable for all
`k ≤ Fintype.card ι`. -/
theorem pureProjector_piSingle_mem_kSeparablePureStates (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι) (z : ∀ i, α i) :
    pureProjector (Pi.single z (1 : ℂ)) ∈ kSeparablePureStates α k := by
  refine kSeparablePureStates_subset_of_le α hk ((isKSeparablePure_card_iff α _).mpr ?_)
  refine ⟨fun i ↦ Pi.single (z i) (1 : ℂ), fun i ↦ ?_, ?_⟩
  · rw [Fintype.sum_eq_single (z i)]
    · simp
    · intro a ha; simp [Pi.single_eq_of_ne ha]
  · rw [← pureProjector_prod_eq_piKronecker]
    congr 1; funext x
    by_cases hx : x = z
    · subst hx; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rw [Pi.single_eq_of_ne hx,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne hi])]

/-- Computational basis projectors belong to `kSeparableStates α k` for `k ≤ Fintype.card ι`. -/
theorem pureProjector_piSingle_mem_kSeparableStates (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι) (z : ∀ i, α i) :
    pureProjector (Pi.single z (1 : ℂ)) ∈ kSeparableStates α k :=
  kSeparablePureStates_subset_kSeparableStates α k
    (pureProjector_piSingle_mem_kSeparablePureStates α hk z)

/-- On a nonempty multipartite system, `kSeparablePureStates α k` is nonempty for
`k ≤ Fintype.card ι`. -/
theorem nonempty_kSeparablePureStates (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (kSeparablePureStates α k).Nonempty := by
  classical
  exact ⟨_, pureProjector_piSingle_mem_kSeparablePureStates α hk (fun i ↦ Classical.arbitrary _)⟩

/-- On a nonempty multipartite system, `kSeparableStates α k` is nonempty for
`k ≤ Fintype.card ι`. -/
theorem nonempty_kSeparableStates (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (kSeparableStates α k).Nonempty :=
  (nonempty_kSeparablePureStates α hk).mono (kSeparablePureStates_subset_kSeparableStates α k)

/-- Maximally mixed multipartite state `(card (∀ i, α i))⁻¹ • 1`. -/
def maximallyMixedState (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    Matrix (∀ i, α i) (∀ i, α i) ℂ :=
  (Fintype.card (∀ i, α i) : ℝ)⁻¹ • 1

/-- Definitional equation for `maximallyMixedState`. -/
theorem maximallyMixedState_def (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    maximallyMixedState α = (Fintype.card (∀ i, α i) : ℝ)⁻¹ • 1 := by rfl

/-- Matrix entry `(x, y)` of `maximallyMixedState α`. -/
@[simp] theorem maximallyMixedState_apply (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (x y : ∀ i, α i) :
    maximallyMixedState α x y =
      ((Fintype.card (∀ i, α i) : ℝ)⁻¹ : ℝ) • (1 : Matrix (∀ i, α i) (∀ i, α i) ℂ) x y := by rfl

/-- On a nonempty multipartite system, `maximallyMixedState α` is a density matrix. -/
theorem isDensityMatrix_maximallyMixedState (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] :
    (maximallyMixedState α).IsDensityMatrix := by
  rw [maximallyMixedState_def]
  exact Matrix.isDensityMatrix_inv_card_smul_one

private lemma sum_pureProjector_piSingle_eq_one (m : Type*) [Fintype m] [DecidableEq m] :
    (∑ z : m, pureProjector (Pi.single z (1 : ℂ))) = (1 : Matrix m m ℂ) := by
  ext x y
  simp only [Matrix.sum_apply, pureProjector_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    rw [Fintype.sum_eq_single x]
    · simp
    · intro z hz; simp [Pi.single_eq_of_ne (Ne.symm hz)]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : x = z
    · subst hxz; simp [Pi.single_eq_of_ne (Ne.symm hxy)]
    · simp [Pi.single_eq_of_ne hxz]

/-- On a nonempty multipartite system, the maximally mixed state is `k`-separable for all
`k ≤ Fintype.card ι`. -/
theorem maximallyMixedState_mem_kSeparableStates (α : ι → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] {k : ℕ} (hk : k ≤ Fintype.card ι) :
    maximallyMixedState α ∈ kSeparableStates α k := by
  have hrewrite : maximallyMixedState α =
      ∑ z : ∀ i, α i,
        (Fintype.card (∀ i, α i) : ℝ)⁻¹ • pureProjector (Pi.single z (1 : ℂ)) := by
    rw [← Finset.smul_sum, sum_pureProjector_piSingle_eq_one (∀ i, α i), maximallyMixedState_def]
  rw [hrewrite]
  refine (convex_kSeparableStates α k).sum_mem (fun _ _ ↦ by positivity) ?_
    (fun z _ ↦ pureProjector_piSingle_mem_kSeparableStates α hk z)
  have hne : (Fintype.card (∀ i, α i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hne]

private lemma isCompact_unitSpherePi {β : Type*} [Fintype β] :
    IsCompact {v : β → ℂ | ∑ y, ‖v y‖ ^ 2 = 1} := by
  refine (isCompact_closedBall (0 : β → ℂ) 1).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y ↦ ?_
  have hle : ‖v y‖ ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← hv]
    exact Finset.single_le_sum (fun z _ ↦ sq_nonneg ‖v z‖) (Finset.mem_univ y)
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hle

/-- The set of `k`-separable pure states is compact. -/
theorem isCompact_kSeparablePureStates (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    IsCompact (kSeparablePureStates α k) := by
  have heq : kSeparablePureStates α k =
      ⋃ P : Finpartition (Finset.univ : Finset ι),
        if k ≤ P.parts.card then
          (fun φ : ∀ B : P.parts, (∀ i : B.1, α i) → ℂ ↦
            pureProjector (fun x ↦ ∏ B : P.parts, φ B (fun i ↦ x i.1))) ''
              Set.univ.pi (fun B : P.parts ↦ {v : (∀ i : B.1, α i) → ℂ | ∑ y, ‖v y‖ ^ 2 = 1})
        else ∅ := by
    ext ρ
    simp only [mem_kSeparablePureStates_iff, isKSeparablePure_iff, isPartitionProductVec_iff,
      Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨P, ψ, hk, ⟨φ, hφ_norm, hφ_eq⟩, rfl⟩
      refine ⟨P, ?_⟩
      simp only [hk, ↓reduceIte, Set.mem_image, Set.mem_univ_pi]
      exact ⟨φ, hφ_norm, congrArg pureProjector (funext hφ_eq).symm⟩
    · rintro ⟨P, hP⟩
      by_cases hk : k ≤ P.parts.card
      · simp only [hk, ↓reduceIte, Set.mem_image, Set.mem_univ_pi] at hP
        rcases hP with ⟨φ, hφ, rfl⟩
        exact ⟨P, _, hk, ⟨φ, hφ, fun _ ↦ rfl⟩, rfl⟩
      · simp [hk] at hP
  rw [heq]
  refine isCompact_iUnion fun P ↦ ?_
  split_ifs
  · refine (isCompact_univ_pi fun _ ↦ isCompact_unitSpherePi).image ?_
    refine continuous_matrix fun x y ↦ ?_
    simp only [pureProjector_apply]; fun_prop
  · exact isCompact_empty

/-- The set of `k`-separable pure states is closed. -/
theorem isClosed_kSeparablePureStates (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    IsClosed (kSeparablePureStates α k) :=
  (isCompact_kSeparablePureStates α k).isClosed

/-- The convex set `𝒮_k` of `k`-separable mixed states is compact. -/
theorem isCompact_kSeparableStates (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    IsCompact (kSeparableStates α k) :=
  (isCompact_kSeparablePureStates α k).convexHull

/-- The convex set `𝒮_k` of `k`-separable mixed states is closed. -/
theorem isClosed_kSeparableStates (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    IsClosed (kSeparableStates α k) :=
  (isCompact_kSeparableStates α k).isClosed

/-- Every extreme point of `𝒮_k` is a `k`-separable pure state. -/
theorem extremePoints_kSeparableStates_subset_pure (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ) :
    (kSeparableStates α k).extremePoints ℝ ⊆ kSeparablePureStates α k :=
  extremePoints_convexHull_subset

end KSeparable

/-! ### 3. Entanglement and genuine multipartite entanglement predicates -/

section EntanglementPredicates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Predicate that a multipartite matrix `ρ` belongs to the `k`-separable state set `𝒮_k`. -/
def IsKSeparable (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop := ρ ∈ kSeparableStates α k

/-- Definitional equation for `IsKSeparable`. -/
theorem isKSeparable_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : IsKSeparable α k ρ = (ρ ∈ kSeparableStates α k) := by
  rfl

/-- `IsKSeparable α k ρ` holds if and only if `ρ ∈ kSeparableStates α k`. -/
@[simp] theorem isKSeparable_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} : IsKSeparable α k ρ ↔ ρ ∈ kSeparableStates α k := by rfl

/-- Every `k`-separable state is a density matrix. -/
theorem IsKSeparable.isDensityMatrix {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsKSeparable α k ρ) : ρ.IsDensityMatrix :=
  isDensityMatrix_of_mem_kSeparableStates (isKSeparable_iff.mp hρ)

/-- Antitonicity of `IsKSeparable` in the partition count `k`. -/
theorem IsKSeparable.mono {α : ι → Type*} [∀ i, Fintype (α i)] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsKSeparable α k₂ ρ) :
    IsKSeparable α k₁ ρ :=
  isKSeparable_iff.mpr (kSeparableStates_subset_of_le α hk (isKSeparable_iff.mp hρ))

/-- A quantum state `ρ` is `k`-entangled if it is a density matrix outside `𝒮_k`. -/
def IsKEntangled (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop := ρ.IsDensityMatrix ∧ ρ ∉ kSeparableStates α k

/-- Definitional equation for `IsKEntangled`. -/
theorem isKEntangled_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    IsKEntangled α k ρ = (ρ.IsDensityMatrix ∧ ρ ∉ kSeparableStates α k) := by rfl

/-- `IsKEntangled α k ρ` holds iff `ρ` is a density matrix outside `kSeparableStates α k`. -/
theorem isKEntangled_iff {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    IsKEntangled α k ρ ↔ ρ.IsDensityMatrix ∧ ρ ∉ kSeparableStates α k := by rfl

/-- For a density matrix `ρ`, `k`-entanglement is equivalent to `¬ IsKSeparable α k ρ`. -/
theorem isKEntangled_iff_not_isKSeparable {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix) :
    IsKEntangled α k ρ ↔ ¬ IsKSeparable α k ρ := by
  rw [isKEntangled_iff, isKSeparable_iff, and_iff_right hρ]

/-- Every `k`-entangled state is a density matrix. -/
theorem IsKEntangled.isDensityMatrix {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsKEntangled α k ρ) : ρ.IsDensityMatrix :=
  (isKEntangled_iff.mp hρ).1

/-- A `k`-entangled state does not belong to `kSeparableStates α k`. -/
theorem IsKEntangled.not_mem_kSeparableStates {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsKEntangled α k ρ) : ρ ∉ kSeparableStates α k :=
  (isKEntangled_iff.mp hρ).2

/-- A `k`-entangled state is not `k`-separable. -/
theorem IsKEntangled.not_isKSeparable {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsKEntangled α k ρ) : ¬ IsKSeparable α k ρ := by
  rw [isKSeparable_iff]; exact hρ.not_mem_kSeparableStates

/-- Monotonicity of `IsKEntangled` in the partition count `k`. -/
theorem IsKEntangled.mono {α : ι → Type*} [∀ i, Fintype (α i)] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsKEntangled α k₁ ρ) :
    IsKEntangled α k₂ ρ :=
  isKEntangled_iff.mpr ⟨hρ.isDensityMatrix,
    fun h ↦ hρ.not_mem_kSeparableStates (kSeparableStates_subset_of_le α hk h)⟩

/-- Full multipartite entanglement: a quantum state `ρ` on `n = Fintype.card ι` parties is
multipartite entangled if it is not fully (`n`-)separable. -/
def IsMultipartiteEntangled (α : ι → Type*) [∀ i, Fintype (α i)]
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop := IsKEntangled α (Fintype.card ι) ρ

/-- Definitional equation for `IsMultipartiteEntangled`. -/
theorem isMultipartiteEntangled_def (α : ι → Type*) [∀ i, Fintype (α i)]
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    IsMultipartiteEntangled α ρ = IsKEntangled α (Fintype.card ι) ρ := by rfl

/-- `IsMultipartiteEntangled α ρ` is equivalent to `IsKEntangled α (Fintype.card ι) ρ`. -/
theorem isMultipartiteEntangled_iff {α : ι → Type*} [∀ i, Fintype (α i)]
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    IsMultipartiteEntangled α ρ ↔ IsKEntangled α (Fintype.card ι) ρ := by rfl

/-- Every multipartite entangled state is a density matrix. -/
theorem IsMultipartiteEntangled.isDensityMatrix {α : ι → Type*} [∀ i, Fintype (α i)]
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsMultipartiteEntangled α ρ) : ρ.IsDensityMatrix :=
  (isMultipartiteEntangled_iff.mp hρ).isDensityMatrix

/-- Genuine multipartite entanglement (GME): a quantum state `ρ` is GME if it is not
biseparable (`k = 2`). -/
def IsGME (α : ι → Type*) [∀ i, Fintype (α i)]
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) : Prop := IsKEntangled α 2 ρ

/-- Definitional equation for `IsGME`. -/
theorem isGME_def (α : ι → Type*) [∀ i, Fintype (α i)] (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ) :
    IsGME α ρ = IsKEntangled α 2 ρ := by rfl

/-- `IsGME α ρ` is equivalent to `IsKEntangled α 2 ρ`. -/
theorem isGME_iff {α : ι → Type*} [∀ i, Fintype (α i)] {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} :
    IsGME α ρ ↔ IsKEntangled α 2 ρ := by rfl

/-- Every genuinely multipartite entangled state is a density matrix. -/
theorem IsGME.isDensityMatrix {α : ι → Type*} [∀ i, Fintype (α i)]
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsGME α ρ) : ρ.IsDensityMatrix :=
  (isGME_iff.mp hρ).isDensityMatrix

/-- Every genuinely multipartite entangled state on at least two parties is multipartite
entangled. -/
theorem IsGME.isMultipartiteEntangled {α : ι → Type*} [∀ i, Fintype (α i)]
    {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : IsGME α ρ) (hn : 2 ≤ Fintype.card ι) :
    IsMultipartiteEntangled α ρ :=
  isMultipartiteEntangled_iff.mpr (IsKEntangled.mono hn (isGME_iff.mp hρ))

end EntanglementPredicates

end Papers.arxiv_2507_17435
