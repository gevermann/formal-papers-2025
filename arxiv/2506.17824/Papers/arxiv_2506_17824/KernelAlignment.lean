module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Cultice, Md. Saif Hassan Onim,
   Annarita Giani, Himanshu Thapliyal, "Quantum-Hybrid Support Vector Machines for Anomaly
   Detection in Industrial Control Systems", arXiv:2506.17824, https://arxiv.org/abs/2506.17824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2506_17824.QuantumKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Kernel Alignment, Kernel-Target Alignment, and Kernel Dissimilarity

Formalizes the kernel similarity and noise-error metrics from Section II-D (`eq:polarity`,
`eq:targetalignment`, `main.tex:499-517`) and Section VI-B (`D_Error`, `main.tex:868`) of
Cultice, Onim, Giani, and Thapliyal (`arXiv:2506.17824`).

## Main definitions

- `kernelAlignment`: normalized Frobenius inner product
  `KA(K₁, K₂) = Tr(K₁ K₂) / √(Tr(K₁²) Tr(K₂²))` (Equation (1) `\label{eq:polarity}`).
- `labelOuterProduct`: rank-one label matrix `y yᵀ`.
- `kernelTargetAlignment`: `KTA_y(K, y) = KA(K, y yᵀ)` (left-hand side of Equation (2)
  `\label{eq:targetalignment}`).
- `kernelTargetAlignmentSimplified`: `(yᵀ K y) / (√(Tr(K²)) N)` (right-hand side of
  Equation (2) `\label{eq:targetalignment}`).
- `kernelDissimilarity`: `D_Error(K₁, K₂) = 1 - KA(K₁, K₂)` (`main.tex:868`).

## Main results

- `trace_mul_eq_frobenius_sum`, `trace_sq_eq_sum_sq`: Frobenius inner-product representation.
- `two_mul_kernelDissimilarity_eq_norm_sub_sq`: exact normalized Frobenius distance identity
  `2 D_Error(K₁, K₂) = ‖K₁ / ‖K₁‖_F - K₂ / ‖K₂‖_F‖_F²`.
- `abs_kernelAlignment_le_one` and `kernelAlignment_eq_one_iff`: sharp Cauchy-Schwarz bounds
  and positive-scaling equality characterization.
- `kernelAlignment_mem_Icc_of_posSemidef` and `kernelAlignment_mem_Icc_of_nonneg`:
  `KA(K₁, K₂) ∈ [0, 1]` for positive semidefinite or entrywise nonnegative symmetric kernels
  (with concrete `Fin 2` counterexample `kernelAlignment_neg_counterexample` for indefinite
  symmetric matrices).
- `kernelTargetAlignment_eq_simplified` and `kernelTargetAlignment_eq_simplified_of_pm_one`:
  exact equivalence of both sides of Equation (2) when `∑ᵢ yᵢ² = N` (in particular
  `y ∈ {-1, 1}ᴺ`), with counterexample `kernelTargetAlignment_simplified_ne_counterexample`
  for `{0, 1}` labels.
- `kernelAlignment_fidelity_mem_Icc`, `kernelDissimilarity_fidelity_mem_Icc`,
  `kernelTargetAlignment_fidelity_mem_Icc`, and `kernelTargetAlignment_expPost_fidelity_mem_Icc`:
  specialization to quantum fidelity and exponentiated fidelity kernel matrices.
-/

namespace Papers.arxiv_2506_17824

public section

open scoped Matrix

section Definitions

/-- Rank-one label outer product `y yᵀ` (`main.tex:513, 517`). -/
def labelOuterProduct {ι : Type*} (y : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ y i * y j

@[simp]
theorem labelOuterProduct_apply {ι : Type*} (y : ι → ℝ) (i j : ι) :
    labelOuterProduct y i j = y i * y j := by
  rfl

variable {ι : Type*} [Fintype ι]

/-- Kernel Alignment `KA(K₁, K₂) = Tr(K₁ K₂) / √(Tr(K₁²) Tr(K₂²))` (Equation (1)
`\label{eq:polarity}`, `main.tex:502-505`). -/
noncomputable def kernelAlignment (K₁ K₂ : Matrix ι ι ℝ) : ℝ :=
  (K₁ * K₂).trace / Real.sqrt ((K₁ * K₁).trace * (K₂ * K₂).trace)

/-- Kernel-Target Alignment `KTA_y(K, y) = KA(K, y yᵀ)` (first expression of Equation (2)
`\label{eq:targetalignment}`, `main.tex:512-513`). -/
noncomputable def kernelTargetAlignment (K : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  kernelAlignment K (labelOuterProduct y)

/-- Simplified Kernel-Target Alignment `(yᵀ K y) / (√(Tr(K²)) N)` (second expression of
Equation (2) `\label{eq:targetalignment}`, `main.tex:514`). -/
noncomputable def kernelTargetAlignmentSimplified (K : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  (y ⬝ᵥ K.mulVec y) / (Real.sqrt (K * K).trace * (Fintype.card ι : ℝ))

/-- Complementary kernel dissimilarity `D_Error(K₁, K₂) = 1 - KA(K₁, K₂)` used to quantify noisy
versus ideal kernel error (Section VI-B, `main.tex:868`). -/
noncomputable def kernelDissimilarity (K₁ K₂ : Matrix ι ι ℝ) : ℝ :=
  1 - kernelAlignment K₁ K₂

end Definitions

section FrobeniusAndAlignment

variable {ι : Type*} [Fintype ι]

/-- For a symmetric real matrix `K₁`, `Tr(K₁ K₂)` equals the Frobenius inner product
`∑ᵢ ∑ⱼ K₁ i j * K₂ i j` (`main.tex:507`). -/
theorem trace_mul_eq_frobenius_sum {K₁ K₂ : Matrix ι ι ℝ} (h₁ : K₁.IsSymm) :
    (K₁ * K₂).trace = ∑ i : ι, ∑ j : ι, K₁ i j * K₂ i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.IsSymm.apply h₁ j i]

/-- For a symmetric real matrix `K`, `Tr(K²) = ∑ᵢ ∑ⱼ (K i j)²`. -/
theorem trace_sq_eq_sum_sq {K : Matrix ι ι ℝ} (hK : K.IsSymm) :
    (K * K).trace = ∑ i : ι, ∑ j : ι, K i j ^ 2 := by
  rw [trace_mul_eq_frobenius_sum hK]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm

/-- For a symmetric real matrix `K`, `0 ≤ Tr(K²)`. -/
theorem trace_sq_nonneg {K : Matrix ι ι ℝ} (hK : K.IsSymm) :
    0 ≤ (K * K).trace := by
  rw [trace_sq_eq_sum_sq hK]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For a symmetric real matrix `K`, `Tr(K²) = 0` iff `K = 0`. -/
theorem trace_sq_eq_zero_iff {K : Matrix ι ι ℝ} (hK : K.IsSymm) :
    (K * K).trace = 0 ↔ K = 0 := by
  rw [trace_sq_eq_sum_sq hK]
  constructor
  · intro h
    ext i j
    have hi :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg (K a b)).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (K i b)).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · intro h
    subst h
    simp

/-- For a symmetric real matrix `K`, `0 < Tr(K²)` iff `K ≠ 0`. -/
theorem trace_sq_pos_iff {K : Matrix ι ι ℝ} (hK : K.IsSymm) :
    0 < (K * K).trace ↔ K ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ h0
    exact hne ((trace_sq_eq_zero_iff hK).mpr h0).symm
  · intro hne
    exact ⟨trace_sq_nonneg hK, fun h0 ↦ hne ((trace_sq_eq_zero_iff hK).mp h0.symm)⟩

/-- Symmetry of Kernel Alignment: `KA(K₁, K₂) = KA(K₂, K₁)`. -/
theorem kernelAlignment_comm (K₁ K₂ : Matrix ι ι ℝ) :
    kernelAlignment K₁ K₂ = kernelAlignment K₂ K₁ := by
  unfold kernelAlignment
  rw [Matrix.trace_mul_comm, mul_comm (K₁ * K₁).trace]

/-- Self-alignment of a nonzero symmetric matrix equals `1`. -/
theorem kernelAlignment_self {K : Matrix ι ι ℝ} (hK : K.IsSymm) (hK0 : K ≠ 0) :
    kernelAlignment K K = 1 := by
  have hpos : 0 < (K * K).trace := (trace_sq_pos_iff hK).mpr hK0
  unfold kernelAlignment
  rw [Real.sqrt_mul_self (le_of_lt hpos), div_self (ne_of_gt hpos)]

/-- Positive scale invariance of Kernel Alignment in the first argument. -/
theorem kernelAlignment_smul_left (K₁ K₂ : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    kernelAlignment (c • K₁) K₂ = kernelAlignment K₁ K₂ := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  unfold kernelAlignment
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show c * (c * (K₁ * K₁).trace) * (K₂ * K₂).trace =
      c ^ 2 * ((K₁ * K₁).trace * (K₂ * K₂).trace) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc), mul_div_mul_left _ _ hc0]

/-- Positive scale invariance of Kernel Alignment in the second argument. -/
theorem kernelAlignment_smul_right (K₁ K₂ : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    kernelAlignment K₁ (c • K₂) = kernelAlignment K₁ K₂ := by
  rw [kernelAlignment_comm, kernelAlignment_smul_left K₂ K₁ hc, kernelAlignment_comm]

/-- Exact normalized Frobenius distance identity (`main.tex:507, 868`): for nonzero symmetric real
matrices `K₁, K₂`, twice the kernel dissimilarity `1 - KA(K₁, K₂)` equals the squared Frobenius
distance between the unit-normalized matrices `K₁ / ‖K₁‖_F` and `K₂ / ‖K₂‖_F`. -/
theorem two_mul_kernelDissimilarity_eq_norm_sub_sq {K₁ K₂ : Matrix ι ι ℝ}
    (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) (h₁0 : K₁ ≠ 0) (h₂0 : K₂ ≠ 0) :
    2 * kernelDissimilarity K₁ K₂ =
      ∑ i : ι, ∑ j : ι,
        (K₁ i j / Real.sqrt (K₁ * K₁).trace - K₂ i j / Real.sqrt (K₂ * K₂).trace) ^ 2 := by
  set a := Real.sqrt (K₁ * K₁).trace
  set b := Real.sqrt (K₂ * K₂).trace
  have h1pos : 0 < (K₁ * K₁).trace := (trace_sq_pos_iff h₁).mpr h₁0
  have h2pos : 0 < (K₂ * K₂).trace := (trace_sq_pos_iff h₂).mpr h₂0
  have ha : 0 < a := Real.sqrt_pos.mpr h1pos
  have hb : 0 < b := Real.sqrt_pos.mpr h2pos
  have ha2 : a ^ 2 = (K₁ * K₁).trace := Real.sq_sqrt (le_of_lt h1pos)
  have hb2 : b ^ 2 = (K₂ * K₂).trace := Real.sq_sqrt (le_of_lt h2pos)
  have hab : Real.sqrt ((K₁ * K₁).trace * (K₂ * K₂).trace) = a * b :=
    Real.sqrt_mul (le_of_lt h1pos) _
  have hsum :
      ∑ i : ι, ∑ j : ι, (K₁ i j / a - K₂ i j / b) ^ 2 =
        (∑ i : ι, ∑ j : ι, K₁ i j ^ 2) / a ^ 2 -
          2 * (∑ i : ι, ∑ j : ι, K₁ i j * K₂ i j) / (a * b) +
          (∑ i : ι, ∑ j : ι, K₂ i j ^ 2) / b ^ 2 := by
    have hpt : ∀ i j : ι,
        (K₁ i j / a - K₂ i j / b) ^ 2 =
          K₁ i j ^ 2 / a ^ 2 - 2 * (K₁ i j * K₂ i j) / (a * b) + K₂ i j ^ 2 / b ^ 2 := by
      intro i j
      field_simp [ne_of_gt ha, ne_of_gt hb]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum]
  rw [hsum, ← trace_sq_eq_sum_sq h₁, ← trace_sq_eq_sum_sq h₂, ← trace_mul_eq_frobenius_sum h₁,
    ha2, hb2, div_self (ne_of_gt h1pos), div_self (ne_of_gt h2pos)]
  unfold kernelDissimilarity kernelAlignment
  rw [hab]
  ring

private theorem two_mul_one_add_kernelAlignment_eq_norm_add_sq {K₁ K₂ : Matrix ι ι ℝ}
    (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) (h₁0 : K₁ ≠ 0) (h₂0 : K₂ ≠ 0) :
    2 * (1 + kernelAlignment K₁ K₂) =
      ∑ i : ι, ∑ j : ι,
        (K₁ i j / Real.sqrt (K₁ * K₁).trace + K₂ i j / Real.sqrt (K₂ * K₂).trace) ^ 2 := by
  set a := Real.sqrt (K₁ * K₁).trace
  set b := Real.sqrt (K₂ * K₂).trace
  have h1pos : 0 < (K₁ * K₁).trace := (trace_sq_pos_iff h₁).mpr h₁0
  have h2pos : 0 < (K₂ * K₂).trace := (trace_sq_pos_iff h₂).mpr h₂0
  have ha : 0 < a := Real.sqrt_pos.mpr h1pos
  have hb : 0 < b := Real.sqrt_pos.mpr h2pos
  have ha2 : a ^ 2 = (K₁ * K₁).trace := Real.sq_sqrt (le_of_lt h1pos)
  have hb2 : b ^ 2 = (K₂ * K₂).trace := Real.sq_sqrt (le_of_lt h2pos)
  have hab : Real.sqrt ((K₁ * K₁).trace * (K₂ * K₂).trace) = a * b :=
    Real.sqrt_mul (le_of_lt h1pos) _
  have hsum :
      ∑ i : ι, ∑ j : ι, (K₁ i j / a + K₂ i j / b) ^ 2 =
        (∑ i : ι, ∑ j : ι, K₁ i j ^ 2) / a ^ 2 +
          2 * (∑ i : ι, ∑ j : ι, K₁ i j * K₂ i j) / (a * b) +
          (∑ i : ι, ∑ j : ι, K₂ i j ^ 2) / b ^ 2 := by
    have hpt : ∀ i j : ι,
        (K₁ i j / a + K₂ i j / b) ^ 2 =
          K₁ i j ^ 2 / a ^ 2 + 2 * (K₁ i j * K₂ i j) / (a * b) + K₂ i j ^ 2 / b ^ 2 := by
      intro i j
      field_simp [ne_of_gt ha, ne_of_gt hb]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [hsum, ← trace_sq_eq_sum_sq h₁, ← trace_sq_eq_sum_sq h₂, ← trace_mul_eq_frobenius_sum h₁,
    ha2, hb2, div_self (ne_of_gt h1pos), div_self (ne_of_gt h2pos)]
  unfold kernelAlignment
  rw [hab]
  ring

/-- Cauchy-Schwarz bound: for any symmetric real matrices `K₁, K₂`, `|KA(K₁, K₂)| ≤ 1`. -/
theorem abs_kernelAlignment_le_one {K₁ K₂ : Matrix ι ι ℝ} (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) :
    |kernelAlignment K₁ K₂| ≤ 1 := by
  by_cases h₁0 : K₁ = 0
  · subst h₁0
    simp [kernelAlignment]
  by_cases h₂0 : K₂ = 0
  · subst h₂0
    simp [kernelAlignment]
  have hsub : 0 ≤ 2 * (1 - kernelAlignment K₁ K₂) := by
    change 0 ≤ 2 * kernelDissimilarity K₁ K₂
    rw [two_mul_kernelDissimilarity_eq_norm_sub_sq h₁ h₂ h₁0 h₂0]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hadd : 0 ≤ 2 * (1 + kernelAlignment K₁ K₂) := by
    rw [two_mul_one_add_kernelAlignment_eq_norm_add_sq h₁ h₂ h₁0 h₂0]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- Equality characterization for Kernel Alignment: nonzero symmetric real matrices satisfy
`KA(K₁, K₂) = 1` iff `K₂` is a positive scalar multiple of `K₁`. -/
theorem kernelAlignment_eq_one_iff {K₁ K₂ : Matrix ι ι ℝ}
    (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) (h₁0 : K₁ ≠ 0) (h₂0 : K₂ ≠ 0) :
    kernelAlignment K₁ K₂ = 1 ↔ ∃ c : ℝ, 0 < c ∧ K₂ = c • K₁ := by
  have ha : 0 < Real.sqrt (K₁ * K₁).trace := Real.sqrt_pos.mpr ((trace_sq_pos_iff h₁).mpr h₁0)
  have hb : 0 < Real.sqrt (K₂ * K₂).trace := Real.sqrt_pos.mpr ((trace_sq_pos_iff h₂).mpr h₂0)
  constructor
  · intro hka
    have h0 :
        ∑ i : ι, ∑ j : ι,
          (K₁ i j / Real.sqrt (K₁ * K₁).trace - K₂ i j / Real.sqrt (K₂ * K₂).trace) ^ 2 = 0 := by
      rw [← two_mul_kernelDissimilarity_eq_norm_sub_sq h₁ h₂ h₁0 h₂0, kernelDissimilarity, hka]
      ring
    refine ⟨Real.sqrt (K₂ * K₂).trace / Real.sqrt (K₁ * K₁).trace, div_pos hb ha, ?_⟩
    ext i j
    have hi :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)
    have hj :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    have heq : K₁ i j / Real.sqrt (K₁ * K₁).trace = K₂ i j / Real.sqrt (K₂ * K₂).trace :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hmul : K₁ i j / Real.sqrt (K₁ * K₁).trace * Real.sqrt (K₂ * K₂).trace = K₂ i j := by
      rw [heq, div_mul_cancel₀ _ (ne_of_gt hb)]
    rw [← hmul]
    ring
  · rintro ⟨c, hc, rfl⟩
    rw [kernelAlignment_smul_right K₁ K₁ hc, kernelAlignment_self h₁ h₁0]

/-- Equality characterization for Kernel Dissimilarity: for nonzero symmetric real matrices,
`D_Error(K₁, K₂) = 0` iff `K₂ = c • K₁` for some `c > 0` (`main.tex:868`). -/
theorem kernelDissimilarity_eq_zero_iff {K₁ K₂ : Matrix ι ι ℝ}
    (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm) (h₁0 : K₁ ≠ 0) (h₂0 : K₂ ≠ 0) :
    kernelDissimilarity K₁ K₂ = 0 ↔ ∃ c : ℝ, 0 < c ∧ K₂ = c • K₁ := by
  unfold kernelDissimilarity
  rw [sub_eq_zero, eq_comm]
  exact kernelAlignment_eq_one_iff h₁ h₂ h₁0 h₂0

/-- Self-dissimilarity of a nonzero symmetric kernel matrix vanishes. -/
theorem kernelDissimilarity_self {K : Matrix ι ι ℝ} (hK : K.IsSymm) (hK0 : K ≠ 0) :
    kernelDissimilarity K K = 0 := by
  unfold kernelDissimilarity
  rw [kernelAlignment_self hK hK0, sub_self]

/-- The trace of the product of two real positive semidefinite matrices is nonnegative, proved
via the TauCeti Gram factorization `K₁ = Aᴴ * A`. -/
theorem trace_mul_nonneg_of_posSemidef {K₁ K₂ : Matrix ι ι ℝ}
    (h₁ : K₁.PosSemidef) (h₂ : K₂.PosSemidef) :
    0 ≤ (K₁ * K₂).trace := by
  classical
  obtain ⟨A, rfl⟩ := (Matrix.posSemidef_iff_eq_conjTranspose_mul_self (B := K₁)).mp h₁
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hpsd : (A * K₂ * Aᴴ).PosSemidef := h₂.mul_mul_conjTranspose_same A
  exact Finset.sum_nonneg fun i _ ↦ hpsd.diag_nonneg

/-- For real positive semidefinite kernel matrices `K₁, K₂`, Kernel Alignment lies in `[0, 1]`
(`main.tex:507`). -/
theorem kernelAlignment_mem_Icc_of_posSemidef {K₁ K₂ : Matrix ι ι ℝ}
    (h₁ : K₁.PosSemidef) (h₂ : K₂.PosSemidef) :
    kernelAlignment K₁ K₂ ∈ Set.Icc (0 : ℝ) 1 := by
  have hs₁ : K₁.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h₁.isHermitian
  have hs₂ : K₂.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h₂.isHermitian
  refine ⟨?_, (abs_le.mp (abs_kernelAlignment_le_one hs₁ hs₂)).2⟩
  exact div_nonneg (trace_mul_nonneg_of_posSemidef h₁ h₂) (Real.sqrt_nonneg _)

/-- For symmetric entrywise nonnegative matrices `K₁, K₂`, Kernel Alignment lies in `[0, 1]`
(`main.tex:507`). -/
theorem kernelAlignment_mem_Icc_of_nonneg {K₁ K₂ : Matrix ι ι ℝ}
    (h₁ : K₁.IsSymm) (h₂ : K₂.IsSymm)
    (hn₁ : ∀ i j, 0 ≤ K₁ i j) (hn₂ : ∀ i j, 0 ≤ K₂ i j) :
    kernelAlignment K₁ K₂ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, (abs_le.mp (abs_kernelAlignment_le_one h₁ h₂)).2⟩
  unfold kernelAlignment
  rw [trace_mul_eq_frobenius_sum h₁]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hn₁ i j) (hn₂ i j))
    (Real.sqrt_nonneg _)

/-- For real positive semidefinite matrices `K₁, K₂`, the dissimilarity error `D_Error(K₁, K₂)`
lies in `[0, 1]` (`main.tex:868`). -/
theorem kernelDissimilarity_mem_Icc_of_posSemidef {K₁ K₂ : Matrix ι ι ℝ}
    (h₁ : K₁.PosSemidef) (h₂ : K₂.PosSemidef) :
    kernelDissimilarity K₁ K₂ ∈ Set.Icc (0 : ℝ) 1 := by
  have h := kernelAlignment_mem_Icc_of_posSemidef h₁ h₂
  unfold kernelDissimilarity
  constructor <;> linarith [h.1, h.2]

/-- Source formalization note counterexample (`main.tex:507`): without positive semidefiniteness or
entrywise nonnegativity, Kernel Alignment is bounded in `[-1, 1]` rather than `[0, 1]`; taking
`K₁ = 1` and `K₂ = -1` in `Matrix (Fin 2) (Fin 2) ℝ` yields `KA(K₁, K₂) = -1 < 0`. -/
theorem kernelAlignment_neg_counterexample :
    ∃ K₁ K₂ : Matrix (Fin 2) (Fin 2) ℝ,
      K₁.IsSymm ∧ K₂.IsSymm ∧ K₁ ≠ 0 ∧ K₂ ≠ 0 ∧ kernelAlignment K₁ K₂ = -1 := by
  refine ⟨1, -1, Matrix.isSymm_one, Matrix.isSymm_one.neg, one_ne_zero, neg_ne_zero.mpr one_ne_zero,
    ?_⟩
  unfold kernelAlignment
  have htr : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by
    simp [Matrix.trace]
  simp only [mul_neg, mul_one, neg_neg, Matrix.trace_neg, htr]
  rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end FrobeniusAndAlignment

section KernelTargetAlignment

/-- The rank-one label matrix `y yᵀ` is symmetric. -/
theorem labelOuterProduct_isSymm {ι : Type*} (y : ι → ℝ) : (labelOuterProduct y).IsSymm := by
  ext i j
  simp [labelOuterProduct_apply, mul_comm]

/-- The rank-one label matrix `y yᵀ` is positive semidefinite. -/
theorem labelOuterProduct_posSemidef {ι : Type*} (y : ι → ℝ) :
    (labelOuterProduct y).PosSemidef := by
  have h : labelOuterProduct y = Matrix.vecMulVec y (star y) := by
    ext i j
    simp [labelOuterProduct_apply, Matrix.vecMulVec_apply]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star y

variable {ι : Type*} [Fintype ι]

/-- Trace identity `Tr(K (y yᵀ)) = yᵀ K y` (`main.tex:513-514`). -/
theorem trace_mul_labelOuterProduct (K : Matrix ι ι ℝ) (y : ι → ℝ) :
    (K * labelOuterProduct y).trace = y ⬝ᵥ K.mulVec y := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, labelOuterProduct_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Trace of the square of the rank-one label matrix: `Tr((y yᵀ)²) = (∑ᵢ yᵢ²)²`. -/
theorem trace_sq_labelOuterProduct (y : ι → ℝ) :
    (labelOuterProduct y * labelOuterProduct y).trace = (∑ i : ι, y i ^ 2) ^ 2 := by
  rw [trace_sq_eq_sum_sq (labelOuterProduct_isSymm y)]
  calc ∑ i : ι, ∑ j : ι, labelOuterProduct y i j ^ 2
      = ∑ i : ι, y i ^ 2 * ∑ j : ι, y j ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [labelOuterProduct_apply, mul_pow]
    _ = (∑ i : ι, y i ^ 2) ^ 2 := by
        rw [← Finset.sum_mul, sq]

/-- Exact equivalence of the two expressions in Equation (2) (`\label{eq:targetalignment}`,
`main.tex:512-515`): for any symmetric matrix `K` and label vector `y` satisfying `∑ᵢ yᵢ² = N`,
`KTA_y(K, y) = (yᵀ K y) / (√(Tr(K²)) N)`. -/
theorem kernelTargetAlignment_eq_simplified {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    {y : ι → ℝ} (hy : ∑ i : ι, y i ^ 2 = (Fintype.card ι : ℝ)) :
    kernelTargetAlignment K y = kernelTargetAlignmentSimplified K y := by
  unfold kernelTargetAlignment kernelAlignment kernelTargetAlignmentSimplified
  rw [trace_mul_labelOuterProduct, trace_sq_labelOuterProduct, hy,
    Real.sqrt_mul (trace_sq_nonneg hK), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Binary `±1` label corollary for Equation (2): when
`y ∈ {-1, 1}ᴺ`, `KTA_y(K, y)` equals `(yᵀ K y) / (√(Tr(K²)) N)`. -/
theorem kernelTargetAlignment_eq_simplified_of_pm_one {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    {y : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) :
    kernelTargetAlignment K y = kernelTargetAlignmentSimplified K y := by
  apply kernelTargetAlignment_eq_simplified hK
  have hsq : ∀ i : ι, y i ^ 2 = 1 := fun i ↦ by
    rcases hy i with h | h <;> rw [h] <;> norm_num
  simp [hsq]

/-- For any real positive semidefinite kernel matrix `K` and any label vector `y`,
`KTA_y(K, y) ∈ [0, 1]` (`main.tex:510-517`). -/
theorem kernelTargetAlignment_mem_Icc_of_posSemidef {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (y : ι → ℝ) :
    kernelTargetAlignment K y ∈ Set.Icc (0 : ℝ) 1 :=
  kernelAlignment_mem_Icc_of_posSemidef hK (labelOuterProduct_posSemidef y)

/-- Perfect target alignment: for any nonzero label vector `y`, `KTA_y(y yᵀ, y) = 1`. -/
theorem kernelTargetAlignment_self {y : ι → ℝ} (hy : y ≠ 0) :
    kernelTargetAlignment (labelOuterProduct y) y = 1 := by
  have hne : labelOuterProduct y ≠ 0 := by
    intro h0
    apply hy
    ext i
    have hdiag := congrFun (congrFun h0 i) i
    simp only [labelOuterProduct_apply, Matrix.zero_apply, mul_self_eq_zero] at hdiag
    exact hdiag
  exact kernelAlignment_self (labelOuterProduct_isSymm y) hne

/-- Source formalization note counterexample (`main.tex:512-515`): the second equality of
Equation (2) relies implicitly on `∑ᵢ yᵢ² = N` (e.g., `y ∈ {-1, 1}ᴺ`); for `{0, 1}` labels
`y = ![1, 0]` (`N = 2`) and `K = 1`, the two expressions disagree (`1 / √2 ≠ 1 / (2 √2)`). -/
theorem kernelTargetAlignment_simplified_ne_counterexample :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ),
      K.PosSemidef ∧ K ≠ 0 ∧ y ≠ 0 ∧
        kernelTargetAlignment K y ≠ kernelTargetAlignmentSimplified K y := by
  refine ⟨1, ![1, 0], Matrix.PosSemidef.one, one_ne_zero, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    norm_num at this
  · unfold kernelTargetAlignment kernelAlignment kernelTargetAlignmentSimplified
    rw [trace_mul_labelOuterProduct, trace_sq_labelOuterProduct]
    have htr : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1).trace = 2 := by
      simp [Matrix.trace]
    have hquad : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hysq : ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i ^ 2 = 1 := by
      simp [Fin.sum_univ_two]
    rw [htr, hquad, hysq]
    simp only [one_pow, mul_one, Fintype.card_fin, Nat.cast_ofNat]
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    intro heq
    have h1 : 1 / Real.sqrt 2 * (Real.sqrt 2 * 2) = 1 := by
      rw [heq, div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hsq2) two_ne_zero)]
    have h2 : 1 / Real.sqrt 2 * (Real.sqrt 2 * 2) = 2 := by
      field_simp [ne_of_gt hsq2]
    linarith

end KernelTargetAlignment

section QuantumKernelBridges

/-- Kernel Alignment between any two quantum fidelity kernel matrices lies in `[0, 1]`. -/
theorem kernelAlignment_fidelity_mem_Icc {X ι₁ ι₂ m : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype m]
    (U₁ : X → Matrix.unitaryGroup ι₁ ℂ) (z₁ : ι₁)
    (U₂ : X → Matrix.unitaryGroup ι₂ ℂ) (z₂ : ι₂) (xs : m → X) :
    kernelAlignment (fidelityKernelMatrix U₁ z₁ xs) (fidelityKernelMatrix U₂ z₂ xs) ∈
      Set.Icc (0 : ℝ) 1 :=
  kernelAlignment_mem_Icc_of_posSemidef
    (fidelityKernelMatrix_posSemidef U₁ z₁ xs)
    (fidelityKernelMatrix_posSemidef U₂ z₂ xs)

/-- Kernel Dissimilarity `D_Error` between any two quantum fidelity kernel matrices lies in
`[0, 1]` (`main.tex:868`). -/
theorem kernelDissimilarity_fidelity_mem_Icc {X ι₁ ι₂ m : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype m]
    (U₁ : X → Matrix.unitaryGroup ι₁ ℂ) (z₁ : ι₁)
    (U₂ : X → Matrix.unitaryGroup ι₂ ℂ) (z₂ : ι₂) (xs : m → X) :
    kernelDissimilarity (fidelityKernelMatrix U₁ z₁ xs) (fidelityKernelMatrix U₂ z₂ xs) ∈
      Set.Icc (0 : ℝ) 1 :=
  kernelDissimilarity_mem_Icc_of_posSemidef
    (fidelityKernelMatrix_posSemidef U₁ z₁ xs)
    (fidelityKernelMatrix_posSemidef U₂ z₂ xs)

/-- Kernel-Target Alignment of any quantum fidelity kernel matrix lies in `[0, 1]`. -/
theorem kernelTargetAlignment_fidelity_mem_Icc {X ι m : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m]
    (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (xs : m → X) (y : m → ℝ) :
    kernelTargetAlignment (fidelityKernelMatrix U z₀ xs) y ∈ Set.Icc (0 : ℝ) 1 :=
  kernelTargetAlignment_mem_Icc_of_posSemidef (fidelityKernelMatrix_posSemidef U z₀ xs) y

/-- Kernel-Target Alignment of any exponentiated post-processed quantum fidelity kernel matrix
lies in `[0, 1]` (`main.tex:512-517, 613`). -/
theorem kernelTargetAlignment_expPost_fidelity_mem_Icc {X ι m : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m]
    (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (xs : m → X) (y : m → ℝ) :
    kernelTargetAlignment (expPostKernelMatrix (fidelityKernelMatrix U z₀ xs)) y ∈
      Set.Icc (0 : ℝ) 1 :=
  kernelTargetAlignment_mem_Icc_of_posSemidef
    (expPostKernelMatrix_fidelity_posSemidef U z₀ xs) y

end QuantumKernelBridges

end

end Papers.arxiv_2506_17824
