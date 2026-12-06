module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Spectral and Nilpotent
   Matrix Orderings: Comparison and Applications in Dynamic Systems", arXiv:2510.08579 (v1),
   https://arxiv.org/abs/2510.08579v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Papers.arxiv_2510_08579.Defs

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Stability Class, Solution Norm Envelope, and Asymptotic Dominance

This module formalizes the first half of Section 5 (SNO Applications) of Shih-Yu Chang,
*Spectral and Nilpotent Matrix Orderings: Comparison and Applications in Dynamic Systems*
(`arXiv:2510.08579v1`, `OperatorCompare_SNO_v3.tex`,
lines 819–960):

1. **Stability class, strict SNO stability ordering, and solution norm envelope**
   (`InStabilityClass`, `StabLt`, `solutionNormEnvelope`): Hurwitz stability class
   $\alpha(A) < 0$, the induced strict stability ordering $\prec_{\mathrm{Stab}}$, continuity and
   nonnegativity of $\Gamma_A(t) = \|e^{tA}\|_2$, and exponential decay $\Gamma_A(t) \to 0$ as
   $t \to +\infty$ for $A \in \mathcal{S}$.
2. **Asymptotic dominance** (`tendsto_solutionNormEnvelope_lt_of_spectralAbscissa_lt`,
   `tendsto_solutionNormEnvelope_lt_of_spectralWeakLt_of_ne`,
   `asymptotic_dominance_of_spectralWeakLt_of_spectralAbscissa_ne`,
   `example_diagonal_asymptotic`, `not_asymptotic_dominance_of_spectralWeakLt_eq_abscissa`):
   eventual strict dominance $\Gamma_{A_1}(t) < \Gamma_{A_2}(t)$ when
   $\alpha(A_1) \ne \alpha(A_2)$ under `SpectralWeakLt A₁ A₂`, the $2 \times 2$ diagonal example,
   and a $2 \times 2$ counterexample showing that `SpectralWeakLt A₁ A₂` with equal spectral
   abscissa $\alpha(A_1) = \alpha(A_2)$ need not yield eventual strict dominance.
3. **General induced matrix norms and monotonic vector norms** (`ComplexVectorNorm`,
   `ComplexVectorNorm.IsMonotonic`, `inducedMatNorm`, `inducedSolutionNormEnvelope`,
   `isLeast_inducedSolutionNormEnvelope`,
   `tendsto_inducedSolutionNormEnvelope_zero_of_inStabilityClass`,
   `asymptotic_dominance_of_inducedNorm`): extends Definition 4 and
   Theorem 4 from `Matrix.l2OpNorm` to arbitrary induced matrix norms on `ℂ^n`
   (including all monotonic vector norms).

## Main declarations

* `Papers.arxiv_2510_08579.InStabilityClass`,
  `Papers.arxiv_2510_08579.pos_of_inStabilityClass`,
  `Papers.arxiv_2510_08579.StabLt`,
  `Papers.arxiv_2510_08579.solutionNormEnvelope`,
  `Papers.arxiv_2510_08579.solutionNormEnvelope_eq_l2_opNorm`,
  `Papers.arxiv_2510_08579.norm_toEuclideanLin_exp_le_solutionNormEnvelope`,
  `Papers.arxiv_2510_08579.isLeast_solutionNormEnvelope`,
  `Papers.arxiv_2510_08579.tendsto_solutionNormEnvelope_zero_of_inStabilityClass`.
* `Papers.arxiv_2510_08579.tendsto_solutionNormEnvelope_lt_of_spectralAbscissa_lt`,
  `Papers.arxiv_2510_08579.tendsto_solutionNormEnvelope_lt_of_spectralWeakLt_of_ne`,
  `Papers.arxiv_2510_08579.asymptotic_dominance_of_spectralWeakLt_of_spectralAbscissa_ne`,
  `Papers.arxiv_2510_08579.charpoly_roots_diagonal_two`,
  `Papers.arxiv_2510_08579.sortedEigenvalues_diagonal_two`,
  `Papers.arxiv_2510_08579.solutionNormEnvelope_diagonal_two`,
  `Papers.arxiv_2510_08579.asymptotic_dominance_witness`,
  `Papers.arxiv_2510_08579.not_asymptotic_dominance_of_spectralWeakLt_eq_abscissa`,
  `Papers.arxiv_2510_08579.example_diagonal_asymptotic`.
* `Papers.arxiv_2510_08579.ComplexVectorNorm`,
  `Papers.arxiv_2510_08579.ComplexVectorNorm.IsMonotonic`,
  `Papers.arxiv_2510_08579.ComplexVectorNorm.isMonotonic_iff`,
  `Papers.arxiv_2510_08579.ComplexVectorNorm.l2`,
  `Papers.arxiv_2510_08579.ComplexVectorNorm.l2_apply`,
  `Papers.arxiv_2510_08579.ComplexVectorNorm.isMonotonic_l2`,
  `Papers.arxiv_2510_08579.inducedMatNorm`,
  `Papers.arxiv_2510_08579.inducedMatNorm_mulVec_le`,
  `Papers.arxiv_2510_08579.inducedMatNorm_le_of_mulVec_le`,
  `Papers.arxiv_2510_08579.isLeast_inducedMatNorm`,
  `Papers.arxiv_2510_08579.inducedSolutionNormEnvelope`,
  `Papers.arxiv_2510_08579.inducedSolutionNormEnvelope_def`,
  `Papers.arxiv_2510_08579.isLeast_inducedSolutionNormEnvelope`,
  `Papers.arxiv_2510_08579.tendsto_inducedSolutionNormEnvelope_zero_of_inStabilityClass`,
  `Papers.arxiv_2510_08579.asymptotic_dominance_of_inducedNorm`.

## Source correspondence

Corresponds to `OperatorCompare_SNO_v3.tex`,
Section 5 (SNO Applications):
* Definition 2 (Stability Class): `InStabilityClass`, `pos_of_inStabilityClass`.
* Definition 3 (Strict SNO Stability Ordering): `StabLt`.
* Definition 4 (Solution Norm Envelope): `solutionNormEnvelope`,
  `solutionNormEnvelope_eq_l2_opNorm`, `solutionNormEnvelope_nonneg`,
  `continuous_solutionNormEnvelope`, `norm_toEuclideanLin_exp_le_solutionNormEnvelope`,
  `isLeast_solutionNormEnvelope`, `tendsto_solutionNormEnvelope_zero_of_inStabilityClass`,
  `ComplexVectorNorm`, `ComplexVectorNorm.IsMonotonic`, `inducedMatNorm`,
  `isLeast_inducedMatNorm`, `inducedSolutionNormEnvelope`,
  `isLeast_inducedSolutionNormEnvelope`,
  `tendsto_inducedSolutionNormEnvelope_zero_of_inStabilityClass`.
* Theorem 4 (Asymptotic Dominance): `tendsto_solutionNormEnvelope_lt_of_spectralAbscissa_lt`,
  `tendsto_solutionNormEnvelope_lt_of_spectralWeakLt_of_ne`,
  `asymptotic_dominance_of_spectralWeakLt_of_spectralAbscissa_ne`,
  `asymptotic_dominance_witness`, `not_asymptotic_dominance_of_spectralWeakLt_eq_abscissa`,
  `asymptotic_dominance_of_inducedNorm`.
* Example 1 (Diagonal Matrices): `example_diagonal_asymptotic`.

## Formalization Notes

* In Definition 4 (line 856) and Theorem 5 (line 1023), the
  paper considers a matrix norm induced by a monotonic vector norm ("e.g., the $\ell^2$ norm").
  `solutionNormEnvelope` specializes this choice to `Matrix.l2OpNorm` (which is unitarily
  invariant, as needed in `TransientDominance` for `IsUnitaryJordan` peak comparisons), while
  `inducedSolutionNormEnvelope` and `asymptotic_dominance_of_inducedNorm` (together with
  `transient_eventual_dominance_of_inducedNorm` in `TransientDominance`) establish the
  generalized results for arbitrary induced matrix norms (`ComplexVectorNorm`, including all
  `ComplexVectorNorm.IsMonotonic`).
* In Theorem 4 (Step 4, lines 929–933 of `OperatorCompare_SNO_v3.tex`), the proof
  asserts that when `SpectralWeakLt A₁ A₂` holds with equal spectral abscissas
  `A₁.spectralAbscissa = A₂.spectralAbscissa`, the remaining eigenvalue sums yield a strictly
  smaller polynomial prefactor so `Γ_{A₁}(t) < Γ_{A₂}(t)` for large `t`. For
  `A₁ = diag(-1, -3)` and `A₂ = diag(-1, -2)`, `SpectralWeakLt A₁ A₂` holds with equal spectral
  abscissa `-1`, yet `Γ_{A₁}(t) = exp (-t) = Γ_{A₂}(t)` for all `t ≥ 0`
  (`not_asymptotic_dominance_of_spectralWeakLt_eq_abscissa`).
-/

public section

open Filter NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator Polynomial Topology

namespace Papers.arxiv_2510_08579

/-! ### 1. Stability Class, Strict SNO Stability Ordering, and Solution Norm Envelope -/

/-- A square complex matrix `A` belongs to the **stability class** $\mathcal{S}$ when its
spectral abscissa `A.spectralAbscissa` is strictly negative. -/
def InStabilityClass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.spectralAbscissa < 0

/-- Definitional expansion of `InStabilityClass`. -/
theorem inStabilityClass_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    InStabilityClass A = (A.spectralAbscissa < 0) := by
  rfl

/-- Characterization of `InStabilityClass`. -/
@[grind =]
theorem inStabilityClass_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    InStabilityClass A ↔ A.spectralAbscissa < 0 :=
  Iff.rfl

/-- Every matrix in `InStabilityClass` has positive dimension `0 < n`. -/
theorem pos_of_inStabilityClass {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : InStabilityClass A) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  have h0 : A.spectralAbscissa = 0 := Matrix.spectralAbscissa_of_isEmpty A
  rw [inStabilityClass_iff, h0] at h
  exact lt_irrefl 0 h

/-- Strict SNO stability ordering `A ≺_Stab B`: both `A` and `B` belong to `InStabilityClass`
and `SNOLt A B`. -/
def StabLt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  InStabilityClass A ∧ InStabilityClass B ∧ SNOLt A B

/-- Definitional expansion of `StabLt`. -/
theorem stabLt_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    StabLt A B = (InStabilityClass A ∧ InStabilityClass B ∧ SNOLt A B) := by
  rfl

/-- Characterization of `StabLt`. -/
@[grind =]
theorem stabLt_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} :
    StabLt A B ↔ InStabilityClass A ∧ InStabilityClass B ∧ SNOLt A B :=
  Iff.rfl

private lemma real_smul_matrix {m : ℕ} (t : ℝ) (M : Matrix (Fin m) (Fin m) ℂ) :
    (t : ℂ) • M = t • M := by
  ext i j
  simp [Complex.real_smul]

private lemma norm_eq_l2OpNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    ‖M‖ = Matrix.l2OpNorm M := by
  rw [Matrix.l2_opNorm_def, Matrix.l2OpNorm_def]

/-- The **solution norm envelope** $\Gamma_A(t) = \|e^{tA}\|_2$ of $\dot{x} = Ax$ under the
Euclidean $\ell^2$ operator norm. -/
noncomputable def solutionNormEnvelope {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : ℝ :=
  Matrix.l2OpNorm (NormedSpace.exp (t • A))

/-- Definitional expansion of `solutionNormEnvelope`. -/
theorem solutionNormEnvelope_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    solutionNormEnvelope A t = Matrix.l2OpNorm (NormedSpace.exp (t • A)) := by
  rfl

/-- Under the Euclidean $\ell^2$ operator norm on matrices, `solutionNormEnvelope A t` equals
`‖NormedSpace.exp (t • A)‖`. -/
theorem solutionNormEnvelope_eq_l2_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    solutionNormEnvelope A t = ‖NormedSpace.exp (t • A)‖ := by
  rw [solutionNormEnvelope_def, ← norm_eq_l2OpNorm]

/-- `solutionNormEnvelope A t` is nonnegative for all `t`. -/
@[simp]
theorem solutionNormEnvelope_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    0 ≤ solutionNormEnvelope A t :=
  Matrix.l2OpNorm_nonneg _

/-- For `0 < n`, `solutionNormEnvelope A 0 = 1`. -/
@[simp]
theorem solutionNormEnvelope_zero {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    solutionNormEnvelope A 0 = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [solutionNormEnvelope_def]

/-- The solution norm envelope `t ↦ solutionNormEnvelope A t` is continuous on `ℝ`. -/
theorem continuous_solutionNormEnvelope {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (solutionNormEnvelope A) := by
  have h1 : Continuous fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • A) :=
    (differentiable_exp_smul_const ℂ A).continuous.comp Complex.continuous_ofReal
  exact h1.norm.congr fun t ↦ by
    rw [real_smul_matrix, ← solutionNormEnvelope_eq_l2_opNorm]

/-- Every trajectory `t ↦ exp (t • A) x₀` of `ẋ = A x` in `EuclideanSpace ℂ (Fin n)` is bounded in
norm by `solutionNormEnvelope A t * ‖x₀‖`. -/
theorem norm_toEuclideanLin_exp_le_solutionNormEnvelope {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (x₀ : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin (NormedSpace.exp (t • A)) x₀‖ ≤
      solutionNormEnvelope A t * ‖x₀‖ := by
  rw [solutionNormEnvelope_def, Matrix.l2OpNorm_def]
  exact ((Matrix.toEuclideanLin (NormedSpace.exp (t • A))).toContinuousLinearMap).le_opNorm x₀

/-- On `Set.Ici (0 : ℝ)`, `t ↦ solutionNormEnvelope A t` is the pointwise smallest continuous
upper bound of `t ↦ ‖NormedSpace.exp (t • A)‖`. -/
theorem isLeast_solutionNormEnvelope {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsLeast
      {g : Set.Ici (0 : ℝ) → ℝ |
        Continuous g ∧ ∀ t : Set.Ici (0 : ℝ), ‖NormedSpace.exp (t.1 • A)‖ ≤ g t}
      (fun t : Set.Ici (0 : ℝ) ↦ solutionNormEnvelope A t.1) := by
  refine ⟨⟨(continuous_solutionNormEnvelope A).comp continuous_subtype_val, fun t ↦ ?_⟩, ?_⟩
  · dsimp only
    rw [solutionNormEnvelope_eq_l2_opNorm]
  · rintro g ⟨_, hg⟩ t
    dsimp only
    rw [solutionNormEnvelope_eq_l2_opNorm]
    exact hg t

/-- If `A ∈ InStabilityClass`, then `solutionNormEnvelope A t → 0` as `t → +∞`. -/
theorem tendsto_solutionNormEnvelope_zero_of_inStabilityClass {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (h : InStabilityClass A) :
    Tendsto (solutionNormEnvelope A) atTop (𝓝 0) := by
  have hn : 0 < n := pos_of_inStabilityClass h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hα : A.spectralAbscissa < 0 := inStabilityClass_iff.mp h
  have hhalf : A.spectralAbscissa < A.spectralAbscissa / 2 := by linarith
  have hlim := Matrix.tendsto_inv_mul_log_l2_opNorm_exp_atTop A
  have hev : ∀ᶠ t : ℝ in atTop,
      solutionNormEnvelope A t ≤ Real.exp (t * (A.spectralAbscissa / 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Iio_mem_nhds hhalf)] with
      t ht hlt
    have hlow : Real.exp (t * A.spectralAbscissa) ≤ ‖NormedSpace.exp ((t : ℂ) • A)‖ :=
      Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp A ht.le
    have hpos : 0 < ‖NormedSpace.exp ((t : ℂ) • A)‖ := lt_of_lt_of_le (Real.exp_pos _) hlow
    have hlog : Real.log ‖NormedSpace.exp ((t : ℂ) • A)‖ < t * (A.spectralAbscissa / 2) := by
      have hm := mul_lt_mul_of_pos_left hlt ht
      rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hm
    have hexp : ‖NormedSpace.exp ((t : ℂ) • A)‖ < Real.exp (t * (A.spectralAbscissa / 2)) := by
      have h1 := Real.exp_lt_exp.mpr hlog
      rwa [Real.exp_log hpos] at h1
    rw [solutionNormEnvelope_eq_l2_opNorm, ← real_smul_matrix]
    exact hexp.le
  have hdecay : Tendsto (fun t : ℝ ↦ Real.exp (t * (A.spectralAbscissa / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.atTop_mul_const_of_neg (by linarith : A.spectralAbscissa / 2 < 0)
        tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
    (Filter.Eventually.of_forall (solutionNormEnvelope_nonneg A)) hev

/-! ### 2. Asymptotic Dominance and Diagonal Examples -/

/-- If `0 < n` and `A₁.spectralAbscissa < A₂.spectralAbscissa`, then there exists `T > 0` such
that `solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t` for all `t > T`. -/
theorem tendsto_solutionNormEnvelope_lt_of_spectralAbscissa_lt {n : ℕ} (hn : 0 < n)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hα : A₁.spectralAbscissa < A₂.spectralAbscissa) :
    ∃ T > 0, ∀ t > T, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ : ℝ := (A₁.spectralAbscissa + A₂.spectralAbscissa) / 2
  have hμ₁ : A₁.spectralAbscissa < μ := by dsimp [μ]; linarith
  have hμ₂ : μ < A₂.spectralAbscissa := by dsimp [μ]; linarith
  have hlim := Matrix.tendsto_inv_mul_log_l2_opNorm_exp_atTop A₁
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hμ₁))
  refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have htT₀ : T₀ ≤ t := (le_max_left _ _).trans ht.le
  have hlow₁ : Real.exp (t * A₁.spectralAbscissa) ≤ ‖NormedSpace.exp ((t : ℂ) • A₁)‖ :=
    Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp A₁ ht0.le
  have hpos₁ : 0 < ‖NormedSpace.exp ((t : ℂ) • A₁)‖ := lt_of_lt_of_le (Real.exp_pos _) hlow₁
  have hlog₁ : Real.log ‖NormedSpace.exp ((t : ℂ) • A₁)‖ < t * μ := by
    have hm := mul_lt_mul_of_pos_left (hT₀ t htT₀) ht0
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hm
  have hub₁ : solutionNormEnvelope A₁ t < Real.exp (t * μ) := by
    rw [solutionNormEnvelope_eq_l2_opNorm, ← real_smul_matrix]
    have h1 := Real.exp_lt_exp.mpr hlog₁
    rwa [Real.exp_log hpos₁] at h1
  have hmid : Real.exp (t * μ) < Real.exp (t * A₂.spectralAbscissa) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hμ₂ ht0)
  have hlb₂ : Real.exp (t * A₂.spectralAbscissa) ≤ solutionNormEnvelope A₂ t := by
    rw [solutionNormEnvelope_eq_l2_opNorm, ← real_smul_matrix]
    exact Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp A₂ ht0.le
  exact lt_of_lt_of_le (lt_trans hub₁ hmid) hlb₂

/-- If `0 < n`, `SpectralWeakLt A₁ A₂`, and `A₁.spectralAbscissa ≠ A₂.spectralAbscissa`, then
weak majorization forces `A₁.spectralAbscissa < A₂.spectralAbscissa`, yielding `T > 0` with
`solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t` for all `t > T`. -/
theorem tendsto_solutionNormEnvelope_lt_of_spectralWeakLt_of_ne {n : ℕ}
    (hn : 0 < n) {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (hw : SpectralWeakLt A₁ A₂) (hα : A₁.spectralAbscissa ≠ A₂.spectralAbscissa) :
    ∃ T > 0, ∀ t > T, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t := by
  have hw_le : SpectralWeakLe A₁ A₂ :=
    spectralWeakLe_iff.mpr (strictWeakMajorizes_iff.mp (spectralWeakLt_iff.mp hw)).1
  have hle : A₁.spectralAbscissa ≤ A₂.spectralAbscissa :=
    spectralAbscissa_le_of_spectralWeakLe hn hw_le
  exact tendsto_solutionNormEnvelope_lt_of_spectralAbscissa_lt hn (lt_of_le_of_ne hle hα)

/-- **Asymptotic Dominance (unequal spectral-abscissa case)**: if `A₁, A₂ ∈ InStabilityClass`,
`SpectralWeakLt A₁ A₂`, and `A₁.spectralAbscissa ≠ A₂.spectralAbscissa`, then both envelopes
decay to `0` as `t → +∞` and there exists `T > 0` such that
`solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t` for all `t > T`. -/
theorem asymptotic_dominance_of_spectralWeakLt_of_spectralAbscissa_ne {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : InStabilityClass A₁) (h₂ : InStabilityClass A₂)
    (hw : SpectralWeakLt A₁ A₂) (hα : A₁.spectralAbscissa ≠ A₂.spectralAbscissa) :
    Tendsto (solutionNormEnvelope A₁) atTop (𝓝 0) ∧
      Tendsto (solutionNormEnvelope A₂) atTop (𝓝 0) ∧
      (∃ T > 0, ∀ t > T, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) :=
  ⟨tendsto_solutionNormEnvelope_zero_of_inStabilityClass h₁,
    tendsto_solutionNormEnvelope_zero_of_inStabilityClass h₂,
    tendsto_solutionNormEnvelope_lt_of_spectralWeakLt_of_ne
      (pos_of_inStabilityClass h₁) hw hα⟩

/-- The characteristic polynomial roots of `Matrix.diagonal ![a, b]` form `{a, b}`. -/
theorem charpoly_roots_diagonal_two (a b : ℂ) :
    (Matrix.diagonal ![a, b]).charpoly.roots = {a, b} := by
  simp [Matrix.charpoly_diagonal, Fin.prod_univ_two,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
      (Polynomial.X_sub_C_ne_zero b))]

/-- When `b.re < a.re`, the descending `lexLe`-sorted eigenvalues of `Matrix.diagonal ![a, b]`
are `![a, b]`. -/
theorem sortedEigenvalues_diagonal_two {a b : ℂ} (hab : b.re < a.re) :
    sortedEigenvalues (Matrix.diagonal ![a, b]) = ![a, b] := by
  have hlist : sortedEigenvalueList (Matrix.diagonal ![a, b]) = [a, b] := by
    refine (eq_sortedEigenvalueList_of_perm_roots (Matrix.diagonal ![a, b]) [a, b] ?_ ?_).symm
    · rw [List.pairwise_pair]
      exact lexLe_iff.mpr (Or.inl hab)
    · rw [charpoly_roots_diagonal_two]
      rfl
  ext i
  fin_cases i <;> simp [sortedEigenvalues_apply, hlist]

/-- The solution norm envelope of `Matrix.diagonal ![a, b]` at time `t` is
`max (Real.exp (t * a.re)) (Real.exp (t * b.re))`. -/
theorem solutionNormEnvelope_diagonal_two (a b : ℂ) (t : ℝ) :
    solutionNormEnvelope (Matrix.diagonal ![a, b]) t =
      max (Real.exp (t * a.re)) (Real.exp (t * b.re)) := by
  rw [solutionNormEnvelope_eq_l2_opNorm]
  have hsmul : t • Matrix.diagonal ![a, b] =
      Matrix.diagonal (fun i : Fin 2 ↦ (t : ℂ) * (![a, b] i)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
  rw [hsmul, Matrix.exp_diagonal, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (Real.exp_pos _).le)]
    intro i
    fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
  · refine max_le ?_ ?_
    · have h0 := norm_le_pi_norm (NormedSpace.exp (fun i : Fin 2 ↦ (t : ℂ) * (![a, b] i))) 0
      simpa [← Complex.exp_eq_exp_ℂ, Complex.norm_exp] using h0
    · have h1 := norm_le_pi_norm (NormedSpace.exp (fun i : Fin 2 ↦ (t : ℂ) * (![a, b] i))) 1
      simpa [← Complex.exp_eq_exp_ℂ, Complex.norm_exp] using h1

/-- Joint satisfiability witness for
`asymptotic_dominance_of_spectralWeakLt_of_spectralAbscissa_ne`:
`A₁ = diag(-2, -3)` and `A₂ = diag(-1, -2)` both lie in `InStabilityClass`, satisfy
`SpectralWeakLt A₁ A₂` and `A₁.spectralAbscissa ≠ A₂.spectralAbscissa`, and satisfy eventual
strict envelope dominance. -/
theorem asymptotic_dominance_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-2, -3]
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, -2]
    InStabilityClass A₁ ∧ InStabilityClass A₂ ∧
      SpectralWeakLt A₁ A₂ ∧
      A₁.spectralAbscissa ≠ A₂.spectralAbscissa ∧
      (∃ T > 0, ∀ t > T, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) := by
  intro A₁ A₂
  have hs₁ : sortedEigenvalues A₁ = ![-2, -3] :=
    sortedEigenvalues_diagonal_two (by norm_num)
  have hs₂ : sortedEigenvalues A₂ = ![-1, -2] :=
    sortedEigenvalues_diagonal_two (by norm_num)
  have hα₁ : A₁.spectralAbscissa = -2 := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa (by decide : 0 < 2) A₁, hs₁]
    simp
  have hα₂ : A₂.spectralAbscissa = -1 := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa (by decide : 0 < 2) A₂, hs₂]
    simp
  have hst₁ : InStabilityClass A₁ := by rw [inStabilityClass_iff, hα₁]; norm_num
  have hst₂ : InStabilityClass A₂ := by rw [inStabilityClass_iff, hα₂]; norm_num
  have hw : SpectralWeakLt A₁ A₂ := by
    rw [spectralWeakLt_iff, hs₁, hs₂]
    refine strictWeakMajorizes_of_forall_lexLe_of_exists_lexLt (fun i ↦ ?_) ⟨0, ?_⟩
    · fin_cases i <;> exact lexLe_iff.mpr (Or.inl (by norm_num))
    · exact lexLt_iff.mpr (Or.inl (by norm_num))
  have hα_ne : A₁.spectralAbscissa ≠ A₂.spectralAbscissa := by linarith
  exact ⟨hst₁, hst₂, hw, hα_ne,
    (asymptotic_dominance_of_spectralWeakLt_of_spectralAbscissa_ne hst₁ hst₂ hw hα_ne).2.2⟩

/-- **Counterexample to unguarded asymptotic dominance on equal spectral abscissa**:
`A₁ = diag(-1, -3)` and `A₂ = diag(-1, -2)` belong to `InStabilityClass` and satisfy
`SpectralWeakLt A₁ A₂` with equal spectral abscissa `-1`, yet `solutionNormEnvelope A₁ t =
Real.exp (-t) = solutionNormEnvelope A₂ t` for all `t ≥ 0`. -/
theorem not_asymptotic_dominance_of_spectralWeakLt_eq_abscissa :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, -3]
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, -2]
    InStabilityClass A₁ ∧ InStabilityClass A₂ ∧
      SpectralWeakLt A₁ A₂ ∧
      (∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₁ t = Real.exp (-t) ∧
        solutionNormEnvelope A₂ t = Real.exp (-t)) ∧
      ¬ (∃ T > 0, ∀ t > T, solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) := by
  intro A₁ A₂
  have hs₁ : sortedEigenvalues A₁ = ![-1, -3] :=
    sortedEigenvalues_diagonal_two (by norm_num)
  have hs₂ : sortedEigenvalues A₂ = ![-1, -2] :=
    sortedEigenvalues_diagonal_two (by norm_num)
  have hα₁ : A₁.spectralAbscissa = -1 := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa (by decide : 0 < 2) A₁, hs₁]
    simp
  have hα₂ : A₂.spectralAbscissa = -1 := by
    rw [← sortedEigenvalues_zero_re_eq_spectralAbscissa (by decide : 0 < 2) A₂, hs₂]
    simp
  have hw : SpectralWeakLt A₁ A₂ := by
    rw [spectralWeakLt_iff, hs₁, hs₂]
    refine strictWeakMajorizes_of_forall_lexLe_of_exists_lexLt (fun i ↦ ?_) ⟨1, ?_⟩
    · fin_cases i
      · exact lexLe_refl _
      · exact lexLe_iff.mpr (Or.inl (by norm_num))
    · exact lexLt_iff.mpr (Or.inl (by norm_num))
  have henv : ∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₁ t = Real.exp (-t) ∧
      solutionNormEnvelope A₂ t = Real.exp (-t) := by
    intro t ht
    rw [solutionNormEnvelope_diagonal_two, solutionNormEnvelope_diagonal_two]
    simp only [Complex.neg_re, Complex.one_re, Complex.re_ofNat, mul_neg, mul_one]
    exact ⟨max_eq_left (Real.exp_le_exp.mpr (by linarith)),
      max_eq_left (Real.exp_le_exp.mpr (by linarith))⟩
  refine ⟨by rw [inStabilityClass_iff, hα₁]; norm_num,
    by rw [inStabilityClass_iff, hα₂]; norm_num, hw, henv, ?_⟩
  rintro ⟨T, _, hlt⟩
  have hgt := hlt (T + 1) (by linarith)
  obtain ⟨h1, h2⟩ := henv (T + 1) (by linarith)
  linarith

/-- **Example (Diagonal Matrices)**: for `A₁ = diag(-2, -1)` and `A₂ = diag(-1, 0)`,
`SpectralWeakLt A₁ A₂` holds, `solutionNormEnvelope A₁ t = Real.exp (-t)`,
`solutionNormEnvelope A₂ t = 1`, and `solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t`
for all `t > 0`. -/
theorem example_diagonal_asymptotic :
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-2, -1]
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, 0]
    SpectralWeakLt A₁ A₂ ∧
      (∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₁ t = Real.exp (-t)) ∧
      (∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₂ t = 1) ∧
      (∀ t : ℝ, 0 < t → solutionNormEnvelope A₁ t < solutionNormEnvelope A₂ t) := by
  intro A₁ A₂
  have hs₁ : sortedEigenvalues A₁ = ![-1, -2] := by
    have hlist : sortedEigenvalueList A₁ = [-1, -2] := by
      refine (eq_sortedEigenvalueList_of_perm_roots A₁ [-1, -2] ?_ ?_).symm
      · rw [List.pairwise_pair]; exact lexLe_iff.mpr (Or.inl (by norm_num))
      · rw [charpoly_roots_diagonal_two, Multiset.pair_comm]; rfl
    ext i; fin_cases i <;> simp [sortedEigenvalues_apply, hlist]
  have hs₂ : sortedEigenvalues A₂ = ![0, -1] := by
    have hlist : sortedEigenvalueList A₂ = [0, -1] := by
      refine (eq_sortedEigenvalueList_of_perm_roots A₂ [0, -1] ?_ ?_).symm
      · rw [List.pairwise_pair]; exact lexLe_iff.mpr (Or.inl (by norm_num))
      · rw [charpoly_roots_diagonal_two, Multiset.pair_comm]; rfl
    ext i; fin_cases i <;> simp [sortedEigenvalues_apply, hlist]
  have hw : SpectralWeakLt A₁ A₂ := by
    rw [spectralWeakLt_iff, hs₁, hs₂]
    refine strictWeakMajorizes_of_forall_lexLe_of_exists_lexLt (fun i ↦ ?_) ⟨0, ?_⟩
    · fin_cases i <;> exact lexLe_iff.mpr (Or.inl (by norm_num))
    · exact lexLt_iff.mpr (Or.inl (by norm_num))
  have henv₁ : ∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₁ t = Real.exp (-t) := by
    intro t ht
    rw [solutionNormEnvelope_diagonal_two]
    simp only [Complex.neg_re, Complex.re_ofNat, Complex.one_re, mul_neg, mul_one]
    exact max_eq_right (Real.exp_le_exp.mpr (by linarith))
  have henv₂ : ∀ t : ℝ, 0 ≤ t → solutionNormEnvelope A₂ t = 1 := by
    intro t ht
    rw [solutionNormEnvelope_diagonal_two]
    simp only [Complex.neg_re, Complex.one_re, Complex.zero_re, mul_zero, Real.exp_zero]
    exact max_eq_right (Real.exp_le_one_iff.mpr (by linarith))
  refine ⟨hw, henv₁, henv₂, fun t ht ↦ ?_⟩
  rw [henv₁ t ht.le, henv₂ t ht.le, Real.exp_lt_one_iff]
  linarith

/-! ### 3. General Induced Matrix Norms and Monotonic Vector Norms -/

/-- A positive-definite complex vector norm on `Fin n → ℂ`. -/
structure ComplexVectorNorm (n : ℕ) where
  /-- Underlying norm functional. -/
  toFun : (Fin n → ℂ) → ℝ
  /-- Zero maps to zero. -/
  map_zero' : toFun 0 = 0
  /-- Subadditivity (triangle inequality). -/
  add_le' : ∀ x y : Fin n → ℂ, toFun (x + y) ≤ toFun x + toFun y
  /-- Complex homogeneity. -/
  smul' : ∀ (c : ℂ) (x : Fin n → ℂ), toFun (c • x) = ‖c‖ * toFun x
  /-- Positive definiteness. -/
  eq_zero_of_apply_eq_zero' : ∀ x : Fin n → ℂ, toFun x = 0 → x = 0

instance instFunLikeComplexVectorNorm {n : ℕ} :
    FunLike (ComplexVectorNorm n) (Fin n → ℂ) ℝ where
  coe ν := ν.toFun
  coe_injective := by
    rintro ⟨f₁, _, _, _, _⟩ ⟨f₂, _, _, _, _⟩ h
    cases h
    rfl

namespace ComplexVectorNorm

@[simp]
theorem map_zero {n : ℕ} (ν : ComplexVectorNorm n) : ν 0 = 0 :=
  ν.map_zero'

theorem map_add_le {n : ℕ} (ν : ComplexVectorNorm n) (x y : Fin n → ℂ) :
    ν (x + y) ≤ ν x + ν y :=
  ν.add_le' x y

theorem map_smul {n : ℕ} (ν : ComplexVectorNorm n) (c : ℂ) (x : Fin n → ℂ) :
    ν (c • x) = ‖c‖ * ν x :=
  ν.smul' c x

@[simp]
theorem map_neg {n : ℕ} (ν : ComplexVectorNorm n) (x : Fin n → ℂ) :
    ν (-x) = ν x := by
  have h : (-x : Fin n → ℂ) = (-1 : ℂ) • x := by ext i; simp
  rw [h, ν.map_smul, norm_neg, norm_one, one_mul]

theorem nonneg {n : ℕ} (ν : ComplexVectorNorm n) (x : Fin n → ℂ) :
    0 ≤ ν x := by
  have h : (0 : ℝ) ≤ ν x + ν (-x) := by
    calc (0 : ℝ) = ν 0 := ν.map_zero.symm
      _ = ν (x + (-x)) := by rw [add_neg_cancel]
      _ ≤ ν x + ν (-x) := ν.map_add_le x (-x)
  rw [ν.map_neg] at h
  linarith

theorem eq_zero_of_apply_eq_zero {n : ℕ} (ν : ComplexVectorNorm n) {x : Fin n → ℂ}
    (hx : ν x = 0) : x = 0 :=
  ν.eq_zero_of_apply_eq_zero' x hx

/-- A complex vector norm `ν` on `Fin n → ℂ` is **monotonic** (Horn & Johnson, Def. 5.5.10) if
entrywise modulus dominance `‖x i‖ ≤ ‖y i‖` for all `i` implies `ν x ≤ ν y`. -/
def IsMonotonic {n : ℕ} (ν : ComplexVectorNorm n) : Prop :=
  ∀ x y : Fin n → ℂ, (∀ i : Fin n, ‖x i‖ ≤ ‖y i‖) → ν x ≤ ν y

/-- Characterization of `ComplexVectorNorm.IsMonotonic`. -/
theorem isMonotonic_iff {n : ℕ} {ν : ComplexVectorNorm n} :
    ν.IsMonotonic ↔ ∀ x y : Fin n → ℂ, (∀ i : Fin n, ‖x i‖ ≤ ‖y i‖) → ν x ≤ ν y := by
  rfl

/-- The Euclidean `ℓ²` vector norm on `Fin n → ℂ` packaged as a `ComplexVectorNorm`. -/
noncomputable def l2 (n : ℕ) : ComplexVectorNorm n where
  toFun x := ‖WithLp.toLp 2 x‖
  map_zero' := by simp
  add_le' x y := norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  smul' c x := by
    change ‖c • WithLp.toLp 2 x‖ = ‖c‖ * ‖WithLp.toLp 2 x‖
    exact norm_smul c (WithLp.toLp 2 x)
  eq_zero_of_apply_eq_zero' x hx := by
    have h0 : WithLp.toLp 2 x = 0 := norm_eq_zero.mp hx
    exact congrArg WithLp.ofLp h0

/-- Evaluation of `ComplexVectorNorm.l2 n` on `x : Fin n → ℂ`. -/
theorem l2_apply (n : ℕ) (x : Fin n → ℂ) : l2 n x = ‖WithLp.toLp 2 x‖ := by
  rfl

/-- The Euclidean `ℓ²` vector norm is monotonic. -/
theorem isMonotonic_l2 (n : ℕ) : (l2 n).IsMonotonic := by
  intro x y hxy
  simp only [l2, DFunLike.coe]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  exact sq_le_sq' (by linarith [norm_nonneg (x i), norm_nonneg (y i)]) (hxy i)

end ComplexVectorNorm

private def WithComplexVectorNorm {n : ℕ} (_ν : ComplexVectorNorm n) : Type :=
  Fin n → ℂ

private instance instAddCommGroupWithComplexVectorNorm {n : ℕ} (ν : ComplexVectorNorm n) :
    AddCommGroup (WithComplexVectorNorm ν) :=
  (inferInstance : AddCommGroup (Fin n → ℂ))

private instance instModuleWithComplexVectorNorm {n : ℕ} (ν : ComplexVectorNorm n) :
    Module ℂ (WithComplexVectorNorm ν) :=
  (inferInstance : Module ℂ (Fin n → ℂ))

private instance instNormedAddCommGroupWithComplexVectorNorm {n : ℕ} (ν : ComplexVectorNorm n) :
    NormedAddCommGroup (WithComplexVectorNorm ν) :=
  { toAddCommGroup := instAddCommGroupWithComplexVectorNorm ν
    norm := fun x ↦ ν x
    dist := fun x y ↦ ν (x - y)
    dist_self := fun x ↦ by
      have h0 : (x : Fin n → ℂ) - x = 0 := sub_self _
      exact (congrArg ν h0).trans ν.map_zero
    dist_comm := fun x y ↦ by
      have hneg : (x : Fin n → ℂ) - y = -(y - x) := (neg_sub _ _).symm
      exact (congrArg ν hneg).trans (ν.map_neg _)
    dist_triangle := fun x y z ↦ by
      have hsub : (x : Fin n → ℂ) - z = (x - y) + (y - z) := by abel
      exact (congrArg ν hsub).trans_le (ν.map_add_le _ _)
    edist_dist := fun x y ↦ (ENNReal.ofReal_eq_coe_nnreal (ν.nonneg _)).symm
    dist_eq := fun x y ↦ by
      have hneg : (x : Fin n → ℂ) - y = -(-x + y) := by
        rw [neg_add', neg_neg, sub_eq_add_neg, add_comm]
      exact (congrArg ν hneg).trans (ν.map_neg _)
    eq_of_dist_eq_zero := fun h ↦ sub_eq_zero.mp (ν.eq_zero_of_apply_eq_zero h) }

private instance instNormedSpaceWithComplexVectorNorm {n : ℕ} (ν : ComplexVectorNorm n) :
    NormedSpace ℂ (WithComplexVectorNorm ν) where
  norm_smul_le c x := by
    have hsmul : ((c • x : WithComplexVectorNorm ν) : Fin n → ℂ) = c • (x : Fin n → ℂ) := rfl
    change ν (c • (x : Fin n → ℂ)) ≤ ‖c‖ * ν (x : Fin n → ℂ)
    exact (ν.map_smul c x).le

private def toWithComplexVectorNorm {n : ℕ} (ν : ComplexVectorNorm n) :
    (Fin n → ℂ) ≃ₗ[ℂ] WithComplexVectorNorm ν where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance instFiniteDimensionalWithComplexVectorNorm {n : ℕ} (ν : ComplexVectorNorm n) :
    FiniteDimensional ℂ (WithComplexVectorNorm ν) :=
  (toWithComplexVectorNorm ν).finiteDimensional

private noncomputable def toComplexNormCLM {n : ℕ} (ν : ComplexVectorNorm n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    WithComplexVectorNorm ν →L[ℂ] WithComplexVectorNorm ν :=
  ((toWithComplexVectorNorm ν).toLinearMap.comp
    ((Matrix.mulVecLin M).comp (toWithComplexVectorNorm ν).symm.toLinearMap)).toContinuousLinearMap

/-- Matrix operator norm induced by a complex vector norm `ν : ComplexVectorNorm n`. -/
noncomputable def inducedMatNorm {n : ℕ} (ν : ComplexVectorNorm n)
    (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖toComplexNormCLM ν M‖

/-- Submultiplicativity of `inducedMatNorm ν` with respect to matrix-vector multiplication. -/
theorem inducedMatNorm_mulVec_le {n : ℕ} (ν : ComplexVectorNorm n)
    (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ν (M *ᵥ x) ≤ inducedMatNorm ν M * ν x := by
  change ‖toComplexNormCLM ν M (toWithComplexVectorNorm ν x)‖ ≤
    ‖toComplexNormCLM ν M‖ * ‖toWithComplexVectorNorm ν x‖
  exact ContinuousLinearMap.le_opNorm _ _

/-- Operator-norm upper bound criterion for `inducedMatNorm ν`. -/
theorem inducedMatNorm_le_of_mulVec_le {n : ℕ} (ν : ComplexVectorNorm n)
    (M : Matrix (Fin n) (Fin n) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : Fin n → ℂ, ν (M *ᵥ x) ≤ C * ν x) :
    inducedMatNorm ν M ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound (toComplexNormCLM ν M) hC fun x ↦ ?_
  exact hbound x

/-- `inducedMatNorm ν M` is nonnegative. -/
@[simp]
theorem inducedMatNorm_nonneg {n : ℕ} (ν : ComplexVectorNorm n) (M : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ inducedMatNorm ν M :=
  norm_nonneg _

/-- `inducedMatNorm ν M` is the least nonnegative constant `C` satisfying
`ν (M *ᵥ x) ≤ C * ν x` for all `x : Fin n → ℂ`. -/
theorem isLeast_inducedMatNorm {n : ℕ} (ν : ComplexVectorNorm n) (M : Matrix (Fin n) (Fin n) ℂ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x : Fin n → ℂ, ν (M *ᵥ x) ≤ C * ν x}
      (inducedMatNorm ν M) :=
  ⟨⟨inducedMatNorm_nonneg ν M, fun x ↦ inducedMatNorm_mulVec_le ν M x⟩,
    fun _ ⟨hC, hbound⟩ ↦ inducedMatNorm_le_of_mulVec_le ν M hC hbound⟩

/-- Subadditivity of `inducedMatNorm ν`. -/
theorem inducedMatNorm_add_le {n : ℕ} (ν : ComplexVectorNorm n) (M N : Matrix (Fin n) (Fin n) ℂ) :
    inducedMatNorm ν (M + N) ≤ inducedMatNorm ν M + inducedMatNorm ν N := by
  have hadd : toComplexNormCLM ν (M + N) = toComplexNormCLM ν M + toComplexNormCLM ν N := by
    ext x
    simp [toComplexNormCLM, toWithComplexVectorNorm]
  change ‖toComplexNormCLM ν (M + N)‖ ≤ ‖toComplexNormCLM ν M‖ + ‖toComplexNormCLM ν N‖
  rw [hadd]
  exact norm_add_le _ _

/-- Positive norm equivalence between `inducedMatNorm ν` and `Matrix.l2OpNorm` on
`Matrix (Fin n) (Fin n) ℂ`. -/
theorem exists_pos_equiv_l2OpNorm {n : ℕ} (ν : ComplexVectorNorm n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ M : Matrix (Fin n) (Fin n) ℂ,
        c * Matrix.l2OpNorm M ≤ inducedMatNorm ν M ∧
        inducedMatNorm ν M ≤ C * Matrix.l2OpNorm M := by
  let eL : EuclideanSpace ℂ (Fin n) →L[ℂ] WithComplexVectorNorm ν :=
    ⟨((toWithComplexVectorNorm ν).toLinearMap.comp
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap),
      LinearMap.continuous_of_finiteDimensional _⟩
  let eL_inv : WithComplexVectorNorm ν →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    ⟨((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap.comp
      (toWithComplexVectorNorm ν).symm.toLinearMap),
      LinearMap.continuous_of_finiteDimensional _⟩
  let C : ℝ := max (‖eL‖ * ‖eL_inv‖) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C⁻¹, C, inv_pos.mpr hC, hC, fun M ↦ ?_⟩
  let T₂ : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hcomp₁ : toComplexNormCLM ν M = eL.comp (T₂.comp eL_inv) := by
    ext x
    rfl
  have hcomp₂ : T₂ = eL_inv.comp ((toComplexNormCLM ν M).comp eL) := by
    ext x
    rfl
  have hle_C : ‖eL‖ * ‖eL_inv‖ ≤ C := le_max_left _ _
  have hub : inducedMatNorm ν M ≤ C * Matrix.l2OpNorm M := by
    change ‖toComplexNormCLM ν M‖ ≤ C * Matrix.l2OpNorm M
    rw [hcomp₁, Matrix.l2OpNorm_def]
    calc ‖eL.comp (T₂.comp eL_inv)‖
        ≤ ‖eL‖ * ‖T₂.comp eL_inv‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖eL‖ * (‖T₂‖ * ‖eL_inv‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = (‖eL‖ * ‖eL_inv‖) * ‖T₂‖ := by ring
      _ ≤ C * ‖T₂‖ := mul_le_mul_of_nonneg_right hle_C (norm_nonneg _)
  have hlb : C⁻¹ * Matrix.l2OpNorm M ≤ inducedMatNorm ν M := by
    have h2 : Matrix.l2OpNorm M ≤ C * inducedMatNorm ν M := by
      change Matrix.l2OpNorm M ≤ C * ‖toComplexNormCLM ν M‖
      rw [Matrix.l2OpNorm_def]
      calc ‖T₂‖ = ‖eL_inv.comp ((toComplexNormCLM ν M).comp eL)‖ := by rw [← hcomp₂]
        _ ≤ ‖eL_inv‖ * ‖(toComplexNormCLM ν M).comp eL‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖eL_inv‖ * (‖toComplexNormCLM ν M‖ * ‖eL‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = (‖eL‖ * ‖eL_inv‖) * ‖toComplexNormCLM ν M‖ := by ring
        _ ≤ C * ‖toComplexNormCLM ν M‖ := mul_le_mul_of_nonneg_right hle_C (norm_nonneg _)
    calc C⁻¹ * Matrix.l2OpNorm M
        ≤ C⁻¹ * (C * inducedMatNorm ν M) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hC.le)
      _ = inducedMatNorm ν M := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  exact ⟨hlb, hub⟩

/-- The **solution norm envelope** $\Gamma_A^{\nu}(t) = \|e^{tA}\|_\nu$ for an arbitrary induced
matrix norm `inducedMatNorm ν`. -/
noncomputable def inducedSolutionNormEnvelope {n : ℕ} (ν : ComplexVectorNorm n)
    (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : ℝ :=
  inducedMatNorm ν (NormedSpace.exp (t • A))

/-- Definitional expansion of `inducedSolutionNormEnvelope`. -/
theorem inducedSolutionNormEnvelope_def {n : ℕ} (ν : ComplexVectorNorm n)
    (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    inducedSolutionNormEnvelope ν A t = inducedMatNorm ν (NormedSpace.exp (t • A)) := by
  rfl

/-- `inducedSolutionNormEnvelope ν A t` is nonnegative. -/
@[simp]
theorem inducedSolutionNormEnvelope_nonneg {n : ℕ} (ν : ComplexVectorNorm n)
    (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    0 ≤ inducedSolutionNormEnvelope ν A t :=
  inducedMatNorm_nonneg ν _

/-- `t ↦ inducedSolutionNormEnvelope ν A t` is continuous on `ℝ`. -/
theorem continuous_inducedSolutionNormEnvelope {n : ℕ} (ν : ComplexVectorNorm n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (inducedSolutionNormEnvelope ν A) := by
  obtain ⟨_, C, _, _, hequiv⟩ := exists_pos_equiv_l2OpNorm ν
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  have hcont : Continuous (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • A)) :=
    (differentiable_exp_smul_const ℂ A).continuous.comp Complex.continuous_ofReal
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont t₀ (ε / C) (div_pos hε ‹0 < C›)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hdiff :
      |inducedSolutionNormEnvelope ν A t - inducedSolutionNormEnvelope ν A t₀| ≤
        inducedMatNorm ν (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) := by
    have h1 : inducedSolutionNormEnvelope ν A t ≤
        inducedMatNorm ν (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) +
          inducedSolutionNormEnvelope ν A t₀ := by
      calc inducedSolutionNormEnvelope ν A t
          = inducedMatNorm ν ((NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) +
              NormedSpace.exp (t₀ • A)) := by
            rw [inducedSolutionNormEnvelope_def]
            congr 1
            abel
        _ ≤ inducedMatNorm ν (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) +
              inducedSolutionNormEnvelope ν A t₀ := inducedMatNorm_add_le ν _ _
    have h2 : inducedSolutionNormEnvelope ν A t₀ ≤
        inducedMatNorm ν (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) +
          inducedSolutionNormEnvelope ν A t := by
      have hneg : inducedMatNorm ν (-(NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A))) =
          inducedMatNorm ν (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) := by
        have hclm : toComplexNormCLM ν (-(NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A))) =
            -toComplexNormCLM ν (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) := by
          ext x; simp [toComplexNormCLM, toWithComplexVectorNorm]
        change ‖toComplexNormCLM ν _‖ = ‖toComplexNormCLM ν _‖
        rw [hclm, norm_neg]
      calc inducedSolutionNormEnvelope ν A t₀
          = inducedMatNorm ν (-(NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) +
              NormedSpace.exp (t • A)) := by
            rw [inducedSolutionNormEnvelope_def]
            congr 1
            abel
        _ ≤ inducedMatNorm ν (-(NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A))) +
              inducedSolutionNormEnvelope ν A t := inducedMatNorm_add_le ν _ _
        _ = inducedMatNorm ν (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) +
              inducedSolutionNormEnvelope ν A t := by rw [hneg]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdist := hball t ht
  rw [dist_eq_norm, real_smul_matrix, real_smul_matrix, norm_eq_l2OpNorm] at hdist
  have hbd : inducedMatNorm ν (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) < ε := by
    calc inducedMatNorm ν (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A))
        ≤ C * Matrix.l2OpNorm (NormedSpace.exp (t • A) - NormedSpace.exp (t₀ • A)) :=
          (hequiv _).2
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist ‹0 < C›
      _ = ε := mul_div_cancel₀ _ ‹0 < C›.ne'
  exact lt_of_le_of_lt hdiff hbd

/-- On `Set.Ici (0 : ℝ)`, `t ↦ inducedSolutionNormEnvelope ν A t` is the pointwise smallest
continuous upper bound of `t ↦ inducedMatNorm ν (NormedSpace.exp (t • A))`. -/
theorem isLeast_inducedSolutionNormEnvelope {n : ℕ} (ν : ComplexVectorNorm n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    IsLeast
      {g : Set.Ici (0 : ℝ) → ℝ |
        Continuous g ∧ ∀ t : Set.Ici (0 : ℝ), inducedMatNorm ν (NormedSpace.exp (t.1 • A)) ≤ g t}
      (fun t : Set.Ici (0 : ℝ) ↦ inducedSolutionNormEnvelope ν A t.1) := by
  refine ⟨⟨(continuous_inducedSolutionNormEnvelope ν A).comp continuous_subtype_val,
    fun t ↦ le_rfl⟩, ?_⟩
  rintro g ⟨_, hg⟩ t
  exact hg t

/-- If `A ∈ InStabilityClass`, then `inducedSolutionNormEnvelope ν A t → 0` as `t → +∞` for any
induced matrix norm `ν`. -/
theorem tendsto_inducedSolutionNormEnvelope_zero_of_inStabilityClass {n : ℕ}
    (ν : ComplexVectorNorm n) {A : Matrix (Fin n) (Fin n) ℂ} (h : InStabilityClass A) :
    Tendsto (inducedSolutionNormEnvelope ν A) atTop (𝓝 0) := by
  obtain ⟨_, C, _, hC, hequiv⟩ := exists_pos_equiv_l2OpNorm ν
  have hdec : Tendsto (fun t : ℝ ↦ C * solutionNormEnvelope A t) atTop (𝓝 0) := by
    simpa using (tendsto_solutionNormEnvelope_zero_of_inStabilityClass h).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdec
    (fun t ↦ inducedSolutionNormEnvelope_nonneg ν A t)
    (fun t ↦ (hequiv (NormedSpace.exp (t • A))).2)

/-- If `0 < n` and `A₁.spectralAbscissa < A₂.spectralAbscissa`, then for any vector norm
`ν : ComplexVectorNorm n`, there exists `T > 0` such that
`inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t` for all `t > T`. -/
theorem tendsto_inducedSolutionNormEnvelope_lt_of_spectralAbscissa_lt {n : ℕ} (hn : 0 < n)
    (ν : ComplexVectorNorm n) {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (hα : A₁.spectralAbscissa < A₂.spectralAbscissa) :
    ∃ T > 0, ∀ t > T, inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, C, hc, hC, hequiv⟩ := exists_pos_equiv_l2OpNorm ν
  let μ : ℝ := (A₁.spectralAbscissa + A₂.spectralAbscissa) / 2
  have hμ₁ : A₁.spectralAbscissa < μ := by dsimp [μ]; linarith
  have hμ₂ : μ < A₂.spectralAbscissa := by dsimp [μ]; linarith
  have hlim := Matrix.tendsto_inv_mul_log_l2_opNorm_exp_atTop A₁
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hμ₁))
  let T₁ : ℝ := max (max T₀ 1) (Real.log (C / c) / (A₂.spectralAbscissa - μ) + 1)
  have hT₁ : 0 < T₁ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨T₁, hT₁, fun t ht ↦ ?_⟩
  have ht1 : 1 < t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have htT₀ : T₀ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht.le
  have hlow₁ : Real.exp (t * A₁.spectralAbscissa) ≤ ‖NormedSpace.exp ((t : ℂ) • A₁)‖ :=
    Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp A₁ ht0.le
  have hpos₁ : 0 < ‖NormedSpace.exp ((t : ℂ) • A₁)‖ := lt_of_lt_of_le (Real.exp_pos _) hlow₁
  have hlog₁ : Real.log ‖NormedSpace.exp ((t : ℂ) • A₁)‖ < t * μ := by
    have hm := mul_lt_mul_of_pos_left (hT₀ t htT₀) ht0
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hm
  have hub₁ : solutionNormEnvelope A₁ t < Real.exp (t * μ) := by
    rw [solutionNormEnvelope_eq_l2_opNorm, ← real_smul_matrix]
    have h1 := Real.exp_lt_exp.mpr hlog₁
    rwa [Real.exp_log hpos₁] at h1
  have hlb₂ : Real.exp (t * A₂.spectralAbscissa) ≤ solutionNormEnvelope A₂ t := by
    rw [solutionNormEnvelope_eq_l2_opNorm, ← real_smul_matrix]
    exact Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp A₂ ht0.le
  have hgap : Real.log (C / c) < t * (A₂.spectralAbscissa - μ) := by
    have hdiff : 0 < A₂.spectralAbscissa - μ := sub_pos.mpr hμ₂
    have ht_gt : Real.log (C / c) / (A₂.spectralAbscissa - μ) < t := by
      have h2 := lt_of_le_of_lt (le_max_right _ _) ht
      linarith
    exact (div_lt_iff₀ hdiff).mp ht_gt
  have hexp_gap : C * Real.exp (t * μ) < c * Real.exp (t * A₂.spectralAbscissa) := by
    have hratio : C / c < Real.exp (t * (A₂.spectralAbscissa - μ)) := by
      calc C / c = Real.exp (Real.log (C / c)) := (Real.exp_log (div_pos hC hc)).symm
        _ < Real.exp (t * (A₂.spectralAbscissa - μ)) := Real.exp_lt_exp.mpr hgap
    have hmul : C < c * Real.exp (t * (A₂.spectralAbscissa - μ)) := by
      simpa [mul_comm] using (div_lt_iff₀ hc).mp hratio
    calc C * Real.exp (t * μ)
        < (c * Real.exp (t * (A₂.spectralAbscissa - μ))) * Real.exp (t * μ) :=
          mul_lt_mul_of_pos_right hmul (Real.exp_pos _)
      _ = c * (Real.exp (t * (A₂.spectralAbscissa - μ)) * Real.exp (t * μ)) := by ring
      _ = c * Real.exp (t * A₂.spectralAbscissa) := by
          rw [← Real.exp_add, show t * (A₂.spectralAbscissa - μ) + t * μ =
            t * A₂.spectralAbscissa by ring]
  calc inducedSolutionNormEnvelope ν A₁ t
      ≤ C * solutionNormEnvelope A₁ t := (hequiv _).2
    _ < C * Real.exp (t * μ) := mul_lt_mul_of_pos_left hub₁ hC
    _ < c * Real.exp (t * A₂.spectralAbscissa) := hexp_gap
    _ ≤ c * solutionNormEnvelope A₂ t := mul_le_mul_of_nonneg_left hlb₂ hc.le
    _ ≤ inducedSolutionNormEnvelope ν A₂ t := (hequiv _).1

/-- **Asymptotic Dominance for arbitrary induced matrix norms (including monotonic vector norms)**:
if `A₁, A₂ ∈ InStabilityClass`, `SpectralWeakLt A₁ A₂`, and
`A₁.spectralAbscissa ≠ A₂.spectralAbscissa`, then for any vector norm `ν : ComplexVectorNorm n`
(in particular any `ν.IsMonotonic`), both `inducedSolutionNormEnvelope ν A₁` and
`inducedSolutionNormEnvelope ν A₂` decay to `0` as `t → +∞` and there exists `T > 0` such that
`inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t` for all `t > T`. -/
theorem asymptotic_dominance_of_inducedNorm {n : ℕ} (ν : ComplexVectorNorm n)
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : InStabilityClass A₁) (h₂ : InStabilityClass A₂)
    (hw : SpectralWeakLt A₁ A₂) (hα : A₁.spectralAbscissa ≠ A₂.spectralAbscissa) :
    Tendsto (inducedSolutionNormEnvelope ν A₁) atTop (𝓝 0) ∧
      Tendsto (inducedSolutionNormEnvelope ν A₂) atTop (𝓝 0) ∧
      (∃ T > 0, ∀ t > T,
        inducedSolutionNormEnvelope ν A₁ t < inducedSolutionNormEnvelope ν A₂ t) := by
  have hn : 0 < n := pos_of_inStabilityClass h₁
  have hw_le : SpectralWeakLe A₁ A₂ :=
    spectralWeakLe_iff.mpr (strictWeakMajorizes_iff.mp (spectralWeakLt_iff.mp hw)).1
  have hle : A₁.spectralAbscissa ≤ A₂.spectralAbscissa :=
    spectralAbscissa_le_of_spectralWeakLe hn hw_le
  exact ⟨tendsto_inducedSolutionNormEnvelope_zero_of_inStabilityClass ν h₁,
    tendsto_inducedSolutionNormEnvelope_zero_of_inStabilityClass ν h₂,
    tendsto_inducedSolutionNormEnvelope_lt_of_spectralAbscissa_lt hn ν (lt_of_le_of_ne hle hα)⟩

end Papers.arxiv_2510_08579
