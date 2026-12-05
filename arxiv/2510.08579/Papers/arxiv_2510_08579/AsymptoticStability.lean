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

/-!
# Stability Class, Solution Norm Envelope, and Asymptotic Dominance

This module formalizes the first half of Section `\label{sec:SNO Applications}` of Shih-Yu Chang,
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

## Source correspondence

Corresponds to `OperatorCompare_SNO_v3.tex`,
Section `\label{sec:SNO Applications}`:
* `\label{def:Stability Class}`: `InStabilityClass`, `pos_of_inStabilityClass`.
* `\label{def:Strict SNO Stability Ordering}`: `StabLt`.
* `\label{def:Solution Norm Envelope}`: `solutionNormEnvelope`,
  `solutionNormEnvelope_eq_l2_opNorm`, `solutionNormEnvelope_nonneg`,
  `continuous_solutionNormEnvelope`, `norm_toEuclideanLin_exp_le_solutionNormEnvelope`,
  `isLeast_solutionNormEnvelope`, `tendsto_solutionNormEnvelope_zero_of_inStabilityClass`.
* `\label{thm:asymptotic}`: `tendsto_solutionNormEnvelope_lt_of_spectralAbscissa_lt`,
  `tendsto_solutionNormEnvelope_lt_of_spectralWeakLt_of_ne`,
  `asymptotic_dominance_of_spectralWeakLt_of_spectralAbscissa_ne`,
  `asymptotic_dominance_witness`, `not_asymptotic_dominance_of_spectralWeakLt_eq_abscissa`.
* Example (Diagonal Matrices): `example_diagonal_asymptotic`.

## Formalization Notes

* In `\label{thm:asymptotic}` (Step 4, lines 929–933 of `OperatorCompare_SNO_v3.tex`), the proof
  asserts that when `SpectralWeakLt A₁ A₂` holds with equal spectral abscissas
  `A₁.spectralAbscissa = A₂.spectralAbscissa`, the remaining eigenvalue sums yield a strictly
  smaller polynomial prefactor so `Γ_{A₁}(t) < Γ_{A₂}(t)` for large `t`. For
  `A₁ = diag(-1, -3)` and `A₂ = diag(-1, -2)`, `SpectralWeakLt A₁ A₂` holds with equal spectral
  abscissa `-1`, yet `Γ_{A₁}(t) = exp (-t) = Γ_{A₂}(t)` for all `t ≥ 0`
  (`not_asymptotic_dominance_of_spectralWeakLt_eq_abscissa`).
-/

public section

open Filter NormedSpace Set
open scoped Matrix.Norms.L2Operator Polynomial Topology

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

end Papers.arxiv_2510_08579
