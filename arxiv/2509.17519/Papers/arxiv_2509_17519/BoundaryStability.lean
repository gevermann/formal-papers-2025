module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruqaya Hussein, Sergey Kryzhevich, Khosro
   Tajbakhsh, "Residual fertility and delay in sterile insect population dynamics",
   arXiv:2509.17519v1, https://arxiv.org/abs/2509.17519. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayDifferential.ExponentialStability
public import PaperLib.Analysis.ODE.DelayDifferential.Quasipolynomial
public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2509_17519.BoundaryTruncated
public import Papers.arxiv_2509_17519.Equilibria

import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Analytic.Order

/-!
# Origin and Exact Boundary Linearization, Spectral Stability, and Local Exponential Decay

Formalization of the Section 4 spectral and nonlinear stability analysis of the trivial extinction
equilibrium `(0, 0, 0)` and the boundary equilibrium `E⁰ = (0, 0, (r - ξ₃) / ξ₃)` for the exact
delayed sterile insect population model `sitField`, together with counterexamples refuting the
paper's truncated boundary regime claims `(4.5)`–`(4.6)` / Theorem 1.

## Main declarations

* **Origin linearization**: `Papers.arxiv_2509_17519.sitJac0_zero`,
  `Papers.arxiv_2509_17519.sitJac1_zero`,
  `Papers.arxiv_2509_17519.discreteDelayCharFun_zero`,
  `Papers.arxiv_2509_17519.discreteDelayCharFun_zero_eq_zero_iff`.
* **Exact boundary linearization & spectral classification**:
  `Papers.arxiv_2509_17519.exactBoundaryEig1`,
  `Papers.arxiv_2509_17519.exactBoundaryEig2`,
  `Papers.arxiv_2509_17519.exactBoundaryEig3`,
  `Papers.arxiv_2509_17519.discreteDelayCharFun_boundary`,
  `Papers.arxiv_2509_17519.exactBoundaryEig2_neg`,
  `Papers.arxiv_2509_17519.exactBoundaryEig3_neg`,
  `Papers.arxiv_2509_17519.exactBoundaryEig1_neg_iff`,
  `Papers.arxiv_2509_17519.exactBoundaryEig1_pos_iff`,
  `Papers.arxiv_2509_17519.boundary_never_source`,
  `Papers.arxiv_2509_17519.boundary_spectrallyStable_iff`,
  `Papers.arxiv_2509_17519.boundary_isHurwitzStable_iff`,
  `Papers.arxiv_2509_17519.boundary_saddle_index_one_iff`,
  `Papers.arxiv_2509_17519.boundary_never_saddle_index_two`,
  `Papers.arxiv_2509_17519.boundary_rhpZeroCount_eq`.
* **Nonlinear ODE and DDE local exponential decay**:
  `Papers.arxiv_2509_17519.sitField_localExpDecay_of_spectrallyStable`,
  `Papers.arxiv_2509_17519.boundary_ode_localExpDecay`,
  `Papers.arxiv_2509_17519.boundary_dde_localExpDecay`.
* **Truncated-regime counterexamples**:
  `Papers.arxiv_2509_17519.paperCond46_unstable_for_exact_model`,
  `Papers.arxiv_2509_17519.paperCond46_not_necessary_for_exact_stability`.

## Source correspondence

References to Ruqaya Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, *Residual fertility and
delay in sterile insect population dynamics* (arXiv:2509.17519v1), Section 4 (lines 223–297):
- Origin linearization eq. `\label{4.2}`–`\label{4.3}`: `sitJac0_zero`, `sitJac1_zero`,
  `discreteDelayCharFun_zero`, `discreteDelayCharFun_zero_eq_zero_iff`.
- Exact boundary linearization and Theorem 1: `discreteDelayCharFun_boundary`,
  `boundary_never_source`, `boundary_spectrallyStable_iff`, `boundary_isHurwitzStable_iff`,
  `boundary_ode_localExpDecay`, `boundary_dde_localExpDecay`, `boundary_saddle_index_one_iff`,
  `boundary_never_saddle_index_two`, `boundary_rhpZeroCount_eq`.

## Formalization Notes

Statement discrepancies for Theorem 1 (`arXiv:2509.17519v1`, lines 280–296) proved here against
the exact model `\label{2.1}` at `E⁰ = (0, 0, (r - ξ₃) / ξ₃)` (`r > ξ₃`):
1. A positive boundary equilibrium is never a source/repellor (`boundary_never_source`), whereas
   `\label{4.5}` forces `r < ξ₃` (`BoundaryTruncated.paperCond45_implies_r_lt_ξ₃`).
2. Condition `\label{4.6}` is neither sufficient (`paperCond46_unstable_for_exact_model`) nor
   necessary (`paperCond46_not_necessary_for_exact_stability`) for stability of `E⁰` in the exact
   model `\label{2.1}`; the sharp stability criterion for all `τ ≥ 0` is `p.ξ₃ < p.ξ₁`
   (`boundary_spectrallyStable_iff`, `boundary_isHurwitzStable_iff`, `boundary_ode_localExpDecay`,
   `boundary_dde_localExpDecay`).
3. Unstable index 2 never occurs at a positive boundary equilibrium; saddle index 1 holds iff
   `p.ξ₁ < p.ξ₃` (`boundary_saddle_index_one_iff`, `boundary_never_saddle_index_two`,
   `boundary_rhpZeroCount_eq`).
-/

public section

open Filter Set

namespace Papers.arxiv_2509_17519

noncomputable section

section OriginLinearization

/-- Explicit evaluation of the instantaneous Jacobian `sitJac0 p 0` at the origin `(0, 0, 0)`. -/
theorem sitJac0_zero (p : Parameters) :
    sitJac0 p 0 = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 1, 0 => p.b
      | 2, 0 => p.c
      | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coeffA2_def, coeffA3_def, coeffB4_def, coeffB6_def, coeffB7_def, coeffC2_def,
      coeffC3_def, coeffC8_def]

/-- The delayed Jacobian `sitJac1 p 0` vanishes identically at the origin `(0, 0, 0)`. -/
theorem sitJac1_zero (p : Parameters) : sitJac1 p 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coeffA4_def, coeffC4_def]

/-- At `(0, 0, 0)`, the delay characteristic quasipolynomial reduces to `z ^ 3` for all `τ`. -/
theorem discreteDelayCharFun_zero (p : Parameters) (τ : ℝ) (z : ℂ) :
    ODE.discreteDelayCharFun (sitJac0 p 0) (sitJac1 p 0) τ z = z ^ 3 := by
  rw [sitJac0_zero, sitJac1_zero, discreteDelayCharFun_of_lower _ _ (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) τ z]
  simp [pow_succ]

/-- The only characteristic root of the origin linearization is `z = 0`, independently of `τ`. -/
theorem discreteDelayCharFun_zero_eq_zero_iff (p : Parameters) (τ : ℝ) (z : ℂ) :
    ODE.discreteDelayCharFun (sitJac0 p 0) (sitJac1 p 0) τ z = 0 ↔ z = 0 := by
  rw [discreteDelayCharFun_zero, pow_eq_zero_iff (by norm_num)]

end OriginLinearization

section ExactBoundaryLinearization

/-- First exact eigenvalue `(r - ξ₃)(ξ₃ - ξ₁) / ξ₃` of the full delayed model linearized at
`E⁰ = (0, 0, (r - ξ₃) / ξ₃)`. -/
def exactBoundaryEig1 (p : Parameters) : ℝ := (p.r - p.ξ₃) * (p.ξ₃ - p.ξ₁) / p.ξ₃

lemma exactBoundaryEig1_def (p : Parameters) :
    exactBoundaryEig1 p = (p.r - p.ξ₃) * (p.ξ₃ - p.ξ₁) / p.ξ₃ := by
  rfl

/-- Second exact eigenvalue `ξ₂ (ξ₃ - r) / ξ₃` of the full delayed model linearized at
`E⁰ = (0, 0, (r - ξ₃) / ξ₃)`. -/
def exactBoundaryEig2 (p : Parameters) : ℝ := p.ξ₂ * (p.ξ₃ - p.r) / p.ξ₃

lemma exactBoundaryEig2_def (p : Parameters) :
    exactBoundaryEig2 p = p.ξ₂ * (p.ξ₃ - p.r) / p.ξ₃ := by
  rfl

/-- Third exact eigenvalue `-(r - ξ₃)^2 / r` of the full delayed model linearized at
`E⁰ = (0, 0, (r - ξ₃) / ξ₃)`. -/
def exactBoundaryEig3 (p : Parameters) : ℝ := -(p.r - p.ξ₃) ^ 2 / p.r

lemma exactBoundaryEig3_def (p : Parameters) :
    exactBoundaryEig3 p = -(p.r - p.ξ₃) ^ 2 / p.r := by
  rfl

/-- Equivalence between `boundaryEq p` and `Function.update (0 : Fin 3 → ℝ) 2
((p.r - p.ξ₃) / p.ξ₃)`. -/
lemma boundaryEq_eq_update (p : Parameters) :
    boundaryEq p = Function.update (0 : Fin 3 → ℝ) 2 ((p.r - p.ξ₃) / p.ξ₃) := by
  ext i; fin_cases i <;> simp

private lemma boundary_den_eq (p : Parameters) (hξ₃ : p.ξ₃ ≠ 0) :
    1 + boundaryEq p 0 + boundaryEq p 1 + boundaryEq p 2 = p.r / p.ξ₃ := by
  simp only [boundaryEq_zero, boundaryEq_one, boundaryEq_two, add_zero]
  field_simp [hξ₃]; ring

private lemma boundary_diag_entries (p : Parameters) (hr : p.r ≠ 0) (hξ₃ : p.ξ₃ ≠ 0) :
    sitJac0 p (boundaryEq p) 0 0 = exactBoundaryEig1 p ∧
      sitJac0 p (boundaryEq p) 1 1 = exactBoundaryEig2 p ∧
      sitJac0 p (boundaryEq p) 2 2 = exactBoundaryEig3 p ∧
      sitJac0 p (boundaryEq p) 0 1 = 0 ∧ sitJac0 p (boundaryEq p) 0 2 = 0 ∧
      sitJac0 p (boundaryEq p) 1 2 = 0 ∧ sitJac1 p (boundaryEq p) 0 2 = 0 := by
  have he0 : boundaryEq p 0 = 0 := boundaryEq_zero p
  have he1 : boundaryEq p 1 = 0 := boundaryEq_one p
  have he2 : boundaryEq p 2 = (p.r - p.ξ₃) / p.ξ₃ := boundaryEq_two p
  have hden : 1 + boundaryEq p 0 + boundaryEq p 1 + boundaryEq p 2 = p.r / p.ξ₃ :=
    boundary_den_eq p hξ₃
  refine ⟨?_, ?_, ?_, ?_, sitJac0_zero_two p (boundaryEq p), ?_, ?_⟩
  · rw [sitJac0_zero_zero, coeffA2_def, exactBoundaryEig1_def, hden, he0, he1, he2]
    field_simp [hr, hξ₃]; ring
  · rw [sitJac0_one_one, coeffB7_def, exactBoundaryEig2_def, he0, he1, he2]
    field_simp [hξ₃]; ring
  · rw [sitJac0_two_two, coeffC3_def, exactBoundaryEig3_def, hden, he0, he1, he2]
    field_simp [hr, hξ₃]; ring
  · simp [coeffA3_def, he0]
  · simp [coeffB6_def, he1]
  · simp [coeffA4_def, he0]

/-- For every delay `τ : ℝ` and every `z : ℂ`, the exact characteristic quasipolynomial of the
delayed sterile insect model at `boundaryEq p` is independent of `τ` and factors over
`exactBoundaryEig1 p`, `exactBoundaryEig2 p`, and `exactBoundaryEig3 p`. -/
theorem discreteDelayCharFun_boundary (p : Parameters) (hr : p.r ≠ 0) (hξ₃ : p.ξ₃ ≠ 0)
    (τ : ℝ) (z : ℂ) :
    ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p)) (sitJac1 p (boundaryEq p)) τ z =
      (z - (exactBoundaryEig1 p : ℂ)) * (z - (exactBoundaryEig2 p : ℂ)) *
        (z - (exactBoundaryEig3 p : ℂ)) := by
  obtain ⟨h00, h11, h22, h01, h02, h12, k02⟩ := boundary_diag_entries p hr hξ₃
  rw [discreteDelayCharFun_of_lower _ _ h01 h02 h12 (sitJac1_zero_one p _) k02
    (sitJac1_one_two p _) (sitJac1_zero_zero p _) (sitJac1_one_one p _) (sitJac1_two_two p _)
    τ z, h00, h11, h22]

private lemma boundary_charFun_eq_zero_iff (p : Parameters) (hr : p.r ≠ 0) (hξ₃ : p.ξ₃ ≠ 0)
    (τ : ℝ) (z : ℂ) :
    ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p)) (sitJac1 p (boundaryEq p)) τ z = 0 ↔
      z = (exactBoundaryEig1 p : ℂ) ∨ z = (exactBoundaryEig2 p : ℂ) ∨
        z = (exactBoundaryEig3 p : ℂ) := by
  rw [discreteDelayCharFun_boundary p hr hξ₃ τ, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, sub_eq_zero, or_assoc]

/-- The second exact boundary eigenvalue is strictly negative for `p.IsPositive` and `p.ξ₃ < p.r`.
-/
theorem exactBoundaryEig2_neg {p : Parameters} (hp : p.IsPositive) (hξ₃r : p.ξ₃ < p.r) :
    exactBoundaryEig2 p < 0 := by
  rw [exactBoundaryEig2_def]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp.ξ₂_pos (sub_neg.mpr hξ₃r)) hp.ξ₃_pos

/-- The third exact boundary eigenvalue is strictly negative for `p.IsPositive` and `p.ξ₃ < p.r`.
-/
theorem exactBoundaryEig3_neg {p : Parameters} (hp : p.IsPositive) (hξ₃r : p.ξ₃ < p.r) :
    exactBoundaryEig3 p < 0 := by
  rw [exactBoundaryEig3_def]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (sub_pos.mpr hξ₃r))) hp.r_pos

/-- For positive parameters with `p.ξ₃ < p.r`, `exactBoundaryEig1 p < 0` iff `p.ξ₃ < p.ξ₁`. -/
theorem exactBoundaryEig1_neg_iff {p : Parameters} (hp : p.IsPositive) (hξ₃r : p.ξ₃ < p.r) :
    exactBoundaryEig1 p < 0 ↔ p.ξ₃ < p.ξ₁ := by
  rw [exactBoundaryEig1_def, div_lt_iff₀ hp.ξ₃_pos, zero_mul]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For positive parameters with `p.ξ₃ < p.r`, `0 < exactBoundaryEig1 p` iff `p.ξ₁ < p.ξ₃`. -/
theorem exactBoundaryEig1_pos_iff {p : Parameters} (hp : p.IsPositive) (hξ₃r : p.ξ₃ < p.r) :
    0 < exactBoundaryEig1 p ↔ p.ξ₁ < p.ξ₃ := by
  rw [exactBoundaryEig1_def, lt_div_iff₀ hp.ξ₃_pos, zero_mul]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma boundary_root_eq_eig1_of_re_pos {p : Parameters} (hp : p.IsPositive)
    (hξ₃r : p.ξ₃ < p.r) (τ : ℝ) {z : ℂ}
    (hz : ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p))
      (sitJac1 p (boundaryEq p)) τ z = 0)
    (hzre : 0 < z.re) : z = (exactBoundaryEig1 p : ℂ) := by
  rcases (boundary_charFun_eq_zero_iff p hp.r_pos.ne' hp.ξ₃_pos.ne' τ z).mp hz with rfl | rfl | rfl
  · rfl
  · exfalso; linarith [exactBoundaryEig2_neg hp hξ₃r, Complex.ofReal_re (exactBoundaryEig2 p)]
  · exfalso; linarith [exactBoundaryEig3_neg hp hξ₃r, Complex.ofReal_re (exactBoundaryEig3 p)]

/-- At any positive boundary equilibrium (`p.IsPositive` and `p.ξ₃ < p.r`), the equilibrium is
never a source/repellor: at least two eigenvalues are strictly negative, so not all eigenvalues
or characteristic roots can have positive real part. -/
theorem boundary_never_source {p : Parameters} (hp : p.IsPositive) (hξ₃r : p.ξ₃ < p.r) (τ : ℝ) :
    ¬ (0 < exactBoundaryEig1 p ∧ 0 < exactBoundaryEig2 p ∧ 0 < exactBoundaryEig3 p) ∧
      ¬ (∀ z : ℂ,
        ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p))
          (sitJac1 p (boundaryEq p)) τ z = 0 → 0 < z.re) := by
  have h2 := exactBoundaryEig2_neg hp hξ₃r
  refine ⟨fun h ↦ not_lt_of_gt h2 h.2.1, fun hall ↦ ?_⟩
  have hroot := (boundary_charFun_eq_zero_iff p hp.r_pos.ne' hp.ξ₃_pos.ne' τ
    (exactBoundaryEig2 p : ℂ)).mpr (Or.inr (Or.inl rfl))
  have hpos := hall (exactBoundaryEig2 p : ℂ) hroot
  simp only [Complex.ofReal_re] at hpos
  linarith

/-- Sharp delay-independent spectral stability criterion for the exact model at the positive
boundary equilibrium: all characteristic roots have strictly negative real part iff `p.ξ₃ < p.ξ₁`.
-/
theorem boundary_spectrallyStable_iff {p : Parameters} (hp : p.IsPositive)
    (hξ₃r : p.ξ₃ < p.r) (τ : ℝ) :
    (∀ z : ℂ,
      ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p))
        (sitJac1 p (boundaryEq p)) τ z = 0 → z.re < 0) ↔ p.ξ₃ < p.ξ₁ := by
  constructor
  · intro hstab
    have hroot := (boundary_charFun_eq_zero_iff p hp.r_pos.ne' hp.ξ₃_pos.ne' τ
      (exactBoundaryEig1 p : ℂ)).mpr (Or.inl rfl)
    have hlt := hstab (exactBoundaryEig1 p : ℂ) hroot
    simp only [Complex.ofReal_re] at hlt
    exact (exactBoundaryEig1_neg_iff hp hξ₃r).mp hlt
  · intro hξ₃ξ₁ z hz
    rcases (boundary_charFun_eq_zero_iff p hp.r_pos.ne' hp.ξ₃_pos.ne' τ z).mp hz with
      rfl | rfl | rfl
    · simpa using (exactBoundaryEig1_neg_iff hp hξ₃r).mpr hξ₃ξ₁
    · simpa using exactBoundaryEig2_neg hp hξ₃r
    · simpa using exactBoundaryEig3_neg hp hξ₃r

private lemma aeval_charpoly_eq_discreteDelayCharFun_zero {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    Polynomial.aeval z (J₀ + J₁).charpoly = ODE.discreteDelayCharFun J₀ J₁ 0 z := by
  have haeval : Polynomial.aeval z (J₀ + J₁).charpoly =
      ((J₀ + J₁).map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ODE.discreteDelayCharFun_zero_delay]
  congr 1; ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- At zero delay, the total Jacobian `sitJac0 p (boundaryEq p) + sitJac1 p (boundaryEq p)` is
Hurwitz stable if and only if `p.ξ₃ < p.ξ₁`. -/
theorem boundary_isHurwitzStable_iff {p : Parameters} (hp : p.IsPositive) (hξ₃r : p.ξ₃ < p.r) :
    (sitJac0 p (boundaryEq p) + sitJac1 p (boundaryEq p)).IsHurwitzStable ↔ p.ξ₃ < p.ξ₁ := by
  rw [Matrix.isHurwitzStable_iff, ← boundary_spectrallyStable_iff hp hξ₃r 0]
  simp only [aeval_charpoly_eq_discreteDelayCharFun_zero]

/-- Sharp saddle-index-one characterization at the positive boundary equilibrium: `p.ξ₁ < p.ξ₃`
iff there is a unique open right-half-plane root (`exactBoundaryEig1 p > 0`) while the other two
eigenvalues `exactBoundaryEig2 p` and `exactBoundaryEig3 p` are strictly negative. -/
theorem boundary_saddle_index_one_iff {p : Parameters} (hp : p.IsPositive)
    (hξ₃r : p.ξ₃ < p.r) (τ : ℝ) :
    p.ξ₁ < p.ξ₃ ↔
      ((∃! z : ℂ,
          ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p))
            (sitJac1 p (boundaryEq p)) τ z = 0 ∧ 0 < z.re) ∧
        0 < exactBoundaryEig1 p ∧ exactBoundaryEig2 p < 0 ∧ exactBoundaryEig3 p < 0) := by
  refine ⟨fun hξ₁ξ₃ ↦ ?_, fun h ↦ (exactBoundaryEig1_pos_iff hp hξ₃r).mp h.2.1⟩
  have h1 := (exactBoundaryEig1_pos_iff hp hξ₃r).mpr hξ₁ξ₃
  refine ⟨⟨(exactBoundaryEig1 p : ℂ),
      ⟨(boundary_charFun_eq_zero_iff p hp.r_pos.ne' hp.ξ₃_pos.ne' τ _).mpr (Or.inl rfl),
        by simpa using h1⟩,
      fun z ⟨hz, hzre⟩ ↦ boundary_root_eq_eig1_of_re_pos hp hξ₃r τ hz hzre⟩,
    h1, exactBoundaryEig2_neg hp hξ₃r, exactBoundaryEig3_neg hp hξ₃r⟩

/-- At a positive boundary equilibrium, there can never be two distinct characteristic roots with
strictly positive real part (ruling out a saddle of unstable index 2). -/
theorem boundary_never_saddle_index_two {p : Parameters} (hp : p.IsPositive)
    (hξ₃r : p.ξ₃ < p.r) (τ : ℝ) :
    ¬ ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧
      ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p))
        (sitJac1 p (boundaryEq p)) τ z₁ = 0 ∧
      ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p))
        (sitJac1 p (boundaryEq p)) τ z₂ = 0 ∧
      0 < z₁.re ∧ 0 < z₂.re := by
  rintro ⟨z₁, z₂, hne, hz₁, hz₂, hr₁, hr₂⟩
  exact hne ((boundary_root_eq_eig1_of_re_pos hp hξ₃r τ hz₁ hr₁).trans
    (boundary_root_eq_eig1_of_re_pos hp hξ₃r τ hz₂ hr₂).symm)

/-- Exact open right-half-plane zero multiplicity `ODE.rhpZeroCount` at the positive boundary
equilibrium: it equals `1` when `p.ξ₁ < p.ξ₃` and `0` when `p.ξ₃ ≤ p.ξ₁` (never `2` or `3`). -/
theorem boundary_rhpZeroCount_eq {p : Parameters} (hp : p.IsPositive) (hξ₃r : p.ξ₃ < p.r) (τ : ℝ) :
    ODE.rhpZeroCount
        (ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p)) (sitJac1 p (boundaryEq p)) τ) =
      if p.ξ₁ < p.ξ₃ then 1 else 0 := by
  classical
  set f : ℂ → ℂ := ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p)) (sitJac1 p (boundaryEq p)) τ
  have hfeq : f = fun z : ℂ ↦
      (z - (exactBoundaryEig1 p : ℂ)) * (z - (exactBoundaryEig2 p : ℂ)) *
        (z - (exactBoundaryEig3 p : ℂ)) :=
    funext fun z ↦ discreteDelayCharFun_boundary p hp.r_pos.ne' hp.ξ₃_pos.ne' τ z
  rw [ODE.rhpZeroCount_def]
  split_ifs with hlt
  · have h1 := (exactBoundaryEig1_pos_iff hp hξ₃r).mpr hlt
    let _ : Unique {z : ℂ // 0 < z.re ∧ f z = 0} :=
      { default := ⟨(exactBoundaryEig1 p : ℂ), by simpa using h1, by rw [hfeq]; simp⟩
        uniq := fun ⟨z, hzre, hfz⟩ ↦
          Subtype.ext (boundary_root_eq_eig1_of_re_pos hp hξ₃r τ hfz hzre) }
    have : Fintype {z : ℂ // 0 < z.re ∧ f z = 0} := Unique.fintype
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    change analyticOrderNatAt f (exactBoundaryEig1 p : ℂ) = 1
    have han : AnalyticAt ℂ f (exactBoundaryEig1 p : ℂ) := by
      rw [hfeq]
      exact ((analyticAt_id.sub analyticAt_const).mul
        (analyticAt_id.sub analyticAt_const)).mul (analyticAt_id.sub analyticAt_const)
    have hf0 : f (exactBoundaryEig1 p : ℂ) = 0 := by rw [hfeq]; simp
    have hderiv : HasDerivAt f
        (((exactBoundaryEig1 p : ℂ) - (exactBoundaryEig2 p : ℂ)) *
          ((exactBoundaryEig1 p : ℂ) - (exactBoundaryEig3 p : ℂ)))
        (exactBoundaryEig1 p : ℂ) := by
      rw [hfeq]
      have hd1 : HasDerivAt (fun z : ℂ ↦ z - (exactBoundaryEig1 p : ℂ)) 1
          (exactBoundaryEig1 p : ℂ) := (hasDerivAt_id _).sub_const _
      have hd2 : HasDerivAt (fun z : ℂ ↦ z - (exactBoundaryEig2 p : ℂ)) 1
          (exactBoundaryEig1 p : ℂ) := (hasDerivAt_id _).sub_const _
      have hd3 : HasDerivAt (fun z : ℂ ↦ z - (exactBoundaryEig3 p : ℂ)) 1
          (exactBoundaryEig1 p : ℂ) := (hasDerivAt_id _).sub_const _
      convert (hd1.mul hd2).mul hd3 using 1; simp only [Pi.mul_apply]; ring
    have h12 : exactBoundaryEig1 p ≠ exactBoundaryEig2 p :=
      ne_of_gt (lt_trans (exactBoundaryEig2_neg hp hξ₃r) h1)
    have h13 : exactBoundaryEig1 p ≠ exactBoundaryEig3 p :=
      ne_of_gt (lt_trans (exactBoundaryEig3_neg hp hξ₃r) h1)
    have hne : deriv f (exactBoundaryEig1 p : ℂ) ≠ 0 := by
      rw [hderiv.deriv]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h12))
        (sub_ne_zero.mpr (by exact_mod_cast h13))
    have hord := han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hne
    simp only [hf0, sub_zero] at hord
    rw [analyticOrderNatAt, hord]; rfl
  · have : IsEmpty {z : ℂ // 0 < z.re ∧ f z = 0} := ⟨fun ⟨z, hzre, hfz⟩ ↦ by
      have hz1 := boundary_root_eq_eig1_of_re_pos hp hξ₃r τ hfz hzre
      rw [hz1, Complex.ofReal_re] at hzre
      exact hlt ((exactBoundaryEig1_pos_iff hp hξ₃r).mp hzre)⟩
    exact tsum_empty

end ExactBoundaryLinearization

section NonlinearStability

/-- Nonlinear Poincaré–Lyapunov local exponential stability of the non-delayed ODE `sitOdeField p`
at the positive boundary equilibrium `boundaryEq p = (0, 0, (r - ξ₃) / ξ₃)` whenever `p.ξ₃ < p.ξ₁`.
-/
theorem boundary_ode_localExpDecay {p : Parameters} (hp : p.IsPositive) (hξ₃r : p.ξ₃ < p.r)
    (hξ₃ξ₁ : p.ξ₃ < p.ξ₁) {rad : ℝ} (hrad : 0 < rad) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) rad, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (sitOdeField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - boundaryEq p‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖x t - boundaryEq p‖ < rad ∧
            ‖x t - boundaryEq p‖ ≤ K * Real.exp (-α * t) * ‖x 0 - boundaryEq p‖ := by
  have hD1 : 1 + boundaryEq p 0 ≠ 0 := by simp
  have hD : 1 + boundaryEq p 0 + boundaryEq p 1 + boundaryEq p 2 ≠ 0 := by
    rw [boundary_den_eq p hp.ξ₃_pos.ne']
    exact div_ne_zero hp.r_pos.ne' hp.ξ₃_pos.ne'
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hrad
    ((isEquilibrium_iff p _).mp (isEquilibrium_boundaryEq hp.r_pos.ne' hp.ξ₃_pos.ne'))
    (hasFDerivAt_sitOdeField p hD1 hD)
    ((boundary_isHurwitzStable_iff hp hξ₃r).mpr hξ₃ξ₁)

private def clampVec (ρ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ := fun i ↦ max (-ρ) (min ρ (u i))

private lemma abs_clampVec_le {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Fin 3 → ℝ) (i : Fin 3) :
    |clampVec ρ u i| ≤ ρ :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampVec_eq_self {ρ : ℝ} {u : Fin 3 → ℝ} (hu : ‖u‖ ≤ ρ) : clampVec ρ u = u := by
  ext i
  obtain ⟨h1, h2⟩ := abs_le.mp ((norm_le_pi_norm u i).trans hu)
  simp [clampVec, min_eq_right h2, max_eq_right h1]

private lemma continuous_clampVec (ρ : ℝ) : Continuous (clampVec ρ) :=
  continuous_pi fun i ↦ continuous_const.max (continuous_const.min (continuous_apply i))

/-- General local exponential stability of the nonlinear SIT delayed system `sitField p` around
any nonnegative equilibrium `e ∈ nonnegOctant` whose characteristic quasipolynomial
`ODE.discreteDelayCharFun (sitJac0 p e) (sitJac1 p e) τ` is spectrally stable at `τ ≥ 0`. -/
theorem sitField_localExpDecay_of_spectrallyStable {p : Parameters} {e : Fin 3 → ℝ}
    (he : IsEquilibrium p e) (hnn : e ∈ nonnegOctant) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstab : ∀ z : ℂ, ODE.discreteDelayCharFun (sitJac0 p e) (sitJac1 p e) τ z = 0 → z.re < 0)
    {rad : ℝ} (hrad : 0 < rad) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) rad, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ {x : ℝ → Fin 3 → ℝ} {M₀ : ℝ},
        IsSitDdeSol p τ x → 0 ≤ M₀ → M₀ < δ → (∀ s ∈ Set.Icc (-τ) 0, ‖x s - e‖ ≤ M₀) →
        ∀ t ≥ (0 : ℝ), ‖x t - e‖ < rad ∧ ‖x t - e‖ ≤ K * M₀ * Real.exp (-α * t) := by
  rw [mem_nonnegOctant] at hnn
  have hD1 : 1 + e 0 ≠ 0 := by linarith [hnn.1]
  have hD : 1 + e 0 + e 1 + e 2 ≠ 0 := by linarith [hnn.1, hnn.2.1, hnn.2.2]
  let ρ : ℝ := min (rad / 2) (1 / 6)
  have hρ_pos : 0 < ρ := lt_min (half_pos hrad) (by norm_num)
  have hρ_le_six : ρ ≤ 1 / 6 := min_le_right _ _
  have hρ_lt_rad : ρ < rad := (min_le_left _ _).trans_lt (half_lt_self hrad)
  let g : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun uv ↦ sitRem p e (clampVec ρ uv.1) (clampVec ρ uv.2)
  have hg_cont : Continuous g := by
    have hge : g = fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        sitField p (e + clampVec ρ uv.1) (e + clampVec ρ uv.2) - sitOdeField p e -
          (sitJac0 p e).mulVecLin.toContinuousLinearMap (clampVec ρ uv.1) -
          (sitJac1 p e).mulVecLin.toContinuousLinearMap (clampVec ρ uv.2) := by
      ext ⟨u, v⟩ i; simp [g, sitRem_def]
    rw [hge]
    have hmap_cont : Continuous fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (e + clampVec ρ uv.1, e + clampVec ρ uv.2) :=
      (continuous_const.add ((continuous_clampVec ρ).comp continuous_fst)).prodMk
        (continuous_const.add ((continuous_clampVec ρ).comp continuous_snd))
    have hmem : ∀ uv : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (e + clampVec ρ uv.1, e + clampVec ρ uv.2) ∈
          {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
            1 + x.1 0 ≠ 0 ∧ 1 + x.1 0 + x.1 1 + x.2 2 ≠ 0 ∧
            1 + x.2 0 + x.1 1 + x.1 2 ≠ 0} := by
      rintro ⟨u, v⟩
      have hu0 := (abs_le.mp (abs_clampVec_le hρ_pos.le u 0)).1
      have hu1 := (abs_le.mp (abs_clampVec_le hρ_pos.le u 1)).1
      have hu2 := (abs_le.mp (abs_clampVec_le hρ_pos.le u 2)).1
      have hv0 := (abs_le.mp (abs_clampVec_le hρ_pos.le v 0)).1
      have hv2 := (abs_le.mp (abs_clampVec_le hρ_pos.le v 2)).1
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply] <;>
        linarith [hnn.1, hnn.2.1, hnn.2.2, hρ_le_six]
    have hfield_cont : Continuous fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        sitField p (e + clampVec ρ uv.1) (e + clampVec ρ uv.2) :=
      (continuousOn_sitField p).comp_continuous hmap_cont hmem
    have hj0_cont : Continuous fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (sitJac0 p e).mulVecLin.toContinuousLinearMap (clampVec ρ uv.1) :=
      (sitJac0 p e).mulVecLin.toContinuousLinearMap.continuous.comp
        ((continuous_clampVec ρ).comp continuous_fst)
    have hj1_cont : Continuous fun uv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (sitJac1 p e).mulVecLin.toContinuousLinearMap (clampVec ρ uv.2) :=
      (sitJac1 p e).mulVecLin.toContinuousLinearMap.continuous.comp
        ((continuous_clampVec ρ).comp continuous_snd)
    exact ((hfield_cont.sub continuous_const).sub hj0_cont).sub hj1_cont
  have hg_tan : ∀ ε > 0, ∃ r > 0, ∀ u₀ u₁ : Fin 3 → ℝ, max ‖u₀‖ ‖u₁‖ ≤ r →
      ‖g (u₀, u₁)‖ ≤ ε * max ‖u₀‖ ‖u₁‖ := fun ε hε ↦ by
    obtain ⟨r₁, hr₁, hr₁_bd⟩ := exists_norm_sitRem_le p hD1 hD hε
    refine ⟨min r₁ ρ, lt_min hr₁ hρ_pos, fun u₀ u₁ hmax ↦ ?_⟩
    have hu₀ : clampVec ρ u₀ = u₀ :=
      clampVec_eq_self ((le_max_left _ _).trans (hmax.trans (min_le_right _ _)))
    have hu₁ : clampVec ρ u₁ = u₁ :=
      clampVec_eq_self ((le_max_right _ _).trans (hmax.trans (min_le_right _ _)))
    dsimp [g]; rw [hu₀, hu₁]
    exact hr₁_bd u₀ u₁ (hmax.trans (min_le_left _ _))
  obtain ⟨γ₀, hγ₀, hlin_stab⟩ :=
    ODE.exists_linearized_exp_stability_discreteDelay (sitJac0 p e) (sitJac1 p e) hτ hstab
      g hg_cont hg_tan
  let α : ℝ := γ₀ / 2
  have hα_pos : 0 < α := half_pos hγ₀
  obtain ⟨δ₁, hδ₁_pos, C, hC1, hbound⟩ := hlin_stab hα_pos (half_lt_self hγ₀)
  have hC_pos : 0 < C := by linarith
  let δ : ℝ := min δ₁ (ρ / (2 * C))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have hδ_lt_rad : δ < rad := by
    have h1 : δ ≤ ρ / 2 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_left hρ_pos.le (by norm_num) (by linarith))
    linarith
  refine ⟨δ, ⟨hδ_pos, hδ_lt_rad⟩, C, hC1, α, hα_pos,
    fun {x} {M₀} hx hM₀_nn hM₀_lt hinit ↦ ?_⟩
  obtain ⟨hx_cont, hx_deriv⟩ := (isSitDdeSol_iff p τ x).mp hx
  let y : ℝ → Fin 3 → ℝ := fun t ↦ x t - e
  have hM₀_lt_δ₁ : M₀ < δ₁ := hM₀_lt.trans_le (min_le_left _ _)
  have hCM₀ : C * M₀ < ρ / 2 := by
    have hlt : C * M₀ < C * (ρ / (2 * C)) :=
      mul_lt_mul_of_pos_left (hM₀_lt.trans_le (min_le_right _ _)) hC_pos
    have heq : C * (ρ / (2 * C)) = ρ / 2 := by field_simp [hC_pos.ne']
    linarith
  have hM₀_lt_ρ : M₀ < ρ := by
    have hle : M₀ ≤ C * M₀ := le_mul_of_one_le_left hM₀_nn hC1
    linarith
  have hy_cont : ContinuousOn y (Ici (-τ)) := hx_cont.sub continuousOn_const
  have hy_deriv : ∀ {T₀ : ℝ}, 0 ≤ T₀ → (∀ s ∈ Icc (-τ) T₀, ‖y s‖ ≤ ρ) →
      ∀ t ∈ Ioo 0 T₀,
        HasDerivAt y
          ((sitJac0 p e).mulVec (y t) + (sitJac1 p e).mulVec (y (t - τ)) +
            g (y t, y (t - τ))) t := by
    intro T₀ _ hball t ht
    have hyt : ‖y t‖ ≤ ρ := hball t ⟨(neg_nonpos.mpr hτ).trans ht.1.le, ht.2.le⟩
    have hyτ : ‖y (t - τ)‖ ≤ ρ :=
      hball (t - τ) ⟨by linarith [ht.1], by linarith [ht.2, hτ]⟩
    have heq_rhs : (sitJac0 p e).mulVec (y t) + (sitJac1 p e).mulVec (y (t - τ)) +
        g (y t, y (t - τ)) = sitField p (x t) (x (t - τ)) := by
      dsimp [g]
      rw [clampVec_eq_self hyt, clampVec_eq_self hyτ, sitRem_def]
      have hxt : e + y t = x t := by simp [y]
      have hxτ : e + y (t - τ) = x (t - τ) := by simp [y]
      rw [hxt, hxτ, (isEquilibrium_iff p e).mp he]
      abel
    rw [heq_rhs]
    simpa [y] using (hx_deriv t ht.1).sub_const e
  have hy_lt : ∀ t ∈ Ici (0 : ℝ), ‖y t‖ < ρ := by
    by_contra hnot; push Not at hnot
    obtain ⟨T₁, hT₁, hT₁_ge⟩ := hnot
    let S : Set ℝ := Icc 0 T₁ ∩ y ⁻¹' {v : Fin 3 → ℝ | ρ ≤ ‖v‖}
    have hS_closed : IsClosed S :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (hy_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))))
        isClosed_Icc (isClosed_le continuous_const continuous_norm)
    obtain ⟨Tstar, hTstar_mem, hTstar_min⟩ :=
      (isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left).exists_isMinOn
        ⟨T₁, ⟨hT₁, le_rfl⟩, hT₁_ge⟩ continuousOn_id
    have h0_lt_Tstar : 0 < Tstar := by
      rcases eq_or_lt_of_le hTstar_mem.1.1 with rfl | hpos
      · linarith [hinit 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩, show ρ ≤ ‖y 0‖ from hTstar_mem.2]
      · exact hpos
    have h_lt_on : ∀ s ∈ Ico 0 Tstar, ‖y s‖ < ρ := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact absurd (hTstar_min ⟨⟨hs.1, hs.2.le.trans hTstar_mem.1.2⟩, hle⟩) (not_le.mpr hs.2)
    have hTstar_le : ‖y Tstar‖ ≤ ρ := by
      by_contra hgt; push Not at hgt
      have hcont_at := (hy_cont.norm.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ)))).continuousWithinAt
        ⟨h0_lt_Tstar.le, le_rfl⟩ |>.mono Ico_subset_Icc_self
      obtain ⟨δ₂, hδ₂, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont_at ((‖y Tstar‖ - ρ) / 2)
        (by linarith)
      let s : ℝ := max 0 (Tstar - min (Tstar / 2) (δ₂ / 2))
      have hs_mem : s ∈ Ico 0 Tstar := ⟨le_max_left _ _, max_lt h0_lt_Tstar
        (by linarith [lt_min (half_pos h0_lt_Tstar) (half_pos hδ₂)])⟩
      have hdist : dist s Tstar < δ₂ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
        linarith [le_max_right 0 (Tstar - min (Tstar / 2) (δ₂ / 2)),
          min_le_right (Tstar / 2) (δ₂ / 2)]
      have hle := hclose hs_mem hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hle
      linarith [h_lt_on s hs_mem, hle.2]
    have hball_Tstar : ∀ s ∈ Icc (-τ) Tstar, ‖y s‖ ≤ ρ := fun s hs ↦ by
      by_cases hs0 : s ≤ 0
      · exact (hinit s ⟨hs.1, hs0⟩).trans hM₀_lt_ρ.le
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact hTstar_le
        · exact (h_lt_on s ⟨(lt_of_not_ge hs0).le, hlt⟩).le
    have hbd_Tstar := hbound hTstar_mem.1.1 (hy_cont.mono Icc_subset_Ici_self)
      (hy_deriv hTstar_mem.1.1 hball_Tstar) hM₀_nn hM₀_lt_δ₁ hinit Tstar
      ⟨hTstar_mem.1.1, le_rfl⟩
    have hexp1 : Real.exp (-α * Tstar) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hα_pos, h0_lt_Tstar])
    have hcontra : ρ ≤ C * M₀ := (show ρ ≤ ‖y Tstar‖ from hTstar_mem.2).trans
      (hbd_Tstar.trans ((mul_le_mul_of_nonneg_left hexp1
        (mul_nonneg hC_pos.le hM₀_nn)).trans_eq (mul_one _)))
    linarith
  intro t ht
  have hball_t : ∀ s ∈ Icc (-τ) t, ‖y s‖ ≤ ρ := fun s hs ↦ by
    by_cases hs0 : s ≤ 0
    · exact (hinit s ⟨hs.1, hs0⟩).trans hM₀_lt_ρ.le
    · exact (hy_lt s (lt_of_not_ge hs0).le).le
  exact ⟨(hy_lt t ht).trans hρ_lt_rad, hbound ht (hy_cont.mono Icc_subset_Ici_self)
    (hy_deriv ht hball_t) hM₀_nn hM₀_lt_δ₁ hinit t ⟨ht, le_rfl⟩⟩

/-- **Repaired Theorem 1(ii) (Nonlinear DDE local exponential decay at `E⁰` for all `τ ≥ 0`)**:
for `p.ξ₃ < p.r` and `p.ξ₃ < p.ξ₁`, the positive boundary equilibrium `boundaryEq p` is locally
exponentially asymptotically stable for the exact nonlinear DDE `sitField p` for every delay
`τ ≥ 0`. -/
theorem boundary_dde_localExpDecay {p : Parameters} (hp : p.IsPositive) (hξ₃r : p.ξ₃ < p.r)
    (hξ₃ξ₁ : p.ξ₃ < p.ξ₁) {τ : ℝ} (hτ : 0 ≤ τ) {rad : ℝ} (hrad : 0 < rad) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) rad, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ {x : ℝ → Fin 3 → ℝ} {M₀ : ℝ},
        IsSitDdeSol p τ x → 0 ≤ M₀ → M₀ < δ →
        (∀ s ∈ Set.Icc (-τ) 0, ‖x s - boundaryEq p‖ ≤ M₀) →
        ∀ t ≥ (0 : ℝ),
          ‖x t - boundaryEq p‖ < rad ∧
            ‖x t - boundaryEq p‖ ≤ K * M₀ * Real.exp (-α * t) := by
  have heq := isEquilibrium_boundaryEq hp.r_pos.ne' hp.ξ₃_pos.ne'
  have hnn : boundaryEq p ∈ nonnegOctant := by
    rw [mem_nonnegOctant]
    refine ⟨by simp, by simp, ?_⟩
    rw [boundaryEq_two]
    exact div_nonneg (sub_nonneg.mpr hξ₃r.le) hp.ξ₃_pos.le
  exact sitField_localExpDecay_of_spectrallyStable heq hnn hτ
    ((boundary_spectrallyStable_iff hp hξ₃r τ).mpr hξ₃ξ₁) hrad

end NonlinearStability

section Counterexamples

/-- Counterexample showing `PaperCond46` does not imply stability of the exact delayed model at the
positive boundary equilibrium: `p = ⟨1, 1, 1, 13 / 10, 199 / 200, 1, 1⟩` satisfies `p.IsPositive`,
`p.ξ₃ < p.r`, and `PaperCond46 p`, yet `exactBoundaryEig1 p = 3 / 2000 > 0` is a strictly positive
real characteristic root for every delay `τ : ℝ`. -/
theorem paperCond46_unstable_for_exact_model :
    let p : Parameters := ⟨1, 1, 1, 13 / 10, 199 / 200, 1, 1⟩
    p.IsPositive ∧ p.ξ₃ < p.r ∧ PaperCond46 p ∧
      exactBoundaryEig1 p = 3 / 2000 ∧ 0 < exactBoundaryEig1 p ∧
      ∀ τ : ℝ, ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p))
        (sitJac1 p (boundaryEq p)) τ (exactBoundaryEig1 p : ℂ) = 0 := by
  dsimp only
  set p : Parameters := ⟨1, 1, 1, 13 / 10, 199 / 200, 1, 1⟩
  have hp : p.IsPositive := by rw [Parameters.isPositive_iff]; norm_num [p]
  have hξ₃r : p.ξ₃ < p.r := by norm_num [p]
  have h46 : PaperCond46 p := by
    rw [paperCond46_iff]
    refine ⟨hξ₃r, ?_, by norm_num [p]⟩
    have hsqrt17 : (17 / 5 : ℝ) < Real.sqrt 17 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    simp only [p]; norm_num; linarith
  have heig : exactBoundaryEig1 p = 3 / 2000 := by rw [exactBoundaryEig1_def]; norm_num [p]
  refine ⟨hp, hξ₃r, h46, heig, by linarith, fun τ ↦ ?_⟩
  exact (boundary_charFun_eq_zero_iff p hp.r_pos.ne' hp.ξ₃_pos.ne' τ _).mpr (Or.inl rfl)

/-- Sharpness witness showing `PaperCond46` is not necessary for stability of the exact model:
`p = ⟨1, 1, 1, 2, 2, 1, 1⟩` satisfies `p.IsPositive` and `p.ξ₃ < p.r`, violates `PaperCond46 p`,
and is spectrally stable at `boundaryEq p` for every delay `τ : ℝ`. -/
theorem paperCond46_not_necessary_for_exact_stability :
    let p : Parameters := ⟨1, 1, 1, 2, 2, 1, 1⟩
    p.IsPositive ∧ p.ξ₃ < p.r ∧ ¬ PaperCond46 p ∧
      ∀ τ : ℝ, ∀ z : ℂ,
        ODE.discreteDelayCharFun (sitJac0 p (boundaryEq p)) (sitJac1 p (boundaryEq p)) τ z = 0 →
          z.re < 0 := by
  dsimp only
  set p : Parameters := ⟨1, 1, 1, 2, 2, 1, 1⟩
  have hp : p.IsPositive := by rw [Parameters.isPositive_iff]; norm_num [p]
  have hξ₃r : p.ξ₃ < p.r := by norm_num [p]
  have hnot46 : ¬ PaperCond46 p := fun h46 ↦ by
    rw [paperCond46_iff] at h46
    have hupper := h46.2.1
    have hsqrt17 : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    simp only [p] at hupper; norm_num at hupper; linarith
  refine ⟨hp, hξ₃r, hnot46, fun τ ↦
    (boundary_spectrallyStable_iff hp hξ₃r τ).mpr (by norm_num [p])⟩

end Counterexamples

end

end Papers.arxiv_2509_17519
