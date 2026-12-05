module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas, Sadok
   Kallel, "Constrained polynomial roots and a modulated approach to Schur stability",
   arXiv:2503.11252, https://arxiv.org/abs/2503.11252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11252.Embedding

import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury

/-!
# Degree-Two Schur Stability and Increasing-Delay Expansion (`arXiv:2503.11252`, Section 4)

Formalization of Section 4 of
Ziyad AlSharawi, Jose S. Cánovas, and Sadok Kallel, *"Constrained polynomial roots and a modulated
approach to Schur stability"* (`arXiv:2503.11252v1`, `RevisedV4.tex` lines 384–737), proved under
standard Lean axioms:

1. **Quadratic polynomial and linear system** (`\eqref{Eq-PolynomialDegree2}`,
   `\eqref{Eq-SecondOrder1}`): `degTwoCoeffs`, `degTwoPoly`, `degTwoPoly_eq`, `degTwoMap`, and
   `isGlobalAttractor_degTwoMap_zero_iff`.
2. **Quadrant sign cases, boundaries, $\ell_1$-criterion, and Table 1**:
`isGlobalAttractor_degTwoMap_case1`–`case4`, boundary pseudo-fixed points,
   `isGlobalAttractor_degTwoMap_of_abs_add_lt_one`,
   `isSchurStablePoly_degTwoPoly_of_abs_add_lt_one`, and
   `isSchurStablePoly_degTwoPoly_iff_of_nonpos` when $\beta \le 0$.
3. **Increasing delay and Proposition `Th-Order2`** (`\eqref{Eq-SecondOrder2}`,
   `\eqref{In-RevisedSuffCond1}`, `\eqref{iteration}`): `degTwoExpandedMap`,
   `revised_suff_cond_iff`, `isGlobalAttractor_degTwoMap_of_revised_cond`, coupled recurrences
   `degTwoSeqS`/`degTwoSeqT`, `degTwoIterMap`, `isGlobalAttractor_degTwoMap_of_seq_lt_one`,
   `degTwoRegion`, and inclusions/non-inclusions between $S_0$, $S_1$, and $S_2$.

## Main declarations

- `Papers.arxiv_2503_11252.degTwoCoeffs`, `Papers.arxiv_2503_11252.degTwoPoly`,
  `Papers.arxiv_2503_11252.degTwoMap`,
  `Papers.arxiv_2503_11252.isGlobalAttractor_degTwoMap_zero_iff`
- `Papers.arxiv_2503_11252.isGlobalAttractor_degTwoMap_case1`,
  `Papers.arxiv_2503_11252.isGlobalAttractor_degTwoMap_case2`,
  `Papers.arxiv_2503_11252.isGlobalAttractor_degTwoMap_case3`,
  `Papers.arxiv_2503_11252.isGlobalAttractor_degTwoMap_case4`
- `Papers.arxiv_2503_11252.isGlobalAttractor_degTwoMap_of_abs_add_lt_one`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_degTwoPoly_of_abs_add_lt_one`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_degTwoPoly_iff_of_nonpos`
- `Papers.arxiv_2503_11252.degTwoExpandedMap`, `Papers.arxiv_2503_11252.revised_suff_cond_iff`,
  `Papers.arxiv_2503_11252.isGlobalAttractor_degTwoMap_of_revised_cond`
- `Papers.arxiv_2503_11252.degTwoSeqPair`, `Papers.arxiv_2503_11252.degTwoSeqS`,
  `Papers.arxiv_2503_11252.degTwoSeqT`, `Papers.arxiv_2503_11252.degTwoIterMap`
- `Papers.arxiv_2503_11252.isGlobalAttractor_degTwoMap_of_seq_lt_one`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_degTwoPoly_of_seq_lt_one`
- `Papers.arxiv_2503_11252.degTwoRegion`, `Papers.arxiv_2503_11252.degTwoRegion_zero_subset`,
  `Papers.arxiv_2503_11252.degTwoRegion_one_not_subset_two`,
  `Papers.arxiv_2503_11252.degTwoRegion_two_not_subset_one`

## Source correspondence

Corresponds to `RevisedV4.tex` (`arXiv:2503.11252v1`), Section 4
(`lines 384–737`).

## Formalization Notes

Lemma 4.2 is formalized in its strict feasible-pair form in
`Papers/arxiv_2503_11252/Embedding.lean`; all results in this module hold without discrepancy.
-/

public section

namespace Papers.arxiv_2503_11252

open PaperLib

/-! ### 1. Degree-Two Polynomial and Second-Order Linear System -/

/-- Coefficient tuple `(β, -α)` representing the monic quadratic $X^2 - \alpha X + \beta$. -/
def degTwoCoeffs (α β : ℝ) : Fin 2 → ℝ :=
  ![β, -α]

theorem degTwoCoeffs_def (α β : ℝ) : degTwoCoeffs α β = ![β, -α] := by rfl

@[simp, grind =] theorem degTwoCoeffs_zero (α β : ℝ) : degTwoCoeffs α β 0 = β := by rfl

@[simp, grind =] theorem degTwoCoeffs_one (α β : ℝ) : degTwoCoeffs α β 1 = -α := by rfl

/-- The monic real quadratic polynomial $p(X) = X^2 - \alpha X + \beta$. -/
noncomputable def degTwoPoly (α β : ℝ) : Polynomial ℝ :=
  TauCeti.Polynomial.monicOfCoeff (degTwoCoeffs α β)

theorem degTwoPoly_def (α β : ℝ) :
    degTwoPoly α β = TauCeti.Polynomial.monicOfCoeff (degTwoCoeffs α β) := by rfl

/-- Explicit polynomial expansion of `degTwoPoly α β` as $X^2 - C(\alpha) X + C(\beta)$. -/
theorem degTwoPoly_eq (α β : ℝ) :
    degTwoPoly α β = Polynomial.X ^ 2 - Polynomial.C α * Polynomial.X + Polynomial.C β := by
  rw [degTwoPoly_def]
  ext k
  rcases k with _ | _ | _ | k
  · simpa using TauCeti.Polynomial.coeff_monicOfCoeff (degTwoCoeffs α β) 0
  · simpa using TauCeti.Polynomial.coeff_monicOfCoeff (degTwoCoeffs α β) 1
  · rw [TauCeti.Polynomial.coeff_monicOfCoeff_self]
    simp [Polynomial.coeff_X_pow]
  · have hlt : (TauCeti.Polynomial.monicOfCoeff (degTwoCoeffs α β)).natDegree < k + 3 := by
      rw [TauCeti.Polynomial.natDegree_monicOfCoeff]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp [Polynomial.coeff_X_pow]

@[simp] theorem aeval_degTwoPoly (α β : ℝ) (z : ℂ) :
    Polynomial.aeval z (degTwoPoly α β) = z ^ 2 - (α : ℂ) * z + (β : ℂ) := by
  rw [degTwoPoly_eq]; simp

/-- The second-order linear difference map $F(u_0, u_1) = \alpha u_0 - \beta u_1$ associated with
$X^2 - \alpha X + \beta$. -/
def degTwoMap (α β : ℝ) : (Fin 2 → ℝ) → ℝ :=
  linearDiffMap (degTwoCoeffs α β)

theorem degTwoMap_def (α β : ℝ) : degTwoMap α β = linearDiffMap (degTwoCoeffs α β) := by rfl

@[simp, grind =] theorem degTwoMap_apply (α β : ℝ) (u : Fin 2 → ℝ) :
    degTwoMap α β u = α * u 0 - β * u 1 := by
  have hr0 : (0 : Fin 2).rev = 1 := by decide
  have hr1 : (1 : Fin 2).rev = 0 := by decide
  simp only [degTwoMap_def, linearDiffMap_apply, Fin.sum_univ_two, hr0, hr1, degTwoCoeffs_zero,
    degTwoCoeffs_one]
  ring

/-- Characterization of solutions to `degTwoMap α β` via $x_{n+2} = \alpha x_{n+1} - \beta x_n$. -/
theorem isDiffEqSolution_degTwoMap_iff {α β : ℝ} {x : ℕ → ℝ} :
    IsDiffEqSolution (degTwoMap α β) x ↔ ∀ n : ℕ, x (n + 2) = α * x (n + 1) - β * x n := by
  have hr0 : ((0 : Fin 2).rev : ℕ) = 1 := by decide
  have hr1 : ((1 : Fin 2).rev : ℕ) = 0 := by decide
  simp only [isDiffEqSolution_iff, degTwoMap_apply, hr0, hr1, add_zero]

/-- Zero is a global attractor of `degTwoMap α β` if and only if `degTwoPoly α β` is
Schur-stable. -/
theorem isGlobalAttractor_degTwoMap_zero_iff (α β : ℝ) :
    IsGlobalAttractor (degTwoMap α β) 0 ↔ IsSchurStablePoly (degTwoPoly α β) := by
  rw [degTwoMap_def, degTwoPoly_def]
  exact isGlobalAttractor_linearDiffMap_zero_iff (by norm_num) (degTwoCoeffs α β)

/-! ### 2. Quadrant Cases, Pseudo-Fixed Boundaries, $\ell_1$-Criterion, and Table 1 -/

private lemma isGlobalAttractor_of_linear_pTau {k : ℕ} (hk : 1 ≤ k) {τ : Fin k → ℤ}
    (hτ : IsSignSignature τ) {F : (Fin k → ℝ) → ℝ} (hcont : Continuous F)
    (hmono : IsTauMonotone τ F) (hfix : IsScalarFixedPt F 0) {s t : ℝ} (hst : s - t < 1)
    (hadd : s + t < 1)
    (hp : ∀ x y : ℝ, F (pTau τ x y) = s * x + t * y)
    (hd : ∀ x y : ℝ, F (pTauDual τ x y) = t * x + s * y) :
    IsGlobalAttractor F 0 := by
  have huniq : ∀ c : ℝ, IsScalarFixedPt F c → c = 0 := fun c hc ↦ by
    rw [isScalarFixedPt_iff, ← pTau_same τ c, hp c c] at hc
    have hmul : (1 - (s + t)) * c = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
  have hnopseudo : ∀ x y : ℝ, ¬ IsPseudoFixedPt τ F x y := fun x y hpf ↦ by
    rcases isPseudoFixedPt_iff.mp hpf with ⟨hne, hx, hy⟩
    rw [hp x y] at hx; rw [hd x y] at hy
    have hmul : (s - t - 1) * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · exact hne (sub_eq_zero.mp h2)
  have hbox : ∀ X₀ : Fin k → ℝ, ∃ x y : ℝ, x ≤ y ∧
      LeTau τ (pTau τ x y) X₀ ∧ LeTau τ X₀ (pTauDual τ x y) ∧
      x < F (pTau τ x y) ∧ F (pTauDual τ x y) < y := fun X₀ ↦ by
    obtain ⟨x, y, hsf, hlo, hhi⟩ := exists_strictFeasiblePair_box_of_sub_lt_one hτ hst X₀
    rcases strictFeasiblePair_iff.mp hsf with ⟨hxy, hx_lt, hy_lt⟩
    exact ⟨x, y, hxy, hlo, hhi, by rwa [hp x y], by rwa [hd x y]⟩
  exact isGlobalAttractor_of_tauMonotone_box hk hτ hcont hmono hfix huniq hnopseudo hbox

/-- Monotonicity of `degTwoMap α β` with respect to `![1, -1]` when `0 ≤ α` and `0 ≤ β`. -/
theorem isTauMonotone_degTwoMap_case1 {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsTauMonotone ![1, -1] (degTwoMap α β) := by
  rw [isTauMonotone_iff]; intro u v huv; rw [leTau_iff, Fin.forall_fin_two] at huv
  rw [degTwoMap_apply, degTwoMap_apply]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (huv.1.1 (by decide)) hα)
    (mul_le_mul_of_nonneg_left (huv.2.2 (by decide)) hβ)

/-- Monotonicity of `degTwoMap α β` with respect to `![-1, -1]` when `α ≤ 0` and `0 ≤ β`. -/
theorem isTauMonotone_degTwoMap_case2 {α β : ℝ} (hα : α ≤ 0) (hβ : 0 ≤ β) :
    IsTauMonotone ![-1, -1] (degTwoMap α β) := by
  rw [isTauMonotone_iff]; intro u v huv; rw [leTau_iff, Fin.forall_fin_two] at huv
  rw [degTwoMap_apply, degTwoMap_apply]
  exact sub_le_sub (mul_le_mul_of_nonpos_left (huv.1.2 (by decide)) hα)
    (mul_le_mul_of_nonneg_left (huv.2.2 (by decide)) hβ)

/-- Monotonicity of `degTwoMap α β` with respect to `![1, 1]` when `0 ≤ α` and `β ≤ 0`. -/
theorem isTauMonotone_degTwoMap_case3 {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 0) :
    IsTauMonotone ![1, 1] (degTwoMap α β) := by
  rw [isTauMonotone_iff]; intro u v huv; rw [leTau_iff, Fin.forall_fin_two] at huv
  rw [degTwoMap_apply, degTwoMap_apply]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (huv.1.1 (by decide)) hα)
    (mul_le_mul_of_nonpos_left (huv.2.1 (by decide)) hβ)

/-- Monotonicity of `degTwoMap α β` with respect to `![-1, 1]` when `α ≤ 0` and `β ≤ 0`. -/
theorem isTauMonotone_degTwoMap_case4 {α β : ℝ} (hα : α ≤ 0) (hβ : β ≤ 0) :
    IsTauMonotone ![-1, 1] (degTwoMap α β) := by
  rw [isTauMonotone_iff]; intro u v huv; rw [leTau_iff, Fin.forall_fin_two] at huv
  rw [degTwoMap_apply, degTwoMap_apply]
  exact sub_le_sub (mul_le_mul_of_nonpos_left (huv.1.2 (by decide)) hα)
    (mul_le_mul_of_nonpos_left (huv.2.1 (by decide)) hβ)

private lemma isGlobalAttractor_degTwoMap_of_sign {α β : ℝ} {τ : Fin 2 → ℤ}
    (hτ : IsSignSignature τ) (hmono : IsTauMonotone τ (degTwoMap α β))
    {s t : ℝ} (hst : s - t < 1) (hadd : s + t < 1)
    (hp : ∀ x y : ℝ, degTwoMap α β (pTau τ x y) = s * x + t * y)
    (hd : ∀ x y : ℝ, degTwoMap α β (pTauDual τ x y) = t * x + s * y) :
    IsGlobalAttractor (degTwoMap α β) 0 :=
  isGlobalAttractor_of_linear_pTau (by norm_num) hτ
    (degTwoMap_def α β ▸ continuous_linearDiffMap _)
    hmono (degTwoMap_def α β ▸ isScalarFixedPt_linearDiffMap_zero _) hst hadd hp hd

/-- Global attraction of zero for `degTwoMap α β` in quadrant `(+, +)`:
`0 ≤ α`, `0 ≤ β`, and `α + β < 1`, proved via `τ = ![1, -1]`. -/
theorem isGlobalAttractor_degTwoMap_case1 {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsum : α + β < 1) : IsGlobalAttractor (degTwoMap α β) 0 := by
  refine isGlobalAttractor_degTwoMap_of_sign
    (isSignSignature_iff.mpr fun i ↦ by fin_cases i <;> decide)
    (isTauMonotone_degTwoMap_case1 hα hβ) (s := α) (t := -β) (by linarith) (by linarith) ?_ ?_ <;>
  · intro x y
    simp only [degTwoMap_apply, pTau_apply, pTauDual_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]
    ring

/-- Global attraction of zero for `degTwoMap α β` in quadrant `(-, +)`:
`α ≤ 0`, `0 ≤ β`, and `β - α < 1`, proved via `τ = ![-1, -1]`. -/
theorem isGlobalAttractor_degTwoMap_case2 {α β : ℝ} (hα : α ≤ 0) (hβ : 0 ≤ β)
    (hsub : β - α < 1) : IsGlobalAttractor (degTwoMap α β) 0 := by
  refine isGlobalAttractor_degTwoMap_of_sign
    (isSignSignature_iff.mpr fun i ↦ by fin_cases i <;> decide)
    (isTauMonotone_degTwoMap_case2 hα hβ) (s := 0) (t := α - β) (by linarith) (by linarith)
    ?_ ?_ <;>
  · intro x y
    simp only [degTwoMap_apply, pTau_apply, pTauDual_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    ring

/-- Global attraction of zero for `degTwoMap α β` in quadrant `(+, -)`:
`0 ≤ α`, `β ≤ 0`, and `α - β < 1`, proved via `τ = ![1, 1]`. -/
theorem isGlobalAttractor_degTwoMap_case3 {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 0)
    (hsub : α - β < 1) : IsGlobalAttractor (degTwoMap α β) 0 := by
  refine isGlobalAttractor_degTwoMap_of_sign
    (isSignSignature_iff.mpr fun i ↦ by fin_cases i <;> decide)
    (isTauMonotone_degTwoMap_case3 hα hβ) (s := α - β) (t := 0) (by linarith) (by linarith)
    ?_ ?_ <;>
  · intro x y
    simp only [degTwoMap_apply, pTau_apply, pTauDual_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte]
    ring

/-- Global attraction of zero for `degTwoMap α β` in quadrant `(-, -)`:
`α ≤ 0`, `β ≤ 0`, and `-1 < α + β`, proved via `τ = ![-1, 1]`. -/
theorem isGlobalAttractor_degTwoMap_case4 {α β : ℝ} (hα : α ≤ 0) (hβ : β ≤ 0)
    (hsum : -1 < α + β) : IsGlobalAttractor (degTwoMap α β) 0 := by
  refine isGlobalAttractor_degTwoMap_of_sign
    (isSignSignature_iff.mpr fun i ↦ by fin_cases i <;> decide)
    (isTauMonotone_degTwoMap_case4 hα hβ) (s := -β) (t := α) (by linarith) (by linarith) ?_ ?_ <;>
  · intro x y
    simp only [degTwoMap_apply, pTau_apply, pTauDual_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    ring

/-- On the boundary `α - 1 = -β` (i.e. `α + β = 1`), every pair `(x, -x)` with `x ≠ 0` is a
pseudo-fixed point of `degTwoMap α β` with respect to `![1, -1]`. -/
theorem isPseudoFixedPt_degTwoMap_case1_boundary {α β x : ℝ} (hb : α - 1 = -β) (hx : x ≠ 0) :
    IsPseudoFixedPt ![1, -1] (degTwoMap α β) x (-x) := by
  rw [isPseudoFixedPt_iff]
  refine ⟨fun h ↦ hx (by linarith), ?_, ?_⟩
  · simp only [degTwoMap_apply, pTau_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]
    linear_combination x * hb
  · simp only [degTwoMap_apply, pTauDual_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]
    linear_combination -x * hb

/-- On the boundary `α + 1 = β` (i.e. `β - α = 1`), every pair `(x, -x)` with `x ≠ 0` is a
pseudo-fixed point of `degTwoMap α β` with respect to `![-1, -1]`. -/
theorem isPseudoFixedPt_degTwoMap_case2_boundary {α β x : ℝ} (hb : α + 1 = β) (hx : x ≠ 0) :
    IsPseudoFixedPt ![-1, -1] (degTwoMap α β) x (-x) := by
  rw [isPseudoFixedPt_iff]
  refine ⟨fun h ↦ hx (by linarith), ?_, ?_⟩
  · simp only [degTwoMap_apply, pTau_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    linear_combination -x * hb
  · simp only [degTwoMap_apply, pTauDual_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    linear_combination x * hb

/-- On the boundary `β - α = -1` (i.e. `α - β = 1`), every pair `(x, y)` with `x ≠ y` is a
pseudo-fixed point of `degTwoMap α β` with respect to `![1, 1]`. -/
theorem isPseudoFixedPt_degTwoMap_case3_boundary {α β x y : ℝ} (hb : β - α = -1) (hxy : x ≠ y) :
    IsPseudoFixedPt ![1, 1] (degTwoMap α β) x y := by
  rw [isPseudoFixedPt_iff]
  refine ⟨hxy, ?_, ?_⟩
  · simp only [degTwoMap_apply, pTau_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte]
    linear_combination -x * hb
  · simp only [degTwoMap_apply, pTauDual_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte]
    linear_combination -y * hb

/-- On the boundary `α + β = -1`, every pair `(x, -x)` with `x ≠ 0` is a pseudo-fixed point of
`degTwoMap α β` with respect to `![-1, 1]`. -/
theorem isPseudoFixedPt_degTwoMap_case4_boundary {α β x : ℝ} (hb : α + β = -1) (hx : x ≠ 0) :
    IsPseudoFixedPt ![-1, 1] (degTwoMap α β) x (-x) := by
  rw [isPseudoFixedPt_iff]
  refine ⟨fun h ↦ hx (by linarith), ?_, ?_⟩
  · simp only [degTwoMap_apply, pTau_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    linear_combination -x * hb
  · simp only [degTwoMap_apply, pTauDual_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    linear_combination x * hb

/-- The $\ell_1$-criterion `|α| + |β| < 1` implies that zero is a global attractor of
`degTwoMap α β`. -/
theorem isGlobalAttractor_degTwoMap_of_abs_add_lt_one {α β : ℝ} (h : |α| + |β| < 1) :
    IsGlobalAttractor (degTwoMap α β) 0 := by
  rcases le_total 0 α with hα | hα <;> rcases le_total 0 β with hβ | hβ
  · exact isGlobalAttractor_degTwoMap_case1 hα hβ
      (by rwa [abs_of_nonneg hα, abs_of_nonneg hβ] at h)
  · exact isGlobalAttractor_degTwoMap_case3 hα hβ
      (by rw [abs_of_nonneg hα, abs_of_nonpos hβ, ← sub_eq_add_neg] at h; exact h)
  · exact isGlobalAttractor_degTwoMap_case2 hα hβ
      (by rw [abs_of_nonpos hα, abs_of_nonneg hβ, add_comm, ← sub_eq_add_neg] at h; exact h)
  · exact isGlobalAttractor_degTwoMap_case4 hα hβ
      (by rw [abs_of_nonpos hα, abs_of_nonpos hβ] at h; linarith)

/-- The $\ell_1$-criterion `|α| + |β| < 1` implies that `degTwoPoly α β` is Schur-stable. -/
theorem isSchurStablePoly_degTwoPoly_of_abs_add_lt_one {α β : ℝ} (h : |α| + |β| < 1) :
    IsSchurStablePoly (degTwoPoly α β) :=
  (isGlobalAttractor_degTwoMap_zero_iff α β).mp (isGlobalAttractor_degTwoMap_of_abs_add_lt_one h)

/-- When `β ≤ 0`, `degTwoPoly α β` is Schur-stable if and only if `|α| + |β| < 1`. -/
theorem isSchurStablePoly_degTwoPoly_iff_of_nonpos {α β : ℝ} (hβ : β ≤ 0) :
    IsSchurStablePoly (degTwoPoly α β) ↔ |α| + |β| < 1 := by
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair (-α) β
  have hpoly : ∀ z : ℂ, Polynomial.aeval z (degTwoPoly α β) = 0 ↔ z = z₁ ∨ z = z₂ := fun z ↦ by
    have hquad : Polynomial.aeval z (degTwoPoly α β) = z ^ 2 + ((-α : ℝ) : ℂ) * z + (β : ℂ) := by
      rw [aeval_degTwoPoly]; push_cast; ring
    exact hquad ▸ hroots.quad_eq_zero_iff
  rw [isSchurStablePoly_iff]
  have hall : (∀ z : ℂ, Polynomial.aeval z (degTwoPoly α β) = 0 → ‖z‖ < 1) ↔
      ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 := by
    simp only [hpoly]
    exact ⟨fun h ↦ ⟨h z₁ (Or.inl rfl), h z₂ (Or.inr rfl)⟩,
      fun ⟨h1, h2⟩ z hz ↦ hz.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)⟩
  rw [hall, Dynamics.jury_norm_lt_one_unconditional_iff hroots, Dynamics.monicQuadraticEval_one,
    Dynamics.monicQuadraticEval_neg_one, abs_of_nonpos hβ]
  constructor
  · rintro ⟨h1, h2, _⟩
    rcases le_total 0 α with hα | hα <;> [rw [abs_of_nonneg hα]; rw [abs_of_nonpos hα]] <;> linarith
  · intro h
    refine ⟨?_, ?_, by linarith⟩ <;>
    · rcases le_total 0 α with hα | hα <;>
      · first | rw [abs_of_nonneg hα] at h | rw [abs_of_nonpos hα] at h
        linarith

/-- When `β ≤ 0`, zero is a global attractor of `degTwoMap α β` if and only if `|α| + |β| < 1`. -/
theorem isGlobalAttractor_degTwoMap_iff_of_nonpos {α β : ℝ} (hβ : β ≤ 0) :
    IsGlobalAttractor (degTwoMap α β) 0 ↔ |α| + |β| < 1 :=
  (isGlobalAttractor_degTwoMap_zero_iff α β).trans (isSchurStablePoly_degTwoPoly_iff_of_nonpos hβ)

/-! ### 3. Increasing Delay, Revised Stability Condition, and Higher Iterations -/

private lemma isGlobalAttractor_twoTermMap {k : ℕ} (hk : 2 ≤ k) {i₀ i₁ : Fin k} (hne : i₀ ≠ i₁)
    {s t : ℝ} (hst : |s| + |t| < 1) {F : (Fin k → ℝ) → ℝ}
    (hF : ∀ u : Fin k → ℝ, F u = s * u i₀ + t * u i₁) :
    IsGlobalAttractor F 0 := by
  let τ : Fin k → ℤ := fun i ↦
    if i = i₀ then (if 0 ≤ s then 1 else -1)
    else if i = i₁ then (if 0 ≤ t then 1 else -1) else 1
  have hτ : IsSignSignature τ := isSignSignature_iff.mpr fun i ↦ by dsimp [τ]; split_ifs <;> simp
  have hcont : Continuous F := by
    have heq : F = fun u : Fin k → ℝ ↦ s * u i₀ + t * u i₁ := funext hF
    rw [heq]; fun_prop
  have hmono : IsTauMonotone τ F := by
    rw [isTauMonotone_iff]; intro u v huv; rw [hF u, hF v]
    have hu₀ := leTau_iff.mp huv i₀; have hu₁ := leTau_iff.mp huv i₁
    have hs_le : s * u i₀ ≤ s * v i₀ := by
      by_cases hs : 0 ≤ s
      · exact mul_le_mul_of_nonneg_left (hu₀.1 (by simp [τ, hs])) hs
      · exact mul_le_mul_of_nonpos_left (hu₀.2 (by simp [τ, hs])) (le_of_not_ge hs)
    have ht_le : t * u i₁ ≤ t * v i₁ := by
      by_cases ht : 0 ≤ t
      · exact mul_le_mul_of_nonneg_left (hu₁.1 (by simp [τ, hne.symm, ht])) ht
      · exact mul_le_mul_of_nonpos_left (hu₁.2 (by simp [τ, hne.symm, ht])) (le_of_not_ge ht)
    exact add_le_add hs_le ht_le
  have hfix : IsScalarFixedPt F 0 := by rw [isScalarFixedPt_iff, hF]; ring
  let sp : ℝ := max s 0 + max t 0
  let sm : ℝ := min s 0 + min t 0
  have hmax_min : ∀ r : ℝ, max r 0 - min r 0 = |r| := fun r ↦ by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, min_eq_right hr, abs_of_nonneg hr]; ring
    · rw [max_eq_right hr, min_eq_left hr, abs_of_nonpos hr]; ring
  have hsm_sub : sp - sm = |s| + |t| := by dsimp [sp, sm]; linarith [hmax_min s, hmax_min t]
  have hterm : ∀ (r : ℝ) (i : Fin k) (x y : ℝ),
      (τ i = 1 → 0 ≤ r) → (τ i ≠ 1 → r ≤ 0) →
      r * pTau τ x y i = max r 0 * x + min r 0 * y := fun r i x y h1 h2 ↦ by
    by_cases hτi : τ i = 1
    · have hr := h1 hτi
      simp only [pTau_apply, hτi, ↓reduceIte, max_eq_left hr, min_eq_right hr]; ring
    · have hr := h2 hτi
      simp only [pTau_apply, hτi, ↓reduceIte, max_eq_right hr, min_eq_left hr]; ring
  have hp : ∀ x y : ℝ, F (pTau τ x y) = sp * x + sm * y := fun x y ↦ by
    rw [hF]
    have hs_eq := hterm s i₀ x y
      (fun h ↦ by by_contra hlt; simp [τ, hlt] at h)
      (fun h ↦ by by_contra hge; exact h (by simp [τ, (not_le.mp hge).le]))
    have ht_eq := hterm t i₁ x y
      (fun h ↦ by by_contra hlt; simp [τ, hne.symm, hlt] at h)
      (fun h ↦ by by_contra hge; exact h (by simp [τ, hne.symm, (not_le.mp hge).le]))
    rw [hs_eq, ht_eq]; dsimp [sp, sm]; ring
  have hd : ∀ x y : ℝ, F (pTauDual τ x y) = sm * x + sp * y := fun x y ↦ by
    rw [pTauDual_def, hp y x]; ring
  have hsp_nonneg : 0 ≤ sp := add_nonneg (le_max_right s 0) (le_max_right t 0)
  have hsm_nonpos : sm ≤ 0 := add_nonpos (min_le_right s 0) (min_le_right t 0)
  have hadd : sp + sm < 1 := by linarith
  exact isGlobalAttractor_of_linear_pTau (by omega) hτ hcont hmono hfix (hsm_sub ▸ hst) hadd hp hd

/-- The one-step expanded third-order difference map
$F_2(u_0, u_1, u_2) = (\alpha^2 - \beta) u_1 - \alpha \beta u_2$. -/
def degTwoExpandedMap (α β : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (α ^ 2 - β) * u 1 - α * β * u 2

theorem degTwoExpandedMap_def (α β : ℝ) :
    degTwoExpandedMap α β = fun u : Fin 3 → ℝ ↦ (α ^ 2 - β) * u 1 - α * β * u 2 := by rfl

@[simp, grind =] theorem degTwoExpandedMap_apply (α β : ℝ) (u : Fin 3 → ℝ) :
    degTwoExpandedMap α β u = (α ^ 2 - β) * u 1 - α * β * u 2 := by rfl

/-- Every solution of `degTwoMap α β` is also a solution of `degTwoExpandedMap α β`. -/
theorem isDiffEqSolution_degTwoExpandedMap_of_degTwoMap {α β : ℝ} {x : ℕ → ℝ}
    (hx : IsDiffEqSolution (degTwoMap α β) x) :
    IsDiffEqSolution (degTwoExpandedMap α β) x := by
  rw [isDiffEqSolution_degTwoMap_iff] at hx
  rw [isDiffEqSolution_iff]; intro n
  have hr1 : ((1 : Fin 3).rev : ℕ) = 1 := by decide
  have hr2 : ((2 : Fin 3).rev : ℕ) = 0 := by decide
  simp only [degTwoExpandedMap_apply, hr1, hr2, add_zero]
  have h3 := hx (n + 1)
  have h2 := hx n
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h3
  rw [h3, h2]
  ring

/-- Equivalence for `0 < β` between `|α ^ 2 - β| + |α * β| < 1` and the revised stability region
`-1 < α ∧ α < 1 ∧ β < (1 + α ^ 2) / (1 + |α|)`. -/
theorem revised_suff_cond_iff {α β : ℝ} (hβ : 0 < β) :
    |α ^ 2 - β| + |α * β| < 1 ↔ -1 < α ∧ α < 1 ∧ β < (1 + α ^ 2) / (1 + |α|) := by
  have hden : 0 < 1 + |α| := by linarith [abs_nonneg α]
  have habs_mul : |α * β| = |α| * β := by rw [abs_mul, abs_of_pos hβ]
  rw [habs_mul, lt_div_iff₀ hden]
  by_cases hcmp : α ^ 2 ≤ β
  · rw [abs_of_nonpos (sub_nonpos.mpr hcmp)]
    constructor
    · intro h
      have hα_lt : |α| < 1 := by
        by_contra hge
        have h1 : 1 ≤ |α| := not_lt.mp hge
        have hsq : 1 ≤ α ^ 2 := by rw [← sq_abs]; nlinarith
        have hmul : 1 ≤ |α| * β := by nlinarith
        linarith
      rcases abs_lt.mp hα_lt with ⟨hl, hu⟩
      exact ⟨hl, hu, by linarith⟩
    · rintro ⟨_, _, hlt⟩; linarith
  · push Not at hcmp
    rw [abs_of_pos (sub_pos.mpr hcmp)]
    constructor
    · intro h
      have hα_lt : |α| < 1 := by
        by_contra hge
        have h1 : 1 ≤ |α| := not_lt.mp hge
        have hsq : 1 ≤ α ^ 2 := by rw [← sq_abs]; nlinarith
        have hmul : 0 ≤ (|α| - 1) * β := mul_nonneg (by linarith) hβ.le
        linarith
      rcases abs_lt.mp hα_lt with ⟨hl, hu⟩
      have hpow : α ^ 2 * |α| ≤ α ^ 2 := mul_le_of_le_one_right (sq_nonneg α) hα_lt.le
      have hsq : α ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
      exact ⟨hl, hu, by nlinarith⟩
    · rintro ⟨hl, hu, _⟩
      have hα_lt : |α| < 1 := abs_lt.mpr ⟨hl, hu⟩
      have hsq : α ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
      have hneg : (|α| - 1) * β < 0 := mul_neg_of_neg_of_pos (by linarith) hβ
      linarith

/-- Global attraction of zero for `degTwoMap α β` under `-1 < α`, `α < 1`, `0 < β`, and
`β < (1 + α ^ 2) / (1 + |α|)`. -/
theorem isGlobalAttractor_degTwoMap_of_revised_cond {α β : ℝ}
    (h1 : -1 < α) (h2 : α < 1) (h3 : 0 < β) (h4 : β < (1 + α ^ 2) / (1 + |α|)) :
    IsGlobalAttractor (degTwoMap α β) 0 := by
  have hcond : |α ^ 2 - β| + |-(α * β)| < 1 := by
    rw [abs_neg]; exact (revised_suff_cond_iff h3).mpr ⟨h1, h2, h4⟩
  have hconv : IsGlobalAttractor (degTwoExpandedMap α β) 0 :=
    isGlobalAttractor_twoTermMap (k := 3) (by norm_num) (i₀ := 1) (i₁ := 2) (by decide) hcond
      fun u ↦ by simp only [degTwoExpandedMap_apply]; ring
  rw [isGlobalAttractor_iff]
  exact ⟨degTwoMap_def α β ▸ isScalarFixedPt_linearDiffMap_zero _, fun x hx ↦
    (isGlobalAttractor_iff.mp hconv).2 x (isDiffEqSolution_degTwoExpandedMap_of_degTwoMap hx)⟩

/-- Coupled auxiliary recurrence pair `(s_j, t_j)` defined by `(s_0, t_0) = (α, -β)` and
`(s_{j+1}, t_{j+1}) = (α * s_j + t_j, -β * s_j)`. -/
def degTwoSeqPair (α β : ℝ) : ℕ → ℝ × ℝ
  | 0 => (α, -β)
  | j + 1 =>
    let p := degTwoSeqPair α β j
    (α * p.1 + p.2, -β * p.1)

theorem degTwoSeqPair_zero (α β : ℝ) : degTwoSeqPair α β 0 = (α, -β) := by rfl

theorem degTwoSeqPair_succ (α β : ℝ) (j : ℕ) :
    degTwoSeqPair α β (j + 1) =
      (α * (degTwoSeqPair α β j).1 + (degTwoSeqPair α β j).2,
        -β * (degTwoSeqPair α β j).1) := by rfl

/-- First coordinate sequence `s_j` of the iterated delay expansion. -/
def degTwoSeqS (α β : ℝ) (j : ℕ) : ℝ :=
  (degTwoSeqPair α β j).1

theorem degTwoSeqS_def (α β : ℝ) (j : ℕ) : degTwoSeqS α β j = (degTwoSeqPair α β j).1 := by rfl

/-- Second coordinate sequence `t_j` of the iterated delay expansion. -/
def degTwoSeqT (α β : ℝ) (j : ℕ) : ℝ :=
  (degTwoSeqPair α β j).2

theorem degTwoSeqT_def (α β : ℝ) (j : ℕ) : degTwoSeqT α β j = (degTwoSeqPair α β j).2 := by rfl

@[simp, grind =] theorem degTwoSeqS_zero (α β : ℝ) : degTwoSeqS α β 0 = α := by rfl

@[simp, grind =] theorem degTwoSeqS_succ (α β : ℝ) (j : ℕ) :
    degTwoSeqS α β (j + 1) = α * degTwoSeqS α β j + degTwoSeqT α β j := by rfl

@[simp, grind =] theorem degTwoSeqT_zero (α β : ℝ) : degTwoSeqT α β 0 = -β := by rfl

@[simp, grind =] theorem degTwoSeqT_succ (α β : ℝ) (j : ℕ) :
    degTwoSeqT α β (j + 1) = -β * degTwoSeqS α β j := by rfl

/-- The `j`-step iterated delay map
$F_{j+1}(u_0, \dots, u_{j+1}) = s_j u_j + t_j u_{j+1}$. -/
def degTwoIterMap (α β : ℝ) (j : ℕ) (u : Fin (j + 2) → ℝ) : ℝ :=
  degTwoSeqS α β j * u ⟨j, by omega⟩ + degTwoSeqT α β j * u ⟨j + 1, by omega⟩

theorem degTwoIterMap_def (α β : ℝ) (j : ℕ) :
    degTwoIterMap α β j = fun u : Fin (j + 2) → ℝ ↦
      degTwoSeqS α β j * u ⟨j, by omega⟩ + degTwoSeqT α β j * u ⟨j + 1, by omega⟩ := by rfl

@[simp, grind =] theorem degTwoIterMap_apply (α β : ℝ) (j : ℕ) (u : Fin (j + 2) → ℝ) :
    degTwoIterMap α β j u =
      degTwoSeqS α β j * u ⟨j, by omega⟩ + degTwoSeqT α β j * u ⟨j + 1, by omega⟩ := by rfl

/-- Every solution of `degTwoMap α β` solves `degTwoIterMap α β j` for every `j : ℕ`. -/
theorem isDiffEqSolution_degTwoIterMap_of_degTwoMap {α β : ℝ} {x : ℕ → ℝ}
    (hx : IsDiffEqSolution (degTwoMap α β) x) (j : ℕ) :
    IsDiffEqSolution (degTwoIterMap α β j) x := by
  rw [isDiffEqSolution_degTwoMap_iff] at hx
  rw [isDiffEqSolution_iff]
  have hrec : ∀ m n : ℕ,
      x (n + (m + 2)) = degTwoSeqS α β m * x (n + 1) + degTwoSeqT α β m * x n := by
    intro m; induction m with
    | zero => intro n; simp only [degTwoSeqS_zero, degTwoSeqT_zero, Nat.zero_add]; rw [hx n]; ring
    | succ m ih =>
      intro n
      rw [show n + (m + 1 + 2) = (n + 1) + (m + 2) by omega, ih (n + 1),
        show n + 1 + 1 = n + 2 by omega, hx n, degTwoSeqS_succ, degTwoSeqT_succ]
      ring
  intro n
  rw [hrec j n, degTwoIterMap_apply]
  have hrev0 : ((⟨j, by omega⟩ : Fin (j + 2)).rev : ℕ) = 1 := by simp [Fin.val_rev]
  have hrev1 : ((⟨j + 1, by omega⟩ : Fin (j + 2)).rev : ℕ) = 0 := by simp [Fin.val_rev]
  rw [hrev0, hrev1, add_zero]

/-- If `|degTwoSeqS α β j| + |degTwoSeqT α β j| < 1` for some `j : ℕ`, then zero is a global
attractor of `degTwoMap α β`. -/
theorem isGlobalAttractor_degTwoMap_of_seq_lt_one {α β : ℝ} {j : ℕ}
    (hj : |degTwoSeqS α β j| + |degTwoSeqT α β j| < 1) :
    IsGlobalAttractor (degTwoMap α β) 0 := by
  have hne : (⟨j, by omega⟩ : Fin (j + 2)) ≠ ⟨j + 1, by omega⟩ :=
    Fin.ext_iff.not.mpr (by dsimp; omega)
  have hconv : IsGlobalAttractor (degTwoIterMap α β j) 0 :=
    isGlobalAttractor_twoTermMap (by omega) hne hj (degTwoIterMap_apply α β j)
  rw [isGlobalAttractor_iff]
  exact ⟨degTwoMap_def α β ▸ isScalarFixedPt_linearDiffMap_zero _, fun x hx ↦
    (isGlobalAttractor_iff.mp hconv).2 x (isDiffEqSolution_degTwoIterMap_of_degTwoMap hx j)⟩

/-- If `|degTwoSeqS α β j| + |degTwoSeqT α β j| < 1` for some `j : ℕ`, then `degTwoPoly α β` is
Schur-stable. -/
theorem isSchurStablePoly_degTwoPoly_of_seq_lt_one {α β : ℝ} {j : ℕ}
    (hj : |degTwoSeqS α β j| + |degTwoSeqT α β j| < 1) :
    IsSchurStablePoly (degTwoPoly α β) :=
  (isGlobalAttractor_degTwoMap_zero_iff α β).mp (isGlobalAttractor_degTwoMap_of_seq_lt_one hj)

/-- The step-`j` sufficient Schur stability region
$S_j = \{(\alpha, \beta) \in \mathbb{R}^2 \mid |s_j(\alpha, \beta)| + |t_j(\alpha, \beta)| < 1\}$.
-/
def degTwoRegion (j : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |degTwoSeqS p.1 p.2 j| + |degTwoSeqT p.1 p.2 j| < 1}

theorem degTwoRegion_def (j : ℕ) :
    degTwoRegion j = {p : ℝ × ℝ | |degTwoSeqS p.1 p.2 j| + |degTwoSeqT p.1 p.2 j| < 1} := by rfl

@[simp, grind =] theorem mem_degTwoRegion_iff {j : ℕ} {p : ℝ × ℝ} :
    p ∈ degTwoRegion j ↔ |degTwoSeqS p.1 p.2 j| + |degTwoSeqT p.1 p.2 j| < 1 := by rfl

/-- Explicit closed form `s_1 = α ^ 2 - β`. -/
theorem degTwoSeqS_one (α β : ℝ) : degTwoSeqS α β 1 = α ^ 2 - β := by
  simp only [degTwoSeqS_succ, degTwoSeqS_zero, degTwoSeqT_zero]; ring

/-- Explicit closed form `t_1 = -(α * β)`. -/
theorem degTwoSeqT_one (α β : ℝ) : degTwoSeqT α β 1 = -(α * β) := by
  simp only [degTwoSeqT_succ, degTwoSeqS_zero]; ring

/-- Explicit closed form `s_2 = α * (α ^ 2 - 2 * β)`. -/
theorem degTwoSeqS_two (α β : ℝ) : degTwoSeqS α β 2 = α * (α ^ 2 - 2 * β) := by
  simp only [degTwoSeqS_succ, degTwoSeqS_zero, degTwoSeqT_succ, degTwoSeqT_zero]; ring

/-- Explicit closed form `t_2 = -β * (α ^ 2 - β)`. -/
theorem degTwoSeqT_two (α β : ℝ) : degTwoSeqT α β 2 = -β * (α ^ 2 - β) := by
  simp only [degTwoSeqT_succ, degTwoSeqS_succ, degTwoSeqS_zero, degTwoSeqT_zero]; ring

/-- The base $\ell_1$-region `degTwoRegion 0` is contained in `degTwoRegion j` for every `j : ℕ`.
-/
theorem degTwoRegion_zero_subset (j : ℕ) : degTwoRegion 0 ⊆ degTwoRegion j := by
  rintro ⟨α, β⟩ h0
  rw [mem_degTwoRegion_iff, degTwoSeqS_zero, degTwoSeqT_zero, abs_neg] at h0
  rw [mem_degTwoRegion_iff]
  induction j with
  | zero => simpa only [degTwoSeqS_zero, degTwoSeqT_zero, abs_neg] using h0
  | succ j ih =>
    rw [degTwoSeqS_succ, degTwoSeqT_succ]
    have hstep : |α * degTwoSeqS α β j + degTwoSeqT α β j| + |-β * degTwoSeqS α β j| ≤
        (|α| + |β|) * |degTwoSeqS α β j| + |degTwoSeqT α β j| := by
      have h1 := abs_add_le (α * degTwoSeqS α β j) (degTwoSeqT α β j)
      rw [abs_mul] at h1; rw [abs_mul, abs_neg]; linarith
    have hmul : (|α| + |β|) * |degTwoSeqS α β j| ≤ 1 * |degTwoSeqS α β j| :=
      mul_le_mul_of_nonneg_right h0.le (abs_nonneg _)
    linarith

/-- `degTwoRegion 1` is not contained in `degTwoRegion 2`, witnessed by `(1 / 2, 83 / 100)`. -/
theorem degTwoRegion_one_not_subset_two : ¬ (degTwoRegion 1 ⊆ degTwoRegion 2) := by
  intro hsub
  have h1 : ((1 / 2 : ℝ), 83 / 100) ∈ degTwoRegion 1 := by
    rw [mem_degTwoRegion_iff, degTwoSeqS_one, degTwoSeqT_one]; norm_num
  have h2 := hsub h1
  rw [mem_degTwoRegion_iff, degTwoSeqS_two, degTwoSeqT_two] at h2
  norm_num at h2

/-- `degTwoRegion 2` is not contained in `degTwoRegion 1`, witnessed by `(6 / 5, 18 / 25)`. -/
theorem degTwoRegion_two_not_subset_one : ¬ (degTwoRegion 2 ⊆ degTwoRegion 1) := by
  intro hsub
  have h2 : ((6 / 5 : ℝ), 18 / 25) ∈ degTwoRegion 2 := by
    rw [mem_degTwoRegion_iff, degTwoSeqS_two, degTwoSeqT_two]; norm_num
  have h1 := hsub h2
  rw [mem_degTwoRegion_iff, degTwoSeqS_one, degTwoSeqT_one] at h1
  norm_num at h1

/-- Persistence of pseudo-fixed points for all iterated maps when `β - α = -1`: every distinct
pair `(x, y)` is a pseudo-fixed point of `degTwoIterMap α β j` with respect to `fun _ ↦ 1`. -/
theorem isPseudoFixedPt_degTwoIterMap_case3_boundary {α β x y : ℝ} (hb : β - α = -1)
    (hxy : x ≠ y) (j : ℕ) :
    IsPseudoFixedPt (fun _ : Fin (j + 2) ↦ (1 : ℤ)) (degTwoIterMap α β j) x y := by
  have hsum : degTwoSeqS α β j + degTwoSeqT α β j = 1 := by
    induction j with
    | zero => simp only [degTwoSeqS_zero, degTwoSeqT_zero]; linarith
    | succ j ih =>
      rw [degTwoSeqS_succ, degTwoSeqT_succ]; linear_combination ih - degTwoSeqS α β j * hb
  rw [isPseudoFixedPt_iff]
  refine ⟨hxy, ?_, ?_⟩
  · simp only [degTwoIterMap_apply, pTau_apply, ↓reduceIte]
    linear_combination x * hsum
  · simp only [degTwoIterMap_apply, pTauDual_apply, ↓reduceIte]
    linear_combination y * hsum

/-- Persistence of pseudo-fixed points for all iterated maps when `α + β = -1`: for every
`j : ℕ` and `x ≠ 0`, `(x, -x)` is a pseudo-fixed point of `degTwoIterMap α β j` with respect to
the alternating signature assigning `(-1) ^ (j + 1)` at `j` and `(-1) ^ j` at `j + 1`. -/
theorem isPseudoFixedPt_degTwoIterMap_case4_boundary {α β x : ℝ} (hb : α + β = -1)
    (hx : x ≠ 0) (j : ℕ) :
    let τ : Fin (j + 2) → ℤ := fun i ↦
      if i.1 = j then (if Even j then -1 else 1)
      else if i.1 = j + 1 then (if Even j then 1 else -1) else 1
    IsPseudoFixedPt τ (degTwoIterMap α β j) x (-x) := by
  intro τ
  have hdiff : degTwoSeqS α β j - degTwoSeqT α β j = (-1 : ℝ) ^ (j + 1) := by
    induction j with
    | zero =>
      simp only [degTwoSeqS_zero, degTwoSeqT_zero, sub_neg_eq_add]
      simpa using hb
    | succ j ih =>
      rw [degTwoSeqS_succ, degTwoSeqT_succ, pow_succ]
      linear_combination -ih + degTwoSeqS α β j * hb
  rw [isPseudoFixedPt_iff]
  refine ⟨fun h ↦ hx (by linarith), ?_, ?_⟩
  · simp only [degTwoIterMap_apply, pTau_apply]
    rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hev : Even j := ⟨m, hm⟩
      have hτ0 : τ ⟨j, by omega⟩ ≠ 1 := by simp [τ, hev]
      have hτ1 : τ ⟨j + 1, by omega⟩ = 1 := by simp [τ, hev]
      simp only [hτ0, hτ1, ↓reduceIte]
      have hpow : (-1 : ℝ) ^ (j + 1) = -1 := by
        rw [hm, ← two_mul, pow_succ, Even.neg_one_pow (even_two_mul m)]; ring
      rw [hpow] at hdiff
      linear_combination -x * hdiff
    · have hod : ¬ Even j := Nat.not_even_iff_odd.mpr ⟨m, hm⟩
      have hτ0 : τ ⟨j, by omega⟩ = 1 := by simp [τ, hod]
      have hτ1 : τ ⟨j + 1, by omega⟩ ≠ 1 := by simp [τ, hod]
      simp only [hτ0, hτ1, ↓reduceIte]
      have hpow : (-1 : ℝ) ^ (j + 1) = 1 := by
        rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Even.neg_one_pow (even_two_mul _)]
      rw [hpow] at hdiff
      linear_combination x * hdiff
  · simp only [degTwoIterMap_apply, pTauDual_apply]
    rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hev : Even j := ⟨m, hm⟩
      have hτ0 : τ ⟨j, by omega⟩ ≠ 1 := by simp [τ, hev]
      have hτ1 : τ ⟨j + 1, by omega⟩ = 1 := by simp [τ, hev]
      simp only [hτ0, hτ1, ↓reduceIte]
      have hpow : (-1 : ℝ) ^ (j + 1) = -1 := by
        rw [hm, ← two_mul, pow_succ, Even.neg_one_pow (even_two_mul m)]; ring
      rw [hpow] at hdiff
      linear_combination x * hdiff
    · have hod : ¬ Even j := Nat.not_even_iff_odd.mpr ⟨m, hm⟩
      have hτ0 : τ ⟨j, by omega⟩ = 1 := by simp [τ, hod]
      have hτ1 : τ ⟨j + 1, by omega⟩ ≠ 1 := by simp [τ, hod]
      simp only [hτ0, hτ1, ↓reduceIte]
      have hpow : (-1 : ℝ) ^ (j + 1) = 1 := by
        rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Even.neg_one_pow (even_two_mul _)]
      rw [hpow] at hdiff
      linear_combination -x * hdiff

end Papers.arxiv_2503_11252
