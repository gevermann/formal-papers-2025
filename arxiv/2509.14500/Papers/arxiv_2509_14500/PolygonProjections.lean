module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2509_14500.BesselAndCirculant
public import Papers.arxiv_2509_14500.CyclicPolygons
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Toeplitz Projection, Relative Matrix Departure, and First-Row Circulant Preconditioner

Diagonal-averaging complex Toeplitz projection $\mathtt{T}^K$, relative Frobenius matrix departure
$\Delta_{A, B}(p)$, and first-row circulant preconditioner $\mathtt{C}_R^K$ with even/odd-$L$
Hermiticity characterization (Sections 4.1–4.2 of Joseph Coyle and Nilima Nigam, *"The whys and
hows of conditioning of DG plane wave Trefftz methods: a single element"*, `arXiv:2509.14500v1`),
under standard Lean axioms.

## Main declarations

- **Complex Toeplitz projection and relative departure**: `complexToeplitzDiagAvg`,
  `complexToeplitzProj`, `isToeplitz_complexToeplitzProj`, `isHermitian_complexToeplitzProj`,
  `frobenius_inner_sub_complexToeplitzProj_eq_zero`, `frobenius_norm_sub_complexToeplitzProj_le`,
  `frobenius_norm_sub_complexToeplitzProj_eq_iff`, `relDeparture`, `relDeparture_self`,
  `relDeparture_nonneg`, `relDeparture_eq_zero_of_eq`, `relDeparture_complexToeplitzProj_le`,
  `relDeparture_complexToeplitzProj_le_of_norm_le`.
- **First-row circulant preconditioner and even-$L$ Hermiticity erratum**: `firstRowCirculant`,
  `isCirculantMatrix_firstRowCirculant`, `circulantEig_firstRowCirculant`,
  `firstRowCirculant_eq_self_of_isCirculant`, `regMassMatrix_im_eq_zero_of_even`,
  `isSymm_regMassMatrix_of_even`, `regMassMatrix_row_zero_symm`,
  `isHermitian_firstRowCirculant_regMassMatrix_of_even`,
  `firstRowCirculant_regMassMatrix_three_four_not_isHermitian`.

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Section 4.1 (`\label{eq:deltatoeplitz}`, lines 803–832):
  `complexToeplitzProj`, `relDeparture`.
- `CoyleNigamArxiv_2025.tex`, Section 4.2 (`\label{eq:rcirc}`, lines 833–844):
  `firstRowCirculant`, `isHermitian_firstRowCirculant_regMassMatrix_of_even`,
  `firstRowCirculant_regMassMatrix_three_four_not_isHermitian`.

## Formalization Notes

- `CoyleNigamArxiv_2025.tex`, Section 4.2 (line 842) asserts unconditionally that
  $\mathtt{C}_R^{\mathrm{reg}}$ is not Hermitian. While true for odd $L$ in general (e.g.
  $L = 3, p = 4, \kappa = \pi$ proved in
  `firstRowCirculant_regMassMatrix_three_four_not_isHermitian`), whenever $L$ is even
  `regMassMatrix` is real symmetric (`regMassMatrix_im_eq_zero_of_even`,
  `isSymm_regMassMatrix_of_even`), and because the first row is symmetric
  (`regMassMatrix_row_zero_symm`), `firstRowCirculant (regMassMatrix h hh L hL κ p)` is in fact
  real symmetric and hence Hermitian (`isHermitian_firstRowCirculant_regMassMatrix_of_even`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex Filter InnerProductSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate Matrix RealInnerProductSpace

section FrobeniusSection

open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Complex Diagonal-Averaging Toeplitz Projection $\mathtt{T}^K$ and Relative Departure -/

private lemma card_filter_sub_eq_of_lt_nat (n : ℕ) {d : ℤ} (hd : d.natAbs < n) :
    (Finset.univ.filter (fun q : Fin n × Fin n ↦ (q.1 : ℤ) - q.2 = d)).card = n - d.natAbs := by
  have hcard : (Finset.univ.filter (fun q : Fin n × Fin n ↦ (q.1 : ℤ) - q.2 = d)).card =
      (Finset.univ : Finset (Fin (n - d.natAbs))).card := by
    symm
    refine Finset.card_bij (fun t _ ↦
        if h : 0 ≤ d then (⟨t.1 + d.natAbs, by omega⟩, ⟨t.1, by omega⟩)
        else (⟨t.1, by omega⟩, ⟨t.1 + d.natAbs, by omega⟩)) ?_ ?_ ?_
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> dsimp <;> omega
    · intro t₁ _ t₂ _ hEq
      split_ifs at hEq
      · exact Fin.ext (congrArg (fun p : Fin n × Fin n ↦ p.2.1) hEq)
      · exact Fin.ext (congrArg (fun p : Fin n × Fin n ↦ p.1.1) hEq)
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases h : 0 ≤ d
      · refine ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp; split_ifs
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp; split_ifs
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  simpa using hcard

/-- Complex diagonal average of a `p × p` matrix `A` along offset `d : ℤ`, averaging `A i j`
over all `(i, j)` with `(i : ℤ) - j = d` (or `0` when `|d| ≥ p`). -/
def complexToeplitzDiagAvg {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (d : ℤ) : ℂ :=
  if d.natAbs < p then
    (∑ q ∈ Finset.univ.filter (fun q : Fin p × Fin p ↦ (q.1 : ℤ) - q.2 = d), A q.1 q.2) /
      ((p - d.natAbs : ℕ) : ℂ)
  else 0

/-- Definitional expansion of `complexToeplitzDiagAvg`. -/
theorem complexToeplitzDiagAvg_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (d : ℤ) :
    complexToeplitzDiagAvg A d =
      if d.natAbs < p then
        (∑ q ∈ Finset.univ.filter (fun q : Fin p × Fin p ↦ (q.1 : ℤ) - q.2 = d), A q.1 q.2) /
          ((p - d.natAbs : ℕ) : ℂ)
      else 0 := by rfl

/-- Complex diagonal-averaging Toeplitz projection $\mathtt{T}^K$ of a `p × p` complex matrix `A`
(Section 4.1). -/
def complexToeplitzProj {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.toeplitz p (complexToeplitzDiagAvg A)

/-- Definitional expansion of `complexToeplitzProj`. -/
theorem complexToeplitzProj_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    complexToeplitzProj A = Matrix.toeplitz p (complexToeplitzDiagAvg A) := by rfl

/-- Entrywise formula for `complexToeplitzProj A`. -/
@[simp]
theorem complexToeplitzProj_apply {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (i j : Fin p) :
    complexToeplitzProj A i j = complexToeplitzDiagAvg A ((i : ℤ) - j) := by rfl

/-- `complexToeplitzProj A` is a Toeplitz matrix. -/
theorem isToeplitz_complexToeplitzProj {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    (complexToeplitzProj A).IsToeplitz :=
  Matrix.isToeplitz_toeplitz p (complexToeplitzDiagAvg A)

/-- `complexToeplitzProj` preserves Toeplitz matrices. -/
@[simp]
theorem complexToeplitzProj_eq_self_of_isToeplitz {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsToeplitz) : complexToeplitzProj A = A := by
  ext i j
  rw [complexToeplitzProj_apply, complexToeplitzDiagAvg_def]
  have hd : ((i : ℤ) - j).natAbs < p := by omega
  split_ifs
  have hsum : (∑ q ∈ Finset.univ.filter
        (fun q : Fin p × Fin p ↦ (q.1 : ℤ) - q.2 = (i : ℤ) - j), A q.1 q.2) =
      ((p - ((i : ℤ) - j).natAbs : ℕ) : ℂ) * A i j := by
    calc (∑ q ∈ Finset.univ.filter
            (fun q : Fin p × Fin p ↦ (q.1 : ℤ) - q.2 = (i : ℤ) - j), A q.1 q.2)
        = ∑ _q ∈ Finset.univ.filter
            (fun q : Fin p × Fin p ↦ (q.1 : ℤ) - q.2 = (i : ℤ) - j), A i j :=
          Finset.sum_congr rfl fun q hq ↦ hA q.1 q.2 i j (Finset.mem_filter.mp hq).2
      _ = ((p - ((i : ℤ) - j).natAbs : ℕ) : ℂ) * A i j := by
          rw [Finset.sum_const, card_filter_sub_eq_of_lt_nat p hd, nsmul_eq_mul]
  have hne : ((p - ((i : ℤ) - j).natAbs : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, mul_div_cancel_left₀ _ hne]

/-- The diagonal-averaging Toeplitz projection preserves Hermiticity. -/
theorem isHermitian_complexToeplitzProj {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) : (complexToeplitzProj A).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, complexToeplitzProj_apply, complexToeplitzProj_apply,
    complexToeplitzDiagAvg_def, complexToeplitzDiagAvg_def]
  have hd_eq : ((j : ℤ) - i).natAbs = ((i : ℤ) - j).natAbs := by omega
  have hd : ((i : ℤ) - j).natAbs < p := by omega
  simp only [hd, ↓reduceIte, hd_eq, star_div₀]
  have hden : star (((p - ((i : ℤ) - j).natAbs : ℕ) : ℂ)) =
      ((p - ((i : ℤ) - j).natAbs : ℕ) : ℂ) := by simp
  rw [hden]
  congr 1
  rw [star_sum]
  refine Finset.sum_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    omega
  · intro q₁ _ q₂ _ heq
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    omega
  · intro q _
    exact congrFun (congrFun hA.eq q.2) q.1

private lemma complex_frobenius_norm_sq_eq_of_inner_sub_eq_zero {p : ℕ}
    {A P T : Matrix (Fin p) (Fin p) ℂ} (horth : ⟪A - P, P - T⟫_ℂ = 0) :
    ‖A - T‖ ^ 2 = ‖A - P‖ ^ 2 + ‖P - T‖ ^ 2 := by
  have hsplit : A - T = (A - P) + (P - T) := by abel
  rw [hsplit, @norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]

/-- Orthogonality of the complex Toeplitz projection residual to every complex Toeplitz matrix. -/
theorem frobenius_inner_sub_complexToeplitzProj_eq_zero {p : ℕ}
    (A T : Matrix (Fin p) (Fin p) ℂ) (hT : T.IsToeplitz) :
    ⟪A - complexToeplitzProj A, T⟫_ℂ = 0 := by
  obtain ⟨t, rfl⟩ := (Matrix.isToeplitz_iff_exists_toeplitz T).mp hT
  rw [Matrix.frobenius_inner_eq_sum_conj_mul]
  have hprod : (∑ i : Fin p, ∑ j : Fin p,
        conj ((A - complexToeplitzProj A) i j) * Matrix.toeplitz p t i j) =
      ∑ q : Fin p × Fin p,
        conj (A q.1 q.2 - complexToeplitzDiagAvg A ((q.1 : ℤ) - q.2)) * t ((q.1 : ℤ) - q.2) := by
    rw [← Fintype.sum_prod_type']; rfl
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to
    (g := fun q : Fin p × Fin p ↦ (q.1 : ℤ) - q.2) (t := Finset.Ioo (-(p : ℤ)) (p : ℤ))]
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_lt : d.natAbs < p := by simp only [Finset.mem_Ioo] at hd; omega
    have hne : ((p - d.natAbs : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinner : (∑ q ∈ Finset.univ.filter (fun q : Fin p × Fin p ↦ (q.1 : ℤ) - q.2 = d),
          conj (A q.1 q.2 - complexToeplitzDiagAvg A ((q.1 : ℤ) - q.2)) *
            t ((q.1 : ℤ) - q.2)) =
        conj (∑ q ∈ Finset.univ.filter (fun q : Fin p × Fin p ↦ (q.1 : ℤ) - q.2 = d),
          (A q.1 q.2 - complexToeplitzDiagAvg A d)) * t d := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [(Finset.mem_filter.mp hq).2]
    rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, card_filter_sub_eq_of_lt_nat p hd_lt,
      nsmul_eq_mul, complexToeplitzDiagAvg_def]
    split_ifs
    rw [mul_div_cancel₀ _ hne, sub_self, map_zero, zero_mul]
  · intro q _; simp only [Finset.mem_Ioo]; omega

/-- `complexToeplitzProj A` minimizes the Frobenius distance to `A` among all complex Toeplitz
matrices. -/
theorem frobenius_norm_sub_complexToeplitzProj_le {p : ℕ} (A T : Matrix (Fin p) (Fin p) ℂ)
    (hT : T.IsToeplitz) : ‖A - complexToeplitzProj A‖ ≤ ‖A - T‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hsq := complex_frobenius_norm_sq_eq_of_inner_sub_eq_zero
    (frobenius_inner_sub_complexToeplitzProj_eq_zero A _
      ((isToeplitz_complexToeplitzProj A).sub hT))
  linarith [sq_nonneg ‖complexToeplitzProj A - T‖]

/-- Uniqueness of the closest complex Toeplitz matrix in Frobenius norm. -/
theorem frobenius_norm_sub_complexToeplitzProj_eq_iff {p : ℕ} (A T : Matrix (Fin p) (Fin p) ℂ)
    (hT : T.IsToeplitz) : ‖A - T‖ = ‖A - complexToeplitzProj A‖ ↔ T = complexToeplitzProj A := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := complex_frobenius_norm_sq_eq_of_inner_sub_eq_zero
    (frobenius_inner_sub_complexToeplitzProj_eq_zero A _
      ((isToeplitz_complexToeplitzProj A).sub hT))
  rw [heq] at hsq
  have h0 : ‖complexToeplitzProj A - T‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm

/-- Relative departure $\Delta_{A, B}(p) = \|A - B\|_F / (p \|B\|_F)$ of a `p × p` complex
matrix `A` from a comparison matrix `B` in Frobenius norm. -/
def relDeparture {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℂ) : ℝ :=
  ‖A - B‖ / ((p : ℝ) * ‖B‖)

/-- Definitional expansion of `relDeparture`. -/
theorem relDeparture_def {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℂ) :
    relDeparture A B = ‖A - B‖ / ((p : ℝ) * ‖B‖) := by rfl

/-- Relative departure of a matrix from itself vanishes. -/
@[simp]
theorem relDeparture_self {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    relDeparture A A = 0 := by
  simp [relDeparture]

/-- Relative departure is always nonnegative. -/
theorem relDeparture_nonneg {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℂ) :
    0 ≤ relDeparture A B := by
  rw [relDeparture_def]
  positivity

/-- Relative departure vanishes when the two matrices are equal. -/
theorem relDeparture_eq_zero_of_eq {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℂ} (h : A = B) :
    relDeparture A B = 0 := by
  subst h
  exact relDeparture_self A

/-- Upper bound on the relative Frobenius departure to `complexToeplitzProj A` against any
complex Toeplitz matrix `T`. -/
theorem relDeparture_complexToeplitzProj_le {p : ℕ} (A T : Matrix (Fin p) (Fin p) ℂ)
    (hT : T.IsToeplitz) :
    relDeparture A (complexToeplitzProj A) ≤ ‖A - T‖ / ((p : ℝ) * ‖complexToeplitzProj A‖) := by
  rw [relDeparture_def]
  exact div_le_div_of_nonneg_right
    (frobenius_norm_sub_complexToeplitzProj_le A T hT) (by positivity)

/-- Relative Frobenius departure optimality of `complexToeplitzProj A` among nonzero Toeplitz
matrices `T` with `‖T‖ ≤ ‖complexToeplitzProj A‖`. -/
theorem relDeparture_complexToeplitzProj_le_of_norm_le {p : ℕ} (A T : Matrix (Fin p) (Fin p) ℂ)
    (hT : T.IsToeplitz) (hT0 : T ≠ 0) (hnorm : ‖T‖ ≤ ‖complexToeplitzProj A‖) :
    relDeparture A (complexToeplitzProj A) ≤ relDeparture A T := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact absurd (Matrix.ext fun i ↦ i.elim0) hT0
    · exact Nat.cast_pos.mpr hp
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hden_pos : 0 < (p : ℝ) * ‖T‖ := mul_pos hp_pos hT_pos
  have hden_le : (p : ℝ) * ‖T‖ ≤ (p : ℝ) * ‖complexToeplitzProj A‖ :=
    mul_le_mul_of_nonneg_left hnorm hp_pos.le
  calc relDeparture A (complexToeplitzProj A)
      ≤ ‖A - T‖ / ((p : ℝ) * ‖complexToeplitzProj A‖) :=
        relDeparture_complexToeplitzProj_le A T hT
    _ ≤ ‖A - T‖ / ((p : ℝ) * ‖T‖) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le
    _ = relDeparture A T := (relDeparture_def A T).symm

/-! ### 2. First-Row Circulant Preconditioner $\mathtt{C}_R^K$ and Even-$L$ Hermiticity Erratum -/

/-- First-row circulant preconditioner $\mathtt{C}_R^K = \mathrm{circ}[A_{0,0}, \dots, A_{0,p-1}]$
(`\label{eq:rcirc}`, returning `0` when `p = 0`). -/
def firstRowCirculant {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  if hp : 0 < p then Matrix.rowCirculant (A ⟨0, hp⟩) else 0

/-- Definitional expansion of `firstRowCirculant`. -/
theorem firstRowCirculant_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    firstRowCirculant A = if hp : 0 < p then Matrix.rowCirculant (A ⟨0, hp⟩) else 0 := by rfl

/-- Entrywise formula for `firstRowCirculant A` when `[NeZero p]`. -/
@[simp]
theorem firstRowCirculant_apply {p : ℕ} [NeZero p] (A : Matrix (Fin p) (Fin p) ℂ) (i j : Fin p) :
    firstRowCirculant A i j = A 0 (j - i) := by
  rw [firstRowCirculant_def]
  split_ifs with hp
  · exact Matrix.rowCirculant_apply _ i j
  · exact absurd (NeZero.pos p) hp

/-- `firstRowCirculant A` is circulant for every `A`. -/
theorem isCirculantMatrix_firstRowCirculant {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    IsCirculantMatrix (firstRowCirculant A) := by
  rw [isCirculantMatrix_iff, firstRowCirculant_def]
  split_ifs with hp
  · exact ⟨A ⟨0, hp⟩, rfl⟩
  · have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
    subst hp0
    exact ⟨Fin.elim0, Matrix.ext fun i ↦ i.elim0⟩

/-- `firstRowCirculant A` has the same discrete Fourier eigenvalues `circulantEig` as `A`. -/
theorem circulantEig_firstRowCirculant {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (q : Fin p) :
    circulantEig (firstRowCirculant A) q = circulantEig A q := by
  have : NeZero p := ⟨q.pos.ne'⟩
  rw [circulantEig_def, circulantEig_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change firstRowCirculant A 0 j * _ = A 0 j * _
  rw [firstRowCirculant_apply, sub_zero]

/-- `firstRowCirculant` preserves circulant matrices. -/
theorem firstRowCirculant_eq_self_of_isCirculant {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : IsCirculantMatrix A) : firstRowCirculant A = A := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Matrix.ext fun i ↦ i.elim0
  · have : NeZero p := ⟨hp.ne'⟩
    ext i j
    rw [firstRowCirculant_apply]
    exact (isCirculantMatrix_iff_sub_eq A).mp hA 0 (j - i) i j (by abel)

private lemma regMassMatrix_eq_segment_sum (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L) (κ : ℝ)
    {p : ℕ} (m ℓ : Fin p) :
    regMassMatrix h hh L hL κ p m ℓ =
      ∑ j : Fin L, ∫ s in (0 : ℝ)..1,
        Complex.exp (Complex.I * (κ : ℂ) * ((⟪evenDir p m.1 - evenDir p ℓ.1,
          (1 - s) • (regularPolygon h hh L hL).vertex j +
            s • (regularPolygon h hh L hL).vertex
              ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩⟫_ℝ : ℝ) : ℂ)) *
          (‖(regularPolygon h hh L hL).vertex ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ -
            (regularPolygon h hh L hL).vertex j‖ : ℂ) := by
  have hL0 : 0 < L := by omega
  let v := (regularPolygon h hh L hL).vertex
  have hspeed (j : Fin L) (s : ℝ) :
      curveSpeed (fun u ↦ (1 - u) • v j + u • v ⟨(j.1 + 1) % L, Nat.mod_lt _ hL0⟩) s =
        ‖v ⟨(j.1 + 1) % L, Nat.mod_lt _ hL0⟩ - v j‖ := by
    let v₀ := v j
    let v₁ := v ⟨(j.1 + 1) % L, Nat.mod_lt _ hL0⟩
    have hd (i : Fin 2) :
        deriv (fun u : ℝ ↦ ((1 - u) • v₀ + u • v₁).ofLp i) s = v₁.ofLp i - v₀.ofLp i := by
      have hfun : (fun u : ℝ ↦ ((1 - u) • v₀ + u • v₁).ofLp i) =
          fun u : ℝ ↦ (1 - u) * v₀.ofLp i + u * v₁.ofLp i := by ext u; simp
      have hderiv : HasDerivAt (fun u : ℝ ↦ (1 - u) * v₀.ofLp i + u * v₁.ofLp i)
          ((0 - 1) * v₀.ofLp i + 1 * v₁.ofLp i) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const (v₀.ofLp i)).add
          ((hasDerivAt_id s).mul_const (v₁.ofLp i))
      rw [hfun, hderiv.deriv]; ring
    rw [curveSpeed_def, hd 0, hd 1, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    dsimp only [v₀, v₁]
  rw [regMassMatrix_def, cyclicMassMatrix_def, massMatrix_apply, CyclicPolygon.boundary_def,
    boundaryLineIntegral_def, polygonBoundary_def]
  simp only [hL0, ↓reduceDIte, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hspeed j s, evenDirFin_apply, evenDirFin_apply, planeWave_mul_star, sub_zero]

private lemma regularPolygon_vertex_add_half (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L)
    (heven : Even L) (u : Fin L) :
    (regularPolygon h hh L hL).vertex (u + ⟨L / 2, Nat.div_lt_self (by omega) (by decide)⟩) =
      -(regularPolygon h hh L hL).vertex u := by
  rcases heven with ⟨k, rfl⟩
  have hk_pos : 0 < k := by omega
  have hL0 : 0 < k + k := by omega
  let kFin : Fin (k + k) := ⟨k, by omega⟩
  have hk_val : (k + k) / 2 = k := by omega
  have hstep : (u + kFin).1 + (k + k) * ((u.1 + k) / (k + k)) = u.1 + k := by
    simpa [Fin.val_add, kFin] using Nat.mod_add_div (u.1 + k) (k + k)
  let q : ℕ := (u.1 + k) / (k + k)
  have hLne : ((k + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
  have hang : (regularPolygon h hh (k + k) hL).θ (u + kFin) =
      (regularPolygon h hh (k + k) hL).θ u + Real.pi - (q : ℝ) * (2 * Real.pi) := by
    simp only [regularPolygon_θ]
    have hvalR : (((u + kFin).1 : ℕ) : ℝ) = (u.1 : ℝ) + (k : ℝ) - ((k + k : ℕ) : ℝ) * (q : ℝ) := by
      have hc : (((u + kFin).1 + (k + k) * q : ℕ) : ℝ) = ((u.1 + k : ℕ) : ℝ) := by
        exact_mod_cast hstep
      push_cast at hc ⊢; linarith
    rw [hvalR]
    field_simp [hLne]
    push_cast; ring
  have hcos : Real.cos ((regularPolygon h hh (k + k) hL).θ (u + kFin)) =
      -Real.cos ((regularPolygon h hh (k + k) hL).θ u) := by
    rw [hang, Real.cos_sub_nat_mul_two_pi, Real.cos_add_pi]
  have hsin : Real.sin ((regularPolygon h hh (k + k) hL).θ (u + kFin)) =
      -Real.sin ((regularPolygon h hh (k + k) hL).θ u) := by
    rw [hang, Real.sin_sub_nat_mul_two_pi, Real.sin_add_pi]
  rw [show (⟨(k + k) / 2, Nat.div_lt_self (by omega) (by decide)⟩ : Fin (k + k)) = kFin from
    Fin.ext hk_val]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, CyclicPolygon.vertex_apply, regularPolygon_h, polarVec_ofLp_zero,
      PiLp.neg_apply]
    rw [hcos]; ring
  · simp only [Fin.mk_one, CyclicPolygon.vertex_apply, regularPolygon_h, polarVec_ofLp_one,
      PiLp.neg_apply]
    rw [hsin]; ring

/-- Whenever `L` is even, every entry of `regMassMatrix h hh L hL κ p` has zero imaginary part
(by central inversion symmetry `x ↦ -x` of the regular `L`-gon). -/
theorem regMassMatrix_im_eq_zero_of_even (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L)
    (heven : Even L) (κ : ℝ) {p : ℕ} (m ℓ : Fin p) :
    (regMassMatrix h hh L hL κ p m ℓ).im = 0 := by
  have hL0 : 0 < L := by omega
  have : NeZero L := ⟨hL0.ne'⟩
  apply Complex.conj_eq_iff_im.mp
  rw [← RCLike.star_def, regMassMatrix_eq_segment_sum h hh hL κ m ℓ, star_sum]
  let kFin : Fin L := ⟨L / 2, Nat.div_lt_self hL0 (by decide)⟩
  symm
  refine Fintype.sum_equiv (Equiv.addRight kFin) _ _ fun j ↦ ?_
  dsimp only [Equiv.coe_addRight]
  let P := regularPolygon h hh L hL
  let j' : Fin L := ⟨(j.1 + 1) % L, Nat.mod_lt _ hL0⟩
  have hj'_shift : (⟨((j + kFin).1 + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = j' + kFin := by
    apply Fin.ext
    change ((j + kFin).1 + 1) % L = (j'.1 + kFin.1) % L
    rw [Fin.val_add]
    dsimp [j', kFin]
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp only [add_right_comm]
  rw [hj'_shift, regularPolygon_vertex_add_half h hh hL heven j,
    regularPolygon_vertex_add_half h hh hL heven j']
  have hnorm_eq : ‖-P.vertex j' - -P.vertex j‖ = ‖P.vertex j' - P.vertex j‖ := by
    rw [show -P.vertex j' - -P.vertex j = -(P.vertex j' - P.vertex j) by abel, norm_neg]
  rw [hnorm_eq, RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hinner : ⟪evenDir p m.1 - evenDir p ℓ.1, (1 - s) • (-P.vertex j) + s • (-P.vertex j')⟫_ℝ =
      -⟪evenDir p m.1 - evenDir p ℓ.1, (1 - s) • P.vertex j + s • P.vertex j'⟫_ℝ := by
    rw [show (1 - s) • (-P.vertex j) + s • (-P.vertex j') =
        -((1 - s) • P.vertex j + s • P.vertex j') by module,
      inner_neg_right]
  rw [hinner, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, map_neg]
  dsimp only [P, j']
  ring

/-- Whenever `L` is even, `regMassMatrix h hh L hL κ p` is symmetric (`Aᵀ = A`). -/
theorem isSymm_regMassMatrix_of_even (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L)
    (heven : Even L) (κ : ℝ) (p : ℕ) : (regMassMatrix h hh L hL κ p).IsSymm := by
  ext m ℓ
  have hH := (isHermitian_cyclicMassMatrix (regularPolygon h hh L hL) κ p).eq
  rw [← regMassMatrix_def] at hH
  have hconj := congrFun (congrFun hH ℓ) m
  rw [Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.conj_eq_iff_im.mpr (regMassMatrix_im_eq_zero_of_even h hh hL heven κ m ℓ)] at hconj
  simpa [Matrix.transpose_apply] using hconj.symm

private def reflectX (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, -x.ofLp 1]

private lemma reflectX_polarVec (r t : ℝ) : reflectX (polarVec r t) = polarVec r (-t) := by
  ext i; fin_cases i <;> simp [reflectX, polarVec_def]

private lemma reflectX_linear_comb (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    reflectX (a • x + b • y) = a • reflectX x + b • reflectX y := by
  ext i; fin_cases i
  · simp [reflectX]
  · simp [reflectX]; ring

private lemma reflectX_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    reflectX (x - y) = reflectX x - reflectX y := by
  ext i; fin_cases i
  · simp [reflectX]
  · simp [reflectX]; ring

private lemma norm_reflectX (x : EuclideanSpace ℝ (Fin 2)) : ‖reflectX x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, reflectX]

private lemma reflectX_inner_reflectX (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪reflectX x, reflectX y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, reflectX]

private lemma regularPolygon_vertex_neg (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L) (u : Fin L) :
    (regularPolygon h hh L hL).vertex (-u) = reflectX ((regularPolygon h hh L hL).vertex u) := by
  have hL0 : 0 < L := by omega
  have : NeZero L := ⟨hL0.ne'⟩
  rw [CyclicPolygon.vertex_apply, CyclicPolygon.vertex_apply, regularPolygon_h, reflectX_polarVec]
  by_cases hu : u = 0
  · subst hu; simp
  · have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero (fun h0 ↦ hu (Fin.ext h0))
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
    have hval : (-u).1 = L - u.1 :=
      (Fin.val_neg' u).trans (Nat.mod_eq_of_lt (by omega))
    have hang : (regularPolygon h hh L hL).θ (-u) =
        2 * Real.pi - (regularPolygon h hh L hL).θ u := by
      simp only [regularPolygon_θ, hval, Nat.cast_sub u.isLt.le]
      field_simp [hLne]
    rw [hang]
    ext i; fin_cases i
    · simp [polarVec_def, Real.cos_two_pi_sub]
    · simp [polarVec_def, Real.sin_two_pi_sub]

private lemma evenDir_neg_fin {p : ℕ} [NeZero p] (j : Fin p) :
    evenDir p (-j).1 = reflectX (evenDir p j.1) := by
  rw [evenDir_def, evenDir_def, reflectX_polarVec]
  by_cases hj : j = 0
  · subst hj; simp
  · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 ↦ hj (Fin.ext h0))
    have hp0 : 0 < p := NeZero.pos p
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
    have hval : (-j).1 = p - j.1 :=
      (Fin.val_neg' j).trans (Nat.mod_eq_of_lt (by omega))
    have hsub : (((p - j.1 : ℕ) : ℤ) : ℝ) = (p : ℝ) - ((j.1 : ℤ) : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_sub j.isLt.le, Int.cast_natCast]
    have hang : dirAngle p ((-j).1 : ℤ) = 2 * Real.pi - dirAngle p (j.1 : ℤ) := by
      simp only [dirAngle_def, hval, hsub]
      field_simp [hpne]
    rw [hang]
    ext i; fin_cases i
    · simp [polarVec_def, Real.cos_two_pi_sub]
    · simp [polarVec_def, Real.sin_two_pi_sub]

/-- For every regular `L`-gon (`3 ≤ L`), the first row of `regMassMatrix h hh L hL κ p` is
palindromic (`M_{0, j} = M_{0, -j}`) by x-axis reflection symmetry. -/
theorem regMassMatrix_row_zero_symm (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L) (κ : ℝ)
    {p : ℕ} [NeZero p] (j : Fin p) :
    regMassMatrix h hh L hL κ p 0 j = regMassMatrix h hh L hL κ p 0 (-j) := by
  have hL0 : 0 < L := by omega
  have : NeZero L := ⟨hL0.ne'⟩
  let P := regularPolygon h hh L hL
  let step : Fin L := ⟨1, by omega⟩
  let f : Fin L → Fin L := fun u ↦ -(u + step)
  let e : Fin L ≃ Fin L :=
    { toFun := f
      invFun := f
      left_inv := fun u ↦ by dsimp [f]; abel
      right_inv := fun v ↦ by dsimp [f]; abel }
  rw [regMassMatrix_eq_segment_sum h hh hL κ 0 j, regMassMatrix_eq_segment_sum h hh hL κ 0 (-j)]
  refine Fintype.sum_equiv e _ _ fun u ↦ ?_
  have he_next : (⟨((e u).1 + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = -u := by
    have h1 : (⟨((e u).1 + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = e u + step := Fin.ext rfl
    rw [h1]; dsimp [e, f]; abel
  let u' : Fin L := ⟨(u.1 + 1) % L, Nat.mod_lt _ hL0⟩
  have he_eq : e u = -u' := by
    have h1 : u' = u + step := Fin.ext rfl
    dsimp [e, f]; rw [← h1]
  rw [he_next, he_eq, regularPolygon_vertex_neg h hh hL u, regularPolygon_vertex_neg h hh hL u']
  have hnorm_eq : ‖reflectX (P.vertex u) - reflectX (P.vertex u')‖ =
      ‖P.vertex u' - P.vertex u‖ := by
    rw [← reflectX_sub, norm_reflectX, norm_sub_rev]
  change (∫ s in (0 : ℝ)..1,
      Complex.exp (Complex.I * (κ : ℂ) * ((⟪evenDir p (0 : Fin p).1 - evenDir p j.1,
        (1 - s) • P.vertex u + s • P.vertex u'⟫_ℝ : ℝ) : ℂ)) *
        (‖P.vertex u' - P.vertex u‖ : ℂ)) =
    ∫ s in (0 : ℝ)..1,
      Complex.exp (Complex.I * (κ : ℂ) * ((⟪evenDir p (0 : Fin p).1 - evenDir p (-j).1,
        (1 - s) • reflectX (P.vertex u') + s • reflectX (P.vertex u)⟫_ℝ : ℝ) : ℂ)) *
        (‖reflectX (P.vertex u) - reflectX (P.vertex u')‖ : ℂ)
  rw [hnorm_eq]
  have hsub_int := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦
      Complex.exp (Complex.I * (κ : ℂ) * ((⟪evenDir p (0 : Fin p).1 - evenDir p j.1,
        (1 - s) • P.vertex u + s • P.vertex u'⟫_ℝ : ℝ) : ℂ)) *
        (‖P.vertex u' - P.vertex u‖ : ℂ)) 1 (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub_int
  rw [← hsub_int]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hd0 : reflectX (evenDir p (0 : Fin p).1) = evenDir p (0 : Fin p).1 := by
    rw [← evenDir_neg_fin 0, neg_zero]
  have hleft : reflectX (evenDir p (0 : Fin p).1 - evenDir p j.1) =
      evenDir p (0 : Fin p).1 - evenDir p (-j).1 := by
    rw [reflectX_sub, hd0, evenDir_neg_fin j]
  have hinner : ⟪evenDir p (0 : Fin p).1 - evenDir p (-j).1,
      (1 - s) • reflectX (P.vertex u') + s • reflectX (P.vertex u)⟫_ℝ =
      ⟪evenDir p (0 : Fin p).1 - evenDir p j.1,
        (1 - (1 - s)) • P.vertex u + (1 - s) • P.vertex u'⟫_ℝ := by
    calc ⟪evenDir p (0 : Fin p).1 - evenDir p (-j).1,
            (1 - s) • reflectX (P.vertex u') + s • reflectX (P.vertex u)⟫_ℝ
        = ⟪reflectX (evenDir p (0 : Fin p).1 - evenDir p j.1),
            reflectX ((1 - (1 - s)) • P.vertex u + (1 - s) • P.vertex u')⟫_ℝ := by
          congr 1
          · exact hleft.symm
          · rw [reflectX_linear_comb, sub_sub_cancel]; abel
      _ = ⟪evenDir p (0 : Fin p).1 - evenDir p j.1,
            (1 - (1 - s)) • P.vertex u + (1 - s) • P.vertex u'⟫_ℝ :=
          reflectX_inner_reflectX _ _
  rw [hinner]

/-- For every regular `L`-gon (`3 ≤ L`), `firstRowCirculant (regMassMatrix h hh L hL κ p)` is
always complex-symmetric (`Cᵀ = C`). -/
theorem isSymm_firstRowCirculant_regMassMatrix (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L)
    (κ : ℝ) (p : ℕ) : (firstRowCirculant (regMassMatrix h hh L hL κ p)).IsSymm := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext i; exact i.elim0
  · have : NeZero p := ⟨hp.ne'⟩
    ext m ℓ
    rw [Matrix.transpose_apply, firstRowCirculant_apply, firstRowCirculant_apply,
      ← neg_sub ℓ m, ← regMassMatrix_row_zero_symm h hh hL κ (ℓ - m)]

/-- Erratum resolution to Section 4.2 (line 842): whenever `L` is even,
`firstRowCirculant (regMassMatrix h hh L hL κ p)` is real symmetric and hence Hermitian. -/
theorem isHermitian_firstRowCirculant_regMassMatrix_of_even (h : ℝ) (hh : 0 < h) {L : ℕ}
    (hL : 3 ≤ L) (heven : Even L) (κ : ℝ) (p : ℕ) :
    (firstRowCirculant (regMassMatrix h hh L hL κ p)).IsHermitian := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext i; exact i.elim0
  · have : NeZero p := ⟨hp.ne'⟩
    ext m ℓ
    rw [Matrix.conjTranspose_apply, firstRowCirculant_apply, firstRowCirculant_apply,
      RCLike.star_def,
      Complex.conj_eq_iff_im.mpr (regMassMatrix_im_eq_zero_of_even h hh hL heven κ 0 (m - ℓ)),
      ← neg_sub ℓ m, ← regMassMatrix_row_zero_symm h hh hL κ (ℓ - m)]

private lemma integral_sin_affine (a b : ℝ) (ha : a ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.sin (a * s + b) = (Real.cos b - Real.cos (a + b)) / a := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ -Real.cos (a * u + b) / a) (Real.sin (a * s + b)) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u + b) (a * 1) s :=
      ((hasDerivAt_id' s).const_mul a).add_const b
    have h1 := ((Real.hasDerivAt_cos (a * s + b)).comp s hlin).neg
    exact (h1.div_const a).congr_deriv (by field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.sin (a * s + b)).intervalIntegrable 0 1)]
  ring_nf

/-- Explicit odd-`L` counterexample (`L = 3`, `p = 4`, `h = 1`, `κ = π`): for the equilateral
triangle, `firstRowCirculant (regMassMatrix 1 zero_lt_one 3 (by decide) Real.pi 4)` is not
Hermitian (`(M_{0,1}).im = 2 √3 / π ≠ 0`). -/
theorem firstRowCirculant_regMassMatrix_three_four_not_isHermitian :
    ¬ (firstRowCirculant (regMassMatrix 1 zero_lt_one 3 (by decide) Real.pi 4)).IsHermitian := by
  intro hH
  have him : (regMassMatrix 1 zero_lt_one 3 (by decide) Real.pi 4 0 1).im = 0 := by
    have heq := congrFun (congrFun hH.eq 0) 1
    rw [Matrix.conjTranspose_apply, RCLike.star_def, firstRowCirculant_apply,
      firstRowCirculant_apply, sub_zero, zero_sub,
      ← regMassMatrix_row_zero_symm 1 zero_lt_one (by decide) Real.pi 1] at heq
    exact Complex.conj_eq_iff_im.mp heq
  let P := regularPolygon 1 zero_lt_one 3 (by decide)
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hsin_2pi3 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcos_4pi3 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hsin_4pi3 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have hv0 : P.vertex 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [P, polarVec_def]
  have hv1 : P.vertex 1 = WithLp.toLp 2 ![-1 / 2, √3 / 2] := by
    have h1 : P.θ 1 = 2 * Real.pi / 3 := by simp [P]
    rw [CyclicPolygon.vertex_apply, h1, regularPolygon_h]
    ext i; fin_cases i <;> simp [polarVec_def, hcos_2pi3, hsin_2pi3]
  have hv2 : P.vertex 2 = WithLp.toLp 2 ![-1 / 2, -(√3 / 2)] := by
    have h2 : P.θ 2 = 4 * Real.pi / 3 := by simp [P]; ring
    rw [CyclicPolygon.vertex_apply, h2, regularPolygon_h]
    ext i; fin_cases i <;> simp [polarVec_def, hcos_4pi3, hsin_4pi3]
  have hlen0 : ‖P.vertex 1 - P.vertex 0‖ = √3 := by
    rw [hv1, hv0, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    calc (-1 / 2 - 1 : ℝ) ^ 2 + (√3 / 2 - 0) ^ 2 = 9 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 3 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hlen1 : ‖P.vertex 2 - P.vertex 1‖ = √3 := by
    rw [hv2, hv1, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    calc (-1 / 2 - (-1 / 2 : ℝ)) ^ 2 + (-(√3 / 2) - √3 / 2) ^ 2 = (√3) ^ 2 := by ring
      _ = 3 := Real.sq_sqrt (by norm_num)
  have hlen2 : ‖P.vertex 0 - P.vertex 2‖ = √3 := by
    rw [hv0, hv2, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    calc (1 - (-1 / 2 : ℝ)) ^ 2 + (0 - -(√3 / 2)) ^ 2 = 9 / 4 + (√3) ^ 2 / 4 := by ring
      _ = 3 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hd01 : evenDir 4 (0 : Fin 4).1 - evenDir 4 (1 : Fin 4).1 = WithLp.toLp 2 ![1, -1] := by
    have ha0 : dirAngle 4 ((0 : Fin 4).1 : ℤ) = 0 := by simp [dirAngle_def]
    have ha1 : dirAngle 4 ((1 : Fin 4).1 : ℤ) = Real.pi / 2 := by
      simp [dirAngle_def]; ring
    rw [evenDir_def, evenDir_def, ha0, ha1]
    ext i; fin_cases i <;> simp [polarVec_def]
  have him_eq : (regMassMatrix 1 zero_lt_one 3 (by decide) Real.pi 4 0 1).im =
      ∑ j : Fin 3, ∫ s in (0 : ℝ)..1,
        Real.sin (Real.pi * ⟪evenDir 4 (0 : Fin 4).1 - evenDir 4 (1 : Fin 4).1,
          (1 - s) • P.vertex j + s • P.vertex ⟨(j.1 + 1) % 3, by omega⟩⟫_ℝ) *
          ‖P.vertex ⟨(j.1 + 1) % 3, by omega⟩ - P.vertex j‖ := by
    rw [regMassMatrix_eq_segment_sum 1 zero_lt_one (by decide) Real.pi 0 1,
      ← Complex.imCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint : IntervalIntegrable (fun s : ℝ ↦
        Complex.exp (Complex.I * (Real.pi : ℂ) *
          ((⟪evenDir 4 (0 : Fin 4).1 - evenDir 4 (1 : Fin 4).1,
            (1 - s) • P.vertex j + s • P.vertex ⟨(j.1 + 1) % 3, by omega⟩⟫_ℝ : ℝ) : ℂ)) *
          (‖P.vertex ⟨(j.1 + 1) % 3, by omega⟩ - P.vertex j‖ : ℂ)) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      fun_prop
    rw [← Complex.imCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Complex.I * (Real.pi : ℂ) *
        ((⟪evenDir 4 (0 : Fin 4).1 - evenDir 4 (1 : Fin 4).1,
            (1 - s) • P.vertex j + s • P.vertex ⟨(j.1 + 1) % 3, by omega⟩⟫_ℝ : ℝ) : ℂ) =
        ((Real.pi * ⟪evenDir 4 (0 : Fin 4).1 - evenDir 4 (1 : Fin 4).1,
            (1 - s) • P.vertex j + s • P.vertex ⟨(j.1 + 1) % 3, by omega⟩⟫_ℝ : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
    rw [hexp, Complex.imCLM_apply, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [him_eq, Fin.sum_univ_three] at him
  change (∫ s in (0 : ℝ)..1, Real.sin (Real.pi * ⟪evenDir 4 (0 : Fin 4).1 -
          evenDir 4 (1 : Fin 4).1, (1 - s) • P.vertex 0 + s • P.vertex 1⟫_ℝ) *
        ‖P.vertex 1 - P.vertex 0‖) +
      (∫ s in (0 : ℝ)..1, Real.sin (Real.pi * ⟪evenDir 4 (0 : Fin 4).1 -
          evenDir 4 (1 : Fin 4).1, (1 - s) • P.vertex 1 + s • P.vertex 2⟫_ℝ) *
        ‖P.vertex 2 - P.vertex 1‖) +
      (∫ s in (0 : ℝ)..1, Real.sin (Real.pi * ⟪evenDir 4 (0 : Fin 4).1 -
          evenDir 4 (1 : Fin 4).1, (1 - s) • P.vertex 2 + s • P.vertex 0⟫_ℝ) *
        ‖P.vertex 0 - P.vertex 2‖) = 0 at him
  rw [hlen0, hlen1, hlen2, hd01, hv0, hv1, hv2] at him
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, intervalIntegral.integral_mul_const] at him
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt3 : √3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3p_add_ne : 3 + √3 ≠ 0 := by positivity
  have h3m_sub_ne : 3 - √3 ≠ 0 := by linarith
  have h3p_neg : -(Real.pi * ((3 + √3) / 2)) ≠ 0 := by nlinarith [Real.pi_pos]
  have h3m_pos : Real.pi * ((3 - √3) / 2) ≠ 0 := by nlinarith [Real.pi_pos]
  have hs_pos : Real.pi * √3 ≠ 0 := (mul_pos Real.pi_pos hsqrt3_pos).ne'
  let S := Real.sin (Real.pi * (√3 / 2))
  have hi0 : ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * (((1 - s) * 1 + s * (-1 / 2)) * 1 +
      ((1 - s) * 0 + s * (√3 / 2)) * -1)) =
      2 * (1 - S) / (Real.pi * (3 + √3)) := by
    have hcongr : (fun s : ℝ ↦ Real.sin (Real.pi * (((1 - s) * 1 + s * (-1 / 2)) * 1 +
        ((1 - s) * 0 + s * (√3 / 2)) * -1))) =
        fun s : ℝ ↦ Real.sin (-(Real.pi * ((3 + √3) / 2)) * s + Real.pi) := by
      ext s; congr 1; ring
    rw [hcongr, integral_sin_affine _ _ h3p_neg,
      show -(Real.pi * ((3 + √3) / 2)) + Real.pi = -(Real.pi * (√3 / 2) + Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi, Real.cos_add_pi_div_two]
    dsimp [S]
    field_simp [Real.pi_ne_zero, h3p_add_ne]
    ring
  have hi1 : ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * (((1 - s) * (-1 / 2) + s * (-1 / 2)) * 1 +
      ((1 - s) * (√3 / 2) + s * (-(√3 / 2))) * -1)) =
      -(2 * S) / (Real.pi * √3) := by
    have hcongr : (fun s : ℝ ↦ Real.sin (Real.pi * (((1 - s) * (-1 / 2) + s * (-1 / 2)) * 1 +
        ((1 - s) * (√3 / 2) + s * (-(√3 / 2))) * -1))) =
        fun s : ℝ ↦ Real.sin ((Real.pi * √3) * s + (-(Real.pi * (√3 / 2) + Real.pi / 2))) := by
      ext s; congr 1; ring
    rw [hcongr, integral_sin_affine _ _ hs_pos,
      show Real.pi * √3 + -(Real.pi * (√3 / 2) + Real.pi / 2) =
        -(Real.pi / 2 - Real.pi * (√3 / 2)) by ring,
      Real.cos_neg, Real.cos_neg, Real.cos_add_pi_div_two, Real.cos_pi_div_two_sub]
    dsimp [S]; ring
  have hi2 : ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * (((1 - s) * (-1 / 2) + s * 1) * 1 +
      ((1 - s) * (-(√3 / 2)) + s * 0) * -1)) =
      2 * (1 + S) / (Real.pi * (3 - √3)) := by
    have hcongr : (fun s : ℝ ↦ Real.sin (Real.pi * (((1 - s) * (-1 / 2) + s * 1) * 1 +
        ((1 - s) * (-(√3 / 2)) + s * 0) * -1))) =
        fun s : ℝ ↦ Real.sin ((Real.pi * ((3 - √3) / 2)) * s +
          (-(Real.pi / 2 - Real.pi * (√3 / 2)))) := by
      ext s; congr 1; ring
    rw [hcongr, integral_sin_affine _ _ h3m_pos,
      show Real.pi * ((3 - √3) / 2) + -(Real.pi / 2 - Real.pi * (√3 / 2)) = Real.pi by ring,
      Real.cos_neg, Real.cos_pi_div_two_sub, Real.cos_pi]
    dsimp [S]
    field_simp [Real.pi_ne_zero, h3m_sub_ne]
    ring
  rw [hi0, hi1, hi2] at him
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum_val : (2 * (1 - S) / (Real.pi * (3 + √3)) * √3 +
      -(2 * S) / (Real.pi * √3) * √3 +
      2 * (1 + S) / (Real.pi * (3 - √3)) * √3) * (6 * Real.pi) = 12 * √3 := by
    field_simp [Real.pi_ne_zero, hsqrt3_pos.ne', h3p_add_ne, h3m_sub_ne]
    ring_nf
    rw [show √3 ^ 3 = √3 ^ 2 * √3 by ring, hsq3]
    ring
  have h0 := congrArg (· * (6 * Real.pi)) him
  rw [zero_mul, hsum_val] at h0
  have hpos : (0 : ℝ) < 12 * √3 := by positivity
  linarith

end FrobeniusSection

end Papers.arxiv_2509_14500
