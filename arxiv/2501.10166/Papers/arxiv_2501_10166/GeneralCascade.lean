module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya Majumdar, Bojko N. Bakalov, Dror
   Baron, Yuan Liu, "Implementing Finite Impulse Response Filters on Quantum Computers",
   arXiv:2501.10166 (v1), https://arxiv.org/abs/2501.10166v1, DOI:
   https://doi.org/10.1109/ICASSP49660.2025.10887919. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2501_10166.SingleFilter
public import Papers.arxiv_2501_10166.BlockDilation

/-!
# General $(d_1, d_2)$-Tap Quantum FIR Filter Cascading

Formalizes the general $(d_1, d_2)$-tap FIR cascade (`FIR_on_QC.tex:372–375`) of
*Implementing Finite Impulse Response Filters on Quantum Computers* (`arXiv:2501.10166v1`) under
standard Lean axioms: repaired $\mathcal{U}_1, \mathcal{U}_2$, discrete convolution, $(2, 2)$
specialization, literal-prose erratum disproofs for $(2, 3)$ and $(3, 2)$, unscaled contraction
obstruction, Halmos block-encoding and `IsUnitaryBlockEncoding` bridge, `ancillaLiftVec` input
bridge, quantum output expectation, and an asymmetric $(2, 3)$ non-vacuity witness.

## Main declarations

- `Papers.arxiv_2501_10166.generalCascadeMatrixU1` and
  `Papers.arxiv_2501_10166.generalCascadeRow2`: repaired $(d_1, d_2)$-tap filter matrices
  $\mathcal{U}_1 \in M_N(\mathbb{C})$ and row $d - 1$ of $\mathcal{U}_2$.
- `Papers.arxiv_2501_10166.convolvedFirCoeffs`,
  `Papers.arxiv_2501_10166.classicalFirOutput_convolvedFirCoeffs`,
  `Papers.arxiv_2501_10166.generalCascade_conv_match`, and
  `Papers.arxiv_2501_10166.generalCascade_two_tap_convolvedFirCoeffs`: discrete FIR convolution
  identity, matrix-product match, and $(2, 2)$ specialization.
- `Papers.arxiv_2501_10166.literalGeneralCascadeRow1`,
  `Papers.arxiv_2501_10166.literalGeneralCascadeU1`,
  `Papers.arxiv_2501_10166.literalGeneralCascade_misses_latest_tap_erratum`, and
  `Papers.arxiv_2501_10166.literalGeneralCascade_3_2_index_mismatch_erratum`: source-erratum
  disproofs for $(2, 3)$ and $(3, 2)$.
- `Papers.arxiv_2501_10166.generalCascadeU1_mulVec_norm_sq_le`,
  `Papers.arxiv_2501_10166.generalCascadeU1_conjTranspose_mulVec_norm_sq_le`,
  `Papers.arxiv_2501_10166.rescaledGeneralCascadeU1_posSemidef`,
  `Papers.arxiv_2501_10166.rescaledGeneralCascadeBlockU1_mem_unitaryGroup`,
  `Papers.arxiv_2501_10166.rescaledGeneralCascadeBlockU1_isUnitaryBlockEncoding`,
  `Papers.arxiv_2501_10166.generalCascadeMatrixU1_not_contraction`, and
  `Papers.arxiv_2501_10166.not_isUnitaryBlockEncoding_generalCascadeMatrixU1`: $\ell^2$
  contraction bound, unitary asymmetric Halmos block-encoding for $\gamma \ge \sqrt{d_1}$,
  `QuantumInformation.IsUnitaryBlockEncoding` bridge, and unscaled contraction obstruction.
- `Papers.arxiv_2501_10166.exists_generalCascadeUnitary2`,
  `Papers.arxiv_2501_10166.generalCascadePauliZ_kronecker_eq`, and
  `Papers.arxiv_2501_10166.generalCascadeBlockU2_mem_unitaryGroup`: existence of unitary
  $\mathcal{U}_2 \in U(2^m)$ and block-diagonal $Z \otimes \mathcal{U}_2 \in U(2^{m+1})$.
- `Papers.arxiv_2501_10166.generalCascadeInputState`,
  `Papers.arxiv_2501_10166.generalCascadeInputState_eq_ancillaLiftVec`,
  `Papers.arxiv_2501_10166.isNormalizedState_generalCascadeInputState`,
  `Papers.arxiv_2501_10166.isNormalizedState_generalCascadeInputState_iff`,
  `Papers.arxiv_2501_10166.generalCascadeOutputState`,
  `Papers.arxiv_2501_10166.isNormalizedState_generalCascadeOutputState`,
  `Papers.arxiv_2501_10166.generalCascadeOutputState_tap_entry`,
  `Papers.arxiv_2501_10166.generalCascade_measurementExpectation`, and
  `Papers.arxiv_2501_10166.generalCascade_nonvacuity_witness`: normalized cascaded states,
  `ancillaLiftVec` bridge, exact $(d - 1)$-th tap output amplitude, $\Pi_{d-1}$-measurement
  expectation, and asymmetric $(2, 3)$ non-vacuity witness.

## Source correspondence

- `FIR_on_QC.tex` (`arXiv:2501.10166v1`):
  - General $(d_1, d_2)$-tap cascade prose (lines 372–375):
    `generalCascadeMatrixU1`, `generalCascadeRow2`, `convolvedFirCoeffs`,
    `classicalFirOutput_convolvedFirCoeffs`, `generalCascade_conv_match`,
    `rescaledGeneralCascadeBlockU1_mem_unitaryGroup`,
    `rescaledGeneralCascadeBlockU1_isUnitaryBlockEncoding`, `exists_generalCascadeUnitary2`,
    `generalCascadeOutputState_tap_entry`, `generalCascade_measurementExpectation`.

## Formalization Notes

See `Papers/arxiv_2501_10166/README.md` (`## Formalization Notes`) for the indexing and
row-count discrepancy in `FIR_on_QC.tex:372–375`
(`literalGeneralCascade_misses_latest_tap_erratum`,
`literalGeneralCascade_3_2_index_mismatch_erratum`), together with the unscaled contraction
obstruction (`generalCascadeMatrixU1_not_contraction`,
`not_isUnitaryBlockEncoding_generalCascadeMatrixU1`) and the $\gamma \ge \sqrt{d_1}$
block-encoding rescaling.
-/

@[expose] public section

namespace Papers.arxiv_2501_10166

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Repaired $(d_1, d_2)$-Tap Cascade Matrices and Classical Convolution -/

/-- Repaired first-stage matrix $\mathcal{U}_1 \in M_N(\mathbb{C})$ for a $(d_1, d_2)$-tap
cascade: active rows $r \in [d_1 - 1, d_1 + d_2 - 1)$ place $p_1(r - c) / \|p_1\|_2$ for
$0 \le r - c < d_1$ and $0$ elsewhere. -/
noncomputable def generalCascadeMatrixU1 (p₁ : ℕ → ℂ) (d₁ d₂ N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let d := d₁ + d₂ - 1
  Matrix.of fun r c ↦
    if d₁ - 1 ≤ r.1 ∧ r.1 < d ∧ c.1 ≤ r.1 ∧ r.1 - c.1 < d₁ then
      p₁ (r.1 - c.1) / ((filterNorm p₁ d₁ : ℝ) : ℂ)
    else 0

/-- Active-window entry evaluation of `generalCascadeMatrixU1`. -/
@[simp]
lemma generalCascadeMatrixU1_apply_active (p₁ : ℕ → ℂ) {d₁ d₂ N : ℕ} {r c : Fin N}
    (h1 : d₁ - 1 ≤ r.1) (h2 : r.1 < d₁ + d₂ - 1) (h3 : c.1 ≤ r.1) (h4 : r.1 - c.1 < d₁) :
    generalCascadeMatrixU1 p₁ d₁ d₂ N r c = p₁ (r.1 - c.1) / ((filterNorm p₁ d₁ : ℝ) : ℂ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2, h3, h4⟩ h

/-- Vanishing of `generalCascadeMatrixU1` outside its active support. -/
lemma generalCascadeMatrixU1_apply_eq_zero (p₁ : ℕ → ℂ) {d₁ d₂ N : ℕ} {r c : Fin N}
    (h : ¬ (d₁ - 1 ≤ r.1 ∧ r.1 < d₁ + d₂ - 1 ∧ c.1 ≤ r.1 ∧ r.1 - c.1 < d₁)) :
    generalCascadeMatrixU1 p₁ d₁ d₂ N r c = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- Second-stage row (`FIR_on_QC.tex:374–375`): row $d - 1$ places
$p_2(d - 1 - r) / \|p_2\|_2$ in columns $r \in [d_1 - 1, d)$. -/
noncomputable def generalCascadeRow2 (p₂ : ℕ → ℂ) (d₁ d₂ : ℕ) (r : ℕ) : ℂ :=
  let d := d₁ + d₂ - 1
  if d₁ - 1 ≤ r ∧ r < d then p₂ (d - 1 - r) / ((filterNorm p₂ d₂ : ℝ) : ℂ) else 0

/-- Active-column evaluation of `generalCascadeRow2`. -/
@[simp]
lemma generalCascadeRow2_apply_active (p₂ : ℕ → ℂ) {d₁ d₂ r : ℕ}
    (h1 : d₁ - 1 ≤ r) (h2 : r < d₁ + d₂ - 1) :
    generalCascadeRow2 p₂ d₁ d₂ r = p₂ (d₁ + d₂ - 1 - 1 - r) / ((filterNorm p₂ d₂ : ℝ) : ℂ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h

/-- Vanishing of `generalCascadeRow2` outside `[d₁ - 1, d₁ + d₂ - 1)`. -/
lemma generalCascadeRow2_apply_eq_zero (p₂ : ℕ → ℂ) {d₁ d₂ r : ℕ}
    (h : ¬ (d₁ - 1 ≤ r ∧ r < d₁ + d₂ - 1)) :
    generalCascadeRow2 p₂ d₁ d₂ r = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- Discrete convolution $(p_2 * p_1)[k] = \sum_{j=0}^{d_2-1} p_2(j) \tilde{p}_1(k - j)$. -/
def convolvedFirCoeffs (p₁ p₂ : ℕ → ℂ) (d₁ d₂ k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range d₂, p₂ j * if j ≤ k ∧ k - j < d₁ then p₁ (k - j) else 0

/-- Definitional unfolding of `convolvedFirCoeffs`. -/
lemma convolvedFirCoeffs_def (p₁ p₂ : ℕ → ℂ) (d₁ d₂ k : ℕ) :
    convolvedFirCoeffs p₁ p₂ d₁ d₂ k =
      ∑ j ∈ Finset.range d₂, p₂ j * if j ≤ k ∧ k - j < d₁ then p₁ (k - j) else 0 :=
  rfl

/-- Classical $(d_1, d_2)$-tap cascade identity: evaluating `convolvedFirCoeffs` equals
$\sum_{j=0}^{d_2-1} p_2(j) y_1[n - j]$ for all $d_1, d_2 \ge 1$ and causal time
$n \ge d_1 + d_2 - 2$, with every tap offset causal ($k \le n$). -/
theorem classicalFirOutput_convolvedFirCoeffs (p₁ p₂ x : ℕ → ℂ) {d₁ d₂ n : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hn : d₁ + d₂ - 2 ≤ n) :
    (∀ k < d₁ + d₂ - 1, k ≤ n) ∧
      classicalFirOutput (convolvedFirCoeffs p₁ p₂ d₁ d₂) x (d₁ + d₂ - 1) n =
        ∑ j ∈ Finset.range d₂, p₂ j * classicalFirOutput p₁ x d₁ (n - j) := by
  refine ⟨fun k hk ↦ by omega, ?_⟩
  have hd₁_pos : 0 < d₁ := hd₁
  have hd₂_pos : 0 < d₂ := hd₂
  simp only [classicalFirOutput_def, convolvedFirCoeffs_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show ∑ k ∈ Finset.range (d₁ + d₂ - 1),
      (p₂ j * if j ≤ k ∧ k - j < d₁ then p₁ (k - j) else 0) * x (n - k) =
      p₂ j * ∑ k ∈ Finset.range (d₁ + d₂ - 1),
        if j ≤ k ∧ k - j < d₁ then p₁ (k - j) * x (n - k) else 0 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring]
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not
    (Finset.range (d₁ + d₂ - 1)) (fun k ↦ j ≤ k ∧ k - j < d₁), add_comm,
    Finset.sum_eq_zero (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]), zero_add,
    Finset.mul_sum]
  refine Finset.sum_nbij' (fun k ↦ k - j) (fun i ↦ j + i)
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2.2)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_filter, Finset.mem_range]; omega)
    (fun k hk ↦ by have := (Finset.mem_filter.mp hk).2; omega) (fun _ _ ↦ by omega)
    fun k hk ↦ by
      have h := (Finset.mem_filter.mp hk).2
      rw [ite_eq_left_iff.mpr fun nh ↦ absurd h nh, show n - j - (k - j) = n - k by omega]

/-- Repaired $(d_1, d_2)$-tap matrix-product convolution identity (`FIR_on_QC.tex:372–375`)
whenever both filters are nontrivial, with nonzero denominator
`filterNorm p₁ d₁ * filterNorm p₂ d₂`. -/
theorem generalCascade_conv_match (p₁ p₂ : ℕ → ℂ) {d₁ d₂ N : ℕ}
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0) (hp₂ : ∃ j < d₂, p₂ j ≠ 0)
    (hN : d₁ + d₂ - 1 ≤ N) {c : ℕ} (hc : c < d₁ + d₂ - 1) :
    ((filterNorm p₁ d₁ * filterNorm p₂ d₂ : ℝ) : ℂ) ≠ 0 ∧
      ∑ r : Fin N,
        generalCascadeRow2 p₂ d₁ d₂ r.1 * generalCascadeMatrixU1 p₁ d₁ d₂ N r ⟨c, by omega⟩ =
        convolvedFirCoeffs p₁ p₂ d₁ d₂ (d₁ + d₂ - 2 - c) /
          ((filterNorm p₁ d₁ * filterNorm p₂ d₂ : ℝ) : ℂ) := by
  have hd₁ : 1 ≤ d₁ := by obtain ⟨i, hi, _⟩ := hp₁; omega
  have hd₂ : 1 ≤ d₂ := by obtain ⟨j, hj, _⟩ := hp₂; omega
  refine ⟨Complex.ofReal_ne_zero.mpr (mul_pos (filterNorm_pos hp₁) (filterNorm_pos hp₂)).ne', ?_⟩
  let d := d₁ + d₂ - 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin N ↦ d₁ - 1 ≤ r.1 ∧ r.1 < d), add_comm,
    Finset.sum_eq_zero (fun r hr ↦ by
      rw [generalCascadeRow2_apply_eq_zero p₂ (Finset.mem_filter.mp hr).2, zero_mul]),
    zero_add, convolvedFirCoeffs_def, Finset.sum_div]
  refine Finset.sum_nbij' (fun r : Fin N ↦ d - 1 - r.1)
    (fun k : ℕ ↦ (⟨d - 1 - k, by dsimp [d]; omega⟩ : Fin N))
    (fun r hr ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; dsimp [d]; omega))
    (fun k hk ↦ by rw [Finset.mem_range] at hk; simp; dsimp [d]; omega)
    (fun r hr ↦ by have := (Finset.mem_filter.mp hr).2; ext; dsimp [d]; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; dsimp [d]; omega) fun r hr ↦ ?_
  have h := (Finset.mem_filter.mp hr).2
  rw [generalCascadeRow2_apply_active p₂ h.1 h.2,
    show d₁ + d₂ - 1 - 1 - r.1 = d - 1 - r.1 from rfl]
  by_cases hcr : c ≤ r.1 ∧ r.1 - c < d₁
  · have hU1 := generalCascadeMatrixU1_apply_active p₁ (c := (⟨c, by omega⟩ : Fin N))
      h.1 h.2 hcr.1 hcr.2
    have hk : d - 1 - r.1 ≤ d₁ + d₂ - 2 - c ∧ d₁ + d₂ - 2 - c - (d - 1 - r.1) < d₁ := by
      dsimp [d]; omega
    rw [hU1, ite_eq_left_iff.mpr (fun nh ↦ absurd hk nh),
      show d₁ + d₂ - 2 - c - (d - 1 - r.1) = r.1 - c by dsimp [d]; omega]
    push_cast; ring
  · have hU1 := generalCascadeMatrixU1_apply_eq_zero p₁ (d₂ := d₂) (r := r)
      (c := (⟨c, by omega⟩ : Fin N)) fun h' ↦ hcr ⟨h'.2.2.1, h'.2.2.2⟩
    have hk : ¬ (d - 1 - r.1 ≤ d₁ + d₂ - 2 - c ∧ d₁ + d₂ - 2 - c - (d - 1 - r.1) < d₁) := by
      dsimp [d]; omega
    rw [hU1, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hk)]; simp

/-- $(2, 2)$-tap specialization of `convolvedFirCoeffs`: recovers the 3-tap cascaded coefficients
$p_2(0)p_1(0)$, $p_2(0)p_1(1) + p_2(1)p_1(0)$, and $p_2(1)p_1(1)$. -/
theorem generalCascade_two_tap_convolvedFirCoeffs (p₁ p₂ : ℕ → ℂ) :
    convolvedFirCoeffs p₁ p₂ 2 2 0 = p₂ 0 * p₁ 0 ∧
      convolvedFirCoeffs p₁ p₂ 2 2 1 = p₂ 0 * p₁ 1 + p₂ 1 * p₁ 0 ∧
      convolvedFirCoeffs p₁ p₂ 2 2 2 = p₂ 1 * p₁ 1 := by
  simp [convolvedFirCoeffs_def, Finset.sum_range_succ]

/-! ### Erratum Disproof of the Literal General-Cascade Prose (`FIR_on_QC.tex:372–375`) -/

/-- Row $d - 1$ as literally described in `FIR_on_QC.tex:373–374`: zeros in columns $< d_1 - 1$
and normalized $p_1$ in columns $[d_1 - 1, 2 d_1 - 1)$. -/
noncomputable def literalGeneralCascadeRow1 (p₁ : ℕ → ℂ) (d₁ N : ℕ) (c : Fin N) : ℂ :=
  if d₁ - 1 ≤ c.1 ∧ c.1 < (d₁ - 1) + d₁ then
    p₁ ((d₁ - 1) + d₁ - 1 - c.1) / ((filterNorm p₁ d₁ : ℝ) : ℂ)
  else 0

/-- Literal $\mathcal{U}_1 \in M_N(\mathbb{C})$ from `FIR_on_QC.tex:373–374`, fixing the $d_1$
rows $r \in [d - d_1, d)$ by left-shifting row $d - 1$ by $d - 1 - r$. -/
noncomputable def literalGeneralCascadeU1 (p₁ : ℕ → ℂ) (d₁ d₂ N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let d := d₁ + d₂ - 1
  Matrix.of fun r c ↦
    if d - d₁ ≤ r.1 ∧ r.1 < d then
      let shift := d - 1 - r.1
      if h : c.1 + shift < N then literalGeneralCascadeRow1 p₁ d₁ N ⟨c.1 + shift, h⟩ else 0
    else 0

/-- Erratum witness for $(2, 3)$ ($d = 4$, $N = 8$, `FIR_on_QC.tex:373–374`): column $3$ of
`literalGeneralCascadeU1 p₁ 2 3 8` vanishes identically, so `(U₂ * U₁) 3 3 = 0` for every `U₂`,
missing $p_2(0) p_1(0) x[n]$. -/
theorem literalGeneralCascade_misses_latest_tap_erratum (p₁ p₂ : ℕ → ℂ)
    (hp₁ : p₁ 0 ≠ 0) (hp₂ : p₂ 0 ≠ 0) (U₂ : Matrix (Fin 8) (Fin 8) ℂ) :
    (U₂ * literalGeneralCascadeU1 p₁ 2 3 8) 3 3 = 0 ∧
      (U₂ * literalGeneralCascadeU1 p₁ 2 3 8) 3 3 ≠
        convolvedFirCoeffs p₁ p₂ 2 3 0 / ((filterNorm p₁ 2 * filterNorm p₂ 3 : ℝ) : ℂ) := by
  have hcol3 : ∀ r : Fin 8, literalGeneralCascadeU1 p₁ 2 3 8 r 3 = 0 := fun r ↦ by
    fin_cases r <;> simp [literalGeneralCascadeU1, literalGeneralCascadeRow1]
  have hz : (U₂ * literalGeneralCascadeU1 p₁ 2 3 8) 3 3 = 0 := by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ ↦ by rw [hcol3 r, mul_zero]
  refine ⟨hz, ?_⟩
  rw [hz, ne_comm, show convolvedFirCoeffs p₁ p₂ 2 3 0 = p₂ 0 * p₁ 0 by
    simp [convolvedFirCoeffs_def]]
  have hd1 : (filterNorm p₁ 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (filterNorm_pos ⟨0, by decide, hp₁⟩).ne'
  have hd2 : (filterNorm p₂ 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (filterNorm_pos ⟨0, by decide, hp₂⟩).ne'
  push_cast; exact div_ne_zero (mul_ne_zero hp₂ hp₁) (mul_ne_zero hd1 hd2)

/-- Erratum witness for $(3, 2)$ ($d = 4$, $N = 8$, `FIR_on_QC.tex:373–374`): literal row $3$
spills into column $4 \ge d$ while zeroing column $1$, and if `U₂ 3 1 = 0` then
`(U₂ * U₁) 3 0 = 0`, missing $p_2(1) p_1(2) x[n - 3]$. -/
theorem literalGeneralCascade_3_2_index_mismatch_erratum (p₁ p₂ : ℕ → ℂ)
    (hp₁0 : p₁ 0 ≠ 0) (hp₁2 : p₁ 2 ≠ 0) (hp₂1 : p₂ 1 ≠ 0)
    (U₂ : Matrix (Fin 8) (Fin 8) ℂ) (hU₂1 : U₂ 3 1 = 0) :
    literalGeneralCascadeRow1 p₁ 3 8 4 = p₁ 0 / ((filterNorm p₁ 3 : ℝ) : ℂ) ∧
      literalGeneralCascadeRow1 p₁ 3 8 4 ≠ 0 ∧ literalGeneralCascadeRow1 p₁ 3 8 1 = 0 ∧
      (U₂ * literalGeneralCascadeU1 p₁ 3 2 8) 3 0 = 0 ∧
      (U₂ * literalGeneralCascadeU1 p₁ 3 2 8) 3 0 ≠
        convolvedFirCoeffs p₁ p₂ 3 2 3 / ((filterNorm p₁ 3 * filterNorm p₂ 2 : ℝ) : ℂ) := by
  have hspill : literalGeneralCascadeRow1 p₁ 3 8 4 = p₁ 0 / ((filterNorm p₁ 3 : ℝ) : ℂ) := by
    simp [literalGeneralCascadeRow1]
  have hd1 : (filterNorm p₁ 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (filterNorm_pos ⟨0, by decide, hp₁0⟩).ne'
  have hcol0 : ∀ r : Fin 8, r ≠ 1 → literalGeneralCascadeU1 p₁ 3 2 8 r 0 = 0 := fun r hr ↦ by
    fin_cases r <;> simp_all [literalGeneralCascadeU1, literalGeneralCascadeRow1]
  have hz : (U₂ * literalGeneralCascadeU1 p₁ 3 2 8) 3 0 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun r _ ↦
      if hr : r = 1 then by subst hr; simp [hU₂1] else by rw [hcol0 r hr, mul_zero]
  refine ⟨hspill, hspill ▸ div_ne_zero hp₁0 hd1, by simp [literalGeneralCascadeRow1], hz, ?_⟩
  rw [hz, ne_comm, show convolvedFirCoeffs p₁ p₂ 3 2 3 = p₂ 1 * p₁ 2 by
    simp [convolvedFirCoeffs_def, Finset.sum_range_succ]]
  have hd2 : (filterNorm p₂ 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (filterNorm_pos ⟨1, by decide, hp₂1⟩).ne'
  push_cast; exact div_ne_zero (mul_ne_zero hp₂1 hp₁2) (mul_ne_zero hd1 hd2)

/-! ### $\ell^2$-Operator Bound and Asymmetric Halmos Dilation of $\mathcal{U}_1$ -/

private lemma sum_norm_div_filterNorm_sq {p : ℕ → ℂ} {d : ℕ} (hp : ∃ i < d, p i ≠ 0) :
    ∑ i ∈ Finset.range d, ‖p i / ((filterNorm p d : ℝ) : ℂ)‖ ^ 2 = 1 := by
  have hpos : 0 < filterNorm p d := filterNorm_pos hp
  have hsq : ∑ i ∈ Finset.range d, ‖p i‖ ^ 2 = filterNorm p d ^ 2 := by
    rw [filterNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [Finset.sum_congr rfl (fun i _ ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_pow]),
    ← Finset.sum_div, hsq, div_self (sq_pos_of_pos hpos).ne']

private lemma sum_tap_subset_le_one {p : ℕ → ℂ} {d : ℕ} (hp : ∃ i < d, p i ≠ 0)
    {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf_inj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) (hf_mem : ∀ a ∈ s, f a < d) :
    ∑ a ∈ s, ‖p (f a) / ((filterNorm p d : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
  classical
  calc ∑ a ∈ s, ‖p (f a) / ((filterNorm p d : ℝ) : ℂ)‖ ^ 2
      = ∑ k ∈ s.image f, ‖p k / ((filterNorm p d : ℝ) : ℂ)‖ ^ 2 :=
          (Finset.sum_image (f := fun k ↦ ‖p k / ((filterNorm p d : ℝ) : ℂ)‖ ^ 2) hf_inj).symm
    _ ≤ ∑ k ∈ Finset.range d, ‖p k / ((filterNorm p d : ℝ) : ℂ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun a ha ↦ Finset.mem_range.mpr (hf_mem a ha))
            fun _ _ _ ↦ sq_nonneg _
    _ = 1 := sum_norm_div_filterNorm_sq hp

private lemma card_fin_le_Ico_len {N : ℕ} (s : Finset (Fin N)) (a b : ℕ)
    (hs : ∀ x ∈ s, a ≤ x.1 ∧ x.1 < b) : s.card ≤ b - a :=
  (Finset.card_image_of_injOn fun _ _ _ _ h ↦ Fin.ext h).symm.trans_le
    ((Finset.card_le_card fun _ hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      exact Finset.mem_Ico.mpr (hs x hx)).trans_eq (Nat.card_Ico a b))

/-- Operator-norm bound: $\|\mathcal{U}_1 v\|_2^2 \le d_1 \|v\|_2^2$ for $v \in \mathbb{C}^N$. -/
theorem generalCascadeU1_mulVec_norm_sq_le {p₁ : ℕ → ℂ} {d₁ d₂ N : ℕ}
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0) (v : Fin N → ℂ) :
    ∑ r : Fin N, ‖((generalCascadeMatrixU1 p₁ d₁ d₂ N).mulVec v) r‖ ^ 2 ≤
      (d₁ : ℝ) * ∑ c : Fin N, ‖v c‖ ^ 2 := by
  let B := generalCascadeMatrixU1 p₁ d₁ d₂ N
  let S : Fin N → Finset (Fin N) := fun r ↦ Finset.univ.filter fun c : Fin N ↦
    d₁ - 1 ≤ r.1 ∧ r.1 < d₁ + d₂ - 1 ∧ c.1 ≤ r.1 ∧ r.1 - c.1 < d₁
  refine mulVec_norm_sq_le_of_row_l2_col_sparsity B S d₁
    (fun r c hc ↦ generalCascadeMatrixU1_apply_eq_zero p₁ fun h ↦
      hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩))
    (fun r ↦ ?_) (fun c ↦ ?_) v
  · rw [Finset.sum_congr rfl fun c hc ↦ by
      have h := (Finset.mem_filter.mp hc).2
      rw [show B r c = p₁ (r.1 - c.1) / ((filterNorm p₁ d₁ : ℝ) : ℂ) from
        generalCascadeMatrixU1_apply_active p₁ h.1 h.2.1 h.2.2.1 h.2.2.2]]
    exact sum_tap_subset_le_one hp₁ (S r) (fun c ↦ r.1 - c.1)
      (fun _ hc₁ _ hc₂ h ↦ by
        have := (Finset.mem_filter.mp hc₁).2.2.2.1
        have := (Finset.mem_filter.mp hc₂).2.2.2.1; ext; omega)
      (fun c hc ↦ (Finset.mem_filter.mp hc).2.2.2.2)
  · exact (card_fin_le_Ico_len (Finset.univ.filter fun r : Fin N ↦ c ∈ S r) c.1 (c.1 + d₁)
      fun r hr ↦ by
        have h := (Finset.mem_filter.mp ((Finset.mem_filter.mp hr).2)).2
        exact ⟨h.2.2.1, by omega⟩).trans_eq (by omega)

/-- Adjoint operator-norm bound: $\|\mathcal{U}_1^\dagger v\|_2^2 \le d_1 \|v\|_2^2$. -/
theorem generalCascadeU1_conjTranspose_mulVec_norm_sq_le {p₁ : ℕ → ℂ} {d₁ d₂ N : ℕ}
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0) (v : Fin N → ℂ) :
    ∑ r : Fin N, ‖(((generalCascadeMatrixU1 p₁ d₁ d₂ N)ᴴ).mulVec v) r‖ ^ 2 ≤
      (d₁ : ℝ) * ∑ c : Fin N, ‖v c‖ ^ 2 := by
  let B := generalCascadeMatrixU1 p₁ d₁ d₂ N
  let S : Fin N → Finset (Fin N) := fun c ↦ Finset.univ.filter fun r : Fin N ↦
    d₁ - 1 ≤ r.1 ∧ r.1 < d₁ + d₂ - 1 ∧ c.1 ≤ r.1 ∧ r.1 - c.1 < d₁
  refine mulVec_norm_sq_le_of_row_l2_col_sparsity (Bᴴ) S d₁ (fun c r hr ↦ by
    have hz : B r c = 0 := generalCascadeMatrixU1_apply_eq_zero p₁ fun h ↦
      hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
    simp [Matrix.conjTranspose_apply, hz]) (fun c ↦ ?_) (fun r ↦ ?_) v
  · rw [Finset.sum_congr rfl fun r hr ↦ by
      have h := (Finset.mem_filter.mp hr).2
      rw [Matrix.conjTranspose_apply, norm_star,
        show B r c = p₁ (r.1 - c.1) / ((filterNorm p₁ d₁ : ℝ) : ℂ) from
          generalCascadeMatrixU1_apply_active p₁ h.1 h.2.1 h.2.2.1 h.2.2.2]]
    exact sum_tap_subset_le_one hp₁ (S c) (fun r ↦ r.1 - c.1)
      (fun _ hr₁ _ hr₂ h ↦ by
        have := (Finset.mem_filter.mp hr₁).2.2.2.1
        have := (Finset.mem_filter.mp hr₂).2.2.2.1; ext; omega)
      (fun r hr ↦ (Finset.mem_filter.mp hr).2.2.2.2)
  · exact (card_fin_le_Ico_len (Finset.univ.filter fun c : Fin N ↦ r ∈ S c)
      (r.1 + 1 - d₁) (r.1 + 1) fun c hc ↦ by
        have h := (Finset.mem_filter.mp ((Finset.mem_filter.mp hc).2)).2
        exact ⟨by omega, by omega⟩).trans (by omega)

/-- For $\gamma \ge \sqrt{d_1}$, $A = \gamma^{-1} \mathcal{U}_1$ is a contraction. -/
theorem rescaledGeneralCascadeU1_posSemidef {p₁ : ℕ → ℂ} {d₁ d₂ N : ℕ} {γ : ℝ}
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0) (hγ : Real.sqrt d₁ ≤ γ) :
    let A : Matrix (Fin N) (Fin N) ℂ :=
      ((1 / γ : ℝ) : ℂ) • generalCascadeMatrixU1 p₁ d₁ d₂ N
    (1 - A * Aᴴ).PosSemidef ∧ (1 - Aᴴ * A).PosSemidef := by
  have hd₁_pos : 0 < d₁ := by obtain ⟨i, hi, _⟩ := hp₁; omega
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd₁_pos)) hγ
  have hKγ : (d₁ : ℝ) ≤ γ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hγ 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg d₁)] at hsq
  exact rescaled_contraction_of_mulVec_bounds (Nat.cast_nonneg d₁) hγ_pos hKγ
    (generalCascadeU1_mulVec_norm_sq_le hp₁)
    (generalCascadeU1_conjTranspose_mulVec_norm_sq_le hp₁)

/-- Unitary asymmetric Halmos block-encoding of $\gamma^{-1}\mathcal{U}_1$ in $U(2N)$. -/
theorem rescaledGeneralCascadeBlockU1_mem_unitaryGroup {p₁ : ℕ → ℂ} {d₁ d₂ N : ℕ} {γ : ℝ}
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0) (hγ : Real.sqrt d₁ ≤ γ) :
    asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • generalCascadeMatrixU1 p₁ d₁ d₂ N) ∈
      Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ :=
  have h := rescaledGeneralCascadeU1_posSemidef (d₂ := d₂) (N := N) hp₁ hγ
  asymmetricHalmosDilation_mem_unitaryGroup h.1 h.2

/-- Canonical $(\gamma, 0)$-unitary block-encoding of `generalCascadeMatrixU1 p₁ d₁ d₂ N`
for any $\gamma \ge \sqrt{d_1}$ when $p_1$ has a nonzero tap. -/
theorem rescaledGeneralCascadeBlockU1_isUnitaryBlockEncoding
    {p₁ : ℕ → ℂ} {d₁ d₂ N : ℕ} {γ : ℝ}
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0) (hγ : Real.sqrt d₁ ≤ γ) :
    QuantumInformation.IsUnitaryBlockEncoding
      ((asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) •
        generalCascadeMatrixU1 p₁ d₁ d₂ N)).reindex
        (sumEquivProdFinTwo (Fin N)) (sumEquivProdFinTwo (Fin N)))
      (0 : Fin 2) (generalCascadeMatrixU1 p₁ d₁ d₂ N) γ := by
  have hd₁_pos : 0 < d₁ := by obtain ⟨i, hi, _⟩ := hp₁; omega
  have hγ_pos : 0 < γ := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd₁_pos)) hγ
  have hKγ : (d₁ : ℝ) ≤ γ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hγ 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg d₁)] at hsq
  exact isUnitaryBlockEncoding_rescaled_of_mulVec_bounds (Nat.cast_nonneg d₁) hγ_pos hKγ
    (generalCascadeU1_mulVec_norm_sq_le hp₁)
    (generalCascadeU1_conjTranspose_mulVec_norm_sq_le hp₁)

/-- Unscaled contraction obstruction for the general $(d_1, d_2)$-tap cascade: whenever
$d_1, d_2 \ge 2$, $d_1 + d_2 - 1 \le N$, $p_1$ is nonzero, and adjacent active rows overlap
nontrivially ($\sum_{k=0}^{d_1 - 2} \overline{p_1(k)} p_1(k + 1) \ne 0$), the unscaled matrix
$\mathcal{U}_1$ fails to be a contraction ($I_N - \mathcal{U}_1 \mathcal{U}_1^\dagger \not\ge 0$).
-/
theorem generalCascadeMatrixU1_not_contraction {p₁ : ℕ → ℂ} {d₁ d₂ N : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hN : d₁ + d₂ - 1 ≤ N)
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0)
    (hoverlap : (∑ k ∈ Finset.range (d₁ - 1), star (p₁ k) * p₁ (k + 1)) ≠ 0) :
    ¬ (1 - generalCascadeMatrixU1 p₁ d₁ d₂ N *
      (generalCascadeMatrixU1 p₁ d₁ d₂ N)ᴴ).PosSemidef := by
  intro hpsd
  let B := generalCascadeMatrixU1 p₁ d₁ d₂ N
  let fn : ℝ := filterNorm p₁ d₁
  have hfn_pos : 0 < fn := filterNorm_pos hp₁
  have hfn_sq : ((fn : ℂ)) * (fn : ℂ) = ((fn ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, sq]
  let S : ℂ := ∑ k ∈ Finset.range (d₁ - 1), star (p₁ k) * p₁ (k + 1)
  let z : ℂ := S / ((fn ^ 2 : ℝ) : ℂ)
  have hz_ne : z ≠ 0 :=
    div_ne_zero hoverlap (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hfn_pos).ne')
  let r₁ : Fin N := ⟨d₁ - 1, by omega⟩
  let r₂ : Fin N := ⟨d₁, by omega⟩
  have hr₁_val : r₁.1 = d₁ - 1 := rfl
  have hr₂_val : r₂.1 = d₁ := rfl
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; omega
  let w : Fin N → ℂ := fun r ↦ if r = r₁ then 1 else if r = r₂ then z else 0
  have hre : 0 ≤ (star w ⬝ᵥ ((1 - B * Bᴴ) *ᵥ w)).re :=
    Matrix.PosSemidef.re_dotProduct_nonneg hpsd w
  have hsplit : (star w ⬝ᵥ ((1 - B * Bᴴ) *ᵥ w)).re =
      (∑ r : Fin N, ‖w r‖ ^ 2) - ∑ c : Fin N, ‖((Bᴴ).mulVec w) c‖ ^ 2 := by
    have hdot : star w ⬝ᵥ ((1 - B * Bᴴ) *ᵥ w) =
        star w ⬝ᵥ w - star ((Bᴴ).mulVec w) ⬝ᵥ ((Bᴴ).mulVec w) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have hnorm : ∀ u : Fin N → ℂ, (star u ⬝ᵥ u).re = ∑ i : Fin N, ‖u i‖ ^ 2 := fun u ↦ by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hdot, Complex.sub_re, hnorm w, hnorm ((Bᴴ).mulVec w)]
  have hw_norm : ∑ r : Fin N, ‖w r‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
    have hsum : ∑ r : Fin N, ‖w r‖ ^ 2 = ‖w r₁‖ ^ 2 + ‖w r₂‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁),
        ← Finset.add_sum_erase (Finset.univ.erase r₁) _
          (Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ r₂⟩),
        Finset.sum_eq_zero (fun r hr ↦ by
          have hr2 := Finset.ne_of_mem_erase hr
          have hr1 := Finset.ne_of_mem_erase (Finset.mem_erase.mp hr).2
          simp [w, hr1, hr2]), add_zero]
    rw [hsum]
    simp [w, hr₁₂.symm]
  have hBw : ∀ c : Fin N, ((Bᴴ).mulVec w) c = star (B r₁ c) + z * star (B r₂ c) := fun c ↦ by
    rw [Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁),
      ← Finset.add_sum_erase (Finset.univ.erase r₁) _
        (Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ r₂⟩),
      Finset.sum_eq_zero (fun r hr ↦ by
        have hr2 := Finset.ne_of_mem_erase hr
        have hr1 := Finset.ne_of_mem_erase (Finset.mem_erase.mp hr).2
        simp [w, hr1, hr2]), add_zero]
    simp [w, hr₁₂.symm, Matrix.conjTranspose_apply, mul_comm]
  have hnorm_add : ∀ u v : ℂ, ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (star u * v).re := by
    intro u v
    have hid : ∀ q : ℂ, ‖q‖ ^ 2 = (star q * q).re := fun q ↦ by
      rw [Complex.star_def, Complex.conj_mul']; simp [← Complex.ofReal_pow]
    rw [hid (u + v), hid u, hid v, star_add, add_mul, mul_add, mul_add, Complex.add_re,
      Complex.add_re, Complex.add_re]
    have hconj : (star v * u).re = (star u * v).re := by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    linarith
  have hr₁_norm : ∑ c : Fin N, ‖B r₁ c‖ ^ 2 = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin N ↦ c.1 < d₁),
      add_comm, Finset.sum_eq_zero (fun c hc ↦ by
        have hc' := not_lt.mp (Finset.mem_filter.mp hc).2
        have hzero : B r₁ c = 0 := generalCascadeMatrixU1_apply_eq_zero p₁ fun h ↦ by omega
        simp [hzero]), zero_add]
    rw [← sum_norm_div_filterNorm_sq hp₁]
    refine Finset.sum_nbij' (fun c : Fin N ↦ d₁ - 1 - c.1) (fun k ↦ ⟨d₁ - 1 - k, by omega⟩)
      (fun c hc ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hc).2; omega))
      (fun k hk ↦ by rw [Finset.mem_range] at hk; simp; omega)
      (fun c hc ↦ by have := (Finset.mem_filter.mp hc).2; ext; dsimp; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; dsimp; omega) fun c hc ↦ ?_
    have hc' := (Finset.mem_filter.mp hc).2
    have hact := generalCascadeMatrixU1_apply_active p₁ (d₁ := d₁) (d₂ := d₂) (r := r₁) (c := c)
      (by omega) (by omega) (by omega) (by omega)
    rw [show B r₁ c = p₁ (d₁ - 1 - c.1) / ((filterNorm p₁ d₁ : ℝ) : ℂ) from hact]
  have hr₂_norm : ∑ c : Fin N, ‖B r₂ c‖ ^ 2 = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c : Fin N ↦ 1 ≤ c.1 ∧ c.1 ≤ d₁),
      add_comm, Finset.sum_eq_zero (fun c hc ↦ by
        have hc' := (Finset.mem_filter.mp hc).2
        have hzero : B r₂ c = 0 := generalCascadeMatrixU1_apply_eq_zero p₁ fun h ↦ by omega
        simp [hzero]), zero_add]
    rw [← sum_norm_div_filterNorm_sq hp₁]
    refine Finset.sum_nbij' (fun c : Fin N ↦ d₁ - c.1) (fun k ↦ ⟨d₁ - k, by omega⟩)
      (fun c hc ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hc).2; omega))
      (fun k hk ↦ by rw [Finset.mem_range] at hk; simp; omega)
      (fun c hc ↦ by have := (Finset.mem_filter.mp hc).2; ext; dsimp; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; dsimp; omega) fun c hc ↦ ?_
    have hc' := (Finset.mem_filter.mp hc).2
    have hact := generalCascadeMatrixU1_apply_active p₁ (d₁ := d₁) (d₂ := d₂) (r := r₂) (c := c)
      (by omega) (by omega) (by omega) (by omega)
    rw [show B r₂ c = p₁ (d₁ - c.1) / ((filterNorm p₁ d₁ : ℝ) : ℂ) from hact]
  have hover_sum : ∑ c : Fin N, B r₁ c * star (B r₂ c) = star z := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c : Fin N ↦ 1 ≤ c.1 ∧ c.1 < d₁),
      add_comm, Finset.sum_eq_zero (fun c hc ↦ by
        have hc' := (Finset.mem_filter.mp hc).2
        by_cases h0 : c.1 = 0
        · have hzero : B r₂ c = 0 := generalCascadeMatrixU1_apply_eq_zero p₁ fun h ↦ by omega
          simp [hzero]
        · have hzero : B r₁ c = 0 := generalCascadeMatrixU1_apply_eq_zero p₁ fun h ↦ by omega
          simp [hzero]), zero_add]
    have hstar : star z = (∑ k ∈ Finset.range (d₁ - 1), p₁ k * star (p₁ (k + 1))) /
        ((fn ^ 2 : ℝ) : ℂ) := by
      simp only [z, S, map_div₀, map_sum, map_mul, Complex.star_def, Complex.conj_conj,
        Complex.conj_ofReal]
    rw [hstar, Finset.sum_div]
    refine Finset.sum_nbij' (fun c : Fin N ↦ d₁ - 1 - c.1) (fun k ↦ ⟨d₁ - 1 - k, by omega⟩)
      (fun c hc ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hc).2; omega))
      (fun k hk ↦ by rw [Finset.mem_range] at hk; simp; omega)
      (fun c hc ↦ by have := (Finset.mem_filter.mp hc).2; ext; dsimp; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; dsimp; omega) fun c hc ↦ ?_
    have hc' := (Finset.mem_filter.mp hc).2
    have h1 := generalCascadeMatrixU1_apply_active p₁ (d₁ := d₁) (d₂ := d₂) (r := r₁) (c := c)
      (by omega) (by omega) (by omega) (by omega)
    have h2 := generalCascadeMatrixU1_apply_active p₁ (d₁ := d₁) (d₂ := d₂) (r := r₂) (c := c)
      (by omega) (by omega) (by omega) (by omega)
    rw [show B r₁ c = p₁ (d₁ - 1 - c.1) / (fn : ℂ) from h1,
      show B r₂ c = p₁ (d₁ - c.1) / (fn : ℂ) from h2,
      show d₁ - c.1 = d₁ - 1 - c.1 + 1 by omega]
    simp only [map_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, hfn_sq]
  have hBw_norm : ∑ c : Fin N, ‖((Bᴴ).mulVec w) c‖ ^ 2 = 1 + ‖z‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
    have hterm : ∀ c : Fin N, ‖((Bᴴ).mulVec w) c‖ ^ 2 =
        ‖B r₁ c‖ ^ 2 + ‖z‖ ^ 2 * ‖B r₂ c‖ ^ 2 + 2 * (z * (B r₁ c * star (B r₂ c))).re := by
      intro c
      rw [hBw c, hnorm_add (star (B r₁ c)) (z * star (B r₂ c)), norm_star, norm_mul,
        norm_star, mul_pow, star_star, mul_left_comm (B r₁ c) z]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hr₁_norm, hr₂_norm, mul_one,
      ← Complex.re_sum, ← Finset.mul_sum, hover_sum]
    have hzz : (z * star z).re = ‖z‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj']; simp [← Complex.ofReal_pow]
    rw [hzz]
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  linarith

/-- Arbitrary-ancilla block-encoding obstruction for unscaled `generalCascadeMatrixU1`: under the
hypotheses of `generalCascadeMatrixU1_not_contraction`, no unitary matrix $U$ over any finite
ancilla register $\iota$ can form a $(1,
  a_0)$-unitary block encoding of `generalCascadeMatrixU1`. -/
theorem not_isUnitaryBlockEncoding_generalCascadeMatrixU1
    {ι : Type*} [Fintype ι] [DecidableEq ι] (anc0 : ι)
    {p₁ : ℕ → ℂ} {d₁ d₂ N : ℕ}
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hN : d₁ + d₂ - 1 ≤ N)
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0)
    (hoverlap : (∑ k ∈ Finset.range (d₁ - 1), star (p₁ k) * p₁ (k + 1)) ≠ 0)
    (U : Matrix (ι × Fin N) (ι × Fin N) ℂ) :
    ¬ QuantumInformation.IsUnitaryBlockEncoding U anc0
      (generalCascadeMatrixU1 p₁ d₁ d₂ N) 1 :=
  not_isUnitaryBlockEncoding_of_not_contraction anc0
    (generalCascadeMatrixU1_not_contraction hd₁ hd₂ hN hp₁ hoverlap) U

/-! ### Unitary Second-Stage Realization $\mathcal{U}_2$ and $U_2 = Z \otimes \mathcal{U}_2$ -/

/-- Constructive unitary $\mathcal{U}_2 \in U(2^m)$ realizing `generalCascadeRow2 p₂ d₁ d₂`
in row $d_1 + d_2 - 2$ and $e_{2^m - 1}$ in the last row and column. -/
theorem exists_generalCascadeUnitary2 {p₂ : ℕ → ℂ} {d₁ d₂ m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hm : d₁ + d₂ ≤ 2 ^ m) (hp₂ : ∃ i < d₂, p₂ i ≠ 0) :
    ∃ U₂ : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ,
      (∀ c : Fin (2 ^ m),
        (U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) ⟨d₁ + d₂ - 2, by omega⟩ c =
          generalCascadeRow2 p₂ d₁ d₂ c.1) ∧
      (∀ c : Fin (2 ^ m),
        (U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) ⟨2 ^ m - 1, by omega⟩ c =
          if c = ⟨2 ^ m - 1, by omega⟩ then 1 else 0) ∧
      (∀ r : Fin (2 ^ m),
        (U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) r ⟨2 ^ m - 1, by omega⟩ =
          if r = ⟨2 ^ m - 1, by omega⟩ then 1 else 0) := by
  classical
  let rowIdx : Fin (2 ^ m) := ⟨d₁ + d₂ - 2, by omega⟩
  let lastIdx : Fin (2 ^ m) := ⟨2 ^ m - 1, by omega⟩
  have hne : rowIdx ≠ lastIdx := fun h ↦ by
    have : d₁ + d₂ - 2 = 2 ^ m - 1 := congrArg Fin.val h; omega
  let u₁ : EuclideanSpace ℂ (Fin (2 ^ m)) :=
    WithLp.toLp 2 fun c ↦ star (generalCascadeRow2 p₂ d₁ d₂ c.1)
  let u₂ : EuclideanSpace ℂ (Fin (2 ^ m)) := EuclideanSpace.single lastIdx 1
  have hu₁_last : u₁.ofLp lastIdx = 0 := by
    have hnot : ¬ (d₁ - 1 ≤ lastIdx.1 ∧ lastIdx.1 < d₁ + d₂ - 1) := by dsimp [lastIdx]; omega
    simp [u₁, generalCascadeRow2_apply_eq_zero p₂ hnot]
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsplit : ∑ c : Fin (2 ^ m), ‖u₁.ofLp c‖ ^ 2 =
        ∑ c ∈ Finset.univ.filter (fun c : Fin (2 ^ m) ↦ d₁ - 1 ≤ c.1 ∧ c.1 < d₁ + d₂ - 1),
          ‖u₁.ofLp c‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c : Fin (2 ^ m) ↦ d₁ - 1 ≤ c.1 ∧ c.1 < d₁ + d₂ - 1), add_comm,
        Finset.sum_eq_zero (fun c hc ↦ by
          simp [u₁, generalCascadeRow2_apply_eq_zero p₂ (Finset.mem_filter.mp hc).2]), zero_add]
    have hico : (∑ c ∈ Finset.univ.filter
          (fun c : Fin (2 ^ m) ↦ d₁ - 1 ≤ c.1 ∧ c.1 < d₁ + d₂ - 1), ‖u₁.ofLp c‖ ^ 2) =
        ∑ r ∈ Finset.Ico (d₁ - 1) (d₁ + d₂ - 1), ‖generalCascadeRow2 p₂ d₁ d₂ r‖ ^ 2 := by
      refine Finset.sum_nbij' (fun c : Fin (2 ^ m) ↦ c.1)
        (fun r ↦ ⟨min r (2 ^ m - 1), Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)⟩)
        (fun c hc ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hc).2) ?_
        (fun _ _ ↦ by ext; dsimp; omega)
        (fun r hr ↦ by have := Finset.mem_Ico.mp hr; dsimp; omega) (fun _ _ ↦ by simp [u₁])
      intro r hr; have hr' := Finset.mem_Ico.mp hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.min_eq_left (by omega : r ≤ 2 ^ m - 1)]
      exact hr'
    have hrange : (∑ r ∈ Finset.Ico (d₁ - 1) (d₁ + d₂ - 1), ‖generalCascadeRow2 p₂ d₁ d₂ r‖ ^ 2) =
        ∑ k ∈ Finset.range d₂, ‖p₂ k / ((filterNorm p₂ d₂ : ℝ) : ℂ)‖ ^ 2 := by
      refine Finset.sum_nbij' (fun r ↦ d₁ + d₂ - 2 - r) (fun k ↦ d₁ + d₂ - 2 - k)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
        (fun k hk ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hk; omega))
        (fun r hr ↦ by have := Finset.mem_Ico.mp hr; omega)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; omega) ?_
      intro r hr; have hr' := Finset.mem_Ico.mp hr
      rw [generalCascadeRow2_apply_active p₂ hr'.1 hr'.2,
        show d₁ + d₂ - 1 - 1 - r = d₁ + d₂ - 2 - r by omega]
    rw [hsplit, hico, hrange, sum_norm_div_filterNorm_sq hp₂, Real.sqrt_one]
  have horth_12 : inner ℂ u₁ u₂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [u₂, dotProduct, hu₁_last]
  let seed : Fin (2 ^ m) → EuclideanSpace ℂ (Fin (2 ^ m)) :=
    fun i ↦ if i = rowIdx then u₁ else if i = lastIdx then u₂ else 0
  let s : Set (Fin (2 ^ m)) := {rowIdx, lastIdx}
  have horth_seed : Orthonormal ℂ (s.domRestrict seed) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [seed, hu₁_norm]
    · simp [seed, hne, hne.symm, horth_12]
    · have : inner ℂ u₂ u₁ = 0 := by rw [← inner_conj_symm, horth_12, map_zero]
      simp [seed, hne.symm, this]
    · simp [seed, hne.symm, u₂]
  obtain ⟨b, hb⟩ := horth_seed.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let Umat : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := Matrix.of fun i j ↦ star ((b i).ofLp j)
  have hU : Umat ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i k
    simp only [Umat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hi := (orthonormal_iff_ite.mp b.orthonormal) i k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hi
    simpa [Matrix.conjTranspose_apply, star_star, mul_comm] using hi
  have hrow : ∀ c : Fin (2 ^ m), Umat rowIdx c = generalCascadeRow2 p₂ d₁ d₂ c.1 := fun c ↦ by
    have hb1 : b rowIdx = u₁ := by simpa [seed] using hb rowIdx (by simp [s])
    simp [Umat, hb1, u₁]
  have hlast_row : ∀ c : Fin (2 ^ m), Umat lastIdx c = if c = lastIdx then 1 else 0 := fun c ↦ by
    have hb2 : b lastIdx = u₂ := by simpa [seed, hne.symm] using hb lastIdx (by simp [s])
    simp only [Umat, Matrix.of_apply, hb2, u₂]
    by_cases hc : c = lastIdx <;> simp [hc]
  have hlast_col : ∀ r : Fin (2 ^ m), Umat r lastIdx = if r = lastIdx then 1 else 0 := fun r ↦ by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hlast_row, apply_ite star,
      Matrix.one_apply] using congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) r) lastIdx
  exact ⟨⟨Umat, hU⟩, hrow, hlast_row, hlast_col⟩

/-- Block matrix `fromBlocks U₂ 0 0 (-U₂)` equals $Z \otimes U_2$. -/
theorem generalCascadePauliZ_kronecker_eq {N : ℕ} (U₂ : Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin 2) (r s : Fin N) :
    Matrix.kronecker (QuantumInformation.pauliZMat.map (Complex.ofRealHom)) U₂ (i, r) (j, s) =
      Matrix.fromBlocks U₂ 0 0 (-U₂)
        ((finSumFinEquiv (m := N) (n := N)).symm ((finProdFinEquiv (i, r)).cast (two_mul N)))
        ((finSumFinEquiv (m := N) (n := N)).symm ((finProdFinEquiv (j, s)).cast (two_mul N))) :=
  by
  have hL : ∀ k : Fin N, (finSumFinEquiv (m := N) (n := N)).symm
      ((finProdFinEquiv ((0 : Fin 2), k)).cast (two_mul N)) = Sum.inl k := fun k ↦ by
    rw [(finSumFinEquiv (m := N) (n := N)).symm_apply_eq, finSumFinEquiv_apply_left]; ext; simp
  have hR : ∀ k : Fin N, (finSumFinEquiv (m := N) (n := N)).symm
      ((finProdFinEquiv ((1 : Fin 2), k)).cast (two_mul N)) = Sum.inr k := fun k ↦ by
    rw [(finSumFinEquiv (m := N) (n := N)).symm_apply_eq, finSumFinEquiv_apply_right]; ext; simp
  fin_cases i <;> fin_cases j <;> simp [Matrix.kronecker, hL, hR]

/-- Unitarity of $Z \otimes \mathcal{U}_2 = \mathrm{diag}(\mathcal{U}_2, -\mathcal{U}_2)$
whenever $\mathcal{U}_2 \in U(N)$. -/
theorem generalCascadeBlockU2_mem_unitaryGroup {N : ℕ} (U₂ : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.fromBlocks (U₂ : Matrix (Fin N) (Fin N) ℂ) 0 0
        (-(U₂ : Matrix (Fin N) (Fin N) ℂ)) ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.fromBlocks (U₂ : Matrix (Fin N) (Fin N) ℂ) 0 0
        (-(U₂ : Matrix (Fin N) (Fin N) ℂ)) *
      (Matrix.fromBlocks (U₂ : Matrix (Fin N) (Fin N) ℂ) 0 0
        (-(U₂ : Matrix (Fin N) (Fin N) ℂ)))ᴴ = 1
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hU : (U₂ : Matrix (Fin N) (Fin N) ℂ) * (U₂ : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U₂.2
  simp [hU]

/-! ### Cascaded Quantum Input/Output States, Tap Amplitude, and Measurement -/

/-- Ancilla-extended $(m + 1)$-qubit input state $|0\rangle \otimes |X_n^{\text{sig}}\rangle$. -/
noncomputable def generalCascadeInputState (x : ℕ → ℂ) (d m n : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ m) ⊕ Fin (2 ^ m)) :=
  WithLp.toLp 2 fun k : Fin (2 ^ m) ⊕ Fin (2 ^ m) ↦
    match k with | Sum.inl i => (encodeSignalState x d m n).ofLp i | Sum.inr _ => 0

/-- Evaluation of `generalCascadeInputState` on `Sum.inl i`. -/
@[simp]
lemma generalCascadeInputState_apply_inl (x : ℕ → ℂ) (d m n : ℕ) (i : Fin (2 ^ m)) :
    (generalCascadeInputState x d m n).ofLp (Sum.inl i) = (encodeSignalState x d m n).ofLp i :=
  rfl

/-- Evaluation of `generalCascadeInputState` on `Sum.inr j`. -/
@[simp]
lemma generalCascadeInputState_apply_inr (x : ℕ → ℂ) (d m n : ℕ) (j : Fin (2 ^ m)) :
    (generalCascadeInputState x d m n).ofLp (Sum.inr j) = 0 :=
  rfl

/-- Normalization of `generalCascadeInputState` when $d + 1 \le 2^m$ and window energy $\le 1$. -/
theorem isNormalizedState_generalCascadeInputState {x : ℕ → ℂ} {d m n : ℕ}
    (hm : d + 1 ≤ 2 ^ m) (hnorm : signalWindowNormSq x d n ≤ 1) :
    QuantumInformation.IsNormalizedState (generalCascadeInputState x d m n) := by
  have hs := isNormalizedState_encodeSignalState (x := x) (d := d) (m := m) (n := n) hm hnorm
  rw [QuantumInformation.isNormalizedState_iff, EuclideanSpace.norm_eq] at hs ⊢
  rw [show ∑ k : Fin (2 ^ m) ⊕ Fin (2 ^ m), ‖(generalCascadeInputState x d m n).ofLp k‖ ^ 2 =
      ∑ i : Fin (2 ^ m), ‖(encodeSignalState x d m n).ofLp i‖ ^ 2 by
    rw [Fintype.sum_sum_type]; simp, hs]

/-- Canonical `QuantumInformation.ancillaLiftVec` identification for `generalCascadeInputState`:
reindexing along `sumEquivProdFinTwo` matches lifting `encodeSignalState` by ancilla `0 : Fin 2`.
-/
theorem generalCascadeInputState_eq_ancillaLiftVec (x : ℕ → ℂ) (d m n : ℕ)
    (k : Fin (2 ^ m) ⊕ Fin (2 ^ m)) :
    (generalCascadeInputState x d m n).ofLp k =
      QuantumInformation.ancillaLiftVec (0 : Fin 2) (encodeSignalState x d m n).ofLp
        (sumEquivProdFinTwo (Fin (2 ^ m)) k) := by
  cases k <;> simp [QuantumInformation.ancillaLiftVec_apply]

/-- Exact unit-norm characterization for `generalCascadeInputState`: for $d + 1 \le 2^m$,
`generalCascadeInputState x d m n` is normalized if and only if
`signalWindowNormSq x d n ≤ 1`. -/
theorem isNormalizedState_generalCascadeInputState_iff {x : ℕ → ℂ} {d m n : ℕ}
    (hm : d + 1 ≤ 2 ^ m) :
    QuantumInformation.IsNormalizedState (generalCascadeInputState x d m n) ↔
      signalWindowNormSq x d n ≤ 1 := by
  rw [← isNormalizedState_encodeSignalState_iff (x := x) (d := d) (m := m) (n := n) hm,
    QuantumInformation.isNormalizedState_iff, QuantumInformation.isNormalizedState_iff,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    show ∑ k : Fin (2 ^ m) ⊕ Fin (2 ^ m), ‖(generalCascadeInputState x d m n).ofLp k‖ ^ 2 =
        ∑ i : Fin (2 ^ m), ‖(encodeSignalState x d m n).ofLp i‖ ^ 2 by
      rw [Fintype.sum_sum_type]; simp]

/-- Output state $|Y_n\rangle = (Z \otimes \mathcal{U}_2) U_1 |X_n\rangle$ of the repaired
general $(d_1, d_2)$-tap quantum FIR cascade. -/
noncomputable def generalCascadeOutputState (p₁ : ℕ → ℂ) (d₁ d₂ m : ℕ) (γ : ℝ)
    (U₂ : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ) (x : ℕ → ℂ) (n : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ m) ⊕ Fin (2 ^ m)) :=
  let U₂m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := U₂
  let U₁ := asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • generalCascadeMatrixU1 p₁ d₁ d₂ (2 ^ m))
  WithLp.toLp 2
    ((Matrix.fromBlocks U₂m 0 0 (-U₂m) * U₁).mulVec
      (generalCascadeInputState x (d₁ + d₂ - 1) m n).ofLp)

/-- Definitional unfolding of `generalCascadeOutputState`. -/
lemma generalCascadeOutputState_def (p₁ : ℕ → ℂ) (d₁ d₂ m : ℕ) (γ : ℝ)
    (U₂ : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ) (x : ℕ → ℂ) (n : ℕ) :
    generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n =
      WithLp.toLp 2
        ((Matrix.fromBlocks (U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) 0 0
            (-(U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) *
          asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) •
            generalCascadeMatrixU1 p₁ d₁ d₂ (2 ^ m))).mulVec
          (generalCascadeInputState x (d₁ + d₂ - 1) m n).ofLp) :=
  rfl

/-- Normalization of `generalCascadeOutputState` when $d_1 + d_2 \le 2^m$ and
$\gamma \ge \sqrt{d_1}$. -/
theorem isNormalizedState_generalCascadeOutputState {p₁ x : ℕ → ℂ} {d₁ d₂ m n : ℕ} {γ : ℝ}
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0) (hγ : Real.sqrt d₁ ≤ γ) (hm : d₁ + d₂ ≤ 2 ^ m)
    (hnorm : signalWindowNormSq x (d₁ + d₂ - 1) n ≤ 1)
    (U₂ : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ) :
    QuantumInformation.IsNormalizedState (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n) := by
  have hd₁ : 1 ≤ d₁ := by obtain ⟨i, hi, _⟩ := hp₁; omega
  let U : Matrix.unitaryGroup (Fin (2 ^ m) ⊕ Fin (2 ^ m)) ℂ :=
    ⟨Matrix.fromBlocks (U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) 0 0
        (-(U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) *
      asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) • generalCascadeMatrixU1 p₁ d₁ d₂ (2 ^ m)),
      Submonoid.mul_mem _ (generalCascadeBlockU2_mem_unitaryGroup U₂)
        (rescaledGeneralCascadeBlockU1_mem_unitaryGroup (N := 2 ^ m) (d₂ := d₂) hp₁ hγ)⟩
  simpa [generalCascadeOutputState_def, U] using isNormalizedState_unitary_mulVec U
    (isNormalizedState_generalCascadeInputState (x := x) (d := d₁ + d₂ - 1) (m := m) (n := n)
      (by omega) hnorm)

/-- Output-amplitude theorem for the general $(d_1, d_2)$-tap cascade at `Sum.inl (d - 1)`:
establishes output state normalization, causal tap offsets ($k \le n$), and equality with
$\frac{1}{\gamma \|p_1\|_2 \|p_2\|_2} \sum_{k=0}^{d-1} (p_2 * p_1)[k]\, x[n - k]$ for
nontrivial filters, $\gamma \ge \sqrt{d_1}$, normalized signal window, and causal time
$n \ge d_1 + d_2 - 2$. -/
theorem generalCascadeOutputState_tap_entry {p₁ p₂ x : ℕ → ℂ} {d₁ d₂ m n : ℕ} {γ : ℝ}
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0) (hp₂ : ∃ j < d₂, p₂ j ≠ 0)
    (hγ : Real.sqrt d₁ ≤ γ) (hm : d₁ + d₂ ≤ 2 ^ m)
    (hnorm : signalWindowNormSq x (d₁ + d₂ - 1) n ≤ 1) (hn : d₁ + d₂ - 2 ≤ n)
    {U₂ : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ}
    (hU₂ : ∀ c : Fin (2 ^ m),
      (U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) ⟨d₁ + d₂ - 2, by omega⟩ c =
        generalCascadeRow2 p₂ d₁ d₂ c.1) :
    QuantumInformation.IsNormalizedState (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n) ∧
      (∀ k < d₁ + d₂ - 1, k ≤ n) ∧
      (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n).ofLp (Sum.inl ⟨d₁ + d₂ - 2, by omega⟩) =
        ((1 / γ : ℝ) : ℂ) *
          (classicalFirOutput (convolvedFirCoeffs p₁ p₂ d₁ d₂) x (d₁ + d₂ - 1) n /
            ((filterNorm p₁ d₁ * filterNorm p₂ d₂ : ℝ) : ℂ)) := by
  have hd₁ : 1 ≤ d₁ := by obtain ⟨i, hi, _⟩ := hp₁; omega
  have hd₂ : 1 ≤ d₂ := by obtain ⟨j, hj, _⟩ := hp₂; omega
  refine ⟨isNormalizedState_generalCascadeOutputState hp₁ hγ hm hnorm U₂,
    fun k hk ↦ by omega, ?_⟩
  let d := d₁ + d₂ - 1
  let A := ((1 / γ : ℝ) : ℂ) • generalCascadeMatrixU1 p₁ d₁ d₂ (2 ^ m)
  rw [generalCascadeOutputState_def]
  change ((Matrix.fromBlocks (U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) 0 0
        (-(U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) *
      asymmetricHalmosDilation A).mulVec (generalCascadeInputState x d m n).ofLp)
        (Sum.inl ⟨d₁ + d₂ - 2, by omega⟩) = _
  rw [asymmetricCascadeProduct_block]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, generalCascadeInputState_apply_inl,
    generalCascadeInputState_apply_inr, mul_zero, Finset.sum_const_zero, add_zero]
  have hrow : ∀ c : Fin (2 ^ m),
      ((U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) * A) ⟨d₁ + d₂ - 2, by omega⟩ c =
        ((1 / γ : ℝ) : ℂ) * ∑ r : Fin (2 ^ m),
          generalCascadeRow2 p₂ d₁ d₂ r.1 * generalCascadeMatrixU1 p₁ d₁ d₂ (2 ^ m) r c := by
    intro c; rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact congrArg (((1 / γ : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun r _ ↦ by rw [hU₂ r])
  simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin (2 ^ m) ↦ c.1 < d),
    add_comm, Finset.sum_eq_zero (fun c hc ↦ by
      have hc' : d ≤ c.1 := not_lt.mp (Finset.mem_filter.mp hc).2
      have hcol : ∀ r : Fin (2 ^ m), generalCascadeMatrixU1 p₁ d₁ d₂ (2 ^ m) r c = 0 := fun r ↦
        generalCascadeMatrixU1_apply_eq_zero p₁ fun h ↦ by dsimp [d] at hc'; omega
      simp [hcol]), zero_add, classicalFirOutput_def, Finset.sum_div]
  refine Finset.sum_nbij' (fun c : Fin (2 ^ m) ↦ d - 1 - c.1)
    (fun k ↦ ⟨d - 1 - k, by dsimp [d]; omega⟩)
    (fun c hc ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_filter.mp hc).2; dsimp [d] at this ⊢; omega))
    (fun k hk ↦ by rw [Finset.mem_range] at hk; simp; dsimp [d]; omega)
    (fun c hc ↦ by have := (Finset.mem_filter.mp hc).2; ext; dsimp [d] at this ⊢; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk; dsimp [d]; omega) fun c hc ↦ ?_
  have hc' := (Finset.mem_filter.mp hc).2
  have hmatch := (generalCascade_conv_match p₁ p₂ hp₁ hp₂ (N := 2 ^ m) (by omega) hc').2
  rw [show (⟨c.1, by omega⟩ : Fin (2 ^ m)) = c from Fin.ext rfl] at hmatch
  rw [hmatch, encodeSignalState_apply_tap x d m n hc',
    show d₁ + d₂ - 2 - c.1 = d - 1 - c.1 from rfl, div_mul_eq_mul_div]

/-- Computational-basis rank-one projector $\Pi_k = |k\rangle\langle k|$ over index type `ι`. -/
abbrev cascadeBasisProjector {ι : Type*} [DecidableEq ι] (k : ι) : Matrix ι ι ℂ :=
  basisProjector k

/-- Entrywise evaluation of `cascadeBasisProjector`. -/
lemma cascadeBasisProjector_apply {ι : Type*} [DecidableEq ι] (k i j : ι) :
    cascadeBasisProjector k i j = if i = k ∧ j = k then 1 else 0 :=
  basisProjector_apply k i j

/-- Projective measurement expectation for the repaired general $(d_1, d_2)$-tap cascade under
nontrivial filters, $\gamma \ge \sqrt{d_1}$, normalized signal window, and causal time
$n \ge d_1 + d_2 - 2$: measuring `generalCascadeOutputState` with
$|0\rangle\langle 0| \otimes |d-1\rangle\langle d-1|$ yields
$\left\|\frac{1}{\gamma \|p_1\|_2 \|p_2\|_2} \sum_{k=0}^{d-1} (p_2 * p_1)[k]\,
x[n-k]\right\|^2$. -/
theorem generalCascade_measurementExpectation {p₁ p₂ x : ℕ → ℂ} {d₁ d₂ m n : ℕ} {γ : ℝ}
    (hp₁ : ∃ i < d₁, p₁ i ≠ 0) (hp₂ : ∃ j < d₂, p₂ j ≠ 0)
    (hγ : Real.sqrt d₁ ≤ γ) (hm : d₁ + d₂ ≤ 2 ^ m)
    (hnorm : signalWindowNormSq x (d₁ + d₂ - 1) n ≤ 1) (hn : d₁ + d₂ - 2 ≤ n)
    {U₂ : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ}
    (hU₂ : ∀ c : Fin (2 ^ m),
      (U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) ⟨d₁ + d₂ - 2, by omega⟩ c =
        generalCascadeRow2 p₂ d₁ d₂ c.1) :
    let idx : Fin (2 ^ m) ⊕ Fin (2 ^ m) := Sum.inl ⟨d₁ + d₂ - 2, by omega⟩
    QuantumInformation.expectationValue (Matrix.toEuclideanLin (cascadeBasisProjector idx))
        (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n) =
      ‖((1 / γ : ℝ) : ℂ) *
        (classicalFirOutput (convolvedFirCoeffs p₁ p₂ d₁ d₂) x (d₁ + d₂ - 1) n /
          ((filterNorm p₁ d₁ * filterNorm p₂ d₂ : ℝ) : ℂ))‖ ^ 2 := by
  dsimp only
  rw [expectationValue_basisProjector,
    (generalCascadeOutputState_tap_entry hp₁ hp₂ hγ hm hnorm hn hU₂).2.2]

/-- Unconditional non-degenerate joint-hypothesis witness for an asymmetric $(d_1, d_2) = (2, 3)$
cascade ($d = 4$, $m = 3$, $N = 8$, $\gamma = 2 \ge \sqrt{2}$, $n = 5$): exhibits nontrivial
complex taps $p_1, p_2$, normalized complex signal $x$, and unitary $\mathcal{U}_2 \in U(8)$
from `exists_generalCascadeUnitary2` such that $U_1$ is a $(\gamma, 0)$-unitary block encoding,
`generalCascadeOutputState` is normalized, entry `Sum.inl 3` is nonzero, and the projective
measurement expectation is strictly positive. -/
theorem generalCascade_nonvacuity_witness :
    let d₁ : ℕ := 2
    let d₂ : ℕ := 3
    let m : ℕ := 3
    let n : ℕ := 5
    let γ : ℝ := 2
    let p₁ : ℕ → ℂ := fun i ↦ if i = 0 then 1 else if i = 1 then Complex.I else 0
    let p₂ : ℕ → ℂ := fun j ↦
      if j = 0 then 1 else if j = 1 then Complex.I else if j = 2 then 1 + Complex.I else 0
    let x : ℕ → ℂ := fun k ↦ if 2 ≤ k ∧ k ≤ 5 then (1 / 2 : ℂ) * Complex.I ^ k else 0
    ∃ U₂ : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ,
      (∀ c : Fin (2 ^ m),
        (U₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) ⟨d₁ + d₂ - 2, by norm_num [d₁, d₂, m]⟩ c =
          generalCascadeRow2 p₂ d₁ d₂ c.1) ∧
      (∃ i < d₁, p₁ i ≠ 0) ∧
      (∃ j < d₂, p₂ j ≠ 0) ∧
      Real.sqrt d₁ ≤ γ ∧
      d₁ + d₂ ≤ 2 ^ m ∧
      signalWindowNormSq x (d₁ + d₂ - 1) n ≤ 1 ∧
      d₁ + d₂ - 2 ≤ n ∧
      QuantumInformation.IsUnitaryBlockEncoding
        ((asymmetricHalmosDilation (((1 / γ : ℝ) : ℂ) •
          generalCascadeMatrixU1 p₁ d₁ d₂ (2 ^ m))).reindex
          (sumEquivProdFinTwo (Fin (2 ^ m))) (sumEquivProdFinTwo (Fin (2 ^ m))))
        (0 : Fin 2) (generalCascadeMatrixU1 p₁ d₁ d₂ (2 ^ m)) γ ∧
      QuantumInformation.IsNormalizedState (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n) ∧
      (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n).ofLp
        (Sum.inl ⟨3, by norm_num [m]⟩) ≠ 0 ∧
      0 < QuantumInformation.expectationValue
        (Matrix.toEuclideanLin
          (cascadeBasisProjector
            (Sum.inl ⟨3, by norm_num [m]⟩ : Fin (2 ^ m) ⊕ Fin (2 ^ m))))
        (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n) := by
  intro d₁ d₂ m n γ p₁ p₂ x
  have hp₁ : ∃ i < d₁, p₁ i ≠ 0 := ⟨0, by decide, by simp [p₁]⟩
  have hp₂ : ∃ j < d₂, p₂ j ≠ 0 := ⟨0, by decide, by simp [p₂]⟩
  have hγ : Real.sqrt d₁ ≤ γ :=
    Real.sqrt_le_iff.mpr ⟨by norm_num [γ], by norm_num [d₁, γ]⟩
  have hm : d₁ + d₂ ≤ 2 ^ m := by norm_num [d₁, d₂, m]
  have hnorm : signalWindowNormSq x (d₁ + d₂ - 1) n ≤ 1 := by
    rw [signalWindowNormSq_def, show d₁ + d₂ - 1 = 4 from rfl, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [x, n, Nat.sub_zero]
    norm_num [norm_mul, norm_pow, Complex.norm_I]
  have hn : d₁ + d₂ - 2 ≤ n := by omega
  obtain ⟨U₂, hU₂, -, -⟩ := exists_generalCascadeUnitary2 (by omega) (by omega) hm hp₂
  have hbe := rescaledGeneralCascadeBlockU1_isUnitaryBlockEncoding (d₂ := d₂) (N := 2 ^ m) hp₁ hγ
  have htap := generalCascadeOutputState_tap_entry hp₁ hp₂ hγ hm hnorm hn hU₂
  have hfir_ne : classicalFirOutput (convolvedFirCoeffs p₁ p₂ d₁ d₂) x (d₁ + d₂ - 1) n ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [classicalFirOutput_def, convolvedFirCoeffs_def, d₁, d₂, n, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, p₁, p₂, x] at hre
    norm_num [Complex.I_sq, pow_succ] at hre
  have hden1 : (filterNorm p₁ d₁ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (filterNorm_pos hp₁).ne'
  have hden2 : (filterNorm p₂ d₂ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (filterNorm_pos hp₂).ne'
  have hamp_ne :
      (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n).ofLp
        (Sum.inl ⟨3, by norm_num [m]⟩) ≠ 0 := by
    change (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n).ofLp
      (Sum.inl ⟨d₁ + d₂ - 2, by omega⟩) ≠ 0
    rw [htap.2.2]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num [γ]))
      (div_ne_zero hfir_ne (by push_cast; exact mul_ne_zero hden1 hden2))
  have hexp_pos :
      0 < QuantumInformation.expectationValue
        (Matrix.toEuclideanLin
          (cascadeBasisProjector
            (Sum.inl ⟨3, by norm_num [m]⟩ : Fin (2 ^ m) ⊕ Fin (2 ^ m))))
        (generalCascadeOutputState p₁ d₁ d₂ m γ U₂ x n) := by
    rw [expectationValue_basisProjector]
    exact sq_pos_of_pos (norm_pos_iff.mpr hamp_ne)
  exact ⟨U₂, hU₂, hp₁, hp₂, hγ, hm, hnorm, hn, hbe, htap.1, hamp_ne, hexp_pos⟩

end Papers.arxiv_2501_10166
