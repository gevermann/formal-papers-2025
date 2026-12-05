module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya V. Marmary, Christian Grussler,
   "Tractable Downfall of Basis Pursuit in Structured Sparse Optimization", arXiv:2503.19126,
   https://arxiv.org/abs/2503.19126, DOI: https://doi.org/10.1137/25m178122x. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_19126/README.md.
-/

public import PaperLib.Analysis.TotalPositivity.PenaBlock
public import PaperLib.Analysis.TotalPositivity.SignConsistency
public import PaperLib.Analysis.TotalPositivity.VariationBounding
public import PaperLib.Analysis.TotalPositivity.Wronskian
public import PaperLib.Order.Monotone.UnimodalSequence
public import Papers.arxiv_2503_19126.LTISystems
public import Papers.arxiv_2503_19126.SparseRecovery

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Variation-Bounding Unimodality and Compressed Sensing Dictionaries (arXiv:2503.19126)

Formalization under standard Lean axioms of the preliminary compound-matrix, variation-bounding,
consecutive-minor, Vandermonde, and Peña parametrization properties, the general unimodality
theorem for the pseudoinverse column $\ell_1$ profile $p$ via sign consistency and variation
bounding (with pure sign-consistency, rank-$r$ projection, and diagonal column-scaling
corollaries), and the compressed-sensing Wronskian criterion with confluent Vandermonde (monomial)
and real exponential dictionaries from Marmary and Grussler (arXiv:2503.19126).

## Main declarations

- `compoundMatrix_mul_eq`, `rank_eq_min_iff_compoundMatrix_ne_zero`,
  `isVariationBounding_pred_iff_isSignConsistent_of_lt_rank`,
  `isVariationBounding_pred_iff_isSignConsistent_of_full_col_rank`: compound-matrix and
  variation-bounding vs. sign-consistency equivalences.
- `wideConsecutiveCounterexample`, `wideConsecutiveCounterexample_not_isSignConsistent`,
  `isStrictlySignConsistent_tall_iff_consecutive`, `isSignConsistent_tall_iff_consecutive`,
  `isTotallyPositiveOfOrder_iff_consecutive_pos`,
  `isTotallyNonnegOfOrder_iff_consecutive_nonneg_of_pred_pos`: wide `2 × 3` counterexample and tall
  `n × m` consecutive-minor characterizations for `(S)SC_m` and `(S)TP_k`.
- `extControllabilityMatrix_diagonal_ones_eq_vandermondeRect`,
  `isTotallyPositiveOfOrder_extControllabilityMatrix_diagonal_ones_iff`,
  `isTotallyNonnegOfOrder_extControllabilityMatrix_diagonal_ones_iff`,
  `det_nonleading_minor_eq_det_leading_mul_penaBlockMatrix`,
  `isSignConsistent_iff_isTotallyNonnegRect_penaBlock`,
  `isStrictlySignConsistent_iff_isTotallyPositive_penaBlock`: Vandermonde controllability `(S)TP_m`
  characterizations and Peña's block parametrization.
- `pinvColL1Vec_eq_inv_mulVec_col_l1`, `isUnimodalFin_inv_mulVec_col_l1`,
  `isUnimodalFin_pinvColL1Vec`, `pinvColL1Vec_lt_one_tail_of_isUnimodal`,
  `not_isBPMinimizer_tail_of_pinvColL1Vec_lt_one`: unimodality of
  $p_k = \|V_{(:,1:m)}^{-1} V_{(:,\{k\})}\|_{\ell_1}$ and monotone tail `(BP)` failure.
- `isSignConsistent_transpose_iff_isVariationBounding`,
  `rank_rowForwardDiff_eq_iff_forall_const_not_mem_range`,
  `isVariationBounding_rowForwardDiff_iff_isSignConsistent`,
  `isUnimodalFin_pinvColL1Vec_of_isSignConsistent`, `isUnimodalFin_pinvColL1Vec_of_proj`,
  `vecL0Count_diagonal_inv_mulVec`, `isL0Minimizer_mul_diagonal_iff`,
  `extControllabilityMatrix_diagonal_mul_altSign`,
  `isSignConsistent_extControllabilityMatrix_neg_diagonal_mul_altSign`: pure-`SC_m`, rank-`r`
  projection, and diagonal column-scaling specializations.
- `dictEval`, `dictForwardDiff`, `collocationMatrix_transpose_mulVec_eq_dictEval`,
  `isStrictlySignConsistent_collocation_of_wronskian`,
  `isSignConsistent_collocation_of_wronskian_Icc`,
  `isStrictlySignConsistent_rowForwardDiff_collocation_of_wronskian`,
  `isSignConsistent_rowForwardDiff_collocation_of_wronskian_Icc`,
  `closedSimplexStrictSSCCounterexample`: collocation dictionary, Wronskian criteria for $X^\top$
  and $\Delta X^\top$, and closed-boundary strict `SSC_3` counterexample.
- `monomial4Wronskian_det_two`, `monomial4Wronskian_det_three`,
  `monomial4ForwardDiffWronskian_det_two`, `monomial4ForwardDiffWronskian_det_three`,
  `isStrictlySignConsistent_monomial_collocation`,
  `isStrictlySignConsistent_rowForwardDiff_monomial_collocation`,
  `isSignConsistent_monomial_collocation_and_rowForwardDiff`,
  `isStrictlySignConsistent_exp_collocation`,
  `isStrictlySignConsistent_rowForwardDiff_exp_collocation`,
  `isSignConsistent_rowForwardDiff_exp_collocation`,
  `isUnimodalFin_exp_collocation_pinvColL1Vec`: confluent Vandermonde and exponential dictionaries.

## Source correspondence

- `\label[lemma]{lem:comp_properies}` (`sec_prelim.tex:104–110`),
  `\label[lemma]{lem:vb_m_sc_m}` (`sec_prelim.tex:120–122`),
  `\label[proposition]{prop:consecutive_karlin}` (`sec_prelim.tex:125–132`),
  `\label[proposition]{prop:consecutive_old}` & Vandermonde (`sec_prelim.tex:133–152`),
  `\label[lemma]{lem:pena}` (`sec_prelim.tex:153–163`): Section 1.
- `\label{thm:unimodal}` (`sec_main.tex:165–170`, `sec_appendix.tex:134–145`): Section 2.
- `sec_main.tex:179–181` (Remark 4) and `sec_main.tex:290–292` (Remark 5): Section 3.
- `\label{eq:lin_comb_f}`, `\label[proposition]{prop:lin_comb_sc_m}`,
  and confluent Vandermonde / exponential dictionaries (`sec_main.tex:190–253`,
  `sec_appendix.tex:147–156`): Sections 4 and 5.

## Formalization Notes

- `sec_prelim.tex:125–132` (`\label[proposition]{prop:consecutive_karlin}`): the proposition writes
  $X \in \mathbb{R}^{m\times n}$ with $n \ge m$ (wide) while restricting item (i) to the leading $s$
  columns $X_{(:,1:s)}$ ($1 \le s \le m - 1$). At $(m, n) = (2, 3)$,
  `wideConsecutiveCounterexample = [[1, -1, -1], [1, 0, -2]]` has strictly positive column-1 entries
  and consecutive `2 × 2` minors (`1` and `2`), yet its `(1, 3)` minor is `-1 < 0`, so
  $X \notin \mathrm{SC}_2$ (`wideConsecutiveCounterexample_not_isSignConsistent`). The cited
  Karlin–Grussler criterion holds for tall matrices $X \in \mathbb{R}^{n \times m}$ ($n \ge m$),
  matching `sec_appendix.tex:155` (`isStrictlySignConsistent_tall_iff_consecutive`,
  `isSignConsistent_tall_iff_consecutive`).
- `sec_main.tex:207–223` (`\label[proposition]{prop:lin_comb_sc_m}`): strict $\mathrm{SSC}_m$
  requires open-interval nodes $a < t_1 < \dots < t_m < b$, whereas non-strict $\mathrm{SC}_m$
  extends to $a \le t_1 < \dots < t_m \le b$ when each $f_j$ is continuous on $[a, b]$. For
  $(1, t, t^2, t^3)$ on $(0, 1)$ ($n = 4, m = 3$), all consecutive Wronskian minors are strictly
  positive on $(0, 1)$, yet at $t = (0, 1/2, 1)$ the minor on rows $\{2, 3, 4\}$ vanishes
  (`closedSimplexStrictSSCCounterexample`).
-/

public section

namespace Papers.arxiv_2503_19126

open Matrix

private lemma orderEmbedding_fin_self_unique {k : ℕ} (f g : Fin k ↪o Fin k) : f = g :=
  (Finset.orderEmbOfFin_unique' (Finset.card_fin k) fun _ ↦ Finset.mem_univ _).trans
    (Finset.orderEmbOfFin_unique' (Finset.card_fin k) fun _ ↦ Finset.mem_univ _).symm

/-! ### Section 1: Preliminaries on Compound Matrices, Sign Consistency, Vandermonde, and Peña -/

section Preliminaries

/-- Cauchy–Binet multiplicativity `(X * Y)_{[r]} = X_{[r]} * Y_{[r]}` for finite-dimensional
rectangular compound matrices. -/
theorem compoundMatrix_mul_eq {m n p : ℕ} {R : Type*} [CommRing R] (r : ℕ)
    (X : Matrix (Fin m) (Fin n) R) (Y : Matrix (Fin n) (Fin p) R) :
    rectCompoundMatrix r (X * Y) = rectCompoundMatrix r X * rectCompoundMatrix r Y :=
  Matrix.rectCompoundMatrix_mul r X Y

/-- Over a field, an `m × n` matrix `X` has full rank `min m n` if and only if its `(min m n)`-th
multiplicative compound matrix is nonzero. -/
theorem rank_eq_min_iff_compoundMatrix_ne_zero {𝔽 : Type*} [Field 𝔽] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) 𝔽) :
    X.rank = min m n ↔ rectCompoundMatrix (min m n) X ≠ 0 :=
  Matrix.rank_eq_min_iff_rectCompoundMatrix_ne_zero X

/-- Under `1 ≤ k < X.rank` and linear independence of every `k` columns of `X`, `X` is
`(k - 1)`-variation bounding if and only if `X` is `k`-sign consistent. -/
theorem isVariationBounding_pred_iff_isSignConsistent_of_lt_rank {n m k : ℕ} (hk : 1 ≤ k)
    {X : Matrix (Fin n) (Fin m) ℝ} (hrk : k < X.rank)
    (hli : ∀ f : Fin k ↪ Fin m, LinearIndependent ℝ fun i a ↦ X a (f i)) :
    X.IsVariationBounding (k - 1) ↔ X.IsSignConsistent k :=
  Matrix.isVariationBounding_pred_iff_isSignConsistent hk hrk hli

/-- For a tall `n × m` matrix `X` (`1 ≤ m < n`) of full column rank `X.rank = m`, `X` is
`(m - 1)`-variation bounding if and only if `X` is `m`-sign consistent. -/
theorem isVariationBounding_pred_iff_isSignConsistent_of_full_col_rank {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) {X : Matrix (Fin n) (Fin m) ℝ} (hrk : X.rank = m) :
    X.IsVariationBounding (m - 1) ↔ X.IsSignConsistent m :=
  Matrix.isVariationBounding_pred_iff_isSignConsistent_of_rank_eq hm hmn hrk

/-- Concrete `2 × 3` wide matrix `[[1, -1, -1], [1, 0, -2]]` separating positive leading-column
and consecutive `2 × 2` minors from `2`-sign consistency. -/
def wideConsecutiveCounterexample : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, -1, -1], ![1, 0, -2]]

/-- Definitional unfolding of `wideConsecutiveCounterexample`. -/
theorem wideConsecutiveCounterexample_def :
    wideConsecutiveCounterexample = Matrix.of ![![(1 : ℝ), -1, -1], ![1, 0, -2]] := by rfl

/-- Entrywise evaluation of `wideConsecutiveCounterexample`. -/
@[simp, grind =]
theorem wideConsecutiveCounterexample_apply (i : Fin 2) (j : Fin 3) :
    wideConsecutiveCounterexample i j = ![![(1 : ℝ), -1, -1], ![1, 0, -2]] i j := by rfl

/-- Disproof of the literal wide-matrix (`m × n` with `m ≤ n`) consecutive-minor criterion at
`(m, n) = (2, 3)`: `wideConsecutiveCounterexample` has strictly positive `1 × 1` minors in its
first column and strictly positive consecutive `2 × 2` minors (`1` and `2`), yet its `(0, 2)`
column minor is `-1 < 0`, so it is not `2`-sign consistent. -/
theorem wideConsecutiveCounterexample_not_isSignConsistent :
    2 ≤ 3 ∧
      (∀ i : Fin 2, 0 < wideConsecutiveCounterexample i 0) ∧
      (∀ ⦃j₀ : ℕ⦄ (hj : j₀ + 2 ≤ 3),
        0 < (wideConsecutiveCounterexample.contiguousSubmatrix 2 (i₀ := 0) le_rfl hj).det) ∧
      (wideConsecutiveCounterexample.submatrix id ![0, 2]).det = -1 ∧
      ¬ wideConsecutiveCounterexample.IsSignConsistent 2 := by
  refine ⟨by decide, fun i ↦ by fin_cases i <;> norm_num, fun j₀ hj ↦ ?_, ?_, fun hSC ↦ ?_⟩
  · rw [contiguousSubmatrix_def, det_fin_two]
    have : j₀ < 2 := by omega
    interval_cases j₀ <;> norm_num
  · rw [det_fin_two]; norm_num
  · rw [isSignConsistent_fin_iff _ (by decide)] at hSC
    let I : Fin 2 ↪o Fin 2 := (OrderIso.refl (Fin 2)).toOrderEmbedding
    let J₁ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 1] (by decide)
    let J₂ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 2] (by decide)
    have h1 : rectCompoundMatrix 2 wideConsecutiveCounterexample I J₁ = 1 := by
      rw [rectCompoundMatrix_apply, det_fin_two]; norm_num [I, J₁]
    have h2 : rectCompoundMatrix 2 wideConsecutiveCounterexample I J₂ = -1 := by
      rw [rectCompoundMatrix_apply, det_fin_two]; norm_num [I, J₂]
    rcases hSC with hpos | hneg <;> [linarith [hpos I J₂]; linarith [hneg I J₁]]

/-- Consecutive-minor criterion for strict `m`-sign consistency on a tall `n × m` matrix (`m ≤ n`):
if for each `1 ≤ s < m` all contiguous `s × s` minors on the leading `s` columns share a strict
sign, then `X ∈ SSC_m` if and only if all contiguous `m × m` minors of `X` share a strict sign. -/
theorem isStrictlySignConsistent_tall_iff_consecutive {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hmn : m ≤ n)
    (hlow : ∀ (s : ℕ), 1 ≤ s → (hs : s < m) →
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det < 0)) :
    X.IsStrictlySignConsistent m ↔
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        0 < (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det < 0) :=
  Matrix.isStrictlySignConsistent_iff_contiguous_of_leading X hmn hlow

/-- Consecutive-minor criterion for non-strict `m`-sign consistency on a tall `n × m` matrix
(`m ≤ n`): if for each `1 ≤ s < m` all contiguous `s × s` minors on the leading `s` columns share
a strict sign, then `X ∈ SC_m` if and only if all contiguous `m × m` minors of `X` are uniformly
nonnegative or uniformly nonpositive. -/
theorem isSignConsistent_tall_iff_consecutive {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hmn : m ≤ n)
    (hlow : ∀ (s : ℕ), 1 ≤ s → (hs : s < m) →
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det < 0)) :
    X.IsSignConsistent m ↔
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        0 ≤ (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det ≤ 0) :=
  Matrix.isSignConsistent_iff_contiguous_of_leading X hmn hlow

/-- Fekete–Karlin consecutive-minor characterization of strict order-`k` total positivity: an
`m × n` real matrix `X` lies in `STP_k` if and only if all contiguous `j × j` minors (`j ≤ k`) are
strictly positive. -/
theorem isTotallyPositiveOfOrder_iff_consecutive_pos {m n : ℕ} (k : ℕ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    X.IsTotallyPositiveOfOrder k ↔
      ∀ ⦃j : ℕ⦄, j ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + j ≤ m) (hj : j₀ + j ≤ n),
        0 < (X.contiguousSubmatrix j hi hj).det := by
  rw [Matrix.isTotallyPositiveOfOrder_iff_hasPosContiguousMinorsOfOrder,
    Matrix.hasPosContiguousMinorsOfOrder_def]

/-- Consecutive-minor criterion for order-`k` total nonnegativity: if `1 ≤ k` and `X` is strictly
totally positive of order `k - 1`, then `X` is totally nonnegative of order `k` if and only if all
contiguous `k × k` minors of `X` are nonnegative. -/
theorem isTotallyNonnegOfOrder_iff_consecutive_nonneg_of_pred_pos {m n k : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (hk : 1 ≤ k) (hTP : X.IsTotallyPositiveOfOrder (k - 1)) :
    X.IsTotallyNonnegOfOrder k ↔
      ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
        0 ≤ (X.contiguousSubmatrix k hi hj).det :=
  Matrix.isTotallyNonnegOfOrder_iff_contiguous_of_isTotallyPositiveOfOrder_pred X hk hTP

/-- When `A = diagonal x` and `b = fun _ ↦ 1`, `extControllabilityMatrix N (diagonal x) (fun _ ↦ 1)`
equals the `m × N` Vandermonde matrix `vandermondeRect x`. -/
theorem extControllabilityMatrix_diagonal_ones_eq_vandermondeRect {m N : ℕ} {R : Type*}
    [CommRing R] (x : Fin m → R) :
    extControllabilityMatrix N (diagonal x) (fun _ ↦ 1) = vandermondeRect x := by
  ext i j
  rw [extControllabilityMatrix_apply, vandermondeRect_apply, diagonal_pow, mulVec_diagonal]
  simp

/-- For `N ≥ max m 2`, the Vandermonde controllability matrix `C^N(diag(x), 1_m)` is strictly
`m`-totally positive if and only if `0 < x_0 < x_1 < … < x_{m - 1}`. -/
theorem isTotallyPositiveOfOrder_extControllabilityMatrix_diagonal_ones_iff {m N : ℕ}
    {x : Fin m → ℝ} (hN : max m 2 ≤ N) :
    (extControllabilityMatrix N (diagonal x) (fun _ ↦ 1)).IsTotallyPositiveOfOrder m ↔
      (∀ i, 0 < x i) ∧ StrictMono x := by
  rw [extControllabilityMatrix_diagonal_ones_eq_vandermondeRect,
    Matrix.isTotallyPositiveOfOrder_vandermondeRect_iff hN]

/-- For `N ≥ max m 2`, the Vandermonde controllability matrix `C^N(diag(x), 1_m)` is `m`-totally
nonnegative if and only if `0 ≤ x_0 ≤ x_1 ≤ … ≤ x_{m - 1}`. -/
theorem isTotallyNonnegOfOrder_extControllabilityMatrix_diagonal_ones_iff {m N : ℕ}
    {x : Fin m → ℝ} (hN : max m 2 ≤ N) :
    (extControllabilityMatrix N (diagonal x) (fun _ ↦ 1)).IsTotallyNonnegOfOrder m ↔
      (∀ i, 0 ≤ x i) ∧ Monotone x := by
  rw [extControllabilityMatrix_diagonal_ones_eq_vandermondeRect,
    Matrix.isTotallyNonnegOfOrder_vandermondeRect_iff hN]

/-- Peña's determinant identity relating every non-leading `m × m` minor of a tall `n × m` matrix
`X` (`1 ≤ m < n`) with nonsingular leading block `X_{(1:m, :)}` to the corresponding minor of
`penaBlockMatrix hmn.le X` via `penaMinorIndexEquiv`. -/
theorem det_nonleading_minor_eq_det_leading_mul_penaBlockMatrix {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) (X : Matrix (Fin n) (Fin m) ℝ)
    (hX₀ : (leadingSquareBlock hmn.le X).det ≠ 0)
    (γ : {γ : Fin m ↪o Fin n // γ ≠ Fin.castLEOrderEmb hmn.le}) :
    (X.submatrix γ.1 id).det =
      (leadingSquareBlock hmn.le X).det *
        ((penaBlockMatrix hmn.le X).submatrix (penaMinorIndexEquiv hm hmn γ).2.1
          (penaMinorIndexEquiv hm hmn γ).2.2).det :=
  Matrix.det_submatrix_eq_det_leadingSquareBlock_mul_penaBlockMatrix_of_det_ne_zero hm hmn X hX₀ γ

/-- Peña's block characterization of non-strict `m`-sign consistency (`1 ≤ m < n`). -/
theorem isSignConsistent_iff_isTotallyNonnegRect_penaBlock {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (X : Matrix (Fin n) (Fin m) ℝ) (hX₀ : (leadingSquareBlock hmn.le X).det ≠ 0) :
    X.IsSignConsistent m ↔ (penaBlockMatrix hmn.le X).IsTotallyNonnegRect :=
  Matrix.isSignConsistent_iff_isTotallyNonnegRect_penaBlockMatrix_of_det_ne_zero hm hmn X hX₀

/-- Peña's block characterization of strict `m`-sign consistency (`1 ≤ m < n`). -/
theorem isStrictlySignConsistent_iff_isTotallyPositive_penaBlock {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) (X : Matrix (Fin n) (Fin m) ℝ) (hX₀ : (leadingSquareBlock hmn.le X).det ≠ 0) :
    X.IsStrictlySignConsistent m ↔ (penaBlockMatrix hmn.le X).IsTotallyPositive :=
  Matrix.isStrictlySignConsistent_iff_isTotallyPositive_penaBlockMatrix_of_det_ne_zero hm hmn X hX₀

end Preliminaries

/-! ### Section 2: Unimodality via Sign Consistency and Variation Bounding -/

section UnimodalTheorem

/-- When the leading `m × m` block `V_{(:, 1:m)}` is nonsingular, `pinvColL1Vec hmn V` coincides
entrywise with `k ↦ ‖V_{(:, 1:m)}⁻¹ *ᵥ V.col k‖₁`. -/
theorem pinvColL1Vec_eq_inv_mulVec_col_l1 {m n : ℕ} (hmn : m ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ} (hdet : (V.submatrix id (Fin.castLE hmn)).det ≠ 0) :
    pinvColL1Vec hmn V =
      fun k : Fin n ↦ vecL1Norm ((V.submatrix id (Fin.castLE hmn))⁻¹ *ᵥ V.col k) := by
  have hunit : IsUnit (V.submatrix id (Fin.castLE hmn)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  ext k
  rw [pinvColL1Vec_apply, hunit.pinv_eq_inv]
  rfl

private lemma signedAntidiag_mulVec_ones_apply {m : ℕ} (i : Fin m) :
    (signedAntidiag ℝ m *ᵥ (fun _ : Fin m ↦ (1 : ℝ))) i = (-1 : ℝ) ^ i.rev.1 := by
  rw [mulVec, dotProduct, Finset.sum_eq_single i.rev]
  · rw [signedAntidiag_apply_eq_ite_rev]; simp
  · intro j _ hj; rw [signedAntidiag_apply_eq_ite_rev]; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma vecForwardDiff_signedAntidiag_ones {m r : ℕ} (hr : r + 1 < m) :
    (signedAntidiag ℝ m *ᵥ (fun _ : Fin m ↦ (1 : ℝ))) ⟨r + 1, hr⟩ -
      (signedAntidiag ℝ m *ᵥ (fun _ : Fin m ↦ (1 : ℝ))) ⟨r, by omega⟩ =
        2 * (-1 : ℝ) ^ (m - 2 - r) := by
  rw [signedAntidiag_mulVec_ones_apply, signedAntidiag_mulVec_ones_apply]
  have h1 : (⟨r + 1, hr⟩ : Fin m).rev.1 = m - 2 - r := by simp only [Fin.val_rev]; omega
  have h2 : (⟨r, by omega⟩ : Fin m).rev.1 = (m - 2 - r) + 1 := by simp only [Fin.val_rev]; omega
  rw [h1, h2, pow_succ]; ring

private lemma leadingSquareBlock_transpose_eq {m n : ℕ} (hmn : m ≤ n)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    leadingSquareBlock hmn Vᵀ = (V.submatrix id (Fin.castLE hmn))ᵀ := by
  ext i j; rfl

private lemma trailing_mul_leading_inv_apply_eq_inv_mulVec_col {m n : ℕ} (hmn : m ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ} (hdet : (V.submatrix id (Fin.castLE hmn)).det ≠ 0)
    (z : Fin (n - m)) (l : Fin m) :
    (trailingRowsBlock hmn Vᵀ * (leadingSquareBlock hmn Vᵀ)⁻¹) z l =
      ((V.submatrix id (Fin.castLE hmn))⁻¹ *ᵥ V.col ⟨m + z.1, by omega⟩) l := by
  let V₀ := V.submatrix id (Fin.castLE hmn)
  have hunit : IsUnit V₀ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinvT : (V₀ᵀ)⁻¹ = (V₀⁻¹)ᵀ := Matrix.inv_eq_right_inv <| by
    rw [← transpose_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      transpose_one]
  rw [leadingSquareBlock_transpose_eq, hinvT, Matrix.mul_apply]
  simp only [trailingRowsBlock_apply, transpose_apply, mulVec, dotProduct, Matrix.col_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **General variation-bounding unimodality of the column `ℓ_1` profile.**
Let `V : Matrix (Fin m) (Fin n) ℝ` with `m < n` satisfy `Vᵀ.IsSignConsistent m`,
`(rowForwardDiff Vᵀ).IsVariationBounding (m - 1)`, and `det V_{(:, 1:m)} ≠ 0`. Then the vector
`p_k = ‖V_{(:, 1:m)}⁻¹ *ᵥ V.col k‖₁` (`k ∈ Fin n`) is unimodal. -/
theorem isUnimodalFin_inv_mulVec_col_l1 {m n : ℕ} (hmn : m < n)
    {V : Matrix (Fin m) (Fin n) ℝ} (hSC : Vᵀ.IsSignConsistent m)
    (hVB : (rowForwardDiff Vᵀ).IsVariationBounding (m - 1))
    (hdet : (V.submatrix id (Fin.castLE hmn.le)).det ≠ 0) :
    IsUnimodalFin
      (fun k : Fin n ↦ vecL1Norm ((V.submatrix id (Fin.castLE hmn.le))⁻¹ *ᵥ V.col k)) := by
  let p : Fin n → ℝ := fun k ↦ vecL1Norm ((V.submatrix id (Fin.castLE hmn.le))⁻¹ *ᵥ V.col k)
  rw [Matrix.isUnimodalFin_iff_not_exists_neg_lt_pos_vecForwardDiff (by omega : 1 ≤ n)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rintro ⟨a, -, -, ha_neg, -⟩
    simp [vecL1Norm_def, vecForwardDiff_apply] at ha_neg
  · have hp_eq : p = pinvColL1Vec hmn.le V := (pinvColL1Vec_eq_inv_mulVec_col_l1 hmn.le hdet).symm
    have hrk_lead : (V.submatrix id (Fin.castLE hmn.le)).rank = m := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    have hp_lead : ∀ j : Fin m, p (Fin.castLE hmn.le j) = 1 := fun j ↦ by
      rw [hp_eq]; exact pinvColL1Vec_castLE_eq_one hmn.le hrk_lead j
    let W : Matrix (Fin n) (Fin m) ℝ := Vᵀ
    let W₀ : Matrix (Fin m) (Fin m) ℝ := leadingSquareBlock hmn.le W
    have hW₀_det : W₀.det ≠ 0 := by
      rw [show W₀ = (V.submatrix id (Fin.castLE hmn.le))ᵀ from leadingSquareBlock_transpose_eq _ _,
        det_transpose]
      exact hdet
    have hW₀_unit : IsUnit W₀ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hW₀_det)
    have hC_tn : (penaBlockMatrix hmn.le W).IsTotallyNonnegRect :=
      (Matrix.isSignConsistent_iff_isTotallyNonnegRect_penaBlockMatrix_of_det_ne_zero
        hm hmn W hW₀_det).mp hSC
    let ones : Fin m → ℝ := fun _ ↦ 1
    let Q : Matrix (Fin n) (Fin m) ℝ := W * W₀⁻¹ * signedAntidiag ℝ m
    let qVec : Fin n → ℝ := Q *ᵥ ones
    have hq_lead : ∀ i : Fin m, qVec (Fin.castLE hmn.le i) = (-1 : ℝ) ^ i.rev.1 := fun i ↦ by
      have hrow : ∀ j : Fin m, Q (Fin.castLE hmn.le i) j = signedAntidiag ℝ m i j := fun j ↦ by
        have := congr_fun (congr_fun
          (Matrix.mul_leadingSquareBlock_inv_mul_signedAntidiag_submatrix_leading hW₀_unit) i) j
        simpa [Q, W₀] using this
      calc qVec (Fin.castLE hmn.le i)
          = (signedAntidiag ℝ m *ᵥ ones) i := by simp [qVec, mulVec, dotProduct, ones, hrow]
        _ = (-1 : ℝ) ^ i.rev.1 := signedAntidiag_mulVec_ones_apply i
    have hq_trail : ∀ z : Fin (n - m),
        qVec ⟨m + z.1, by omega⟩ = p ⟨m + z.1, by omega⟩ := fun z ↦ by
      have hrow : ∀ j : Fin m, Q ⟨m + z.1, by omega⟩ j = penaBlockMatrix hmn.le W z j := fun j ↦ by
        simpa [Q, W₀] using congr_fun (congr_fun
          (Matrix.mul_leadingSquareBlock_inv_mul_signedAntidiag_submatrix_trailing hmn.le W) z) j
      have habs : ∀ j : Fin m, penaBlockMatrix hmn.le W z j =
          |((V.submatrix id (Fin.castLE hmn.le))⁻¹ *ᵥ V.col ⟨m + z.1, by omega⟩) j.rev| :=
        fun j ↦ by
          rw [← abs_of_nonneg (hC_tn.entry_nonneg z j), penaBlockMatrix_apply, abs_mul, abs_pow,
            abs_neg, abs_one, one_pow, mul_one,
            trailing_mul_leading_inv_apply_eq_inv_mulVec_col hmn.le hdet z j.rev]
      calc qVec ⟨m + z.1, by omega⟩
          = ∑ j : Fin m, penaBlockMatrix hmn.le W z j := by
              simp [qVec, mulVec, dotProduct, ones, hrow]
        _ = ∑ j : Fin m,
              |((V.submatrix id (Fin.castLE hmn.le))⁻¹ *ᵥ V.col ⟨m + z.1, by omega⟩) j.rev| :=
              Finset.sum_congr rfl fun j _ ↦ habs j
        _ = p ⟨m + z.1, by omega⟩ := by rw [← Equiv.sum_comp Fin.revPerm]; simp [p, vecL1Norm_def]
    have hp_eq_q_tail : ∀ k : Fin n, m - 1 ≤ k.1 → p k = qVec k := fun k hk ↦ by
      by_cases hkm : k.1 < m
      · have hkcast : k = Fin.castLE hmn.le ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hkcast, hp_lead, hq_lead]
        have hrev : (⟨m - 1, by omega⟩ : Fin m).rev.1 = 0 := by simp only [Fin.val_rev]; omega
        rw [hrev, pow_zero]
      · let z : Fin (n - m) := ⟨k.1 - m, by omega⟩
        have hk_add : k = ⟨m + z.1, by omega⟩ := Fin.ext (by dsimp [z]; omega)
        rw [hk_add, hq_trail z]
    have hdiff_zero : ∀ a : Fin (n - 1), a.1 < m - 1 → vecForwardDiff p a = 0 := fun a ha ↦ by
      have ha1 : (⟨a.1 + 1, by omega⟩ : Fin n) = Fin.castLE hmn.le ⟨a.1 + 1, by omega⟩ := rfl
      have ha0 : (⟨a.1, by omega⟩ : Fin n) = Fin.castLE hmn.le ⟨a.1, by omega⟩ := rfl
      rw [vecForwardDiff_apply, ha1, ha0, hp_lead, hp_lead, sub_self]
    have hdiff_q_lead : ∀ r : ℕ, (hr : r < m - 1) →
        vecForwardDiff qVec ⟨r, by omega⟩ = 2 * (-1 : ℝ) ^ (m - 2 - r) := fun r hr ↦ by
      have hr1 : (⟨r + 1, by omega⟩ : Fin n) = Fin.castLE hmn.le ⟨r + 1, by omega⟩ := rfl
      have hr0 : (⟨r, by omega⟩ : Fin n) = Fin.castLE hmn.le ⟨r, by omega⟩ := rfl
      rw [vecForwardDiff_apply, hr1, hr0, hq_lead, hq_lead,
        ← signedAntidiag_mulVec_ones_apply, ← signedAntidiag_mulVec_ones_apply]
      exact vecForwardDiff_signedAntidiag_ones (by omega)
    let u : Fin m → ℝ := (W₀⁻¹ * signedAntidiag ℝ m) *ᵥ ones
    have hq_var : signVariation (vecForwardDiff qVec) ≤ ((m - 1 : ℕ) : ℤ) := by
      have hWu : W *ᵥ u = qVec := by simp only [u, qVec, Q, Matrix.mul_assoc, mulVec_mulVec]
      rw [← hWu, ← rowForwardDiff_mulVec]
      exact hVB u (by have := Matrix.signVariation_le_pred u; omega)
    rintro ⟨a, b, hab, ha_neg, hb_pos⟩
    have ha_ge : m - 1 ≤ a.1 := by
      by_contra hlt; push Not at hlt; rw [hdiff_zero a hlt] at ha_neg; exact lt_irrefl 0 ha_neg
    have hb_ge : m - 1 ≤ b.1 := le_trans ha_ge hab.le
    have ha1_ge : m - 1 ≤ (⟨a.1 + 1, by omega⟩ : Fin n).1 := by dsimp; omega
    have hb1_ge : m - 1 ≤ (⟨b.1 + 1, by omega⟩ : Fin n).1 := by dsimp; omega
    have hda : vecForwardDiff qVec a < 0 := by
      rwa [vecForwardDiff_apply, ← hp_eq_q_tail _ ha1_ge, ← hp_eq_q_tail _ ha_ge,
        ← vecForwardDiff_apply]
    have hdb : 0 < vecForwardDiff qVec b := by
      rwa [vecForwardDiff_apply, ← hp_eq_q_tail _ hb1_ge, ← hp_eq_q_tail _ hb_ge,
        ← vecForwardDiff_apply]
    let γFun : Fin (m + 1) → Fin (n - 1) := fun r ↦
      if hr : r.1 < m - 1 then ⟨r.1, by omega⟩ else if r.1 = m - 1 then a else b
    have hγ_lt : ∀ (r : Fin (m + 1)) (hr : r.1 < m - 1), γFun r = ⟨r.1, by omega⟩ :=
      fun r hr ↦ by simp [γFun, hr]
    have hγ_eq : ∀ r : Fin (m + 1), r.1 = m - 1 → γFun r = a := fun r hr ↦ by simp [γFun, hr]
    have hγ_gt : ∀ r : Fin (m + 1), r.1 = m → γFun r = b := fun r hr ↦ by
      have h1 : ¬ m < m - 1 := by omega
      have h2 : m ≠ m - 1 := by omega
      simp [γFun, hr, h1, h2]
    have hγ_mono : StrictMono γFun := fun r₁ r₂ hr ↦ by
      have hr_val : r₁.1 < r₂.1 := hr
      by_cases h1 : r₁.1 < m - 1
      · rw [hγ_lt r₁ h1]
        by_cases h2 : r₂.1 < m - 1
        · rw [hγ_lt r₂ h2]; exact hr_val
        · by_cases h2e : r₂.1 = m - 1
          · rw [hγ_eq r₂ h2e]; change r₁.1 < a.1; omega
          · rw [hγ_gt r₂ (by omega)]; change r₁.1 < b.1; have : a.1 < b.1 := hab; omega
      · rw [hγ_eq r₁ (by omega), hγ_gt r₂ (by omega)]; exact hab
    let γ : Fin (m + 1) ↪o Fin (n - 1) := OrderEmbedding.ofStrictMono γFun hγ_mono
    have hγ_ne : ∀ r : Fin (m + 1), vecForwardDiff qVec (γ r) ≠ 0 := fun r ↦ by
      change vecForwardDiff qVec (γFun r) ≠ 0
      by_cases h1 : r.1 < m - 1
      · rw [hγ_lt r h1, hdiff_q_lead r.1 h1]
        exact mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))
      · by_cases h2 : r.1 = m - 1
        · rw [hγ_eq r h2]; exact hda.ne
        · rw [hγ_gt r (by omega)]; exact hdb.ne'
    have hγ_alt : ∀ r : Fin m,
        vecForwardDiff qVec (γ r.castSucc) * vecForwardDiff qVec (γ r.succ) < 0 := fun r ↦ by
      change vecForwardDiff qVec (γFun r.castSucc) * vecForwardDiff qVec (γFun r.succ) < 0
      have hrc : r.castSucc.1 = r.1 := rfl
      have hrs : r.succ.1 = r.1 + 1 := rfl
      by_cases hlt2 : r.1 + 1 < m - 1
      · have hlt1 : r.castSucc.1 < m - 1 := by omega
        have hlt2' : r.succ.1 < m - 1 := by omega
        rw [hγ_lt _ hlt1, hγ_lt _ hlt2', hdiff_q_lead _ hlt1, hdiff_q_lead _ hlt2']
        have hexp : m - 2 - r.castSucc.1 = (m - 2 - r.succ.1) + 1 := by omega
        rw [hexp, pow_succ]
        have hsq : ((-1 : ℝ) ^ (m - 2 - r.succ.1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith [hsq]
      · by_cases heq2 : r.1 + 1 = m - 1
        · have hlt1 : r.castSucc.1 < m - 1 := by omega
          rw [hγ_lt _ hlt1, hγ_eq _ (by omega), hdiff_q_lead _ hlt1]
          have hexp : m - 2 - r.castSucc.1 = 0 := by omega
          rw [hexp, pow_zero, mul_one]; linarith
        · rw [hγ_eq _ (by omega), hγ_gt _ (by omega)]
          exact mul_neg_of_neg_of_pos hda hdb
    have hm_le_var : (m : ℤ) ≤ signVariation (vecForwardDiff qVec) :=
      (Matrix.le_signVariation_iff_exists_alternating _ m).mpr ⟨γ, hγ_ne, hγ_alt⟩
    omega

/-- Restatement of the general variation-bounding unimodality theorem directly on
`pinvColL1Vec hmn.le V`. -/
theorem isUnimodalFin_pinvColL1Vec {m n : ℕ} (hmn : m < n)
    {V : Matrix (Fin m) (Fin n) ℝ} (hSC : Vᵀ.IsSignConsistent m)
    (hVB : (rowForwardDiff Vᵀ).IsVariationBounding (m - 1))
    (hdet : (V.submatrix id (Fin.castLE hmn.le)).det ≠ 0) :
    IsUnimodalFin (pinvColL1Vec hmn.le V) := by
  rw [pinvColL1Vec_eq_inv_mulVec_col_l1 hmn.le hdet]
  exact isUnimodalFin_inv_mulVec_col_l1 hmn hSC hVB hdet

/-- Monotone tail corollary of unimodality: under the hypotheses of `isUnimodalFin_pinvColL1Vec`,
if `pinvColL1Vec hmn.le V i₀ < 1` at some index `i₀`, then `m ≤ i₀.1` and
`pinvColL1Vec hmn.le V i < 1` for all `i ≥ i₀`. -/
theorem pinvColL1Vec_lt_one_tail_of_isUnimodal {m n : ℕ} (hmn : m < n)
    {V : Matrix (Fin m) (Fin n) ℝ} (hSC : Vᵀ.IsSignConsistent m)
    (hVB : (rowForwardDiff Vᵀ).IsVariationBounding (m - 1))
    (hdet : (V.submatrix id (Fin.castLE hmn.le)).det ≠ 0)
    {i₀ : Fin n} (hi₀ : pinvColL1Vec hmn.le V i₀ < 1) :
    m ≤ i₀.1 ∧ ∀ i : Fin n, i₀ ≤ i → pinvColL1Vec hmn.le V i < 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
    rw [pinvColL1Vec_eq_inv_mulVec_col_l1 hmn.le hdet]; simp [vecL1Norm_def]
  · have hrk : (V.submatrix id (Fin.castLE hmn.le)).rank = m := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    have hmi₀ : m ≤ i₀.1 := le_of_pinvColL1Vec_lt_one hmn.le hrk hi₀
    obtain ⟨k₀, hk₀⟩ := isUnimodalFin_pinvColL1Vec hmn hSC hVB hdet
    have hk₀_lt : k₀ < i₀ := by
      by_contra hnot; push Not at hnot
      let jLast : Fin m := ⟨m - 1, by omega⟩
      have hj_le_i₀ : Fin.castLE hmn.le jLast ≤ i₀ := by change m - 1 ≤ i₀.1; omega
      have h1_le : 1 ≤ pinvColL1Vec hmn.le V i₀ := by
        rw [← pinvColL1Vec_castLE_eq_one hmn.le hrk jLast]
        exact hk₀.mono_left hj_le_i₀ hnot
      linarith
    exact ⟨hmi₀, fun i hii₀ ↦ lt_of_le_of_lt (hk₀.anti_right hk₀_lt.le hii₀) hi₀⟩

/-- Monotone tail Basis Pursuit `(BP)` failure corollary: once `pinvColL1Vec hmn.le V i₀ < 1`,
every `ℓ_0` minimizer `uStar` supported on any column `i ≥ i₀` fails to solve `(BP)`. -/
theorem not_isBPMinimizer_tail_of_pinvColL1Vec_lt_one {m n : ℕ} (hmn : m < n)
    {V : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {uStar : Fin n → ℝ}
    (huStar : IsL0Minimizer V y uStar) (hSC : Vᵀ.IsSignConsistent m)
    (hVB : (rowForwardDiff Vᵀ).IsVariationBounding (m - 1))
    (hdet : (V.submatrix id (Fin.castLE hmn.le)).det ≠ 0)
    {i₀ i : Fin n} (hi₀ : pinvColL1Vec hmn.le V i₀ < 1) (hii₀ : i₀ ≤ i) (hui : uStar i ≠ 0) :
    ¬ IsBPMinimizer V y uStar := by
  have htail := (pinvColL1Vec_lt_one_tail_of_isUnimodal hmn hSC hVB hdet hi₀).2 i hii₀
  have hrk_lead : (V.submatrix id (Fin.castLE hmn.le)).rank = m := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hrk_V : V.rank = m := by
    have hle1 : (V.submatrix id (Fin.castLE hmn.le)).rank ≤ V.rank :=
      Matrix.rank_submatrix_le _ _ _
    have hle2 : V.rank ≤ m := by simpa using Matrix.rank_le_card_height V
    omega
  exact not_isBPMinimizer_of_isL0Minimizer_of_rank_eq hmn.le huStar hrk_lead hrk_V hui
    (by simpa only [pinvColL1Vec_apply] using htail)

end UnimodalTheorem

/-! ### Section 3: Pure Sign-Consistency, Rank-`r` Projection, and Diagonal Scaling -/

section RemarksAndScaling

private lemma rank_transpose_eq_of_leading_det_ne_zero {m n : ℕ} (hmn : m ≤ n)
    {V : Matrix (Fin m) (Fin n) ℝ} (hdet : (V.submatrix id (Fin.castLE hmn)).det ≠ 0) :
    Vᵀ.rank = m := by
  have hdetT : (leadingSquareBlock hmn Vᵀ).det ≠ 0 := by
    rw [leadingSquareBlock_transpose_eq, det_transpose]; exact hdet
  have hrk0 : (Vᵀ.submatrix (Fin.castLE hmn) id).rank = m := by
    simpa [leadingSquareBlock_def] using Matrix.rank_of_det_ne_zero hdetT
  have hle1 : (Vᵀ.submatrix (Fin.castLE hmn) id).rank ≤ Vᵀ.rank := Matrix.rank_submatrix_le _ _ _
  have hle2 : Vᵀ.rank ≤ m := by simpa using Matrix.rank_le_card_width Vᵀ
  omega

/-- Under `1 ≤ m < n` and `det V_{(:, 1:m)} ≠ 0`, `Vᵀ` is `m`-sign consistent if and only if `Vᵀ`
is `(m - 1)`-variation bounding. -/
theorem isSignConsistent_transpose_iff_isVariationBounding {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {V : Matrix (Fin m) (Fin n) ℝ} (hdet : (V.submatrix id (Fin.castLE hmn.le)).det ≠ 0) :
    Vᵀ.IsSignConsistent m ↔ Vᵀ.IsVariationBounding (m - 1) :=
  (Matrix.isVariationBounding_pred_iff_isSignConsistent_of_rank_eq hm hmn
    (rank_transpose_eq_of_leading_det_ne_zero hmn.le hdet)).symm

private lemma eq_const_of_vecForwardDiff_eq_zero {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℝ}
    (hw : vecForwardDiff w = 0) :
    w = fun _ ↦ w ⟨0, hn⟩ := by
  ext ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : w ⟨k + 1, hk⟩ - w ⟨k, by omega⟩ = 0 := by
      simpa [vecForwardDiff_apply] using congr_fun hw ⟨k, by omega⟩
    rw [sub_eq_zero.mp hstep, ih (by omega)]

/-- For a full-column-rank matrix `W : Matrix (Fin n) (Fin m) ℝ` (`W.rank = m`, `1 ≤ n`),
`rowForwardDiff W` has full column rank `m` if and only if no nonzero constant vector lies in the
column space `LinearMap.range W.mulVecLin`. -/
theorem rank_rowForwardDiff_eq_iff_forall_const_not_mem_range {n m : ℕ} (hn : 1 ≤ n)
    {W : Matrix (Fin n) (Fin m) ℝ} (hrk : W.rank = m) :
    (rowForwardDiff W).rank = m ↔
      ∀ c : ℝ, c ≠ 0 → (fun _ : Fin n ↦ c) ∉ LinearMap.range W.mulVecLin := by
  have hinj_W : Function.Injective W.mulVec :=
    W.rank_eq_card_iff_mulVec_injective.mp (by simpa using hrk)
  have hrk_iff : (rowForwardDiff W).rank = m ↔ Function.Injective (rowForwardDiff W).mulVec := by
    simpa using (rowForwardDiff W).rank_eq_card_iff_mulVec_injective
  rw [hrk_iff]
  refine ⟨fun hinj c hc ⟨u, hu⟩ ↦ ?_, fun hno u₁ u₂ hu ↦ ?_⟩
  · have hdiff0 : (rowForwardDiff W) *ᵥ u = 0 := by
      rw [rowForwardDiff_mulVec, show W *ᵥ u = fun _ ↦ c from hu]
      ext i; simp [vecForwardDiff_apply]
    have hu0 : u = 0 := hinj (by simpa using hdiff0)
    have hc0 : c = 0 := by
      have := congr_fun hu ⟨0, hn⟩
      simpa [hu0] using this.symm
    exact hc hc0
  · have hsub : vecForwardDiff (W *ᵥ (u₁ - u₂)) = 0 := by
      rw [← rowForwardDiff_mulVec, mulVec_sub, hu, sub_self]
    have hconst := eq_const_of_vecForwardDiff_eq_zero hn hsub
    let c : ℝ := (W *ᵥ (u₁ - u₂)) ⟨0, hn⟩
    by_cases hc : c = 0
    · have h0 : W *ᵥ (u₁ - u₂) = 0 := by ext i; simpa [c, hc] using congr_fun hconst i
      exact sub_eq_zero.mp (hinj_W (by rw [h0, mulVec_zero]))
    · exact (hno c hc ⟨u₁ - u₂, by ext i; simpa [c] using congr_fun hconst i⟩).elim

/-- Equivalent single-vector formulation: for `W.rank = m` and `1 ≤ n`,
`(rowForwardDiff W).rank = m` if and only if `(fun _ ↦ 1)` is not in `LinearMap.range W.mulVecLin`.
-/
theorem rank_rowForwardDiff_eq_iff_ones_not_mem_range {n m : ℕ} (hn : 1 ≤ n)
    {W : Matrix (Fin n) (Fin m) ℝ} (hrk : W.rank = m) :
    (rowForwardDiff W).rank = m ↔ (fun _ : Fin n ↦ (1 : ℝ)) ∉ LinearMap.range W.mulVecLin := by
  rw [rank_rowForwardDiff_eq_iff_forall_const_not_mem_range hn hrk]
  refine ⟨fun h ↦ h 1 one_ne_zero, fun h c hc ⟨u, hu⟩ ↦ h ⟨c⁻¹ • u, ?_⟩⟩
  ext i
  have hi := congr_fun hu i
  simp only [mulVecLin_apply] at hi ⊢
  rw [mulVec_smul, Pi.smul_apply, hi, smul_eq_mul, inv_mul_cancel₀ hc]

/-- When `1 ≤ m`, `m + 1 < n`, `det V_{(:, 1:m)} ≠ 0`, and `(fun _ ↦ 1)` is not in the column space
of `Vᵀ`, `(rowForwardDiff Vᵀ)` is `(m - 1)`-variation bounding if and only if `(rowForwardDiff Vᵀ)`
is `m`-sign consistent. -/
theorem isVariationBounding_rowForwardDiff_iff_isSignConsistent {m n : ℕ} (hm : 1 ≤ m)
    (hmn1 : m + 1 < n) {V : Matrix (Fin m) (Fin n) ℝ}
    (hdet : (V.submatrix id (Fin.castLE (by omega : m ≤ n))).det ≠ 0)
    (hones : (fun _ : Fin n ↦ (1 : ℝ)) ∉ LinearMap.range Vᵀ.mulVecLin) :
    (rowForwardDiff Vᵀ).IsVariationBounding (m - 1) ↔
      (rowForwardDiff Vᵀ).IsSignConsistent m := by
  have hrk_VT : Vᵀ.rank = m := rank_transpose_eq_of_leading_det_ne_zero (by omega) hdet
  have hrk_diff : (rowForwardDiff Vᵀ).rank = m :=
    (rank_rowForwardDiff_eq_iff_ones_not_mem_range (by omega) hrk_VT).mpr hones
  exact Matrix.isVariationBounding_pred_iff_isSignConsistent_of_rank_eq hm (by omega : m < n - 1)
    hrk_diff

/-- Pure sign-consistency specialization of unimodality: if `1 ≤ m`, `m + 1 < n`,
`Vᵀ.IsSignConsistent m`, `(rowForwardDiff Vᵀ).IsSignConsistent m`, `det V_{(:, 1:m)} ≠ 0`, and
`(fun _ ↦ 1) ∉ LinearMap.range Vᵀ.mulVecLin`, then `pinvColL1Vec (by omega : m ≤ n) V` is unimodal.
-/
theorem isUnimodalFin_pinvColL1Vec_of_isSignConsistent {m n : ℕ} (hm : 1 ≤ m)
    (hmn1 : m + 1 < n) {V : Matrix (Fin m) (Fin n) ℝ}
    (hSC : Vᵀ.IsSignConsistent m) (hSC_diff : (rowForwardDiff Vᵀ).IsSignConsistent m)
    (hdet : (V.submatrix id (Fin.castLE (by omega : m ≤ n))).det ≠ 0)
    (hones : (fun _ : Fin n ↦ (1 : ℝ)) ∉ LinearMap.range Vᵀ.mulVecLin) :
    IsUnimodalFin (pinvColL1Vec (by omega : m ≤ n) V) :=
  isUnimodalFin_pinvColL1Vec (by omega) hSC
    ((isVariationBounding_rowForwardDiff_iff_isSignConsistent hm hmn1 hdet hones).mpr hSC_diff) hdet

/-- Rank-`r` projection version of unimodality: when `V.rank = r` (`r < n`),
`V = V_{(:, 1:r)} * V_{(:, 1:r)}.pinv * V`, and `P = V_{(:, 1:r)}.pinv * V` satisfies
`Pᵀ.IsSignConsistent r` and `(rowForwardDiff Pᵀ).IsVariationBounding (r - 1)`, the profile
`pinvColL1Vec hr.le V` agrees with `pinvColL1Vec hr.le P` and is unimodal. -/
theorem isUnimodalFin_pinvColL1Vec_of_proj {m n r : ℕ} (hr : r < n)
    {V : Matrix (Fin m) (Fin n) ℝ} (hrk : V.rank = r)
    (hproj : V = (V.submatrix id (Fin.castLE hr.le)) * (V.submatrix id (Fin.castLE hr.le)).pinv * V)
    (hSC : ((V.submatrix id (Fin.castLE hr.le)).pinv * V)ᵀ.IsSignConsistent r)
    (hVB : (rowForwardDiff ((V.submatrix id (Fin.castLE hr.le)).pinv * V)ᵀ).IsVariationBounding
      (r - 1)) :
    pinvColL1Vec hr.le ((V.submatrix id (Fin.castLE hr.le)).pinv * V) = pinvColL1Vec hr.le V ∧
      IsUnimodalFin (pinvColL1Vec hr.le V) := by
  let Vr := V.submatrix id (Fin.castLE hr.le)
  let P : Matrix (Fin r) (Fin n) ℝ := Vr.pinv * V
  have hrk_Vr : Vr.rank = r := by
    have h1 : V.rank ≤ (Vr * Vr.pinv).rank := by
      conv_lhs => rw [hproj]
      exact Matrix.rank_mul_le_left (Vr * Vr.pinv) V
    have h2 : (Vr * Vr.pinv).rank ≤ Vr.rank := Matrix.rank_mul_le_left Vr Vr.pinv
    have h3 : Vr.rank ≤ r := by simpa using Matrix.rank_le_card_width Vr
    omega
  have hinj : Function.Injective Vr.mulVec :=
    Vr.rank_eq_card_iff_mulVec_injective.mp (by simpa using hrk_Vr)
  have hpinv_Vr : Vr.pinv * Vr = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ hinj ?_)
    change Vr *ᵥ ((Vr.pinv * Vr) *ᵥ x) = Vr *ᵥ ((1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ x)
    rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, one_mulVec]
  have hP_lead : P.submatrix id (Fin.castLE hr.le) = 1 := by
    ext i j; change (Vr.pinv * Vr) i j = (1 : Matrix (Fin r) (Fin r) ℝ) i j; rw [hpinv_Vr]
  have hP_det : (P.submatrix id (Fin.castLE hr.le)).det ≠ 0 := by rw [hP_lead, det_one]; norm_num
  have hp_eq : pinvColL1Vec hr.le P = pinvColL1Vec hr.le V := by
    ext k
    rw [pinvColL1Vec_apply, pinvColL1Vec_apply, hP_lead, Matrix.pinv_one, one_mulVec]
    rfl
  exact ⟨hp_eq, hp_eq ▸ isUnimodalFin_pinvColL1Vec hr hSC hVB hP_det⟩

private lemma diagonal_mul_inv_eq_one {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0) :
    diagonal d * diagonal (fun j ↦ (d j)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal]; ext i j
  rcases eq_or_ne i j with rfl | hij <;> [simp [hd i]; simp [hij]]

private lemma diagonal_inv_eq {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun j ↦ (d j)⁻¹) :=
  Matrix.inv_eq_right_inv (diagonal_mul_inv_eq_one hd)

/-- Nonzero diagonal scaling preserves the `ℓ_0` count: for `T = diagonal d` with `∀ j, d j ≠ 0`,
`‖T⁻¹ *ᵥ u‖₀ = ‖u‖₀`. -/
theorem vecL0Count_diagonal_inv_mulVec {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0)
    (u : Fin n → ℝ) :
    vecL0Count ((diagonal d)⁻¹ *ᵥ u) = vecL0Count u := by
  classical
  rw [vecL0Count_def, vecL0Count_def, diagonal_inv_eq hd]
  congr 1; ext j; simp [mulVec_diagonal, hd j]

/-- Nonzero diagonal column scaling invariance of the `(ℓ_0)` sparse optimization problem: for
`T = diagonal d` with `∀ j, d j ≠ 0`, `T⁻¹ *ᵥ u` solves `(ℓ_0)` for `(V * T, y)` if and only if
`u` solves `(ℓ_0)` for `(V, y)`. -/
theorem isL0Minimizer_mul_diagonal_iff {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0) (u : Fin n → ℝ) :
    IsL0Minimizer (V * diagonal d) y ((diagonal d)⁻¹ *ᵥ u) ↔ IsL0Minimizer V y u := by
  have hd_mul_inv : diagonal d * (diagonal d)⁻¹ = 1 := by
    rw [diagonal_inv_eq hd]; exact diagonal_mul_inv_eq_one hd
  have hd_inv_mul : (diagonal d)⁻¹ * diagonal d = 1 := by
    rw [diagonal_inv_eq hd, diagonal_mul_diagonal]; ext i j
    rcases eq_or_ne i j with rfl | hij <;> [simp [hd i]; simp [hij]]
  have hfeas_eq : ∀ w : Fin n → ℝ, (V * diagonal d) *ᵥ ((diagonal d)⁻¹ *ᵥ w) = V *ᵥ w := fun w ↦ by
    rw [mulVec_mulVec, Matrix.mul_assoc, hd_mul_inv, Matrix.mul_one]
  rw [isL0Minimizer_iff, isL0Minimizer_iff, hfeas_eq u, vecL0Count_diagonal_inv_mulVec hd u]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, fun v hv ↦ ?_⟩, fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, fun w hw ↦ ?_⟩⟩
  · rw [← vecL0Count_diagonal_inv_mulVec hd v]
    exact hmin ((diagonal d)⁻¹ *ᵥ v) (by rw [hfeas_eq v, hv])
  · have hw_eq : w = (diagonal d)⁻¹ *ᵥ (diagonal d *ᵥ w) := by
      rw [mulVec_mulVec, hd_inv_mul, one_mulVec]
    rw [hw_eq, vecL0Count_diagonal_inv_mulVec hd (diagonal d *ᵥ w)]
    exact hmin (diagonal d *ᵥ w) (by rwa [mulVec_mulVec])

/-- Right multiplication of `C^N(diag(x), 1_m)` by the alternating-sign diagonal matrix
`T = diagonal (fun j : Fin N ↦ (-1) ^ j.1)` produces `C^N(diag(-x), 1_m)`. -/
theorem extControllabilityMatrix_diagonal_mul_altSign {m N : ℕ} {R : Type*} [CommRing R]
    (x : Fin m → R) :
    extControllabilityMatrix N (diagonal x) (fun _ ↦ 1) *
        diagonal (fun j : Fin N ↦ (-1 : R) ^ j.1) =
      extControllabilityMatrix N (diagonal (-x)) (fun _ ↦ 1) := by
  rw [extControllabilityMatrix_diagonal_ones_eq_vandermondeRect,
    extControllabilityMatrix_diagonal_ones_eq_vandermondeRect]
  ext i j
  rw [mul_diagonal, vandermondeRect_apply, vandermondeRect_apply, Pi.neg_apply, ← mul_pow]
  ring

/-- For nonpositive poles `x_i ≤ 0` ordered either monotone or antitone and `m ≤ N`, multiplying
`C^N(diag(x), 1_m)` on the right by `T = diagonal (fun j : Fin N ↦ (-1) ^ j.1)` yields an `m`-sign
consistent matrix. -/
theorem isSignConsistent_extControllabilityMatrix_neg_diagonal_mul_altSign {m N : ℕ}
    (hmN : m ≤ N) {x : Fin m → ℝ} (hx_nonpos : ∀ i, x i ≤ 0) (hord : Monotone x ∨ Antitone x) :
    (extControllabilityMatrix N (diagonal x) (fun _ ↦ 1) *
      diagonal (fun j : Fin N ↦ (-1 : ℝ) ^ j.1)).IsSignConsistent m := by
  rw [extControllabilityMatrix_diagonal_mul_altSign,
    extControllabilityMatrix_diagonal_ones_eq_vandermondeRect]
  have hnn : ∀ i, 0 ≤ (-x) i := fun i ↦ neg_nonneg.mpr (hx_nonpos i)
  rcases hord with hmono | hanti
  · let y : Fin m → ℝ := fun i ↦ -x i.rev
    have hTN : (vandermondeRect y : Matrix (Fin m) (Fin N) ℝ).IsTotallyNonnegRect :=
      Matrix.isTotallyNonnegRect_vandermondeRect (fun i ↦ hnn i.rev) fun _ _ hi ↦
        neg_le_neg (hmono (Fin.rev_le_rev.mpr hi))
    let σ : Equiv.Perm (Fin m) := Fin.revPerm
    have hdet_y : ∀ J : Fin m ↪o Fin N,
        ((vandermondeRect y : Matrix (Fin m) (Fin N) ℝ).submatrix id J).det =
          (Equiv.Perm.sign σ : ℝ) *
            ((vandermondeRect (-x) : Matrix (Fin m) (Fin N) ℝ).submatrix id J).det := fun J ↦ by
      have hsub : (vandermondeRect y : Matrix (Fin m) (Fin N) ℝ).submatrix id J =
          ((vandermondeRect (-x) : Matrix (Fin m) (Fin N) ℝ).submatrix id J).submatrix σ id := by
        ext i j; simp [y, σ, vandermondeRect_apply]
      rw [hsub, det_permute]
    rw [isSignConsistent_fin_iff _ (le_min le_rfl hmN)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · refine Or.inl fun I J ↦ ?_
      rw [orderEmbedding_fin_self_unique I (OrderIso.refl (Fin m)).toOrderEmbedding,
        rectCompoundMatrix_apply]
      have hnn_J : 0 ≤ ((vandermondeRect y : Matrix (Fin m) (Fin N) ℝ).submatrix id J).det :=
        hTN strictMono_id J.strictMono
      rw [hdet_y J, hs] at hnn_J
      simpa using hnn_J
    · refine Or.inr fun I J ↦ ?_
      rw [orderEmbedding_fin_self_unique I (OrderIso.refl (Fin m)).toOrderEmbedding,
        rectCompoundMatrix_apply]
      have hnn_J : 0 ≤ ((vandermondeRect y : Matrix (Fin m) (Fin N) ℝ).submatrix id J).det :=
        hTN strictMono_id J.strictMono
      rw [hdet_y J, hs] at hnn_J
      simpa [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        Left.nonneg_neg_iff] using hnn_J
  · exact (Matrix.isTotallyNonnegRect_vandermondeRect hnn
      (fun _ _ hi ↦ neg_le_neg (hanti hi))).isSignConsistent_fin (le_min le_rfl hmN)

end RemarksAndScaling

/-! ### Section 4: Compressed Sensing Collocation Dictionary and Wronskian Sign Consistency -/

section CompressedSensingWronskian

/-- Linear combination `(X u)(t) = ∑ j, u_j f_j(t)` of a finite function dictionary
`f : Fin n → ℝ → ℝ` with coefficient vector `u : Fin n → ℝ`. -/
def dictEval {n : ℕ} (f : Fin n → ℝ → ℝ) (u : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin n, u j * f j t

/-- Definitional unfolding of `dictEval`. -/
theorem dictEval_def {n : ℕ} (f : Fin n → ℝ → ℝ) (u : Fin n → ℝ) (t : ℝ) :
    dictEval f u t = ∑ j : Fin n, u j * f j t := by rfl

/-- Pointwise evaluation of `dictEval`. -/
@[simp, grind =]
theorem dictEval_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (u : Fin n → ℝ) (t : ℝ) :
    dictEval f u t = ∑ j : Fin n, u j * f j t := by rfl

/-- Forward-difference dictionary `(Δ f)_j(t) = f_{j + 1}(t) - f_j(t)` (`j ∈ Fin (n - 1)`). -/
def dictForwardDiff {n : ℕ} (f : Fin n → ℝ → ℝ) : Fin (n - 1) → ℝ → ℝ :=
  fun j t ↦ f ⟨j.1 + 1, by omega⟩ t - f ⟨j.1, by omega⟩ t

/-- Definitional unfolding of `dictForwardDiff`. -/
theorem dictForwardDiff_def {n : ℕ} (f : Fin n → ℝ → ℝ) :
    dictForwardDiff f =
      fun (j : Fin (n - 1)) t ↦ f ⟨j.1 + 1, by omega⟩ t - f ⟨j.1, by omega⟩ t := by rfl

/-- Pointwise evaluation of `dictForwardDiff`. -/
@[simp, grind =]
theorem dictForwardDiff_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (j : Fin (n - 1)) (t : ℝ) :
    dictForwardDiff f j t = f ⟨j.1 + 1, by omega⟩ t - f ⟨j.1, by omega⟩ t := by rfl

/-- Sampling `dictEval f u` at nodes `t : Fin m → ℝ` produces `(collocationMatrix f t)ᵀ *ᵥ u`,
identifying the `m × n` measurement matrix `V` (`V_{i, j} = f_j(t_i)`) with
`(collocationMatrix f t)ᵀ` and `Vᵀ` with `collocationMatrix f t`. -/
@[simp]
theorem collocationMatrix_transpose_mulVec_eq_dictEval {n m : ℕ} (f : Fin n → ℝ → ℝ)
    (t : Fin m → ℝ) (u : Fin n → ℝ) :
    (collocationMatrix f t)ᵀ *ᵥ u = fun i : Fin m ↦ dictEval f u (t i) := by
  ext i
  simp only [mulVec, dotProduct, transpose_apply, collocationMatrix_apply, dictEval_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Applying `rowForwardDiff` to `collocationMatrix f t` equals the collocation matrix of
`dictForwardDiff f`. -/
@[simp]
theorem rowForwardDiff_collocationMatrix {n m : ℕ} (f : Fin n → ℝ → ℝ) (t : Fin m → ℝ) :
    rowForwardDiff (collocationMatrix f t) = collocationMatrix (dictForwardDiff f) t := by
  ext j i; simp

/-- On `(a, b)` where each `f j` is `C^{m - 1}` (`s ≤ m`), `rowForwardDiff` commutes with forming
`wronskianRect s f x`. -/
theorem rowForwardDiff_wronskianRect_of_contDiffOn {a b : ℝ} {n m s : ℕ} (hs : s ≤ m)
    {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    rowForwardDiff (wronskianRect s f x) = wronskianRect s (dictForwardDiff f) x := by
  ext j k
  rw [rowForwardDiff_apply, wronskianRect_apply, wronskianRect_apply, wronskianRect_apply]
  have hmem : Set.Ioo a b ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
  have hk_le : (k.1 : WithTop ℕ∞) ≤ ((m - 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
  exact (iteratedDeriv_sub
    (((hf ⟨j.1 + 1, by omega⟩ x hx).contDiffAt hmem).of_le hk_le)
    (((hf ⟨j.1, by omega⟩ x hx).contDiffAt hmem).of_le hk_le)).symm

/-- **Wronskian criterion for strict `m`-sign consistency of `collocationMatrix f t` on `(a, b)`.**
-/
theorem isStrictlySignConsistent_collocation_of_wronskian {a b : ℝ} {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) {f : Fin n → ℝ → ℝ}
    (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (hlow : ∀ k : ℕ, 1 ≤ k → (hk : k < m) →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n),
        0 < ((wronskianRect m f x).contiguousSubmatrix k hi (by omega : 0 + k ≤ m)).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n),
        ((wronskianRect m f x).contiguousSubmatrix k hi (by omega : 0 + k ≤ m)).det < 0))
    (htop :
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        0 < ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det < 0))
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Ioo a b) :
    (collocationMatrix f t).IsStrictlySignConsistent m := by
  refine Matrix.isStrictlySignConsistent_collocationMatrix_of_wronskian hm hmn.le hf
    (fun k hk1 hkm ↦ (hlow k hk1 hkm).imp (fun h x hx i₀ hi ↦ ?_) (fun h x hx i₀ hi ↦ ?_))
    htop ht ht_mem <;>
    (rw [← Matrix.contiguousSubmatrix_wronskianRect_eq (m := m) f x hi (by omega)
        (Nat.zero_add k).le]; exact h x hx hi)

/-- **Wronskian criterion for non-strict `m`-sign consistency of `collocationMatrix f t` on
`[a, b]`.** -/
theorem isSignConsistent_collocation_of_wronskian_Icc {a b : ℝ} (hab : a < b) {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) {f : Fin n → ℝ → ℝ}
    (hf_cont : ∀ j, ContinuousOn (f j) (Set.Icc a b))
    (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (hlow : ∀ k : ℕ, 1 ≤ k → (hk : k < m) →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n),
        0 < ((wronskianRect m f x).contiguousSubmatrix k hi (by omega : 0 + k ≤ m)).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n),
        ((wronskianRect m f x).contiguousSubmatrix k hi (by omega : 0 + k ≤ m)).det < 0))
    (htop :
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        0 ≤ ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det ≤ 0))
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Icc a b) :
    (collocationMatrix f t).IsSignConsistent m := by
  refine Matrix.isSignConsistent_collocationMatrix_of_wronskian_Icc hab hm hmn.le hf_cont hf
    (fun k hk1 hkm ↦ (hlow k hk1 hkm).imp (fun h x hx i₀ hi ↦ ?_) (fun h x hx i₀ hi ↦ ?_))
    htop ht ht_mem <;>
    (rw [← Matrix.contiguousSubmatrix_wronskianRect_eq (m := m) f x hi (by omega)
        (Nat.zero_add k).le]; exact h x hx hi)

/-- **Wronskian criterion for strict `m`-sign consistency of
`rowForwardDiff (collocationMatrix f t)` on `(a, b)`.** -/
theorem isStrictlySignConsistent_rowForwardDiff_collocation_of_wronskian {a b : ℝ} {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) {f : Fin n → ℝ → ℝ}
    (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (hlow : ∀ k : ℕ, 1 ≤ k → (hk : k < m) →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n - 1),
        0 < ((rowForwardDiff (wronskianRect m f x)).contiguousSubmatrix k hi
          (by omega : 0 + k ≤ m)).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n - 1),
        ((rowForwardDiff (wronskianRect m f x)).contiguousSubmatrix k hi
          (by omega : 0 + k ≤ m)).det < 0))
    (htop :
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n - 1),
        0 < ((rowForwardDiff (wronskianRect m f x)).contiguousSubmatrix m hi
          (Nat.zero_add m).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n - 1),
        ((rowForwardDiff (wronskianRect m f x)).contiguousSubmatrix m hi
          (Nat.zero_add m).le).det < 0))
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Ioo a b) :
    (rowForwardDiff (collocationMatrix f t)).IsStrictlySignConsistent m := by
  rw [rowForwardDiff_collocationMatrix]
  have hcd_diff : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (dictForwardDiff f j) (Set.Ioo a b) := fun j ↦ by
    rw [dictForwardDiff_def]; exact (hf ⟨j.1 + 1, by omega⟩).sub (hf ⟨j.1, by omega⟩)
  refine Matrix.isStrictlySignConsistent_collocationMatrix_of_wronskian (f := dictForwardDiff f)
    hm (by omega : m ≤ n - 1) hcd_diff
    (fun k hk1 hkm ↦ (hlow k hk1 hkm).imp (fun h x hx i₀ hi ↦ ?_) (fun h x hx i₀ hi ↦ ?_))
    (htop.imp (fun h x hx i₀ hi ↦ ?_) (fun h x hx i₀ hi ↦ ?_)) ht ht_mem
  · rw [← Matrix.contiguousSubmatrix_wronskianRect_eq (m := m) _ x hi (by omega)
      (Nat.zero_add k).le, ← rowForwardDiff_wronskianRect_of_contDiffOn le_rfl hf hx]
    exact h x hx hi
  · rw [← Matrix.contiguousSubmatrix_wronskianRect_eq (m := m) _ x hi (by omega)
      (Nat.zero_add k).le, ← rowForwardDiff_wronskianRect_of_contDiffOn le_rfl hf hx]
    exact h x hx hi
  · rw [← rowForwardDiff_wronskianRect_of_contDiffOn le_rfl hf hx]; exact h x hx hi
  · rw [← rowForwardDiff_wronskianRect_of_contDiffOn le_rfl hf hx]; exact h x hx hi

/-- **Wronskian criterion for non-strict `m`-sign consistency of
`rowForwardDiff (collocationMatrix f t)` on `[a, b]`.** -/
theorem isSignConsistent_rowForwardDiff_collocation_of_wronskian_Icc {a b : ℝ} (hab : a < b)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {f : Fin n → ℝ → ℝ}
    (hf_cont : ∀ j, ContinuousOn (f j) (Set.Icc a b))
    (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (hlow : ∀ k : ℕ, 1 ≤ k → (hk : k < m) →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n - 1),
        0 < ((rowForwardDiff (wronskianRect m f x)).contiguousSubmatrix k hi
          (by omega : 0 + k ≤ m)).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n - 1),
        ((rowForwardDiff (wronskianRect m f x)).contiguousSubmatrix k hi
          (by omega : 0 + k ≤ m)).det < 0))
    (htop :
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n - 1),
        0 ≤ ((rowForwardDiff (wronskianRect m f x)).contiguousSubmatrix m hi
          (Nat.zero_add m).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n - 1),
        ((rowForwardDiff (wronskianRect m f x)).contiguousSubmatrix m hi
          (Nat.zero_add m).le).det ≤ 0))
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Icc a b) :
    (rowForwardDiff (collocationMatrix f t)).IsSignConsistent m := by
  rw [rowForwardDiff_collocationMatrix]
  have hcont_diff : ∀ j, ContinuousOn (dictForwardDiff f j) (Set.Icc a b) := fun j ↦ by
    rw [dictForwardDiff_def]; exact (hf_cont ⟨j.1 + 1, by omega⟩).sub (hf_cont ⟨j.1, by omega⟩)
  have hcd_diff : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (dictForwardDiff f j) (Set.Ioo a b) := fun j ↦ by
    rw [dictForwardDiff_def]; exact (hf ⟨j.1 + 1, by omega⟩).sub (hf ⟨j.1, by omega⟩)
  refine Matrix.isSignConsistent_collocationMatrix_of_wronskian_Icc (f := dictForwardDiff f)
    hab hm (by omega : m ≤ n - 1) hcont_diff hcd_diff
    (fun k hk1 hkm ↦ (hlow k hk1 hkm).imp (fun h x hx i₀ hi ↦ ?_) (fun h x hx i₀ hi ↦ ?_))
    (htop.imp (fun h x hx i₀ hi ↦ ?_) (fun h x hx i₀ hi ↦ ?_)) ht ht_mem
  · rw [← Matrix.contiguousSubmatrix_wronskianRect_eq (m := m) _ x hi (by omega)
      (Nat.zero_add k).le, ← rowForwardDiff_wronskianRect_of_contDiffOn le_rfl hf hx]
    exact h x hx hi
  · rw [← Matrix.contiguousSubmatrix_wronskianRect_eq (m := m) _ x hi (by omega)
      (Nat.zero_add k).le, ← rowForwardDiff_wronskianRect_of_contDiffOn le_rfl hf hx]
    exact h x hx hi
  · rw [← rowForwardDiff_wronskianRect_of_contDiffOn le_rfl hf hx]; exact h x hx hi
  · rw [← rowForwardDiff_wronskianRect_of_contDiffOn le_rfl hf hx]; exact h x hx hi

/-- Compressed-sensing unimodality bridge on `(collocationMatrix f t)ᵀ`. -/
theorem isUnimodalFin_collocation_pinvColL1Vec {n m : ℕ} (hmn : m < n)
    (f : Fin n → ℝ → ℝ) (t : Fin m → ℝ)
    (hSC : (collocationMatrix f t).IsSignConsistent m)
    (hVB : (rowForwardDiff (collocationMatrix f t)).IsVariationBounding (m - 1))
    (hdet : (collocationMatrix (f ∘ Fin.castLE hmn.le) t).det ≠ 0) :
    IsUnimodalFin (pinvColL1Vec hmn.le (collocationMatrix f t)ᵀ) := by
  have hdet' : (((collocationMatrix f t)ᵀ).submatrix id (Fin.castLE hmn.le)).det ≠ 0 := by
    rw [← det_transpose]
    have hsub : (((collocationMatrix f t)ᵀ).submatrix id (Fin.castLE hmn.le))ᵀ =
        collocationMatrix (f ∘ Fin.castLE hmn.le) t := by ext j i; simp [collocationMatrix_apply]
    rwa [hsub]
  exact isUnimodalFin_pinvColL1Vec hmn (by simpa using hSC) (by simpa using hVB) hdet'

end CompressedSensingWronskian

/-! ### Section 5: Confluent Vandermonde, Closed-Boundary Counterexample, and Exponentials -/

section Dictionaries

/-- Cubic monomial dictionary `(1, t, t^2, t^3)` (`n = 4`). -/
def monomial4Dict : Fin 4 → ℝ → ℝ := fun j t ↦ t ^ j.1

/-- Definitional unfolding of `monomial4Dict`. -/
theorem monomial4Dict_def : monomial4Dict = fun (j : Fin 4) (t : ℝ) ↦ t ^ j.1 := by rfl

/-- Pointwise evaluation of `monomial4Dict`. -/
@[simp, grind =]
theorem monomial4Dict_apply (j : Fin 4) (t : ℝ) : monomial4Dict j t = t ^ j.1 := by rfl

private lemma iteratedDeriv_monomial4Dict (j : Fin 4) (k : Fin 3) (t : ℝ) :
    iteratedDeriv k.1 (monomial4Dict j) t =
      match j.1, k.1 with
      | 0, 0 => 1 | 0, _ => 0
      | 1, 0 => t | 1, 1 => 1 | 1, _ => 0
      | 2, 0 => t ^ 2 | 2, 1 => 2 * t | 2, _ => 2
      | _, 0 => t ^ 3 | _, 1 => 3 * t ^ 2 | _, _ => 6 * t := by
  have hdpow : ∀ p : ℕ, deriv (fun s : ℝ ↦ s ^ p) = fun s ↦ (p : ℝ) * s ^ (p - 1) :=
    fun p ↦ by ext s; simp
  have hdcmul : ∀ (c : ℝ) (p : ℕ),
      deriv (fun s : ℝ ↦ c * s ^ p) = fun s ↦ c * ((p : ℝ) * s ^ (p - 1)) :=
    fun c p ↦ by ext s; simp
  rw [monomial4Dict_def]
  fin_cases k
  · fin_cases j <;> simp
  · fin_cases j <;> (simp only [iteratedDeriv_one, hdpow]; ring)
  · fin_cases j <;> (simp only [iteratedDeriv_succ, iteratedDeriv_zero, hdpow, hdcmul]; ring)

/-- Explicit `4 × 3` Wronskian matrix `X_*ᵀ(t)` of `(1, t, t^2, t^3)`. -/
theorem monomial4Wronskian_eq (t : ℝ) :
    wronskianRect 3 monomial4Dict t =
      Matrix.of ![![1, 0, 0], ![t, 1, 0], ![t ^ 2, 2 * t, 2], ![t ^ 3, 3 * t ^ 2, 6 * t]] := by
  ext j k; rw [wronskianRect_apply, iteratedDeriv_monomial4Dict]
  fin_cases j <;> fin_cases k <;> simp

/-- Explicit `3 × 3` forward-difference Wronskian matrix `Δ X_*ᵀ(t)` of `(1, t, t^2, t^3)`. -/
theorem monomial4ForwardDiffWronskian_eq (t : ℝ) :
    rowForwardDiff (wronskianRect 3 monomial4Dict t) =
      Matrix.of ![![t - 1, 1, 0], ![t * (t - 1), 2 * t - 1, 2],
        ![t ^ 2 * (t - 1), t * (3 * t - 2), 6 * t - 2]] := by
  rw [monomial4Wronskian_eq]; ext j k
  fin_cases j <;> fin_cases k <;> simp [rowForwardDiff_apply] <;> ring

/-- Consecutive `2 × 2` leading minors of `wronskianRect 3 monomial4Dict t` (`1`, `t^2`, `t^4`). -/
theorem monomial4Wronskian_det_two (t : ℝ) :
    ((wronskianRect 3 monomial4Dict t).contiguousSubmatrix 2
        (i₀ := 0) (j₀ := 0) (by decide) (by decide)).det = 1 ∧
      ((wronskianRect 3 monomial4Dict t).contiguousSubmatrix 2
        (i₀ := 1) (j₀ := 0) (by decide) (by decide)).det = t ^ 2 ∧
      ((wronskianRect 3 monomial4Dict t).contiguousSubmatrix 2
        (i₀ := 2) (j₀ := 0) (by decide) (by decide)).det = t ^ 4 := by
  rw [monomial4Wronskian_eq]
  refine ⟨by rw [det_fin_two]; simp [contiguousSubmatrix_apply],
    by rw [det_fin_two]; simp [contiguousSubmatrix_apply]; ring,
    by rw [det_fin_two]; simp [contiguousSubmatrix_apply]; ring⟩

/-- Consecutive `3 × 3` minors of `wronskianRect 3 monomial4Dict t` (`2` and `2 * t^3`). -/
theorem monomial4Wronskian_det_three (t : ℝ) :
    ((wronskianRect 3 monomial4Dict t).contiguousSubmatrix 3
        (i₀ := 0) (j₀ := 0) (by decide) (by decide)).det = 2 ∧
      ((wronskianRect 3 monomial4Dict t).contiguousSubmatrix 3
        (i₀ := 1) (j₀ := 0) (by decide) (by decide)).det = 2 * t ^ 3 := by
  rw [monomial4Wronskian_eq]
  refine ⟨by rw [det_fin_three]; simp [contiguousSubmatrix_apply],
    by rw [det_fin_three]; simp [contiguousSubmatrix_apply]; ring⟩

/-- Consecutive `2 × 2` leading minors of `rowForwardDiff (wronskianRect 3 monomial4Dict t)`
(`(t - 1)^2` and `t^2 * (t - 1)^2`). -/
theorem monomial4ForwardDiffWronskian_det_two (t : ℝ) :
    ((rowForwardDiff (wronskianRect 3 monomial4Dict t)).contiguousSubmatrix 2
        (i₀ := 0) (j₀ := 0) (by decide) (by decide)).det = (t - 1) ^ 2 ∧
      ((rowForwardDiff (wronskianRect 3 monomial4Dict t)).contiguousSubmatrix 2
        (i₀ := 1) (j₀ := 0) (by decide) (by decide)).det = t ^ 2 * (t - 1) ^ 2 := by
  rw [monomial4ForwardDiffWronskian_eq]
  refine ⟨?_, ?_⟩ <;> (rw [det_fin_two]; simp [contiguousSubmatrix_apply]; ring)

/-- The `3 × 3` minor of `rowForwardDiff (wronskianRect 3 monomial4Dict t)` (`2 * (t - 1)^3`). -/
theorem monomial4ForwardDiffWronskian_det_three (t : ℝ) :
    ((rowForwardDiff (wronskianRect 3 monomial4Dict t)).contiguousSubmatrix 3
        (i₀ := 0) (j₀ := 0) (by decide) (by decide)).det = 2 * (t - 1) ^ 3 := by
  rw [monomial4ForwardDiffWronskian_eq, det_fin_three]; simp [contiguousSubmatrix_apply]; ring

/-- **Counterexample to closed-simplex strict `SSC_3` in the Wronskian proposition.**
On `(0, 1)`, `monomial4Dict = (1, t, t^2, t^3)` (`n = 4, m = 3`) is smooth on `(0, 1)`, continuous
on `[0, 1]`, and has strictly positive consecutive `k × k` leading Wronskian minors for every
`1 ≤ k ≤ 3` across `(0, 1)`. Yet at the boundary-touching node triple `t = ![0, 1/2, 1]`
(`0 ≤ t_0 < t_1 < t_2 ≤ 1`), `collocationMatrix monomial4Dict t` lies in `SC_3` but **not** in
`SSC_3` because its minor on rows `![1, 2, 3]` vanishes. -/
theorem closedSimplexStrictSSCCounterexample :
    (∀ j : Fin 4, ContinuousOn (monomial4Dict j) (Set.Icc 0 1)) ∧
      (∀ j : Fin 4, ContDiffOn ℝ (3 - 1 : ℕ) (monomial4Dict j) (Set.Ioo 0 1)) ∧
      (∀ k : ℕ, 1 ≤ k → (hk : k ≤ 3) → ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ 4),
        0 < ((wronskianRect 3 monomial4Dict x).contiguousSubmatrix k hi
          (by omega : 0 + k ≤ 3)).det) ∧
      StrictMono (![0, (1 / 2 : ℝ), 1] : Fin 3 → ℝ) ∧
      (∀ c : Fin 3, (![0, (1 / 2 : ℝ), 1] : Fin 3 → ℝ) c ∈ Set.Icc (0 : ℝ) 1) ∧
      (collocationMatrix monomial4Dict ![0, 1 / 2, 1]).IsSignConsistent 3 ∧
      ((collocationMatrix monomial4Dict ![0, 1 / 2, 1]).submatrix ![1, 2, 3] id).det = 0 ∧
      ¬ (collocationMatrix monomial4Dict ![0, 1 / 2, 1]).IsStrictlySignConsistent 3 := by
  have hcont : ∀ j : Fin 4, ContinuousOn (monomial4Dict j) (Set.Icc 0 1) :=
    fun j ↦ by rw [monomial4Dict_def]; exact (continuous_pow j.1).continuousOn
  have hcd : ∀ j : Fin 4, ContDiffOn ℝ (3 - 1 : ℕ) (monomial4Dict j) (Set.Ioo 0 1) :=
    fun j ↦ by rw [monomial4Dict_def]; exact (contDiff_id.pow j.1).contDiffOn
  have hminors : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ 3) → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ 4),
        0 < ((wronskianRect 3 monomial4Dict x).contiguousSubmatrix k hi
          (by omega : 0 + k ≤ 3)).det := by
    intro k hk1 hk3 x ⟨hx0, _⟩ i₀ hi
    interval_cases k
    · rw [monomial4Wronskian_eq, det_fin_one, contiguousSubmatrix_apply]
      have : i₀ < 4 := by omega
      interval_cases i₀ <;>
        [norm_num; simpa using hx0; simpa using pow_pos hx0 2; simpa using pow_pos hx0 3]
    · have h2 := monomial4Wronskian_det_two x
      have : i₀ < 3 := by omega
      interval_cases i₀ <;>
        [exact h2.1 ▸ zero_lt_one; exact h2.2.1 ▸ pow_pos hx0 2; exact h2.2.2 ▸ pow_pos hx0 4]
    · have h3 := monomial4Wronskian_det_three x
      have : i₀ < 2 := by omega
      interval_cases i₀ <;> [exact h3.1 ▸ zero_lt_two; (rw [h3.2]; linarith [pow_pos hx0 3])]
  have ht_mono : StrictMono (![0, (1 / 2 : ℝ), 1] : Fin 3 → ℝ) := fun a b hab ↦ by
    (fin_cases a <;> fin_cases b <;> simp_all); norm_num
  have ht_mem : ∀ c : Fin 3, (![0, (1 / 2 : ℝ), 1] : Fin 3 → ℝ) c ∈ Set.Icc (0 : ℝ) 1 :=
    fun c ↦ by fin_cases c <;> norm_num
  have hSC : (collocationMatrix monomial4Dict ![0, 1 / 2, 1]).IsSignConsistent 3 :=
    isSignConsistent_collocation_of_wronskian_Icc (by norm_num : (0 : ℝ) < 1) (by decide)
      (by decide) hcont hcd
      (fun k hk1 hkm ↦ Or.inl fun x hx i₀ hi ↦ hminors k hk1 hkm.le x hx hi)
      (Or.inl fun x hx i₀ hi ↦ (hminors 3 (by decide) le_rfl x hx hi).le) ht_mono ht_mem
  have hdet0 : ((collocationMatrix monomial4Dict ![0, 1 / 2, 1]).submatrix ![1, 2, 3] id).det =
      0 := by rw [det_fin_three]; norm_num [collocationMatrix_apply]
  refine ⟨hcont, hcd, hminors, ht_mono, ht_mem, hSC, hdet0, fun hSSC ↦ ?_⟩
  rw [isStrictlySignConsistent_fin_iff _ (by decide)] at hSSC
  let I : Fin 3 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![1, 2, 3] (by decide)
  let J : Fin 3 ↪o Fin 3 := (OrderIso.refl (Fin 3)).toOrderEmbedding
  have hz : rectCompoundMatrix 3 (collocationMatrix monomial4Dict ![0, 1 / 2, 1]) I J = 0 := by
    simpa [rectCompoundMatrix_apply, I, J] using hdet0
  rcases hSSC with hpos | hneg <;> [linarith [hpos I J]; linarith [hneg I J]]

/-- For the general monomial dictionary `f_j(s) = s^j` (`j ∈ Fin n`), `collocationMatrix` equals
`(vandermondeRect t)ᵀ`. -/
theorem collocationMatrix_monomial_eq_vandermondeRect_transpose {n m : ℕ} (t : Fin m → ℝ) :
    collocationMatrix (fun (j : Fin n) (s : ℝ) ↦ s ^ j.1) t =
      (vandermondeRect t : Matrix (Fin m) (Fin n) ℝ)ᵀ := by
  ext j i; simp [collocationMatrix_apply, vandermondeRect_apply]

/-- Applying `rowForwardDiff` to the monomial collocation matrix factors as the `(n - 1) × m`
monomial collocation matrix right-multiplied by `diagonal (fun i ↦ t i - 1)`. -/
theorem rowForwardDiff_collocationMatrix_monomial_eq {n m : ℕ} (t : Fin m → ℝ) :
    rowForwardDiff (collocationMatrix (fun (j : Fin n) (s : ℝ) ↦ s ^ j.1) t) =
      collocationMatrix (fun (j : Fin (n - 1)) (s : ℝ) ↦ s ^ j.1) t *
        diagonal (fun i : Fin m ↦ t i - 1) := by
  ext j i
  rw [rowForwardDiff_apply, mul_diagonal, collocationMatrix_apply, collocationMatrix_apply,
    collocationMatrix_apply, pow_succ]
  ring

private lemma rectCompoundMatrix_mul_diagonal_apply {p m : ℕ} (M : Matrix (Fin p) (Fin m) ℝ)
    (d : Fin m → ℝ) (I : Fin m ↪o Fin p) (J : Fin m ↪o Fin m) :
    rectCompoundMatrix m (M * diagonal d) I J =
      rectCompoundMatrix m M I J * ∏ i : Fin m, d i := by
  rw [orderEmbedding_fin_self_unique J (OrderIso.refl (Fin m)).toOrderEmbedding,
    rectCompoundMatrix_apply, rectCompoundMatrix_apply]
  have hsub : (M * diagonal d).submatrix I (OrderIso.refl (Fin m)).toOrderEmbedding =
      M.submatrix I (OrderIso.refl (Fin m)).toOrderEmbedding * diagonal d := by
    ext a b; simp [mul_diagonal]
  rw [hsub, det_mul, det_diagonal]

private lemma isStrictlySignConsistent_mul_diagonal_of_ne_zero {p m : ℕ}
    (hpm : m ≤ p) {M : Matrix (Fin p) (Fin m) ℝ} (hM : M.IsStrictlySignConsistent m)
    {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    (M * diagonal d).IsStrictlySignConsistent m := by
  rw [isStrictlySignConsistent_fin_iff _ (le_min hpm le_rfl)] at hM ⊢
  rcases lt_or_gt_of_ne (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i) with hneg_d | hpos_d
  · exact hM.symm.imp
      (fun h I J ↦ (rectCompoundMatrix_mul_diagonal_apply M d I J).symm ▸
        mul_pos_of_neg_of_neg (h I J) hneg_d)
      (fun h I J ↦ (rectCompoundMatrix_mul_diagonal_apply M d I J).symm ▸
        mul_neg_of_pos_of_neg (h I J) hneg_d)
  · exact hM.imp
      (fun h I J ↦ (rectCompoundMatrix_mul_diagonal_apply M d I J).symm ▸ mul_pos (h I J) hpos_d)
      (fun h I J ↦ (rectCompoundMatrix_mul_diagonal_apply M d I J).symm ▸
        mul_neg_of_neg_of_pos (h I J) hpos_d)

private lemma isSignConsistent_mul_diagonal {p m : ℕ}
    (hpm : m ≤ p) {M : Matrix (Fin p) (Fin m) ℝ} (hM : M.IsSignConsistent m) (d : Fin m → ℝ) :
    (M * diagonal d).IsSignConsistent m := by
  rw [isSignConsistent_fin_iff _ (le_min hpm le_rfl)] at hM ⊢
  rcases le_total (∏ i : Fin m, d i) 0 with hneg_d | hpos_d
  · exact hM.symm.imp
      (fun h I J ↦ (rectCompoundMatrix_mul_diagonal_apply M d I J).symm ▸
        mul_nonneg_of_nonpos_of_nonpos (h I J) hneg_d)
      (fun h I J ↦ (rectCompoundMatrix_mul_diagonal_apply M d I J).symm ▸
        mul_nonpos_of_nonneg_of_nonpos (h I J) hneg_d)
  · exact hM.imp
      (fun h I J ↦ (rectCompoundMatrix_mul_diagonal_apply M d I J).symm ▸ mul_nonneg (h I J) hpos_d)
      (fun h I J ↦ (rectCompoundMatrix_mul_diagonal_apply M d I J).symm ▸
        mul_nonpos_of_nonpos_of_nonneg (h I J) hpos_d)

/-- For arbitrary `m ≤ n` and strictly increasing positive nodes `0 < t_0 < … < t_{m-1}`, the
monomial collocation matrix `collocationMatrix (fun j s ↦ s ^ j.1) t` lies in `SSC_m`. -/
theorem isStrictlySignConsistent_monomial_collocation {n m : ℕ} (hmn : m ≤ n)
    {t : Fin m → ℝ} (ht_pos : ∀ i, 0 < t i) (ht : StrictMono t) :
    (collocationMatrix (fun (j : Fin n) (s : ℝ) ↦ s ^ j.1) t).IsStrictlySignConsistent m := by
  rw [collocationMatrix_monomial_eq_vandermondeRect_transpose,
    isStrictlySignConsistent_transpose_iff]
  exact (Matrix.isTotallyPositive_vandermondeRect ht_pos ht).isStrictlySignConsistent_fin
    (le_min le_rfl hmn)

/-- For `m < n` and strictly increasing positive nodes `0 < t_0 < … < t_{m-1}` avoiding `1`,
`rowForwardDiff (collocationMatrix (fun j s ↦ s ^ j.1) t)` lies in `SSC_m`. -/
theorem isStrictlySignConsistent_rowForwardDiff_monomial_collocation {n m : ℕ} (hmn : m < n)
    {t : Fin m → ℝ} (ht_pos : ∀ i, 0 < t i) (ht_ne_one : ∀ i, t i ≠ 1) (ht : StrictMono t) :
    (rowForwardDiff
      (collocationMatrix (fun (j : Fin n) (s : ℝ) ↦ s ^ j.1) t)).IsStrictlySignConsistent m := by
  rw [rowForwardDiff_collocationMatrix_monomial_eq]
  exact isStrictlySignConsistent_mul_diagonal_of_ne_zero (by omega)
    (isStrictlySignConsistent_monomial_collocation (by omega) ht_pos ht)
    (fun i ↦ sub_ne_zero.mpr (ht_ne_one i))

/-- On `𝓣 = ℝ_{≥ 0}`, for any `m < n` and strictly increasing nodes `0 ≤ t_0 < … < t_{m-1}`, both
`collocationMatrix (fun j s ↦ s ^ j.1) t` and its row forward difference lie in `SC_m`. -/
theorem isSignConsistent_monomial_collocation_and_rowForwardDiff {n m : ℕ} (hmn : m < n)
    {t : Fin m → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i) (ht : StrictMono t) :
    (collocationMatrix (fun (j : Fin n) (s : ℝ) ↦ s ^ j.1) t).IsSignConsistent m ∧
      (rowForwardDiff
        (collocationMatrix (fun (j : Fin n) (s : ℝ) ↦ s ^ j.1) t)).IsSignConsistent m := by
  have h1 : ∀ p : ℕ, m ≤ p →
      (collocationMatrix (fun (j : Fin p) (s : ℝ) ↦ s ^ j.1) t).IsSignConsistent m := fun p hmp ↦ by
    rw [collocationMatrix_monomial_eq_vandermondeRect_transpose, isSignConsistent_transpose_iff]
    exact (Matrix.isTotallyNonnegRect_vandermondeRect ht_nonneg ht.monotone).isSignConsistent_fin
      (le_min le_rfl hmp)
  exact ⟨h1 n hmn.le, rowForwardDiff_collocationMatrix_monomial_eq t ▸
    isSignConsistent_mul_diagonal (by omega) (h1 (n - 1) (by omega)) _⟩

private noncomputable def partialExpIntMatrix {m : ℕ} (k : ℕ) (t a b u : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun q p ↦ if p.1 < k then ∫ s in a p..b p, Real.exp (s * t q) else Real.exp (u p * t q)

private lemma det_updateCol_exp_intervalIntegral {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (p₀ : Fin m) (α β : ℝ) (t : Fin m → ℝ) :
    (Matrix.of fun q p ↦ if p = p₀ then ∫ s in α..β, Real.exp (s * t q) else M q p).det =
      ∫ s in α..β, (Matrix.of fun q p ↦ if p = p₀ then Real.exp (s * t q) else M q p).det := by
  rcases m with _ | r
  · exact p₀.elim0
  · let N : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      fun s ↦ Matrix.of fun q p ↦ if p = p₀ then Real.exp (s * t q) else M q p
    let Nint : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      Matrix.of fun q p ↦ if p = p₀ then ∫ s in α..β, Real.exp (s * t q) else M q p
    change Nint.det = ∫ s in α..β, (N s).det
    have hsub_int : ∀ q : Fin (r + 1),
        Nint.submatrix q.succAbove p₀.succAbove = M.submatrix q.succAbove p₀.succAbove :=
      fun q ↦ by ext i j; simp [Nint, Fin.succAbove_ne p₀ j]
    have hsub_s : ∀ (s : ℝ) (q : Fin (r + 1)),
        (N s).submatrix q.succAbove p₀.succAbove = M.submatrix q.succAbove p₀.succAbove :=
      fun s q ↦ by ext i j; simp [N, Fin.succAbove_ne p₀ j]
    let C : Fin (r + 1) → ℝ :=
      fun q ↦ (-1 : ℝ) ^ (q.1 + p₀.1) * (M.submatrix q.succAbove p₀.succAbove).det
    have hNint : Nint.det = ∑ q : Fin (r + 1), C q * ∫ s in α..β, Real.exp (s * t q) := by
      rw [det_succ_column Nint p₀]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hsub_int q]; simp only [Nint, Matrix.of_apply, ↓reduceIte, C]; ring
    have hNs : ∀ s, (N s).det = ∑ q : Fin (r + 1), C q * Real.exp (s * t q) := fun s ↦ by
      rw [det_succ_column (N s) p₀]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hsub_s s q]; simp only [N, Matrix.of_apply, ↓reduceIte, C]; ring
    simp_rw [hNint, hNs]; rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun _ _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    · exact fun _ _ ↦ (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _

private lemma det_partialExpIntMatrix_pos {m k : ℕ} (hk : k ≤ m) {t a b : Fin m → ℝ}
    (ht : StrictMono t) (hab : ∀ p, a p < b p)
    (hord : ∀ ⦃p₁ p₂ : Fin m⦄, p₁ < p₂ → b p₁ ≤ a p₂) :
    ∀ u : Fin m → ℝ, (∀ p : Fin m, k ≤ p.1 → u p ∈ Set.Ioo (a p) (b p)) →
      0 < (partialExpIntMatrix k t a b u).det := by
  induction k with
  | zero =>
    intro u hu
    have hu_mono : StrictMono u := fun p₁ p₂ hp ↦
      lt_of_lt_of_le (hu p₁ (Nat.zero_le _)).2
        (le_trans (hord hp) (hu p₂ (Nat.zero_le _)).1.le)
    have heq : partialExpIntMatrix 0 t a b u =
        (Matrix.of fun p q : Fin m ↦ Real.exp (u p * t q))ᵀ := by
      ext q p; simp [partialExpIntMatrix]
    rw [heq, det_transpose]; exact (Matrix.isTotallyPositive_exp_mul hu_mono ht).det_pos
  | succ k ih =>
    intro u hu
    let p₀ : Fin m := ⟨k, hk⟩
    have hstep1 : partialExpIntMatrix (k + 1) t a b u =
        Matrix.of fun q p ↦ if p = p₀ then ∫ s in a p₀..b p₀, Real.exp (s * t q)
          else partialExpIntMatrix k t a b u q p := by
      ext q p; simp only [partialExpIntMatrix, Matrix.of_apply]
      rcases eq_or_ne p p₀ with rfl | hp
      · simp [p₀]
      · have : p.1 ≠ k := Fin.val_injective.ne hp
        simp [hp, show p.1 < k + 1 ↔ p.1 < k by omega]
    have hstep2 : ∀ s : ℝ, (Matrix.of fun q p ↦
          if p = p₀ then Real.exp (s * t q) else partialExpIntMatrix k t a b u q p) =
        partialExpIntMatrix k t a b (Function.update u p₀ s) := fun s ↦ by
      ext q p; simp only [partialExpIntMatrix, Matrix.of_apply]
      rcases eq_or_ne p p₀ with rfl | hp <;> [simp [p₀]; simp [hp]]
    rw [hstep1, det_updateCol_exp_intervalIntegral]; simp_rw [hstep2]
    let F : ℝ → ℝ := fun s ↦ (partialExpIntMatrix k t a b (Function.update u p₀ s)).det
    have hF_cont : Continuous F := Continuous.matrix_det <| continuous_matrix fun q p ↦ by
      simp only [partialExpIntMatrix, Matrix.of_apply]
      split_ifs
      · exact continuous_const
      · rcases eq_or_ne p p₀ with rfl | hp
        · simp only [Function.update_self]
          exact Real.continuous_exp.comp (continuous_id.mul continuous_const)
        · simp only [Function.update_of_ne hp]; exact continuous_const
    have hF_pos : ∀ s ∈ Set.Ioo (a p₀) (b p₀), 0 < F s := fun s hs ↦ by
      refine ih (Nat.le_of_succ_le hk) (Function.update u p₀ s) fun p hp ↦ ?_
      rcases eq_or_ne p p₀ with rfl | hpp₀
      · simpa using hs
      · have : p.1 ≠ k := Fin.val_injective.ne hpp₀
        rw [Function.update_of_ne hpp₀]; exact hu p (by omega)
    have hF_nonneg : ∀ s ∈ Set.Ioc (a p₀) (b p₀), 0 ≤ F s := fun s hs ↦
      (isClosed_le continuous_const hF_cont).closure_subset_iff.mpr
        (fun x hx ↦ (hF_pos x hx).le)
        ((closure_Ioo (hab p₀).ne).symm ▸ Set.Ioc_subset_Icc_self hs)
    have hmid : (a p₀ + b p₀) / 2 ∈ Set.Ioo (a p₀) (b p₀) :=
      ⟨by linarith [hab p₀], by linarith [hab p₀]⟩
    exact intervalIntegral.integral_pos (hab p₀) hF_cont.continuousOn hF_nonneg
      ⟨(a p₀ + b p₀) / 2, Set.Ioo_subset_Icc_self hmid, hF_pos _ hmid⟩

private lemma mul_intervalIntegral_exp_eq_sub (α β τ : ℝ) :
    (∫ s in α..β, Real.exp (s * τ)) * τ = Real.exp (β * τ) - Real.exp (α * τ) := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  · have hderiv : ∀ s ∈ Set.uIcc α β,
        HasDerivAt (fun x : ℝ ↦ Real.exp (x * τ) / τ) (Real.exp (s * τ)) s := fun s _ ↦ by
      simpa [mul_div_cancel_right₀ _ hτ] using (((hasDerivAt_id' s).mul_const τ).exp).div_const τ
    have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s * τ)) MeasureTheory.volume α β :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; field_simp [hτ]

private lemma rowForwardDiff_collocation_exp_eq_mul_diagonal {n m : ℕ} (lam : Fin n → ℝ)
    (t : Fin m → ℝ) :
    rowForwardDiff (collocationMatrix (fun (j : Fin n) (x : ℝ) ↦ Real.exp (lam j * x)) t) =
      (Matrix.of fun (j : Fin (n - 1)) (q : Fin m) ↦
        ∫ s in lam ⟨j.1, by omega⟩..lam ⟨j.1 + 1, by omega⟩, Real.exp (s * t q)) *
        diagonal t := by
  ext j q
  rw [rowForwardDiff_apply, collocationMatrix_apply, collocationMatrix_apply, mul_diagonal,
    Matrix.of_apply]
  exact (mul_intervalIntegral_exp_eq_sub _ _ _).symm

private lemma isStrictlySignConsistent_exp_interval_matrix {n m : ℕ} (hmn : m < n)
    {lam : Fin n → ℝ} (hlam : StrictMono lam) {t : Fin m → ℝ} (ht : StrictMono t) :
    (Matrix.of fun (j : Fin (n - 1)) (q : Fin m) ↦
      ∫ s in lam ⟨j.1, by omega⟩..lam ⟨j.1 + 1, by omega⟩,
        Real.exp (s * t q)).IsStrictlySignConsistent m := by
  rw [isStrictlySignConsistent_fin_iff _ (le_min (by omega) le_rfl)]
  refine Or.inl fun I J ↦ ?_
  rw [orderEmbedding_fin_self_unique J (OrderIso.refl (Fin m)).toOrderEmbedding,
    rectCompoundMatrix_apply]
  let a : Fin m → ℝ := fun p ↦ lam ⟨(I p).1, by omega⟩
  let b : Fin m → ℝ := fun p ↦ lam ⟨(I p).1 + 1, by omega⟩
  have hab : ∀ p : Fin m, a p < b p := fun p ↦
    hlam (show (⟨(I p).1, by omega⟩ : Fin n) < ⟨(I p).1 + 1, by omega⟩ by simp)
  have hord : ∀ ⦃p₁ p₂ : Fin m⦄, p₁ < p₂ → b p₁ ≤ a p₂ := fun p₁ p₂ hp ↦ by
    have hIp : (I p₁).1 + 1 ≤ (I p₂).1 := I.strictMono hp
    exact hlam.monotone (show (⟨(I p₁).1 + 1, by omega⟩ : Fin n) ≤ ⟨(I p₂).1, by omega⟩ from hIp)
  have hpos := det_partialExpIntMatrix_pos le_rfl ht hab hord (fun _ ↦ 0)
    (fun p hp ↦ absurd hp (not_le_of_gt p.isLt))
  have heq : partialExpIntMatrix m t a b (fun _ ↦ 0) =
      ((Matrix.of fun (j : Fin (n - 1)) (q : Fin m) ↦
        ∫ s in lam ⟨j.1, by omega⟩..lam ⟨j.1 + 1, by omega⟩, Real.exp (s * t q)).submatrix I
        (OrderIso.refl (Fin m)).toOrderEmbedding)ᵀ := by
    ext q p; simp [partialExpIntMatrix, a, b]
  rwa [heq, det_transpose] at hpos

/-- For strictly increasing exponents `lam : Fin n → ℝ` and strictly increasing sample nodes
`t : Fin m → ℝ` on `ℝ`, `collocationMatrix (exp (lam_j * ·)) t` is strictly totally positive. -/
theorem isTotallyPositive_exp_collocation {n m : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {t : Fin m → ℝ} (ht : StrictMono t) :
    (collocationMatrix (fun (j : Fin n) (x : ℝ) ↦ Real.exp (lam j * x)) t).IsTotallyPositive :=
  Matrix.isTotallyPositive_exp_mul hlam ht

/-- For `m ≤ n`, `StrictMono lam`, and `StrictMono t` on `ℝ`, the exponential collocation matrix
lies in `SSC_m`. -/
theorem isStrictlySignConsistent_exp_collocation {n m : ℕ} (hmn : m ≤ n)
    {lam : Fin n → ℝ} (hlam : StrictMono lam) {t : Fin m → ℝ} (ht : StrictMono t) :
    (collocationMatrix
      (fun (j : Fin n) (x : ℝ) ↦ Real.exp (lam j * x)) t).IsStrictlySignConsistent m :=
  (isTotallyPositive_exp_collocation hlam ht).isStrictlySignConsistent_fin (le_min hmn le_rfl)

/-- For `m < n`, `StrictMono lam`, and strictly increasing nonzero sample nodes `t : Fin m → ℝ`
(`∀ q, t q ≠ 0`), `rowForwardDiff` of the exponential collocation matrix lies in `SSC_m`. -/
theorem isStrictlySignConsistent_rowForwardDiff_exp_collocation {n m : ℕ} (hmn : m < n)
    {lam : Fin n → ℝ} (hlam : StrictMono lam) {t : Fin m → ℝ} (ht : StrictMono t)
    (ht_ne : ∀ q, t q ≠ 0) :
    (rowForwardDiff
      (collocationMatrix
        (fun (j : Fin n) (x : ℝ) ↦ Real.exp (lam j * x)) t)).IsStrictlySignConsistent m := by
  rw [rowForwardDiff_collocation_exp_eq_mul_diagonal]
  exact isStrictlySignConsistent_mul_diagonal_of_ne_zero (by omega)
    (isStrictlySignConsistent_exp_interval_matrix hmn hlam ht) ht_ne

/-- For `m < n`, `StrictMono lam`, and **arbitrary** strictly increasing sample nodes
`t : Fin m → ℝ` on `ℝ`, `rowForwardDiff` of the exponential collocation matrix lies in `SC_m`
(independent of the number of measurements `m < n`). -/
theorem isSignConsistent_rowForwardDiff_exp_collocation {n m : ℕ} (hmn : m < n)
    {lam : Fin n → ℝ} (hlam : StrictMono lam) {t : Fin m → ℝ} (ht : StrictMono t) :
    (rowForwardDiff
      (collocationMatrix
        (fun (j : Fin n) (x : ℝ) ↦ Real.exp (lam j * x)) t)).IsSignConsistent m := by
  rw [rowForwardDiff_collocation_exp_eq_mul_diagonal]
  exact isSignConsistent_mul_diagonal (by omega)
    (isStrictlySignConsistent_exp_interval_matrix hmn hlam ht).isSignConsistent t

/-- End-to-end unimodality of the `ℓ_1` recovery profile for the real exponential dictionary
`f_j(x) = exp(lam_j * x)` (`m < n`, `StrictMono lam`, `StrictMono t`, `∀ q, t q ≠ 0`). -/
theorem isUnimodalFin_exp_collocation_pinvColL1Vec {n m : ℕ} (hmn : m < n)
    {lam : Fin n → ℝ} (hlam : StrictMono lam) {t : Fin m → ℝ} (ht : StrictMono t)
    (ht_ne : ∀ q, t q ≠ 0) :
    IsUnimodalFin
      (pinvColL1Vec hmn.le
        (collocationMatrix (fun (j : Fin n) (x : ℝ) ↦ Real.exp (lam j * x)) t)ᵀ) := by
  have hSC := (isStrictlySignConsistent_exp_collocation hmn.le hlam ht).isSignConsistent
  have hVB :=
    (isStrictlySignConsistent_rowForwardDiff_exp_collocation
      hmn hlam ht ht_ne).isVariationBounding_pred
  have hlam_lead : StrictMono (lam ∘ Fin.castLE hmn.le) := hlam.comp fun _ _ h ↦ h
  have hdet :
      (collocationMatrix ((fun (j : Fin n) (x : ℝ) ↦ Real.exp (lam j * x)) ∘ Fin.castLE hmn.le)
        t).det ≠ 0 :=
    (Matrix.isTotallyPositive_exp_mul hlam_lead ht).det_pos.ne'
  exact isUnimodalFin_collocation_pinvColL1Vec hmn _ t hSC hVB hdet

end Dictionaries

end Papers.arxiv_2503_19126
