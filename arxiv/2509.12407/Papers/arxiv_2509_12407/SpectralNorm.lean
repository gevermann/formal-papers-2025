module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Rajat Subhra Hazra,
   Diego Garlaschelli, "Spectra of random graphs with discrete scale invariance",
   arXiv:2509.12407, https://arxiv.org/abs/2509.12407. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.BandeiraVanHandel
public import Papers.arxiv_2509_12407.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Spectral Norm Bounds for the Multi-Scale Noise Matrix

This module formalizes the quenched spectral-norm theory of the centered edge-fluctuation matrix
`H = A - P` (`msmNoiseMatrix`) in the Multi-Scale Model (MSM) of random graphs with discrete scale
invariance (`arXiv:2509.12407`, `IDRM.tex`, main-text Section
"Bulk of the spectrum" and Supplementary Information Section "Spectral norm bounds", proved under
standard Lean axioms):

1. **Variance profile, row-variance parameter, maximum entry standard deviation, and maximum
   expected degree**:
   `msmVarProfile`, `msmRowVar`, `msmRowStd`, `msmMaxEntryStd`, and `msmMaxDegree`, together with
   exact row-maximizer existence for `1 ≤ n` and the sharp universal bounds
   `msmVarProfile ε x i j ≤ 1 / 4`, `msmMaxEntryStd ε x ≤ 1 / 2`,
   `msmRowStd ε x ≤ Real.sqrt n / 2`, and `msmRowStd ε x ≤ Real.sqrt (msmMaxDegree ε x)`.
2. **Repaired Bandeira–van Handel expectation, tail, degree, and universal `√n` bounds**:
   expected `ℓ²` operator-norm bounds (`integral_opNorm_msmNoiseMatrix_le`,
   `integral_opNorm_msmNoiseMatrix_le_maxDegree`, `integral_opNorm_msmNoiseMatrix_le_sqrt_n`) and
   sub-exponential / sub-Gaussian concentration bounds (`measureReal_opNorm_msmNoiseMatrix_ge_le`,
   `measureReal_opNorm_msmNoiseMatrix_ge_le_maxDegree`,
   `measureReal_opNorm_msmNoiseMatrix_ge_le_sqrt_n`, and high-probability `1 / n` tail rate
   `measureReal_opNorm_msmNoiseMatrix_whp_maxDegree`) derived from
   `PaperLib.Probability.RandomMatrix.BandeiraVanHandel` with the `L^∞` entry scale `K = 1`.
3. **Genuine-MSM counterexamples refuting literal `σ_* = max √v_{ij}` in the sparse regime**:
   `counterexample_msm_exp_literal_sigma_star` and `counterexample_msm_tail_literal_sigma_star`
   under all standing MSM assumptions (`α = 1 / 4 ∈ (0, 1)`, `ε_n = msmScale (1 / 4) n`,
   `x_i ≥ 1`).
4. **Unconditional exponential lower tail bound**:
   `measureReal_opNorm_msmNoiseMatrix_ge_lower` proving
   `1 - exp (-(1 / 2) * δ ^ 2 * (msmRowStd ε x) ^ 2) ≤ ℙ(√(1 - δ) * msmRowStd ε x ≤ ‖H‖)` for all
   `0 < δ < 1`, its universal-constant form `exists_const_lower_tail_opNorm_msmNoiseMatrix`, and
   its logarithmic-variance high-probability consequence
   `measureReal_opNorm_msmNoiseMatrix_ge_lower_of_log_le`.

## Main declarations

- `Papers.arxiv_2509_12407.msmVarProfile`, `Papers.arxiv_2509_12407.msmRowVar`,
  `Papers.arxiv_2509_12407.msmRowStd`, `Papers.arxiv_2509_12407.msmMaxEntryStd`,
  `Papers.arxiv_2509_12407.msmMaxDegree`.
- `Papers.arxiv_2509_12407.msmRowStd_le_half_sqrt`,
  `Papers.arxiv_2509_12407.msmMaxEntryStd_le_half`,
  `Papers.arxiv_2509_12407.msmRowStd_le_sqrt_msmMaxDegree`.
- `Papers.arxiv_2509_12407.integral_opNorm_msmNoiseMatrix_le`,
  `Papers.arxiv_2509_12407.measureReal_opNorm_msmNoiseMatrix_ge_le`,
  `Papers.arxiv_2509_12407.integral_opNorm_msmNoiseMatrix_le_maxDegree`,
  `Papers.arxiv_2509_12407.measureReal_opNorm_msmNoiseMatrix_ge_le_maxDegree`,
  `Papers.arxiv_2509_12407.integral_opNorm_msmNoiseMatrix_le_sqrt_n`,
  `Papers.arxiv_2509_12407.measureReal_opNorm_msmNoiseMatrix_ge_le_sqrt_n`.
- `Papers.arxiv_2509_12407.counterexample_msm_exp_literal_sigma_star`,
  `Papers.arxiv_2509_12407.counterexample_msm_tail_literal_sigma_star`.
- `Papers.arxiv_2509_12407.measureReal_opNorm_msmNoiseMatrix_ge_lower`,
  `Papers.arxiv_2509_12407.exists_const_lower_tail_opNorm_msmNoiseMatrix`.

## Source correspondence

Corresponds to `IDRM.tex`:
- Main-text bulk envelope `\label{eq:upperbound}` (`lines 401–408`) and Supplementary Information
  universal `√n` bound (`lines 952–959`): `msmVarProfile_le_quarter`, `msmRowStd_le_half_sqrt`,
  `integral_opNorm_msmNoiseMatrix_le_sqrt_n`, `measureReal_opNorm_msmNoiseMatrix_ge_le_sqrt_n`.
- Variance profile and Bandeira–van Handel upper bounds `\label{eq:MSM-exp}` and
  `\label{eq:MSM-tail}` (`lines 915–943`): `msmVarProfile`, `msmRowVar`, `msmRowStd`,
  `msmMaxEntryStd`, `integral_opNorm_msmNoiseMatrix_le_of_abs_le`,
  `integral_opNorm_msmNoiseMatrix_le`, `exists_const_integral_opNorm_msmNoiseMatrix`,
  `measureReal_opNorm_msmNoiseMatrix_ge_le_of_abs_le`, `measureReal_opNorm_msmNoiseMatrix_ge_le`,
  `exists_tail_const_opNorm_msmNoiseMatrix`.
- Maximum-expected-degree bounds (`lines 944–951`): `msmMaxDegree`,
  `msmRowStd_le_sqrt_msmMaxDegree`, `integral_opNorm_msmNoiseMatrix_le_maxDegree`,
  `measureReal_opNorm_msmNoiseMatrix_ge_le_maxDegree`,
  `measureReal_opNorm_msmNoiseMatrix_whp_maxDegree`.
- Exponential lower tail bound (`lines 963–987`):
  `measureReal_opNorm_msmNoiseMatrix_ge_lower`,
  `exists_const_lower_tail_opNorm_msmNoiseMatrix`,
  `measureReal_opNorm_msmNoiseMatrix_ge_lower_of_log_le`.

## Formalization Notes

In `IDRM.tex` lines 922–929 (`\label{eq:MSM-exp}` and `\label{eq:MSM-tail}`) and their proof on
lines 935–943, the variance proxy `σ_* := max_{i ≠ j} √(p_{ij}(1 - p_{ij}))` is substituted in
place of the uniform `L^∞` entry bound `max_{i, j} ‖H_{ij}‖_∞ ≤ 1` required by Bandeira and van
Handel (2016), Corollary 3.3, Corollary 3.12, and Remark 3.13. In the sparse graph regime
`p_{ij} → 0`, the standardized Bernoulli variables `(A_{ij} - p_{ij}) / √v_{ij}` take the value
`(1 - p_{ij}) / √(p_{ij}(1 - p_{ij})) ~ p_{ij}^{-1/2} → ∞` when an edge is present and therefore
do not have uniformly bounded sub-Gaussian norm or `L^∞` norm `O(1)`. Consequently, both literal
`\eqref{eq:MSM-exp}` and literal `\eqref{eq:MSM-tail}` with `σ_* = max_{i ≠ j} √v_{ij}` fail under
all standing MSM assumptions (`α = 1 / 4 ∈ (0, 1)`, `ε_n = msmScale (1 / 4) n = n^{-4}`,
`x_i ≥ 1`), as refuted by `counterexample_msm_exp_literal_sigma_star` and
`counterexample_msm_tail_literal_sigma_star`. Replacing `σ_*` by any uniform `L^∞` bound `K > 0`
on `|H_{ij}|` (canonically `K = 1` since `|A_{ij} - p_{ij}| ≤ 1`) restores both theorems and
leaves all downstream `√d_max` and `√n` bounds valid (`integral_opNorm_msmNoiseMatrix_le`,
`measureReal_opNorm_msmNoiseMatrix_ge_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12407

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Variance Profile, Row Standard Deviation, Entry Scale, and Max Expected Degree -/

/-- Entrywise Bernoulli variance profile `v_{ij} = P_{ij} * (1 - P_{ij})` of the Multi-Scale Model
noise matrix `msmNoiseMatrix ε x`. -/
def msmVarProfile {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  msmExpectedMatrix ε x i j * (1 - msmExpectedMatrix ε x i j)

/-- Unapplied definitional formula for `msmVarProfile`. -/
theorem msmVarProfile_def {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmVarProfile ε x = fun i j ↦
      msmExpectedMatrix ε x i j * (1 - msmExpectedMatrix ε x i j) := by
  rfl

@[simp] theorem msmVarProfile_apply {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    msmVarProfile ε x i j = msmExpectedMatrix ε x i j * (1 - msmExpectedMatrix ε x i j) := by
  rfl

/-- Diagonal entries of `msmVarProfile ε x` vanish. -/
theorem msmVarProfile_diag {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    msmVarProfile ε x i i = 0 := by
  simp

/-- Symmetry of `msmVarProfile ε x` in its vertex indices. -/
theorem msmVarProfile_symm {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    msmVarProfile ε x i j = msmVarProfile ε x j i := by
  have hsymm : msmExpectedMatrix ε x i j = msmExpectedMatrix ε x j i :=
    (isSymm_msmExpectedMatrix ε x).apply j i
  simp only [msmVarProfile_apply, hsymm]

/-- Exact identification of the quenched second moment of `msmNoiseMatrix` with
`msmVarProfile`. -/
theorem integral_msmNoiseMatrix_apply_sq_eq_msmVarProfile {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) (i j : Fin n) :
    ∫ G, (msmNoiseMatrix ε x G i j) ^ 2 ∂msmGraphMeasure ε hε x hx = msmVarProfile ε x i j := by
  rw [integral_msmNoiseMatrix_apply_sq, msmVarProfile_apply]

/-- Nonnegativity of `msmVarProfile ε x i j` for nonnegative coupling and fitnesses. -/
theorem msmVarProfile_nonneg {n : ℕ} {ε : ℝ} {x : Fin n → ℝ}
    (hε : 0 ≤ ε) (hx : ∀ k, 0 ≤ x k) (i j : Fin n) :
    0 ≤ msmVarProfile ε x i j := by
  rw [msmVarProfile_apply]
  exact mul_nonneg (msmExpectedMatrix_nonneg hε hx i j)
    (sub_nonneg.2 (msmExpectedMatrix_lt_one ε x i j).le)

/-- Universal upper bound `v_{ij} ≤ 1 / 4` on every entry of `msmVarProfile`. -/
theorem msmVarProfile_le_quarter {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    msmVarProfile ε x i j ≤ 1 / 4 := by
  rw [msmVarProfile_apply]
  nlinarith [sq_nonneg (msmExpectedMatrix ε x i j - 1 / 2)]

/-- Entrywise comparison `v_{ij} ≤ P_{ij}` between the variance profile and expected adjacency
matrix. -/
theorem msmVarProfile_le_expected {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    msmVarProfile ε x i j ≤ msmExpectedMatrix ε x i j := by
  rw [msmVarProfile_apply]
  nlinarith [sq_nonneg (msmExpectedMatrix ε x i j)]

/-- Off-diagonal row-sum identity: omitting the diagonal index `i` does not change the `i`-th row
variance sum since `msmVarProfile ε x i i = 0`. -/
theorem sum_msmVarProfile_erase_eq {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, msmVarProfile ε x i j = ∑ j : Fin n, msmVarProfile ε x i j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), msmVarProfile_diag, sub_zero]

private lemma nonneg_fold_max_zero {α : Type*} {s : Finset α} {f : α → ℝ} :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih => simp [hb, le_max_of_le_right ih]

private lemma le_fold_max_zero {α : Type*} {s : Finset α} (f : α → ℝ) {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert b t hb ih =>
    rcases Finset.mem_insert.1 ha with rfl | hat
    · simp [hb]
    · simp [hb, le_max_of_le_right (ih hat)]

private lemma fold_max_zero_le {α : Type*} {s : Finset α} {f : α → ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hf : ∀ a ∈ s, f a ≤ c) :
    s.fold max 0 f ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc0
  | insert b t hb ih =>
    rw [Finset.fold_insert hb]
    exact max_le (hf b (Finset.mem_insert_self b t))
      (ih fun a hat ↦ hf a (Finset.mem_insert_of_mem hat))

private lemma exists_eq_fold_max_zero {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∃ a ∈ s, f a = s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert b t hb ih =>
    rw [Finset.fold_insert hb]
    rcases t.eq_empty_or_nonempty with rfl | hne
    · refine ⟨b, Finset.mem_insert_self b ∅, ?_⟩
      simp [max_eq_left (hf b (Finset.mem_singleton_self b))]
    · obtain ⟨a, hat, ha_eq⟩ := ih hne fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
      rw [← ha_eq]
      rcases le_total (f a) (f b) with hab | hba
      · exact ⟨b, Finset.mem_insert_self b t, (max_eq_left hab).symm⟩
      · exact ⟨a, Finset.mem_insert_of_mem hat, (max_eq_right hba).symm⟩

/-- Maximum row variance `σ ^ 2 = max_i ∑_j v_{ij}` of `msmNoiseMatrix ε x` (equal to `0` when
`n = 0`). -/
def msmRowVar {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold max 0 fun i ↦ ∑ j : Fin n, msmVarProfile ε x i j

/-- Definitional formula for `msmRowVar`. -/
theorem msmRowVar_def {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmRowVar ε x =
      (Finset.univ : Finset (Fin n)).fold max 0 fun i ↦ ∑ j : Fin n, msmVarProfile ε x i j := by
  rfl

/-- Nonnegativity of `msmRowVar ε x`. -/
theorem msmRowVar_nonneg {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : 0 ≤ msmRowVar ε x := by
  rw [msmRowVar_def]
  exact nonneg_fold_max_zero

/-- Every row variance sum is bounded above by `msmRowVar ε x`. -/
theorem sum_msmVarProfile_le_msmRowVar {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, msmVarProfile ε x i j ≤ msmRowVar ε x := by
  rw [msmRowVar_def]
  exact le_fold_max_zero (fun i ↦ ∑ j : Fin n, msmVarProfile ε x i j) (Finset.mem_univ i)

/-- For `1 ≤ n` and nonnegative coupling and fitnesses, some vertex `i` attains
`msmRowVar ε x`. -/
theorem exists_eq_msmRowVar {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {x : Fin n → ℝ}
    (hε : 0 ≤ ε) (hx : ∀ k, 0 ≤ x k) :
    ∃ i : Fin n, ∑ j : Fin n, msmVarProfile ε x i j = msmRowVar ε x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [msmRowVar_def]
  obtain ⟨i, _, hi⟩ := exists_eq_fold_max_zero hne fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ msmVarProfile_nonneg hε hx i j
  exact ⟨i, hi⟩

/-- Row-variance standard-deviation parameter `σ = √(msmRowVar ε x)` governing the spectral norm
scale of `msmNoiseMatrix ε x`. -/
def msmRowStd {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (msmRowVar ε x)

/-- Definitional formula for `msmRowStd`. -/
theorem msmRowStd_def {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmRowStd ε x = Real.sqrt (msmRowVar ε x) := by
  rfl

/-- Nonnegativity of `msmRowStd ε x`. -/
theorem msmRowStd_nonneg {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : 0 ≤ msmRowStd ε x := by
  rw [msmRowStd_def]
  exact Real.sqrt_nonneg _

@[simp] theorem msmRowStd_sq {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    (msmRowStd ε x) ^ 2 = msmRowVar ε x := by
  rw [msmRowStd_def, Real.sq_sqrt (msmRowVar_nonneg ε x)]

/-- Every row variance sum is bounded above by `(msmRowStd ε x) ^ 2`. -/
theorem sum_msmVarProfile_le_msmRowStd_sq {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, msmVarProfile ε x i j ≤ (msmRowStd ε x) ^ 2 := by
  rw [msmRowStd_sq]
  exact sum_msmVarProfile_le_msmRowVar ε x i

/-- For `1 ≤ n` and nonnegative coupling and fitnesses, some vertex `i` attains
`∑ j, msmVarProfile ε x i j = (msmRowStd ε x) ^ 2`. -/
theorem exists_sum_msmVarProfile_eq_msmRowStd_sq {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {x : Fin n → ℝ}
    (hε : 0 ≤ ε) (hx : ∀ k, 0 ≤ x k) :
    ∃ i : Fin n, ∑ j : Fin n, msmVarProfile ε x i j = (msmRowStd ε x) ^ 2 := by
  rw [msmRowStd_sq]
  exact exists_eq_msmRowVar hn hε hx

/-- Universal row-variance upper bound `msmRowVar ε x ≤ n / 4`. -/
theorem msmRowVar_le_div_four {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmRowVar ε x ≤ (n : ℝ) / 4 := by
  rw [msmRowVar_def]
  refine fold_max_zero_le (by positivity) fun i _ ↦ ?_
  calc ∑ j : Fin n, msmVarProfile ε x i j
      ≤ ∑ _j : Fin n, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ msmVarProfile_le_quarter ε x i j
    _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]

/-- Universal upper bound `σ ≤ √n / 2` on the row standard-deviation parameter `msmRowStd`. -/
theorem msmRowStd_le_half_sqrt {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmRowStd ε x ≤ Real.sqrt n / 2 := by
  rw [msmRowStd_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_div (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  simpa only [(by norm_num : (2 : ℝ) ^ 2 = 4)] using msmRowVar_le_div_four ε x

/-- Maximum entry standard deviation `σ_* = max_{i, j} √(msmVarProfile ε x i j)` (coinciding with
`max_{i ≠ j} √v_{ij}` since `v_{ii} = 0`, and equal to `0` when `n ≤ 1`). -/
def msmMaxEntryStd {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n × Fin n)).fold max 0
    fun p ↦ Real.sqrt (msmVarProfile ε x p.1 p.2)

/-- Definitional formula for `msmMaxEntryStd`. -/
theorem msmMaxEntryStd_def {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmMaxEntryStd ε x =
      (Finset.univ : Finset (Fin n × Fin n)).fold max 0
        fun p ↦ Real.sqrt (msmVarProfile ε x p.1 p.2) := by
  rfl

/-- Off-diagonal characterization of `msmMaxEntryStd`: restricting the maximum to `i ≠ j` leaves
`msmMaxEntryStd ε x` unchanged because `msmVarProfile ε x i i = 0`. -/
theorem msmMaxEntryStd_eq_fold_offDiag {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmMaxEntryStd ε x =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).fold max 0
        fun p ↦ Real.sqrt (msmVarProfile ε x p.1 p.2) := by
  rw [msmMaxEntryStd_def]
  refine le_antisymm ?_ ?_
  · refine fold_max_zero_le nonneg_fold_max_zero fun p _ ↦ ?_
    by_cases hne : p.1 = p.2
    · rw [hne, msmVarProfile_diag, Real.sqrt_zero]
      exact nonneg_fold_max_zero
    · have hp_mem : p ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 ≠ q.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ p, hne⟩
      exact le_fold_max_zero
        (fun q : Fin n × Fin n ↦ Real.sqrt (msmVarProfile ε x q.1 q.2)) hp_mem
  · refine fold_max_zero_le nonneg_fold_max_zero fun p _ ↦ ?_
    exact le_fold_max_zero (fun q : Fin n × Fin n ↦ Real.sqrt (msmVarProfile ε x q.1 q.2))
      (Finset.mem_univ p)

/-- Nonnegativity of `msmMaxEntryStd ε x`. -/
theorem msmMaxEntryStd_nonneg {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : 0 ≤ msmMaxEntryStd ε x := by
  rw [msmMaxEntryStd_def]
  exact nonneg_fold_max_zero

/-- Every entry standard deviation `√(msmVarProfile ε x i j)` is at most `msmMaxEntryStd ε x`. -/
theorem sqrt_msmVarProfile_le_msmMaxEntryStd {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    Real.sqrt (msmVarProfile ε x i j) ≤ msmMaxEntryStd ε x := by
  rw [msmMaxEntryStd_def]
  exact le_fold_max_zero (fun p : Fin n × Fin n ↦ Real.sqrt (msmVarProfile ε x p.1 p.2))
    (Finset.mem_univ (i, j))

/-- Universal upper bound `σ_* ≤ 1 / 2` on `msmMaxEntryStd`. -/
theorem msmMaxEntryStd_le_half {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmMaxEntryStd ε x ≤ 1 / 2 := by
  rw [msmMaxEntryStd_def]
  refine fold_max_zero_le (by norm_num) fun p _ ↦ ?_
  calc Real.sqrt (msmVarProfile ε x p.1 p.2)
      ≤ Real.sqrt (1 / 4 : ℝ) := Real.sqrt_le_sqrt (msmVarProfile_le_quarter ε x p.1 p.2)
    _ = 1 / 2 := by
      rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
        one_div]

/-- Maximum expected vertex degree `d_max = max_i ∑_j P_{ij}` of `msmExpectedMatrix ε x` (equal to
`0` when `n = 0`). -/
def msmMaxDegree {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold max 0 fun i ↦ ∑ j : Fin n, msmExpectedMatrix ε x i j

/-- Definitional formula for `msmMaxDegree`. -/
theorem msmMaxDegree_def {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmMaxDegree ε x =
      (Finset.univ : Finset (Fin n)).fold max 0
        fun i ↦ ∑ j : Fin n, msmExpectedMatrix ε x i j := by
  rfl

/-- Nonnegativity of `msmMaxDegree ε x`. -/
theorem msmMaxDegree_nonneg {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : 0 ≤ msmMaxDegree ε x := by
  rw [msmMaxDegree_def]
  exact nonneg_fold_max_zero

/-- Every expected vertex degree `∑ j, P_{ij}` is bounded above by `msmMaxDegree ε x`. -/
theorem sum_msmExpectedMatrix_le_msmMaxDegree {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, msmExpectedMatrix ε x i j ≤ msmMaxDegree ε x := by
  rw [msmMaxDegree_def]
  exact le_fold_max_zero (fun i ↦ ∑ j : Fin n, msmExpectedMatrix ε x i j) (Finset.mem_univ i)

/-- Comparison `σ ^ 2 ≤ d_max` between maximum row variance and maximum expected degree. -/
theorem msmRowVar_le_msmMaxDegree {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmRowVar ε x ≤ msmMaxDegree ε x := by
  rw [msmRowVar_def]
  refine fold_max_zero_le (msmMaxDegree_nonneg ε x) fun i _ ↦ ?_
  exact (Finset.sum_le_sum fun j _ ↦ msmVarProfile_le_expected ε x i j).trans
    (sum_msmExpectedMatrix_le_msmMaxDegree ε x i)

/-- Square-root comparison `σ ≤ √d_max` between `msmRowStd` and `msmMaxDegree`. -/
theorem msmRowStd_le_sqrt_msmMaxDegree {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmRowStd ε x ≤ Real.sqrt (msmMaxDegree ε x) := by
  rw [msmRowStd_def]
  exact Real.sqrt_le_sqrt (msmRowVar_le_msmMaxDegree ε x)

/-! ### 2. Repaired Bandeira–van Handel Spectral-Norm Expectation and Tail Bounds -/

private lemma aemeasurable_msmNoiseMatrix_sym2Lift {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) (e : Sym2 (Fin n)) :
    AEMeasurable
      (fun G : SimpleGraph (Fin n) ↦ (isSymm_msmNoiseMatrix ε x G).sym2Lift e)
      (msmGraphMeasure ε hε x hx) :=
  (measurable_of_finite _).aemeasurable

/-- General `L^∞`-scale Bandeira–van Handel expected spectral-norm bound for `msmNoiseMatrix`:
for `2 ≤ n` and any uniform entry bound `K > 0` satisfying `|H_{ij}| ≤ K`,
`𝔼‖H‖ ≤ 6 * msmRowStd ε x + 64 * K * √(log n)`. -/
theorem integral_opNorm_msmNoiseMatrix_le_of_abs_le {n : ℕ} (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
    {K : ℝ} (hK : 0 < K) (hK_bdd : ∀ G i j, |msmNoiseMatrix ε x G i j| ≤ K) :
    ∫ G, ‖msmNoiseMatrix ε x G‖ ∂msmGraphMeasure ε hε x hx ≤
      6 * msmRowStd ε x + 64 * K * Real.sqrt (Real.log n) := by
  refine ProbabilityTheory.integral_opNorm_le_of_centered_bounded hn
    (isSymm_msmNoiseMatrix ε x)
    (iIndepFun_msmNoiseMatrix_sym2 ε hε x hx)
    (aemeasurable_msmNoiseMatrix_sym2Lift ε hε x hx)
    (integral_msmNoiseMatrix_apply ε hε x hx)
    hK (msmRowStd_nonneg ε x)
    (fun i j ↦ Filter.Eventually.of_forall fun G ↦ hK_bdd G i j)
    (fun i ↦ ?_)
  simp_rw [integral_msmNoiseMatrix_apply_sq_eq_msmVarProfile]
  exact sum_msmVarProfile_le_msmRowStd_sq ε x i

/-- Repaired Bandeira–van Handel expected spectral-norm bound for `msmNoiseMatrix` (`K = 1`):
for `2 ≤ n`, `𝔼‖H‖ ≤ 6 * msmRowStd ε x + 64 * √(log n)`. -/
theorem integral_opNorm_msmNoiseMatrix_le {n : ℕ} (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∫ G, ‖msmNoiseMatrix ε x G‖ ∂msmGraphMeasure ε hε x hx ≤
      6 * msmRowStd ε x + 64 * Real.sqrt (Real.log n) := by
  simpa only [mul_one] using integral_opNorm_msmNoiseMatrix_le_of_abs_le hn ε hε x hx zero_lt_one
    fun G i j ↦ abs_msmNoiseMatrix_apply_le_one hε hx G i j

/-- Universal-constant form of the repaired expected spectral-norm bound for `msmNoiseMatrix`. -/
theorem exists_const_integral_opNorm_msmNoiseMatrix :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k),
      ∫ G, ‖msmNoiseMatrix ε x G‖ ∂msmGraphMeasure ε hε x hx ≤
        C * (msmRowStd ε x + Real.sqrt (Real.log n)) := by
  refine ⟨64, by norm_num, fun {n} hn ε hε x hx ↦ ?_⟩
  have h := integral_opNorm_msmNoiseMatrix_le hn ε hε x hx
  have hσ := msmRowStd_nonneg ε x
  linarith

/-- General `L^∞`-scale Bandeira–van Handel exponential operator-norm tail bound for
`msmNoiseMatrix` with any uniform entry bound `K > 0`. -/
theorem measureReal_opNorm_msmNoiseMatrix_ge_le_of_abs_le {n : ℕ} (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
    {K δ t : ℝ} (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ht : 0 ≤ t)
    (hK_bdd : ∀ G i j, |msmNoiseMatrix ε x G i j| ≤ K) :
    (msmGraphMeasure ε hε x hx).real
        {G | (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) + t ≤ ‖msmNoiseMatrix ε x G‖} ≤
      (n : ℝ) * Real.exp (-(t ^ 2) / (bandeiraTailConstCentered δ * K ^ 2)) := by
  refine ProbabilityTheory.measureReal_opNorm_ge_le_of_centered_bounded hn
    (isSymm_msmNoiseMatrix ε x)
    (iIndepFun_msmNoiseMatrix_sym2 ε hε x hx)
    (aemeasurable_msmNoiseMatrix_sym2Lift ε hε x hx)
    (integral_msmNoiseMatrix_apply ε hε x hx)
    hK (msmRowStd_nonneg ε x) hδ0 hδ1 ht
    (fun i j ↦ Filter.Eventually.of_forall fun G ↦ hK_bdd G i j)
    (fun i ↦ ?_)
  simp_rw [integral_msmNoiseMatrix_apply_sq_eq_msmVarProfile]
  exact sum_msmVarProfile_le_msmRowStd_sq ε x i

/-- Repaired Bandeira–van Handel exponential operator-norm tail bound for `msmNoiseMatrix`
(`K = 1`): for `1 ≤ n`, `0 < δ ≤ 1 / 2`, and `0 ≤ t`,
`ℙ((1 + δ) * (2 * √2 * msmRowStd ε x) + t ≤ ‖H‖) ≤`
`n * exp (-t² / bandeiraTailConstCentered δ)`. -/
theorem measureReal_opNorm_msmNoiseMatrix_ge_le {n : ℕ} (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
    {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ht : 0 ≤ t) :
    (msmGraphMeasure ε hε x hx).real
        {G | (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) + t ≤ ‖msmNoiseMatrix ε x G‖} ≤
      (n : ℝ) * Real.exp (-(t ^ 2) / bandeiraTailConstCentered δ) := by
  simpa only [one_pow, mul_one] using
    measureReal_opNorm_msmNoiseMatrix_ge_le_of_abs_le hn ε hε x hx zero_lt_one hδ0 hδ1 ht
      fun G i j ↦ abs_msmNoiseMatrix_apply_le_one hε hx G i j

/-- Universal-constant form of the repaired exponential tail bound for `msmNoiseMatrix`. -/
theorem exists_tail_const_opNorm_msmNoiseMatrix {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ c > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
      {t : ℝ}, 0 ≤ t →
      (msmGraphMeasure ε hε x hx).real
          {G | (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) + t ≤ ‖msmNoiseMatrix ε x G‖} ≤
        (n : ℝ) * Real.exp (-(t ^ 2) / c) :=
  ⟨bandeiraTailConstCentered δ, bandeiraTailConstCentered_pos hδ0,
    fun {_} hn ε hε x hx {_} ht ↦ measureReal_opNorm_msmNoiseMatrix_ge_le hn ε hε x hx hδ0 hδ1 ht⟩

/-- Expected spectral-norm bound in terms of maximum expected degree `msmMaxDegree`:
for `2 ≤ n`, `𝔼‖H‖ ≤ 6 * √(msmMaxDegree ε x) + 64 * √(log n)`. -/
theorem integral_opNorm_msmNoiseMatrix_le_maxDegree {n : ℕ} (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∫ G, ‖msmNoiseMatrix ε x G‖ ∂msmGraphMeasure ε hε x hx ≤
      6 * Real.sqrt (msmMaxDegree ε x) + 64 * Real.sqrt (Real.log n) := by
  have h1 := integral_opNorm_msmNoiseMatrix_le hn ε hε x hx
  have h2 := msmRowStd_le_sqrt_msmMaxDegree ε x
  linarith

/-- Exponential spectral-norm tail bound in terms of maximum expected degree `msmMaxDegree`. -/
theorem measureReal_opNorm_msmNoiseMatrix_ge_le_maxDegree {n : ℕ} (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
    {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ht : 0 ≤ t) :
    (msmGraphMeasure ε hε x hx).real
        {G | (1 + δ) * (2 * Real.sqrt 2 * Real.sqrt (msmMaxDegree ε x)) + t ≤
          ‖msmNoiseMatrix ε x G‖} ≤
      (n : ℝ) * Real.exp (-(t ^ 2) / bandeiraTailConstCentered δ) := by
  refine (measureReal_mono fun G hG ↦ ?_).trans
    (measureReal_opNorm_msmNoiseMatrix_ge_le hn ε hε x hx hδ0 hδ1 ht)
  simp only [Set.mem_ofPred_eq] at hG ⊢
  have hle : (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) ≤
      (1 + δ) * (2 * Real.sqrt 2 * Real.sqrt (msmMaxDegree ε x)) := by
    gcongr
    exact msmRowStd_le_sqrt_msmMaxDegree ε x
  linarith

/-- High-probability maximum-degree spectral-norm bound with explicit `1 / n` failure probability:
there exists a universal constant `C' > 0` such that for every `1 ≤ n`,
`ℙ(C' * (√(msmMaxDegree ε x) + √(log n)) ≤ ‖H‖) ≤ (n : ℝ)⁻¹`. -/
theorem measureReal_opNorm_msmNoiseMatrix_whp_maxDegree :
    ∃ C' > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k),
      (msmGraphMeasure ε hε x hx).real
          {G | C' * (Real.sqrt (msmMaxDegree ε x) + Real.sqrt (Real.log n)) ≤
            ‖msmNoiseMatrix ε x G‖} ≤
        (n : ℝ)⁻¹ := by
  let c0 : ℝ := bandeiraTailConstCentered (1 / 2)
  have hc0 : 0 < c0 := bandeiraTailConstCentered_pos (by norm_num)
  let C' : ℝ := max (3 * Real.sqrt 2) (Real.sqrt (2 * c0))
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C', hC'_pos, fun {n} hn ε hε x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  let t : ℝ := Real.sqrt (2 * c0) * Real.sqrt (Real.log (n : ℝ))
  have ht : 0 ≤ t := by positivity
  have hsub :
      {G | C' * (Real.sqrt (msmMaxDegree ε x) + Real.sqrt (Real.log n)) ≤
        ‖msmNoiseMatrix ε x G‖} ⊆
      {G | (1 + (1 / 2 : ℝ)) * (2 * Real.sqrt 2 * Real.sqrt (msmMaxDegree ε x)) + t ≤
        ‖msmNoiseMatrix ε x G‖} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have h1 : 3 * Real.sqrt 2 ≤ C' := le_max_left _ _
    have h2 : Real.sqrt (2 * c0) ≤ C' := le_max_right _ _
    have hdeg_nn : 0 ≤ Real.sqrt (msmMaxDegree ε x) := Real.sqrt_nonneg _
    have hlog_sqrt_nn : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
    have hmul1 : (1 + (1 / 2 : ℝ)) * (2 * Real.sqrt 2 * Real.sqrt (msmMaxDegree ε x)) =
        (3 * Real.sqrt 2) * Real.sqrt (msmMaxDegree ε x) := by ring
    rw [hmul1]
    nlinarith
  have htail := measureReal_opNorm_msmNoiseMatrix_ge_le_maxDegree hn ε hε x hx
    (δ := 1 / 2) (t := t) (by norm_num) le_rfl ht
  refine (measureReal_mono hsub).trans (htail.trans_eq ?_)
  have ht2 : t ^ 2 = 2 * c0 * Real.log (n : ℝ) := by
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog_nn]
  have harg : -(t ^ 2) / c0 = -(2 * Real.log (n : ℝ)) := by
    rw [ht2]
    field_simp [hc0.ne']
  rw [show bandeiraTailConstCentered (1 / 2) = c0 from rfl, harg, Real.exp_neg,
    show 2 * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log hn_pos]
  field_simp [hn_pos.ne']

/-- Universal `√n` expected spectral-norm bound for `msmNoiseMatrix`:
for `2 ≤ n`, `𝔼‖H‖ ≤ 3 * √n + 64 * √(log n)`. -/
theorem integral_opNorm_msmNoiseMatrix_le_sqrt_n {n : ℕ} (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∫ G, ‖msmNoiseMatrix ε x G‖ ∂msmGraphMeasure ε hε x hx ≤
      3 * Real.sqrt n + 64 * Real.sqrt (Real.log n) := by
  have h1 := integral_opNorm_msmNoiseMatrix_le hn ε hε x hx
  have h2 := msmRowStd_le_half_sqrt ε x
  linarith

/-- Universal `√n` exponential spectral-norm tail bound for `msmNoiseMatrix`:
for `1 ≤ n`, `0 < δ ≤ 1 / 2`, and `0 ≤ t`,
`ℙ((1 + δ) * √(2 * n) + t ≤ ‖H‖) ≤ n * exp (-t² / bandeiraTailConstCentered δ)`. -/
theorem measureReal_opNorm_msmNoiseMatrix_ge_le_sqrt_n {n : ℕ} (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
    {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ht : 0 ≤ t) :
    (msmGraphMeasure ε hε x hx).real
        {G | (1 + δ) * Real.sqrt (2 * n) + t ≤ ‖msmNoiseMatrix ε x G‖} ≤
      (n : ℝ) * Real.exp (-(t ^ 2) / bandeiraTailConstCentered δ) := by
  refine (measureReal_mono fun G hG ↦ ?_).trans
    (measureReal_opNorm_msmNoiseMatrix_ge_le hn ε hε x hx hδ0 hδ1 ht)
  simp only [Set.mem_ofPred_eq] at hG ⊢
  have hsqrt : 2 * Real.sqrt 2 * msmRowStd ε x ≤ Real.sqrt (2 * (n : ℝ)) := by
    calc 2 * Real.sqrt 2 * msmRowStd ε x
        ≤ 2 * Real.sqrt 2 * (Real.sqrt (n : ℝ) / 2) := by
          gcongr; exact msmRowStd_le_half_sqrt ε x
      _ = Real.sqrt 2 * Real.sqrt (n : ℝ) := by ring
      _ = Real.sqrt (2 * (n : ℝ)) := (Real.sqrt_mul zero_le_two (n : ℝ)).symm
  have hle : (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) ≤ (1 + δ) * Real.sqrt (2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hsqrt (by linarith)
  linarith

/-! ### 3. Genuine-MSM Counterexamples Refuting Literal `σ_* = max √v_{ij}` -/

private lemma msmScale_quarter_eq {n : ℕ} (hn : 1 ≤ n) :
    msmScale (1 / 4) n = 1 / (n : ℝ) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [msmScale_def, show -(1 / (1 / 4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hn_pos.le, Real.rpow_natCast, one_div]

private lemma opNorm_msmNoiseMatrix_ge_of_adj {n : ℕ} {ε : ℝ} {x : Fin n → ℝ}
    {G : SimpleGraph (Fin n)} {i j : Fin n} (hadj : G.Adj i j) :
    1 - msmLinkProb ε (x i) (x j) ≤ ‖msmNoiseMatrix ε x G‖ := by
  have hij : i ≠ j := G.ne_of_adj hadj
  have hentry : msmNoiseMatrix ε x G i j = 1 - msmLinkProb ε (x i) (x j) := by
    rw [msmNoiseMatrix_apply, msmAdjMatrix_apply, msmExpectedMatrix_apply_of_ne ε x hij]
    simp [hadj]
  have hpos : 0 ≤ 1 - msmLinkProb ε (x i) (x j) :=
    sub_nonneg.2 (msmLinkProb_lt_one ε (x i) (x j)).le
  calc 1 - msmLinkProb ε (x i) (x j)
      = |msmNoiseMatrix ε x G i j| := by rw [hentry, abs_of_nonneg hpos]
    _ = ‖msmNoiseMatrix ε x G i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖msmNoiseMatrix ε x G‖ := Matrix.norm_apply_le_l2_opNorm (msmNoiseMatrix ε x G) i j

/-- Genuine-MSM counterexample refuting literal `σ_* = max_{i ≠ j} √v_{ij}` in the expected
spectral-norm bound: at Pareto exponent `α = 1 / 4 ∈ (0, 1)` and coupling
`ε_n = msmScale (1 / 4) n`, for every `C > 0` there exist `n ≥ 2` and fitnesses `x : Fin n → ℝ`
with `∀ i, 1 ≤ x i` such that `C * (σ + σ_* * √(log n)) < 𝔼‖H‖`. -/
theorem counterexample_msm_exp_literal_sigma_star :
    ∀ C > 0, ∃ n : ℕ, 2 ≤ n ∧ ∃ (x : Fin n → ℝ) (hx1 : ∀ i, 1 ≤ x i),
      C * (msmRowStd (msmScale (1 / 4) n) x +
          msmMaxEntryStd (msmScale (1 / 4) n) x * Real.sqrt (Real.log n)) <
        ∫ G, ‖msmNoiseMatrix (msmScale (1 / 4) n) x G‖
          ∂msmGraphMeasure (msmScale (1 / 4) n) (msmScale_nonneg _ _) x
            (fun i ↦ zero_le_one.trans (hx1 i)) := by
  intro C hC
  let n : ℕ := max 2 (⌊(40 * C / 3) ^ 2⌋₊ + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  let ε : ℝ := msmScale (1 / 4) n
  have hε : 0 ≤ ε := msmScale_nonneg _ _
  let x : Fin n → ℝ := fun _ ↦ (n : ℝ)
  have hx1 : ∀ i : Fin n, 1 ≤ x i := fun _ ↦ by dsimp [x]; linarith
  have hx0 : ∀ i : Fin n, 0 ≤ x i := fun i ↦ zero_le_one.trans (hx1 i)
  refine ⟨n, hn2, x, hx1, ?_⟩
  let μ := msmGraphMeasure ε hε x hx0
  have hprod : ε * (n : ℝ) * (n : ℝ) = 1 / (n : ℝ) ^ 2 := by
    dsimp only [ε]
    rw [msmScale_quarter_eq hn1]
    field_simp [hn_pos.ne']
  let q : ℝ := msmLinkProb ε (n : ℝ) (n : ℝ)
  have h1_sub_q : 1 - q = Real.exp (-(1 / (n : ℝ) ^ 2)) := by
    dsimp only [q]
    rw [msmLinkProb_apply, hprod, sub_sub_cancel]
  have hq_le : q ≤ 1 / (n : ℝ) ^ 2 := by
    have hexp := Real.add_one_le_exp (-(1 / (n : ℝ) ^ 2))
    linarith [h1_sub_q]
  have hv_le : ∀ i j : Fin n, msmVarProfile ε x i j ≤ 1 / (n : ℝ) ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [msmVarProfile_diag]
      positivity
    · have hle1 : msmVarProfile ε x i j ≤ msmExpectedMatrix ε x i j :=
        msmVarProfile_le_expected ε x i j
      have hexp_ij : msmExpectedMatrix ε x i j = q := by
        rw [msmExpectedMatrix_apply_of_ne ε x hij]
      exact hle1.trans (hexp_ij ▸ hq_le)
  have hσ_star_le : msmMaxEntryStd ε x ≤ 1 / (n : ℝ) := by
    rw [msmMaxEntryStd_def]
    refine fold_max_zero_le (by positivity) fun p _ ↦ ?_
    calc Real.sqrt (msmVarProfile ε x p.1 p.2)
        ≤ Real.sqrt (1 / (n : ℝ) ^ 2) := Real.sqrt_le_sqrt (hv_le p.1 p.2)
      _ = 1 / (n : ℝ) := by rw [one_div, Real.sqrt_inv, Real.sqrt_sq hn_pos.le, one_div]
  have hrow_le : msmRowVar ε x ≤ 1 / (n : ℝ) := by
    rw [msmRowVar_def]
    refine fold_max_zero_le (by positivity) fun i _ ↦ ?_
    calc ∑ j : Fin n, msmVarProfile ε x i j
        ≤ ∑ _j : Fin n, (1 / (n : ℝ) ^ 2) := Finset.sum_le_sum fun j _ ↦ hv_le i j
      _ = (n : ℝ) * (1 / (n : ℝ) ^ 2) := by simp
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hσ_le : msmRowStd ε x ≤ 1 / Real.sqrt n := by
    rw [msmRowStd_def]
    calc Real.sqrt (msmRowVar ε x)
        ≤ Real.sqrt (1 / (n : ℝ)) := Real.sqrt_le_sqrt hrow_le
      _ = 1 / Real.sqrt n := by rw [one_div, Real.sqrt_inv, one_div]
  have hlog_le : Real.sqrt (Real.log n) ≤ Real.sqrt n := by
    refine Real.sqrt_le_sqrt ?_
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hlhs_le : msmRowStd ε x + msmMaxEntryStd ε x * Real.sqrt (Real.log n) ≤
      2 / Real.sqrt n := by
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hterm2 : msmMaxEntryStd ε x * Real.sqrt (Real.log n) ≤ 1 / Real.sqrt n := by
      calc msmMaxEntryStd ε x * Real.sqrt (Real.log n)
          ≤ (1 / (n : ℝ)) * Real.sqrt n :=
            mul_le_mul hσ_star_le hlog_le (Real.sqrt_nonneg _) (by positivity)
        _ = 1 / Real.sqrt n := by
            have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            rw [one_div_mul_eq_div, div_eq_div_iff hn_pos.ne' hsqrt_pos.ne']
            linarith
    linarith [hσ_le, hterm2,
      show (1 : ℝ) / Real.sqrt n + 1 / Real.sqrt n = 2 / Real.sqrt n by ring]
  have hbot_prob : μ.real {⊥} ≤ 4 / 5 := by
    let _ : DecidablePred (· ∈ (⊥ : SimpleGraph (Fin n)).edgeSet) := fun _ ↦ isFalse (by simp)
    rw [show μ = SimpleGraph.inhomogeneousRandomMeasure (Fin n) (msmEdgeProb ε hε x hx0) from
        msmGraphMeasure_def ε hε x hx0,
      SimpleGraph.inhomogeneousRandomMeasure_real_singleton,
      SimpleGraph.inhomogeneousWeight_def]
    have hfac : ∀ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n),
        (if e ∈ (⊥ : SimpleGraph (Fin n)).edgeSet then (msmEdgeProb ε hε x hx0 e : ℝ)
         else 1 - (msmEdgeProb ε hε x hx0 e : ℝ)) = Real.exp (-(1 / (n : ℝ) ^ 2)) := by
      intro e he
      have hnd : ¬ e.IsDiag := (SimpleGraph.mem_nonDiagSym2Finset_iff.1 he)
      induction e using Sym2.ind with | _ i j =>
      have hij : i ≠ j := by simpa using hnd
      simp only [SimpleGraph.edgeSet_bot, Set.mem_empty_iff_false, ↓reduceIte,
        coe_msmEdgeProb_mk, msmExpectedMatrix_apply_of_ne ε x hij]
      exact h1_sub_q
    rw [Finset.prod_congr rfl hfac, Finset.prod_const,
      SimpleGraph.card_nonDiagSym2Finset, Fintype.card_fin, ← Real.exp_nat_mul]
    have hchoose : (1 / 4 : ℝ) ≤ (n.choose 2 : ℝ) * (1 / (n : ℝ) ^ 2) := by
      rw [Nat.cast_choose_two, mul_one_div, div_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hexp1 : Real.exp ((n.choose 2 : ℕ) * -(1 / (n : ℝ) ^ 2)) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hexp2 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
      rw [Real.exp_neg]
      have h54 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      calc (Real.exp (1 / 4 : ℝ))⁻¹ ≤ (5 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h54
        _ = 4 / 5 := by norm_num
    exact hexp1.trans hexp2
  let E : Set (SimpleGraph (Fin n)) := ({⊥} : Set (SimpleGraph (Fin n)))ᶜ
  have hmeas_bot : MeasurableSet ({⊥} : Set (SimpleGraph (Fin n))) := MeasurableSet.of_discrete
  have hmeasE : MeasurableSet E := hmeas_bot.compl
  have hprobE : (1 / 5 : ℝ) ≤ μ.real E := by
    have hcompl : μ.real E = 1 - μ.real {⊥} := probReal_compl_eq_one_sub hmeas_bot
    linarith
  have hnorm_on_E : ∀ G ∈ E, (3 / 4 : ℝ) ≤ ‖msmNoiseMatrix ε x G‖ := by
    intro G hG
    have hne : G ≠ ⊥ := by simpa [E] using hG
    have hadj_ex : ∃ i j : Fin n, G.Adj i j := by
      by_contra hno
      push Not at hno
      apply hne
      ext i j
      simp [hno i j]
    obtain ⟨i, j, hadj⟩ := hadj_ex
    have hge := opNorm_msmNoiseMatrix_ge_of_adj (ε := ε) (x := x) hadj
    have h1q : (3 / 4 : ℝ) ≤ 1 - msmLinkProb ε (x i) (x j) := by
      change (3 / 4 : ℝ) ≤ 1 - q
      rw [h1_sub_q]
      have h4n : 1 / (n : ℝ) ^ 2 ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
        _ ≤ Real.exp (-(1 / (n : ℝ) ^ 2)) := Real.exp_le_exp.mpr (by linarith)
    exact h1q.trans hge
  have hint_norm : Integrable (fun G ↦ ‖msmNoiseMatrix ε x G‖) μ := Integrable.of_finite
  have hint_const : Integrable (fun _ : SimpleGraph (Fin n) ↦ (3 / 4 : ℝ)) μ :=
    Integrable.of_finite
  have hint_ge : (3 / 20 : ℝ) ≤ ∫ G, ‖msmNoiseMatrix ε x G‖ ∂μ := by
    calc (3 / 20 : ℝ) = (3 / 4 : ℝ) * (1 / 5 : ℝ) := by norm_num
      _ ≤ (3 / 4 : ℝ) * μ.real E := by gcongr
      _ = ∫ _G in E, (3 / 4 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ G in E, ‖msmNoiseMatrix ε x G‖ ∂μ :=
          setIntegral_mono_on hint_const.integrableOn hint_norm.integrableOn hmeasE hnorm_on_E
      _ ≤ ∫ G, ‖msmNoiseMatrix ε x G‖ ∂μ :=
          setIntegral_le_integral hint_norm (Filter.Eventually.of_forall fun G ↦ norm_nonneg _)
  have hn_gt : (40 * C / 3) ^ 2 < (n : ℝ) := by
    have h1 : ⌊(40 * C / 3) ^ 2⌋₊ + 1 ≤ n := le_max_right _ _
    have h2 : (40 * C / 3) ^ 2 < (⌊(40 * C / 3) ^ 2⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    exact h2.trans_le (by exact_mod_cast h1)
  have hsqrt_gt : 40 * C / 3 < Real.sqrt n := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 40 * C / 3)]
    exact Real.sqrt_lt_sqrt (by positivity) hn_gt
  have hC_lt : C * (2 / Real.sqrt n) < 3 / 20 := by
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    rw [mul_div_assoc', div_lt_iff₀ hsqrt_pos]
    linarith
  exact (mul_le_mul_of_nonneg_left hlhs_le hC.le).trans_lt (hC_lt.trans_le hint_ge)

/-- Genuine-MSM counterexample refuting literal `σ_* = max_{i ≠ j} √v_{ij}` in the exponential
spectral-norm tail bound: at Pareto exponent `α = 1 / 4 ∈ (0, 1)` and coupling
`ε_n = msmScale (1 / 4) n`, for every `δ ∈ (0, 1 / 2]` and `c > 0` there exist `n ≥ 2`, fitnesses
`x : Fin n → ℝ` with `∀ i, 1 ≤ x i`, and `t ≥ 0` such that
`n * exp (-t² / (c * σ_*²)) < ℙ((1 + δ) * (2 * √2 * σ) + t ≤ ‖H‖)`. -/
theorem counterexample_msm_tail_literal_sigma_star :
    ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ c > 0,
      ∃ n : ℕ, 2 ≤ n ∧ ∃ (x : Fin n → ℝ) (hx1 : ∀ i, 1 ≤ x i), ∃ t ≥ 0,
        (n : ℝ) * Real.exp
            (-(t ^ 2) / (c * (msmMaxEntryStd (msmScale (1 / 4) n) x) ^ 2)) <
          (msmGraphMeasure (msmScale (1 / 4) n) (msmScale_nonneg _ _) x
              (fun i ↦ zero_le_one.trans (hx1 i))).real
            {G | (1 + δ) * (2 * Real.sqrt 2 * msmRowStd (msmScale (1 / 4) n) x) + t ≤
              ‖msmNoiseMatrix (msmScale (1 / 4) n) x G‖} := by
  intro δ ⟨hδ0, hδ1⟩ c hc
  let n : ℕ := max 24 (⌈2048 * c ^ 2⌉₊ + 1)
  have hn24 : 24 ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hn24_real : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
  let ε : ℝ := msmScale (1 / 4) n
  have hε : 0 ≤ ε := msmScale_nonneg _ _
  let x : Fin n → ℝ := fun _ ↦ 1
  have hx1 : ∀ i : Fin n, 1 ≤ x i := fun _ ↦ le_rfl
  have hx0 : ∀ i : Fin n, 0 ≤ x i := fun _ ↦ zero_le_one
  refine ⟨n, hn2, x, hx1, 1 / 4, by norm_num, ?_⟩
  let μ := msmGraphMeasure ε hε x hx0
  have hε_eq : ε = 1 / (n : ℝ) ^ 4 := msmScale_quarter_eq hn1
  let p : ℝ := msmLinkProb ε 1 1
  have h1_sub_p : 1 - p = Real.exp (-(1 / (n : ℝ) ^ 4)) := by
    dsimp only [p]
    rw [msmLinkProb_apply, hε_eq, mul_one, mul_one, sub_sub_cancel]
  have hp_le : p ≤ 1 / (n : ℝ) ^ 4 := by
    have hexp := Real.add_one_le_exp (-(1 / (n : ℝ) ^ 4))
    linarith [h1_sub_p]
  have hn4_ge24 : (24 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn24_real 4
  have hp_ge : 1 / (2 * (n : ℝ) ^ 4) ≤ p := by
    have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by linarith
    have hexp_inv : 1 - p ≤ 1 / (1 + 1 / (n : ℝ) ^ 4) := by
      rw [h1_sub_p, Real.exp_neg, ← one_div (Real.exp _)]
      refine one_div_le_one_div_of_le (by positivity) ?_
      linarith [Real.add_one_le_exp (1 / (n : ℝ) ^ 4)]
    have halg : 1 - 1 / (1 + 1 / (n : ℝ) ^ 4) = 1 / ((n : ℝ) ^ 4 + 1) := by
      field_simp [hn4_pos.ne']
      ring
    have hden : 1 / (2 * (n : ℝ) ^ 4) ≤ 1 / ((n : ℝ) ^ 4 + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge
  have hv_le : ∀ i j : Fin n, msmVarProfile ε x i j ≤ 1 / (n : ℝ) ^ 4 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [msmVarProfile_diag]; positivity
    · exact (msmVarProfile_le_expected ε x i j).trans
        (by rw [msmExpectedMatrix_apply_of_ne ε x hij]; exact hp_le)
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  have hu01 : u₀ ≠ u₁ := fun h ↦ by simpa [u₀, u₁] using congr_arg Fin.val h
  have hσ_star_pos : 0 < msmMaxEntryStd ε x := by
    have hv01_pos : 0 < msmVarProfile ε x u₀ u₁ := by
      rw [msmVarProfile_apply, msmExpectedMatrix_apply_of_ne ε x hu01]
      exact mul_pos hp_pos (sub_pos.2 (msmLinkProb_lt_one ε 1 1))
    exact (Real.sqrt_pos.2 hv01_pos).trans_le (sqrt_msmVarProfile_le_msmMaxEntryStd ε x u₀ u₁)
  have hσ_star_le : msmMaxEntryStd ε x ≤ 1 / (n : ℝ) ^ 2 := by
    rw [msmMaxEntryStd_def]
    refine fold_max_zero_le (by positivity) fun q _ ↦ ?_
    calc Real.sqrt (msmVarProfile ε x q.1 q.2)
        ≤ Real.sqrt (1 / (n : ℝ) ^ 4) := Real.sqrt_le_sqrt (hv_le q.1 q.2)
      _ = 1 / (n : ℝ) ^ 2 := by
          rw [one_div, Real.sqrt_inv, show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
            Real.sqrt_sq (by positivity), one_div]
  have hσ_star_sq_le : (msmMaxEntryStd ε x) ^ 2 ≤ 1 / (n : ℝ) ^ 4 := by
    calc (msmMaxEntryStd ε x) ^ 2
        ≤ (1 / (n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (msmMaxEntryStd_nonneg ε x) hσ_star_le 2
      _ = 1 / (n : ℝ) ^ 4 := by ring
  have hrow_le : msmRowVar ε x ≤ 1 / (n : ℝ) ^ 2 := by
    rw [msmRowVar_def]
    refine fold_max_zero_le (by positivity) fun i _ ↦ ?_
    calc ∑ j : Fin n, msmVarProfile ε x i j
        ≤ ∑ _j : Fin n, (1 / (n : ℝ) ^ 4) := Finset.sum_le_sum fun j _ ↦ hv_le i j
      _ = (n : ℝ) / (n : ℝ) ^ 4 := by simp [div_eq_mul_inv]
      _ ≤ 1 / (n : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
            show (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 by ring]
          exact pow_le_pow_right₀ (by linarith) (by decide)
  have hσ_le : msmRowStd ε x ≤ 1 / (n : ℝ) := by
    rw [msmRowStd_def]
    calc Real.sqrt (msmRowVar ε x)
        ≤ Real.sqrt (1 / (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hrow_le
      _ = 1 / (n : ℝ) := by rw [one_div, Real.sqrt_inv, Real.sqrt_sq hn_pos.le, one_div]
  have hthresh_le :
      (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) + 1 / 4 ≤ 1 - p := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]; norm_num
    have h6n : 6 / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith
    have hp_quarter : p ≤ 1 / 4 :=
      hp_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    have h1 : (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) ≤ 6 / (n : ℝ) := by
      have hσ_nn := msmRowStd_nonneg ε x
      have hmul : 2 * Real.sqrt 2 * msmRowStd ε x ≤ 4 * (1 / (n : ℝ)) :=
        mul_le_mul (by linarith) hσ_le hσ_nn (by positivity)
      have hmul2 : (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) ≤
          (3 / 2 : ℝ) * (4 * (1 / (n : ℝ))) :=
        mul_le_mul (by linarith) hmul (mul_nonneg (by positivity) hσ_nn) (by positivity)
      linarith [show (3 / 2 : ℝ) * (4 * (1 / (n : ℝ))) = 6 / (n : ℝ) by ring]
    linarith
  have hprob_ge :
      1 / (2 * (n : ℝ) ^ 4) ≤
        μ.real {G | (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) + 1 / 4 ≤
          ‖msmNoiseMatrix ε x G‖} := by
    have hnd : ¬ (s(u₀, u₁) : Sym2 (Fin n)).IsDiag := by simpa using hu01
    have hsub : {G : SimpleGraph (Fin n) | s(u₀, u₁) ∈ G.edgeSet} ⊆
        {G | (1 + δ) * (2 * Real.sqrt 2 * msmRowStd ε x) + 1 / 4 ≤
          ‖msmNoiseMatrix ε x G‖} := by
      intro G hG
      have hadj : G.Adj u₀ u₁ := by simpa using hG
      exact hthresh_le.trans (opNorm_msmNoiseMatrix_ge_of_adj (ε := ε) (x := x) hadj)
    have hedge : μ.real {G : SimpleGraph (Fin n) | s(u₀, u₁) ∈ G.edgeSet} = p := by
      rw [show μ = SimpleGraph.inhomogeneousRandomMeasure (Fin n) (msmEdgeProb ε hε x hx0) from
          msmGraphMeasure_def ε hε x hx0,
        SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem _ hnd,
        coe_msmEdgeProb_mk, msmExpectedMatrix_apply_of_ne ε x hu01]
    exact hp_ge.trans (hedge ▸ measureReal_mono hsub)
  let u : ℝ := (n : ℝ) ^ 4 / (16 * c)
  have hu_pos : 0 < u := by positivity
  have hexp_le :
      Real.exp (-((1 / 4 : ℝ) ^ 2) / (c * (msmMaxEntryStd ε x) ^ 2)) ≤ Real.exp (-u) := by
    refine Real.exp_le_exp.mpr ?_
    have hden_pos : 0 < c * (msmMaxEntryStd ε x) ^ 2 := by positivity
    have hden_le : c * (msmMaxEntryStd ε x) ^ 2 ≤ c * (1 / (n : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hσ_star_sq_le hc.le
    have hdiv : u ≤ (1 / 4 : ℝ) ^ 2 / (c * (msmMaxEntryStd ε x) ^ 2) := by
      have hu_eq : u = (1 / 4 : ℝ) ^ 2 / (c * (1 / (n : ℝ) ^ 4)) := by
        dsimp only [u]; field_simp [hc.ne', hn_pos.ne']; ring
      rw [hu_eq]
      exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    have hneg : -((1 / 4 : ℝ) ^ 2) / (c * (msmMaxEntryStd ε x) ^ 2) =
        -((1 / 4 : ℝ) ^ 2 / (c * (msmMaxEntryStd ε x) ^ 2)) := by ring
    linarith
  have hexp_u_gt : u ^ 2 / 4 < Real.exp u := by
    have hhalf : u / 2 < Real.exp (u / 2) := by
      linarith [Real.add_one_le_exp (u / 2)]
    have hsq : (u / 2) ^ 2 < (Real.exp (u / 2)) ^ 2 :=
      pow_lt_pow_left₀ hhalf (by positivity) (by decide)
    have hadd : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add, add_halves]
    linarith
  have hn_exp_lt : (n : ℝ) * Real.exp (-u) < 1024 * c ^ 2 / (n : ℝ) ^ 7 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    have hdiv_lt : (n : ℝ) / Real.exp u < (n : ℝ) / (u ^ 2 / 4) :=
      div_lt_div_of_pos_left hn_pos (by positivity) hexp_u_gt
    refine hdiv_lt.trans_eq ?_
    dsimp only [u]
    field_simp [hc.ne', hn_pos.ne']
    ring
  have h2048_lt : 2048 * c ^ 2 < (n : ℝ) ^ 3 := by
    have h1 : ⌈2048 * c ^ 2⌉₊ + 1 ≤ n := le_max_right _ _
    have h2 : 2048 * c ^ 2 < (⌈2048 * c ^ 2⌉₊ : ℝ) + 1 := by
      linarith [Nat.le_ceil (2048 * c ^ 2)]
    have h3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    exact h2.trans_le ((by exact_mod_cast h1 : (⌈2048 * c ^ 2⌉₊ : ℝ) + 1 ≤ (n : ℝ)).trans h3)
  have hrat_lt : 1024 * c ^ 2 / (n : ℝ) ^ 7 < 1 / (2 * (n : ℝ) ^ 4) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hn4_pos : 0 < (n : ℝ) ^ 4 := by positivity
    have hmul := mul_lt_mul_of_pos_right h2048_lt hn4_pos
    linarith [show 2048 * c ^ 2 * (n : ℝ) ^ 4 = 1024 * c ^ 2 * (2 * (n : ℝ) ^ 4) by ring,
      show (n : ℝ) ^ 3 * (n : ℝ) ^ 4 = (n : ℝ) ^ 7 by ring]
  exact ((mul_le_mul_of_nonneg_left hexp_le hn_pos.le).trans_lt hn_exp_lt).trans
    (hrat_lt.trans_le hprob_ge)

/-! ### 4. Unconditional Exponential Lower Tail Bound -/

private lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let hd := fun t : ℝ ↦
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
      ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).sub ((hasDerivAt_id' t).neg.exp)
  have hmono := monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ by
    rw [(hd t).deriv]
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    linarith [Real.add_one_le_exp (-t)]
  have hg0 := hmono hu
  dsimp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hg0
  simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, neg_zero,
    Real.exp_zero, sub_self] at hg0
  linarith

private lemma sum_row_sq_le_opNorm_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (i : Fin n) :
    ∑ j : Fin n, (A i j) ^ 2 ≤ ‖A‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let v : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ e)
  have hv_le : ‖v‖ ≤ ‖A‖ := by simpa [v, he] using A.l2_opNorm_mulVec e
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin n, (A i j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : v.ofLp j = A i j := by
      simp [v, e, Matrix.mulVec_single, hA.apply i j]
    rw [Real.norm_eq_abs, sq_abs, hj]
  exact hv_sq ▸ pow_le_pow_left₀ (norm_nonneg v) hv_le 2

/-- Unconditional exponential lower tail bound for the spectral norm of `msmNoiseMatrix`:
for every `n : ℕ`, `0 ≤ ε`, `x : Fin n → ℝ` (`∀ k, 0 ≤ x k`), and `0 < δ < 1`,
`1 - exp (-(1 / 2) * δ ^ 2 * (msmRowStd ε x) ^ 2) ≤ ℙ(√(1 - δ) * msmRowStd ε x ≤ ‖H‖)`. -/
theorem measureReal_opNorm_msmNoiseMatrix_ge_lower {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - Real.exp (-(1 / 2) * δ ^ 2 * (msmRowStd ε x) ^ 2) ≤
      (msmGraphMeasure ε hε x hx).real
        {G | Real.sqrt (1 - δ) * msmRowStd ε x ≤ ‖msmNoiseMatrix ε x G‖} := by
  by_cases hn0 : n = 0
  · subst hn0
    have hσ0 : msmRowStd ε x = 0 := by
      rw [msmRowStd_def, msmRowVar_def]
      simp
    simp [hσ0]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    let μ := msmGraphMeasure ε hε x hx
    let σ : ℝ := msmRowStd ε x
    obtain ⟨i₀, hi₀⟩ := exists_sum_msmVarProfile_eq_msmRowStd_sq hn1 hε hx
    let S : Finset (Fin n) := Finset.univ.erase i₀
    have hsum_S : ∑ j ∈ S, msmVarProfile ε x i₀ j = σ ^ 2 := by
      dsimp only [S, σ]
      rw [sum_msmVarProfile_erase_eq, hi₀]
    let Y : Fin n → SimpleGraph (Fin n) → ℝ := fun j G ↦ (msmNoiseMatrix ε x G i₀ j) ^ 2
    have hY_nn : ∀ j G, 0 ≤ Y j G := fun j G ↦ sq_nonneg _
    have hY_le1 : ∀ j G, Y j G ≤ 1 := fun j G ↦ by
      dsimp only [Y]
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (abs_msmNoiseMatrix_apply_le_one hε hx G i₀ j) 2).trans_eq (one_pow 2)
    have hmgf_entry : ∀ j : Fin n,
        ∫ G, Real.exp (-(δ * Y j G)) ∂μ ≤
          Real.exp (-((δ - δ ^ 2 / 2) * msmVarProfile ε x i₀ j)) := fun j ↦ by
      have hpt : ∀ G, Real.exp (-(δ * Y j G)) ≤ 1 - (δ - δ ^ 2 / 2) * Y j G := fun G ↦ by
        have hq := exp_neg_le_quadratic (mul_nonneg hδ0.le (hY_nn j G))
        have hsq_le : (Y j G) ^ 2 ≤ Y j G := by nlinarith [hY_nn j G, hY_le1 j G]
        nlinarith [sq_pos_of_pos hδ0]
      have hint1 : Integrable (fun G ↦ Real.exp (-(δ * Y j G))) μ := Integrable.of_finite
      have hint2 : Integrable (fun G ↦ 1 - (δ - δ ^ 2 / 2) * Y j G) μ := Integrable.of_finite
      have hintY : Integrable (Y j) μ := Integrable.of_finite
      calc ∫ G, Real.exp (-(δ * Y j G)) ∂μ
          ≤ ∫ G, (1 - (δ - δ ^ 2 / 2) * Y j G) ∂μ :=
            integral_mono hint1 hint2 hpt
        _ = 1 - (δ - δ ^ 2 / 2) * msmVarProfile ε x i₀ j := by
            rw [integral_sub (integrable_const _) (hintY.const_mul _), integral_const,
              integral_const_mul, probReal_univ, one_smul]
            dsimp only [Y]
            rw [integral_msmNoiseMatrix_apply_sq_eq_msmVarProfile]
        _ ≤ Real.exp (-((δ - δ ^ 2 / 2) * msmVarProfile ε x i₀ j)) := by
            linarith [Real.add_one_le_exp (-((δ - δ ^ 2 / 2) * msmVarProfile ε x i₀ j))]
    let φ : S → Sym2 (Fin n) := fun j ↦ s(i₀, j.1)
    have hφ_inj : Function.Injective φ := by
      intro j₁ j₂ hφ
      have hsym := Sym2.eq_iff.1 hφ
      rcases hsym with ⟨_, h12⟩ | ⟨hi2, _⟩
      · exact Subtype.ext h12
      · exact False.elim ((Finset.mem_erase.1 j₂.2).1 hi2.symm)
    have hind_S : iIndepFun (fun (j : S) G ↦ Real.exp (-(δ * Y j.1 G))) μ := by
      have hmeas_fn : Measurable (fun z : ℝ ↦ Real.exp (-(δ * z ^ 2))) :=
        Real.continuous_exp.measurable.comp
          (measurable_neg.comp ((continuous_pow 2).measurable.const_mul δ))
      have hpre := (iIndepFun_msmNoiseMatrix_sym2 ε hε x hx).precomp hφ_inj
      have hcomp := hpre.comp (fun _ (z : ℝ) ↦ Real.exp (-(δ * z ^ 2))) fun _ ↦ hmeas_fn
      refine hcomp.congr fun j ↦ Filter.Eventually.of_forall fun G ↦ ?_
      dsimp only [Function.comp_def, φ, Y]
      rw [Matrix.IsSymm.sym2Lift_mk]
    have hmgf_sum :
        ∫ G, Real.exp (-(δ * ∑ j ∈ S, Y j G)) ∂μ ≤
          Real.exp (-((δ - δ ^ 2 / 2) * σ ^ 2)) := by
      have hprod_eq : ∀ G, Real.exp (-(δ * ∑ j ∈ S, Y j G)) =
          ∏ j : S, Real.exp (-(δ * Y j.1 G)) := fun G ↦ by
        symm
        rw [Finset.prod_coe_sort S fun j ↦ Real.exp (-(δ * Y j G)), ← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp_rw [hprod_eq]
      rw [hind_S.integral_fun_prod_eq_prod_integral
          fun _ ↦ (measurable_of_finite _).aestronglyMeasurable,
        Finset.prod_coe_sort S fun j ↦ ∫ G, Real.exp (-(δ * Y j G)) ∂μ]
      calc ∏ j ∈ S, ∫ G, Real.exp (-(δ * Y j G)) ∂μ
          ≤ ∏ j ∈ S, Real.exp (-((δ - δ ^ 2 / 2) * msmVarProfile ε x i₀ j)) :=
            Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
              fun j _ ↦ hmgf_entry j
        _ = Real.exp (-((δ - δ ^ 2 / 2) * σ ^ 2)) := by
            rw [← Real.exp_sum, ← hsum_S, Finset.mul_sum, ← Finset.sum_neg_distrib]
    let A : Set (SimpleGraph (Fin n)) :=
      {G | Real.sqrt (1 - δ) * σ ≤ ‖msmNoiseMatrix ε x G‖}
    have hmeasA : MeasurableSet A := MeasurableSet.of_discrete
    have hon_compl : ∀ G ∈ Aᶜ,
        Real.exp (-(δ * (1 - δ) * σ ^ 2)) ≤ Real.exp (-(δ * ∑ j ∈ S, Y j G)) := by
      intro G hG
      have hlt : ‖msmNoiseMatrix ε x G‖ < Real.sqrt (1 - δ) * σ :=
        not_le.1 (by simpa [A] using hG)
      have hrow_le_norm : ∑ j ∈ S, Y j G ≤ ‖msmNoiseMatrix ε x G‖ ^ 2 := by
        calc ∑ j ∈ S, Y j G
            ≤ ∑ j : Fin n, Y j G :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i₀ Finset.univ)
                fun j _ _ ↦ hY_nn j G
          _ ≤ ‖msmNoiseMatrix ε x G‖ ^ 2 :=
              sum_row_sq_le_opNorm_sq (isSymm_msmNoiseMatrix ε x G) i₀
      have hsq_lt : ‖msmNoiseMatrix ε x G‖ ^ 2 ≤ (1 - δ) * σ ^ 2 := by
        calc ‖msmNoiseMatrix ε x G‖ ^ 2
            ≤ (Real.sqrt (1 - δ) * σ) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
          _ = (1 - δ) * σ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by linarith)]
      refine Real.exp_le_exp.mpr ?_
      have hle_sum : ∑ j ∈ S, Y j G ≤ (1 - δ) * σ ^ 2 := hrow_le_norm.trans hsq_lt
      have hmul := mul_le_mul_of_nonneg_left hle_sum hδ0.le
      linarith
    have hint_exp : Integrable (fun G ↦ Real.exp (-(δ * ∑ j ∈ S, Y j G))) μ :=
      Integrable.of_finite
    have hint_const : Integrable
        (fun _ : SimpleGraph (Fin n) ↦ Real.exp (-(δ * (1 - δ) * σ ^ 2))) μ :=
      Integrable.of_finite
    have hmarkov :
        Real.exp (-(δ * (1 - δ) * σ ^ 2)) * μ.real Aᶜ ≤
          Real.exp (-((δ - δ ^ 2 / 2) * σ ^ 2)) := by
      calc Real.exp (-(δ * (1 - δ) * σ ^ 2)) * μ.real Aᶜ
          = ∫ _G in Aᶜ, Real.exp (-(δ * (1 - δ) * σ ^ 2)) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ G in Aᶜ, Real.exp (-(δ * ∑ j ∈ S, Y j G)) ∂μ :=
            setIntegral_mono_on hint_const.integrableOn
              hint_exp.integrableOn hmeasA.compl hon_compl
        _ ≤ ∫ G, Real.exp (-(δ * ∑ j ∈ S, Y j G)) ∂μ :=
            setIntegral_le_integral hint_exp
              (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        _ ≤ Real.exp (-((δ - δ ^ 2 / 2) * σ ^ 2)) := hmgf_sum
    have hcompl_le : μ.real Aᶜ ≤ Real.exp (-(1 / 2) * δ ^ 2 * σ ^ 2) := by
      rw [← le_div_iff₀' (Real.exp_pos _)] at hmarkov
      refine hmarkov.trans_eq ?_
      rw [← Real.exp_sub]
      congr 1
      ring
    have hprobA : μ.real A = 1 - μ.real Aᶜ := by
      have h := probReal_compl_eq_one_sub (μ := μ) hmeasA
      linarith
    linarith

/-- Universal-constant formulation of the exponential lower tail bound for `msmNoiseMatrix`
(realized with `c = 1 / 2`). -/
theorem exists_const_lower_tail_opNorm_msmNoiseMatrix :
    ∃ c > 0, ∀ {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
      {δ : ℝ}, 0 < δ → δ < 1 →
      1 - Real.exp (-c * δ ^ 2 * (msmRowStd ε x) ^ 2) ≤
        (msmGraphMeasure ε hε x hx).real
          {G | Real.sqrt (1 - δ) * msmRowStd ε x ≤ ‖msmNoiseMatrix ε x G‖} :=
  ⟨1 / 2, by norm_num, fun {_} ε hε x hx {_} hδ0 hδ1 ↦ by
    simpa only [neg_div, neg_mul] using
      measureReal_opNorm_msmNoiseMatrix_ge_lower ε hε x hx hδ0 hδ1⟩

/-- High-probability lower bound in the logarithmic-variance regime `C * log n ≤ σ ^ 2`:
for `1 ≤ n`, `1 - n ^ (-C / 8) ≤ ℙ((1 / √2) * msmRowStd ε x ≤ ‖H‖)`. -/
theorem measureReal_opNorm_msmNoiseMatrix_ge_lower_of_log_le {n : ℕ} (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k)
    {C : ℝ} (hvar : C * Real.log n ≤ (msmRowStd ε x) ^ 2) :
    1 - (n : ℝ) ^ (-(C / 8)) ≤
      (msmGraphMeasure ε hε x hx).real
        {G | (1 / Real.sqrt 2) * msmRowStd ε x ≤ ‖msmNoiseMatrix ε x G‖} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hlow := measureReal_opNorm_msmNoiseMatrix_ge_lower ε hε x hx
    (δ := 1 / 2) (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.sqrt_inv, one_div]
  rw [hsqrt] at hlow
  have hexp : Real.exp (-(1 / 2) * (1 / 2 : ℝ) ^ 2 * (msmRowStd ε x) ^ 2) ≤
      (n : ℝ) ^ (-(C / 8)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    linarith
  linarith

end Papers.arxiv_2509_12407

end
