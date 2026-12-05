module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10688.AnalyticDecomp
public import Papers.arxiv_2509_10688.AnalyticRellich
public import Papers.arxiv_2509_10688.BlockCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Combined Perturbation Bounds for Eigenstructure of Hermitian Matrices

This module formalizes under standard Lean axioms the Hermitian eigenvalue and eigenspace
perturbation theory of Xiao Shan Chen and Hongguo Xu (`arXiv:2509.10688`, Section 1 lines 297–326
and Section 2 lines 430–756).

## Main declarations

- `Papers.«arxiv-2509.10688».specGap`, `Papers.«arxiv-2509.10688».deltaBlock`,
  `Papers.«arxiv-2509.10688».deltaBlockMin`, `Papers.«arxiv-2509.10688».deltaGlobalMin`:
  pairwise spectral gap $\delta_{ji}(t)$, block spectral gap $\delta_j(t)$, minimum interval gap
  $\delta_{j,\min}$, and global minimum gap $\delta_{\min}$, with continuity and attainment APIs.
- `Papers.«arxiv-2509.10688».specGap_sq_mul_frobNorm_sq_le_commutator_sq`: Frobenius lower bound
  for the Hermitian Sylvester operator $X \mapsto X M_2 - M_1 X$.
- `Papers.«arxiv-2509.10688».hermitian_multi_block_combined_bound` and
  `Papers.«arxiv-2509.10688».hermitian_global_gap_combined_bound`: multi-block combined
  eigenvalue and eigenspace-basis perturbation bounds along a gauge-parallel real-analytic block
  spectral factorization.
- `Papers.«arxiv-2509.10688».unitary_path_const_of_single_block_gauge` and
  `Papers.«arxiv-2509.10688».hermitian_single_full_block_hoffman_wielandt`: single-block
  degeneracy recovering Hoffman–Wielandt.
- `Papers.«arxiv-2509.10688».deltaBlock_sub_two_mul_opNorm_le_deltaBlockMin`: Weyl-homotopy gap
  lower bound $\delta_{j,\min} \ge \delta_j(0) - 2\|\Delta A\|_2$ when
  $2\|\Delta A\|_2 < \delta_j(0)$.
- `Papers.«arxiv-2509.10688».hermitian_rank_one_blocks_combined_bound`: specialization to `n`
  rank-one eigenvector blocks.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 1 (Eqs. (1.1)–(1.3)) and Section 2 (Eqs. (2.5)–(2.6),
  Theorem 2.1 / Eq. (2.7) / Eq. (2.17), Remark 2.1, Remark 2.2, Remark 2.3).
  (Canonical-angle / Davis–Kahan / Li–Sun bounds, local single-block bounds, and the
  $3 \times 3$ non-vacuity witness live in `Papers.«arxiv-2509.10688».HermitianAngles`.)
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Topology

namespace Papers.arxiv_2509_10688

/-! ### 1. Spectral Gap Definitions and Continuity API -/

/-- Pairwise spectral distance $\min_{\lambda_1 \in \lambda(M_1),\, \lambda_2 \in \lambda(M_2)}
|\lambda_1 - \lambda_2|$ between two square complex matrices. -/
def specGap {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (M₁ : Matrix m₁ m₁ ℂ) (M₂ : Matrix m₂ m₂ ℂ) : ℝ :=
  sInf { d : ℝ | ∃ z₁ ∈ spectrum ℂ M₁, ∃ z₂ ∈ spectrum ℂ M₂, d = ‖z₁ - z₂‖ }

/-- Definitional expansion of `specGap`. -/
theorem specGap_def {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (M₁ : Matrix m₁ m₁ ℂ) (M₂ : Matrix m₂ m₂ ℂ) :
    specGap M₁ M₂ = sInf { d : ℝ | ∃ z₁ ∈ spectrum ℂ M₁, ∃ z₂ ∈ spectrum ℂ M₂, d = ‖z₁ - z₂‖ } :=
  by rfl

/-- `specGap` is always nonnegative. -/
theorem specGap_nonneg {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (M₁ : Matrix m₁ m₁ ℂ) (M₂ : Matrix m₂ m₂ ℂ) :
    0 ≤ specGap M₁ M₂ :=
  Real.sInf_nonneg fun _ ⟨z₁, _, z₂, _, hd⟩ ↦ hd ▸ norm_nonneg (z₁ - z₂)

/-- `specGap` is symmetric in its two matrix arguments. -/
theorem specGap_comm {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (M₁ : Matrix m₁ m₁ ℂ) (M₂ : Matrix m₂ m₂ ℂ) :
    specGap M₁ M₂ = specGap M₂ M₁ := by
  rw [specGap_def, specGap_def]
  congr 1; ext d
  exact ⟨fun ⟨z₁, hz₁, z₂, hz₂, hd⟩ ↦ ⟨z₂, hz₂, z₁, hz₁, hd.trans (norm_sub_rev z₁ z₂)⟩,
    fun ⟨z₂, hz₂, z₁, hz₁, hd⟩ ↦ ⟨z₁, hz₁, z₂, hz₂, hd.trans (norm_sub_rev z₂ z₁)⟩⟩

private theorem spectrum_complex_matrix_nonempty {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (M : Matrix m m ℂ) : (spectrum ℂ M).Nonempty := by
  open scoped Matrix.Norms.Operator in
  exact spectrum.nonempty M

/-- For any `z₁ ∈ spectrum ℂ M₁` and `z₂ ∈ spectrum ℂ M₂`, `specGap M₁ M₂ ≤ ‖z₁ - z₂‖`. -/
theorem specGap_le_norm_sub {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    {M₁ : Matrix m₁ m₁ ℂ} {M₂ : Matrix m₂ m₂ ℂ}
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ spectrum ℂ M₁) (hz₂ : z₂ ∈ spectrum ℂ M₂) :
    specGap M₁ M₂ ≤ ‖z₁ - z₂‖ :=
  csInf_le ⟨0, fun _ ⟨w₁, _, w₂, _, hd⟩ ↦ hd ▸ norm_nonneg (w₁ - w₂)⟩ ⟨z₁, hz₁, z₂, hz₂, rfl⟩

/-- Greatest-lower-bound universal property of `specGap` on nonempty index types. -/
theorem le_specGap_iff {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Nonempty m₁] [Nonempty m₂]
    {M₁ : Matrix m₁ m₁ ℂ} {M₂ : Matrix m₂ m₂ ℂ} {c : ℝ} :
    c ≤ specGap M₁ M₂ ↔ ∀ z₁ ∈ spectrum ℂ M₁, ∀ z₂ ∈ spectrum ℂ M₂, c ≤ ‖z₁ - z₂‖ := by
  obtain ⟨w₁, hw₁⟩ := spectrum_complex_matrix_nonempty M₁
  obtain ⟨w₂, hw₂⟩ := spectrum_complex_matrix_nonempty M₂
  let S : Set ℝ := { d : ℝ | ∃ z₁ ∈ spectrum ℂ M₁, ∃ z₂ ∈ spectrum ℂ M₂, d = ‖z₁ - z₂‖ }
  have hbdd : BddBelow S := ⟨0, fun _ ⟨z₁, _, z₂, _, hd⟩ ↦ hd ▸ norm_nonneg (z₁ - z₂)⟩
  have hne : S.Nonempty := ⟨‖w₁ - w₂‖, w₁, hw₁, w₂, hw₂, rfl⟩
  rw [specGap_def, le_csInf_iff hbdd hne]
  exact ⟨fun h z₁ hz₁ z₂ hz₂ ↦ h ‖z₁ - z₂‖ ⟨z₁, hz₁, z₂, hz₂, rfl⟩,
    fun h _ ⟨z₁, hz₁, z₂, hz₂, hd⟩ ↦ hd ▸ h z₁ hz₁ z₂ hz₂⟩

private theorem spectrum_eq_range_eigDownVec {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    spectrum ℂ M = Set.range fun p : Fin (Fintype.card m) ↦ (eigDownVec M p : ℂ) := by
  rw [hM.spectrum_eq_image_range, eigDownVec_of_isHermitian hM]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  have heig : ∀ p : Fin (Fintype.card m), hM.eigenvalues (e p) = hM.eigenvalues₀ p := fun p ↦ by
    simp [Matrix.IsHermitian.eigenvalues, e]
  ext z; simp only [Set.mem_image, Set.mem_range, RCLike.ofReal_eq_complex_ofReal]
  constructor
  · rintro ⟨r, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm i, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨hM.eigenvalues (e p), ⟨e p, rfl⟩, congrArg Complex.ofReal (heig p)⟩

private theorem spectrum_real_eq_range_eigDownVec {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    spectrum ℝ M = Set.range (eigDownVec M) := by
  rw [hM.spectrum_real_eq_range_eigenvalues, eigDownVec_of_isHermitian hM]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  have heig : ∀ p : Fin (Fintype.card m), hM.eigenvalues (e p) = hM.eigenvalues₀ p := fun p ↦ by
    simp [Matrix.IsHermitian.eigenvalues, e]
  ext r; simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩, fun ⟨p, hp⟩ ↦ ⟨e p, (heig p).trans hp⟩⟩

/-- For Hermitian `M₁` and `M₂` on nonempty finite index types, `specGap M₁ M₂` equals the finite
minimum of `|eigDownVec M₁ p - eigDownVec M₂ q|`. -/
theorem specGap_eq_inf_abs_eigDownVec_sub {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Nonempty m₁] [Nonempty m₂]
    {M₁ : Matrix m₁ m₁ ℂ} {M₂ : Matrix m₂ m₂ ℂ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    let hne : (Finset.univ : Finset (Fin (Fintype.card m₁) × Fin (Fintype.card m₂))).Nonempty :=
      ⟨(⟨0, Fintype.card_pos⟩, ⟨0, Fintype.card_pos⟩), Finset.mem_univ _⟩
    specGap M₁ M₂ = Finset.univ.inf' hne fun pq ↦ |eigDownVec M₁ pq.1 - eigDownVec M₂ pq.2| := by
  intro hne
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    rintro ⟨p, q⟩ _
    have hp : (eigDownVec M₁ p : ℂ) ∈ spectrum ℂ M₁ := by
      rw [spectrum_eq_range_eigDownVec hM₁]; exact ⟨p, rfl⟩
    have hq : (eigDownVec M₂ q : ℂ) ∈ spectrum ℂ M₂ := by
      rw [spectrum_eq_range_eigDownVec hM₂]; exact ⟨q, rfl⟩
    simpa [← Complex.ofReal_sub, Complex.norm_real] using specGap_le_norm_sub hp hq
  · rw [le_specGap_iff]
    intro z₁ hz₁ z₂ hz₂
    rw [spectrum_eq_range_eigDownVec hM₁] at hz₁
    rw [spectrum_eq_range_eigDownVec hM₂] at hz₂
    rcases hz₁ with ⟨p, rfl⟩
    rcases hz₂ with ⟨q, rfl⟩
    have hle := Finset.inf'_le
      (f := fun pq : Fin (Fintype.card m₁) × Fin (Fintype.card m₂) ↦
        |eigDownVec M₁ pq.1 - eigDownVec M₂ pq.2|) (Finset.mem_univ (p, q))
    have hnorm : ‖(eigDownVec M₁ p : ℂ) - (eigDownVec M₂ q : ℂ)‖ =
        |eigDownVec M₁ p - eigDownVec M₂ q| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hnorm ▸ hle

/-- Attainment of `specGap M₁ M₂` at an ordered eigenvalue pair `(p, q)` for Hermitian matrices on
nonempty finite index types. -/
theorem exists_eigDownVec_abs_sub_eq_specGap {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Nonempty m₁] [Nonempty m₂]
    {M₁ : Matrix m₁ m₁ ℂ} {M₂ : Matrix m₂ m₂ ℂ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    ∃ (p : Fin (Fintype.card m₁)) (q : Fin (Fintype.card m₂)),
      |eigDownVec M₁ p - eigDownVec M₂ q| = specGap M₁ M₂ := by
  let hne : (Finset.univ : Finset (Fin (Fintype.card m₁) × Fin (Fintype.card m₂))).Nonempty :=
    ⟨(⟨0, Fintype.card_pos⟩, ⟨0, Fintype.card_pos⟩), Finset.mem_univ _⟩
  obtain ⟨⟨p, q⟩, _, hpq⟩ := Finset.exists_mem_eq_inf' hne
    fun pq ↦ |eigDownVec M₁ pq.1 - eigDownVec M₂ pq.2|
  exact ⟨p, q, hpq.symm.trans (specGap_eq_inf_abs_eigDownVec_sub hM₁ hM₂).symm⟩

private theorem continuous_eigDownVec_of_continuous {X : Type*} [TopologicalSpace X]
    {m : Type*} [Fintype m] [DecidableEq m] {M : X → Matrix m m ℂ}
    (hcont : Continuous M) (hHerm : ∀ x, (M x).IsHermitian)
    (p : Fin (Fintype.card m)) : Continuous fun x ↦ eigDownVec (M x) p := by
  open scoped Matrix.Norms.L2Operator in
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (M x₀) hε)] with x hx
  rw [Real.dist_eq]
  have hlt : ‖M x - M x₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hop : opNorm (M x - M x₀) = ‖M x - M x₀‖ := by rw [opNorm_def]; rfl
  exact (abs_eigDownVec_sub_le_opNorm (hHerm x) (hHerm x₀) p).trans_lt (hop.trans_lt hlt)

/-- Continuity of `x ↦ specGap (M₁ x) (M₂ x)` along continuous Hermitian matrix families on
nonempty finite index types. -/
theorem continuous_specGap_of_continuous {X : Type*} [TopologicalSpace X]
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Nonempty m₁] [Nonempty m₂]
    {M₁ : X → Matrix m₁ m₁ ℂ} {M₂ : X → Matrix m₂ m₂ ℂ}
    (hcont₁ : Continuous M₁) (hcont₂ : Continuous M₂)
    (hHerm₁ : ∀ x, (M₁ x).IsHermitian) (hHerm₂ : ∀ x, (M₂ x).IsHermitian) :
    Continuous fun x ↦ specGap (M₁ x) (M₂ x) := by
  let hne : (Finset.univ : Finset (Fin (Fintype.card m₁) × Fin (Fintype.card m₂))).Nonempty :=
    ⟨(⟨0, Fintype.card_pos⟩, ⟨0, Fintype.card_pos⟩), Finset.mem_univ _⟩
  let g : Fin (Fintype.card m₁) × Fin (Fintype.card m₂) → X → ℝ :=
    fun pq x ↦ |eigDownVec (M₁ x) pq.1 - eigDownVec (M₂ x) pq.2|
  have hfun : (fun x ↦ specGap (M₁ x) (M₂ x)) = Finset.univ.inf' hne g := by
    funext x
    rw [specGap_eq_inf_abs_eigDownVec_sub (hHerm₁ x) (hHerm₂ x), Finset.inf'_apply]
  rw [hfun]
  exact Continuous.finset_inf' hne fun pq _ ↦
    ((continuous_eigDownVec_of_continuous hcont₁ hHerm₁ pq.1).sub
      (continuous_eigDownVec_of_continuous hcont₂ hHerm₂ pq.2)).abs

/-- Instantaneous block spectral gap $\delta_j(t) = \min_{i \neq j} \delta_{ji}(t)$ of the `j`-th
block `Λ j t` against all other blocks `Λ i t` (`i ≠ j`). -/
def deltaBlock {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) (t : ℝ) : ℝ :=
  sInf { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = specGap (Λ j t) (Λ i t) }

/-- Definitional expansion of `deltaBlock`. -/
theorem deltaBlock_def {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) (t : ℝ) :
    deltaBlock Λ j t = sInf { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = specGap (Λ j t) (Λ i t) } := by rfl

/-- `deltaBlock` is always nonnegative. -/
theorem deltaBlock_nonneg {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) (t : ℝ) :
    0 ≤ deltaBlock Λ j t :=
  Real.sInf_nonneg fun _ ⟨i, _, hd⟩ ↦ hd ▸ specGap_nonneg (Λ j t) (Λ i t)

/-- For every `i ≠ j`, `deltaBlock Λ j t ≤ specGap (Λ j t) (Λ i t)`. -/
theorem deltaBlock_le_specGap {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
    {i j : Fin k} (hij : i ≠ j) (t : ℝ) :
    deltaBlock Λ j t ≤ specGap (Λ j t) (Λ i t) :=
  csInf_le ⟨0, fun _ ⟨l, _, hd⟩ ↦ hd ▸ specGap_nonneg (Λ j t) (Λ l t)⟩ ⟨i, hij, rfl⟩

/-- Continuity of `t ↦ deltaBlock Λ j t` on `ℝ` when all block sizes are positive and each `Λ i`
is a continuous Hermitian matrix path. -/
theorem continuous_deltaBlock_of_continuous {k : ℕ} {r : Fin k → ℕ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hr : ∀ i : Fin k, 0 < r i)
    (hcont : ∀ i : Fin k, Continuous (Λ i))
    (hHerm : ∀ (i : Fin k) (t : ℝ), (Λ i t).IsHermitian) (j : Fin k) :
    Continuous (deltaBlock Λ j) := by
  have : ∀ i : Fin k, Nonempty (Fin (r i)) := fun i ↦ ⟨⟨0, hr i⟩⟩
  by_cases hne : (Finset.univ.erase j).Nonempty
  · let g : Fin k → ℝ → ℝ := fun i t ↦ specGap (Λ j t) (Λ i t)
    have hfun : deltaBlock Λ j = (Finset.univ.erase j).inf' hne g := by
      funext t
      rw [Finset.inf'_apply]
      apply le_antisymm
      · rw [Finset.le_inf'_iff]
        intro i hi
        exact deltaBlock_le_specGap Λ (Finset.ne_of_mem_erase hi) t
      · obtain ⟨i₀, hi₀⟩ := hne
        rw [deltaBlock_def]
        refine le_csInf ⟨specGap (Λ j t) (Λ i₀ t), i₀, Finset.ne_of_mem_erase hi₀, rfl⟩ ?_
        rintro _ ⟨i, hij, rfl⟩
        exact Finset.inf'_le (f := fun l ↦ g l t)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    rw [hfun]
    exact Continuous.finset_inf' hne fun i _ ↦
      continuous_specGap_of_continuous (hcont j) (hcont i) (hHerm j) (hHerm i)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hconst : deltaBlock Λ j = fun _ ↦ 0 := by
      funext t
      have hemp : { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = specGap (Λ j t) (Λ i t) } = ∅ := by
        ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, hij, _⟩
        exact Finset.notMem_empty i (hne ▸ Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      simp [deltaBlock_def, hemp]
    rw [hconst]; exact continuous_const

/-- Minimum block spectral gap $\delta_{j,\min} = \inf_{t \in [0, 1]} \delta_j(t)$ over `[0, 1]`. -/
def deltaBlockMin {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) : ℝ :=
  sInf (deltaBlock Λ j '' Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `deltaBlockMin`. -/
theorem deltaBlockMin_def {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) :
    deltaBlockMin Λ j = sInf (deltaBlock Λ j '' Set.Icc (0 : ℝ) 1) := by rfl

/-- `deltaBlockMin` is always nonnegative. -/
theorem deltaBlockMin_nonneg {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) :
    0 ≤ deltaBlockMin Λ j :=
  Real.sInf_nonneg fun _ ⟨t, _, hd⟩ ↦ hd ▸ deltaBlock_nonneg Λ j t

/-- `deltaBlockMin Λ j ≤ deltaBlock Λ j t` for every `t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem deltaBlockMin_le_deltaBlock {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deltaBlockMin Λ j ≤ deltaBlock Λ j t :=
  csInf_le ⟨0, fun _ ⟨s, _, hd⟩ ↦ hd ▸ deltaBlock_nonneg Λ j s⟩ ⟨t, ht, rfl⟩

/-- Attainment of `deltaBlockMin Λ j` at some `t₀ ∈ Set.Icc (0 : ℝ) 1` when `Λ` is a continuous
Hermitian block family with positive block sizes. -/
theorem exists_mem_Icc_deltaBlock_eq_deltaBlockMin {k : ℕ} {r : Fin k → ℕ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hr : ∀ i : Fin k, 0 < r i)
    (hcont : ∀ i : Fin k, Continuous (Λ i))
    (hHerm : ∀ (i : Fin k) (t : ℝ), (Λ i t).IsHermitian) (j : Fin k) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, deltaBlock Λ j t₀ = deltaBlockMin Λ j := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (continuous_deltaBlock_of_continuous hr hcont hHerm j).continuousOn
  refine ⟨t₀, ht₀, le_antisymm ?_ (deltaBlockMin_le_deltaBlock Λ j ht₀)⟩
  rw [deltaBlockMin_def]
  exact le_csInf (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmin ht)

/-- Global minimum block spectral gap $\delta_{\min} = \inf_j \delta_{j,\min}$. -/
def deltaGlobalMin {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) : ℝ :=
  sInf (Set.range (deltaBlockMin Λ))

/-- Definitional expansion of `deltaGlobalMin`. -/
theorem deltaGlobalMin_def {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) :
    deltaGlobalMin Λ = sInf (Set.range (deltaBlockMin Λ)) := by rfl

/-- `deltaGlobalMin` is always nonnegative. -/
theorem deltaGlobalMin_nonneg {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) :
    0 ≤ deltaGlobalMin Λ :=
  Real.sInf_nonneg fun _ ⟨j, hd⟩ ↦ hd ▸ deltaBlockMin_nonneg Λ j

/-- `deltaGlobalMin Λ ≤ deltaBlockMin Λ j` for every `j : Fin k`. -/
theorem deltaGlobalMin_le_deltaBlockMin {k : ℕ} {r : Fin k → ℕ}
    (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ) (j : Fin k) :
    deltaGlobalMin Λ ≤ deltaBlockMin Λ j :=
  csInf_le ⟨0, fun _ ⟨i, hd⟩ ↦ hd ▸ deltaBlockMin_nonneg Λ i⟩ ⟨j, rfl⟩

/-! ### 2. Sylvester Commutator Lower Bound and Differential Block Identities -/

/-- **Hermitian Sylvester commutator Frobenius lower bound**: for Hermitian matrices
`M₁ : Matrix (Fin r₁) (Fin r₁) ℂ` and `M₂ : Matrix (Fin r₂) (Fin r₂) ℂ` (`0 < r₁`, `0 < r₂`) and
any `X : Matrix (Fin r₁) (Fin r₂) ℂ`,
`specGap M₂ M₁ ^ 2 * frobNorm X ^ 2 ≤ frobNorm (X * M₂ - M₁ * X) ^ 2`. -/
theorem specGap_sq_mul_frobNorm_sq_le_commutator_sq {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {M₁ : Matrix (Fin r₁) (Fin r₁) ℂ} {M₂ : Matrix (Fin r₂) (Fin r₂) ℂ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (X : Matrix (Fin r₁) (Fin r₂) ℂ) :
    specGap M₂ M₁ ^ 2 * frobNorm X ^ 2 ≤ frobNorm (X * M₂ - M₁ * X) ^ 2 := by
  have : Nonempty (Fin r₁) := ⟨⟨0, hr₁⟩⟩
  have : Nonempty (Fin r₂) := ⟨⟨0, hr₂⟩⟩
  let G₁ : Matrix (Fin r₁) (Fin r₁) ℂ := hM₁.eigenvectorUnitary.1
  let G₂ : Matrix (Fin r₂) (Fin r₂) ℂ := hM₂.eigenvectorUnitary.1
  have hG₁ : G₁ ∈ Matrix.unitaryGroup (Fin r₁) ℂ := hM₁.eigenvectorUnitary.2
  have hG₂ : G₂ ∈ Matrix.unitaryGroup (Fin r₂) ℂ := hM₂.eigenvectorUnitary.2
  have hG₁s : G₁ᴴ ∈ Matrix.unitaryGroup (Fin r₁) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hG₁
  have hG₁l : G₁ᴴ * G₁ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hG₁
  have hG₂l : G₂ᴴ * G₂ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hG₂
  let d₁ : Fin r₁ → ℂ := fun p ↦ (hM₁.eigenvalues p : ℂ)
  let d₂ : Fin r₂ → ℂ := fun q ↦ (hM₂.eigenvalues q : ℂ)
  have hspec₁ : M₁ = G₁ * Matrix.diagonal d₁ * G₁ᴴ := by
    simpa [G₁, d₁, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hM₁.spectral_theorem
  have hspec₂ : M₂ = G₂ * Matrix.diagonal d₂ * G₂ᴴ := by
    simpa [G₂, d₂, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hM₂.spectral_theorem
  let Y : Matrix (Fin r₁) (Fin r₂) ℂ := G₁ᴴ * X * G₂
  have hZ : G₁ᴴ * (X * M₂ - M₁ * X) * G₂ =
      Y * Matrix.diagonal d₂ - Matrix.diagonal d₁ * Y := by
    have h1 : G₁ᴴ * (X * M₂) * G₂ = Y * Matrix.diagonal d₂ := by
      conv_lhs => rw [hspec₂]
      simp only [Y, Matrix.mul_assoc]
      rw [hG₂l, Matrix.mul_one]
    have h2 : G₁ᴴ * (M₁ * X) * G₂ = Matrix.diagonal d₁ * Y := by
      conv_lhs => rw [hspec₁]
      have hassoc : G₁ᴴ * (G₁ * Matrix.diagonal d₁ * G₁ᴴ * X) * G₂ =
          (G₁ᴴ * G₁) * Matrix.diagonal d₁ * (G₁ᴴ * X * G₂) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hG₁l, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  have hfrobX : frobNorm X = frobNorm Y := by
    dsimp only [Y]
    rw [frobNorm_mul_mem_unitaryGroup hG₂, frobNorm_mem_unitaryGroup_mul hG₁s]
  have hfrobComm : frobNorm (X * M₂ - M₁ * X) =
      frobNorm (Y * Matrix.diagonal d₂ - Matrix.diagonal d₁ * Y) := by
    rw [← hZ, frobNorm_mul_mem_unitaryGroup hG₂, frobNorm_mem_unitaryGroup_mul hG₁s]
  rw [hfrobX, hfrobComm, frobNorm_sq_eq_sum_norm_sq, frobNorm_sq_eq_sum_norm_sq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hentry : (Y * Matrix.diagonal d₂ - Matrix.diagonal d₁ * Y) p q =
      (d₂ q - d₁ p) * Y p q := by
    rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hp_mem : d₁ p ∈ spectrum ℂ M₁ := by
    rw [hM₁.spectrum_eq_image_range]; exact ⟨hM₁.eigenvalues p, ⟨p, rfl⟩, rfl⟩
  have hq_mem : d₂ q ∈ spectrum ℂ M₂ := by
    rw [hM₂.spectrum_eq_image_range]; exact ⟨hM₂.eigenvalues q, ⟨q, rfl⟩, rfl⟩
  have hgap : specGap M₂ M₁ ≤ ‖d₂ q - d₁ p‖ := specGap_le_norm_sub hq_mem hp_mem
  rw [hentry, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (specGap_nonneg M₂ M₁) hgap 2) (sq_nonneg _)

/-- Every block `Λ j t` in a unitary block decomposition
`A + (t : ℂ) • ΔA = U t * blockDiagMat (fun i ↦ Λ i t) * (U t)ᴴ` of Hermitian `A, ΔA` is
automatically Hermitian. -/
theorem isHermitian_block_of_affine_decomp {k : ℕ} {r : Fin k → ℕ}
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (j : Fin k) (t : ℝ) :
    (Λ j t).IsHermitian := by
  have hAt : (A + (t : ℂ) • ΔA).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      RCLike.star_def, Complex.conj_ofReal, hA.eq, hΔA.eq]
  have hUl : (U t)ᴴ * U t = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU_unit t)
  have hblk_eq : blockDiagMat (fun i ↦ Λ i t) = (U t)ᴴ * (A + (t : ℂ) • ΔA) * U t := by
    calc blockDiagMat (fun i ↦ Λ i t)
        = ((U t)ᴴ * U t) * blockDiagMat (fun i ↦ Λ i t) * ((U t)ᴴ * U t) := by
          rw [hUl, Matrix.one_mul, Matrix.mul_one]
      _ = (U t)ᴴ * (U t * blockDiagMat (fun i ↦ Λ i t) * (U t)ᴴ) * U t := by
          simp only [Matrix.mul_assoc]
      _ = (U t)ᴴ * (A + (t : ℂ) • ΔA) * U t := by rw [← hdecomp t]
  have hblk_herm : (blockDiagMat (fun i ↦ Λ i t))ᴴ = blockDiagMat (fun i ↦ Λ i t) := by
    rw [hblk_eq]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAt.eq,
      Matrix.mul_assoc]
  rw [blockDiagMat_conjTranspose] at hblk_herm
  rw [Matrix.IsHermitian]
  ext p q
  have hent := congrFun (congrFun hblk_herm ((blockEquiv r).symm ⟨j, p⟩))
    ((blockEquiv r).symm ⟨j, q⟩)
  simpa only [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq] using hent

private theorem matrixDeriv_affine {m n : Type*} (A ΔA : Matrix m n ℂ) (t : ℝ) :
    matrixDeriv (fun s : ℝ ↦ A + (s : ℂ) • ΔA) t = ΔA := by
  ext i j
  simp only [matrixDeriv_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hd : HasDerivAt (fun s : ℝ ↦ A i j + (s : ℂ) * ΔA i j) (0 + (1 : ℂ) * ΔA i j) t :=
    (hasDerivAt_const t (A i j)).add ((hasDerivAt_id t).ofReal_comp.mul_const (ΔA i j))
  rw [hd.deriv, zero_add, one_mul]

private theorem matrixDeriv_blockDiagMat {k : ℕ} {r : Fin k → ℕ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ} (t : ℝ) :
    matrixDeriv (fun s ↦ blockDiagMat (fun j ↦ Λ j s)) t =
      blockDiagMat (fun j ↦ matrixDeriv (Λ j) t) := by
  ext a b
  simp only [matrixDeriv_apply, blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  rcases hpa : blockEquiv r a with ⟨j, p⟩
  rcases hqb : blockEquiv r b with ⟨j', q⟩
  by_cases hjj : j = j'
  · subst hjj
    have hfun : (fun s ↦ Matrix.blockDiagonal' (fun i ↦ Λ i s) ⟨j, p⟩ ⟨j, q⟩) =
        fun s ↦ Λ j s p q := by
      funext s; rw [Matrix.blockDiagonal'_apply_eq]
    rw [hfun, Matrix.blockDiagonal'_apply_eq, matrixDeriv_apply]
  · have hfun : (fun s ↦ Matrix.blockDiagonal' (fun i ↦ Λ i s) ⟨j, p⟩ ⟨j', q⟩) =
        fun _ ↦ 0 := by
      funext s; exact Matrix.blockDiagonal'_apply_ne (fun i ↦ Λ i s) p q hjj
    rw [hfun, deriv_const,
      Matrix.blockDiagonal'_apply_ne (fun i ↦ matrixDeriv (Λ i) t) p q hjj]

/-- Full conjugated differential identity:
`(U t)ᴴ * ΔA * U t = blockDiagMat (Λ' t) + (U t)ᴴ * U' t * blockDiagMat (Λ t) -
blockDiagMat (Λ t) * (U t)ᴴ * U' t`. -/
theorem conjTranspose_mul_delta_mul_eq_deriv_add_commutator {k : ℕ} {r : Fin k → ℕ}
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hU_ana : IsEntrywiseAnalytic U)
    (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (t : ℝ) :
    (U t)ᴴ * ΔA * U t =
      blockDiagMat (fun j ↦ matrixDeriv (Λ j) t) +
        (U t)ᴴ * matrixDeriv U t * blockDiagMat (fun j ↦ Λ j t) -
        blockDiagMat (fun j ↦ Λ j t) * ((U t)ᴴ * matrixDeriv U t) := by
  have hdiffU : ∀ a b, DifferentiableAt ℝ (fun s ↦ U s a b) t :=
    fun a b ↦ hU_ana.differentiableAt a b t
  have hdiffUs : ∀ a b, DifferentiableAt ℝ (fun s ↦ (U s)ᴴ a b) t :=
    fun a b ↦ (isEntrywiseAnalytic_conjTranspose hU_ana).differentiableAt a b t
  have hdiffΛ : ∀ a b, DifferentiableAt ℝ (fun s ↦ blockDiagMat (fun j ↦ Λ j s) a b) t :=
    fun a b ↦ (isEntrywiseAnalytic_blockDiagMat hΛ_ana).differentiableAt a b t
  have hd := congrArg (fun F ↦ matrixDeriv F t) (funext hdecomp)
  rw [matrixDeriv_affine, matrixDeriv_mul_three hdiffU hdiffΛ hdiffUs,
    matrixDeriv_blockDiagMat, matrixDeriv_conjTranspose] at hd
  have hUl : (U t)ᴴ * U t = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU_unit t)
  have hskew : (matrixDeriv U t)ᴴ * U t = -(U t)ᴴ * matrixDeriv U t := by
    have hs := isSkewHermitian_conjTranspose_mul_matrixDeriv_of_mem_unitaryGroup hU_unit hdiffU
    rw [Matrix.neg_mul]
    exact eq_neg_of_add_eq_zero_right hs
  calc (U t)ᴴ * ΔA * U t
      = (U t)ᴴ * (matrixDeriv U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ +
          U t * blockDiagMat (fun j ↦ matrixDeriv (Λ j) t) * (U t)ᴴ +
          U t * blockDiagMat (fun j ↦ Λ j t) * (matrixDeriv U t)ᴴ) * U t := by rw [hd]
    _ = (U t)ᴴ * matrixDeriv U t * blockDiagMat (fun j ↦ Λ j t) * ((U t)ᴴ * U t) +
          ((U t)ᴴ * U t) * blockDiagMat (fun j ↦ matrixDeriv (Λ j) t) * ((U t)ᴴ * U t) +
          ((U t)ᴴ * U t) * blockDiagMat (fun j ↦ Λ j t) * ((matrixDeriv U t)ᴴ * U t) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = blockDiagMat (fun j ↦ matrixDeriv (Λ j) t) +
          (U t)ᴴ * matrixDeriv U t * blockDiagMat (fun j ↦ Λ j t) -
          blockDiagMat (fun j ↦ Λ j t) * ((U t)ᴴ * matrixDeriv U t) := by
        rw [hUl, hskew]
        simp only [Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg]
        abel

private def subBlock {k : ℕ} {r : Fin k → ℕ}
    (M : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ) (i j : Fin k) :
    Matrix (Fin (r i)) (Fin (r j)) ℂ :=
  Matrix.of fun p q ↦ M ((blockEquiv r).symm ⟨i, p⟩) ((blockEquiv r).symm ⟨j, q⟩)

@[simp] private theorem subBlock_add {k : ℕ} {r : Fin k → ℕ}
    (M N : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ) (i j : Fin k) :
    subBlock (M + N) i j = subBlock M i j + subBlock N i j := rfl

@[simp] private theorem subBlock_sub {k : ℕ} {r : Fin k → ℕ}
    (M N : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ) (i j : Fin k) :
    subBlock (M - N) i j = subBlock M i j - subBlock N i j := rfl

private theorem extract_block_entry {k : ℕ} {r : Fin k → ℕ}
    {U V M : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ} (i j : Fin k) :
    (colSlice U i)ᴴ * M * colSlice V j = subBlock (Uᴴ * M * V) i j := by
  ext p q
  simp only [Matrix.mul_apply, colSlice_apply, Matrix.conjTranspose_apply, subBlock,
    Matrix.of_apply, Finset.sum_mul]

private theorem extract_blockDiagMat_block {k : ℕ} {r : Fin k → ℕ}
    (L : ∀ j : Fin k, Matrix (Fin (r j)) (Fin (r j)) ℂ) (i j : Fin k) :
    subBlock (blockDiagMat L) i j =
      if h : i = j then cast (by subst h; rfl) (L i) else 0 := by
  ext p q
  simp only [subBlock, Matrix.of_apply, blockDiagMat_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  split_ifs with hij
  · subst hij; rw [cast_eq, Matrix.blockDiagonal'_apply_eq]
  · rw [Matrix.blockDiagonal'_apply_ne L p q hij, Matrix.zero_apply]

private theorem extract_comm_right_block {k : ℕ} {r : Fin k → ℕ}
    (W : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ)
    (L : ∀ j : Fin k, Matrix (Fin (r j)) (Fin (r j)) ℂ) (i j : Fin k) :
    subBlock (W * blockDiagMat L) i j = subBlock W i j * L j := by
  ext p q
  have hent := congrFun (congrFun (colSlice_mul_blockDiagMat W L j)
    ((blockEquiv r).symm ⟨i, p⟩)) q
  simpa only [colSlice_apply, subBlock, Matrix.of_apply, Matrix.mul_apply] using hent

private theorem extract_comm_left_block {k : ℕ} {r : Fin k → ℕ}
    (L : ∀ j : Fin k, Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (W : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ) (i j : Fin k) :
    subBlock (blockDiagMat L * W) i j = L i * subBlock W i j := by
  ext p q
  simp only [subBlock, Matrix.of_apply, Matrix.mul_apply]
  have hsum := (Equiv.sum_comp (blockEquiv r).symm fun a ↦
    blockDiagMat L ((blockEquiv r).symm ⟨i, p⟩) a * W a ((blockEquiv r).symm ⟨j, q⟩)).symm
  rw [hsum, Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq]
  · intro i' _ hii'
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [Matrix.blockDiagonal'_apply_ne L p l hii'.symm, zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem slice_prod_eq_block {k : ℕ} {r : Fin k → ℕ}
    (U V : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ) (i j : Fin k) :
    (colSlice U i)ᴴ * colSlice V j = subBlock (Uᴴ * V) i j := by
  ext p q
  simp only [Matrix.mul_apply, colSlice_apply, Matrix.conjTranspose_apply, subBlock,
    Matrix.of_apply]

/-- Diagonal block differential identity ($\dot{\Lambda}_j(t) = U_j(t)^H \Delta A U_j(t)$) under
the parallel-transport gauge condition $U_j(t)^H \dot{U}_j(t) = 0$. -/
theorem matrixDeriv_block_eq_diag_perturbation {k : ℕ} {r : Fin k → ℕ}
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0)
    (j : Fin k) (t : ℝ) :
    matrixDeriv (Λ j) t = (colSlice (U t) j)ᴴ * ΔA * colSlice (U t) j := by
  rw [extract_block_entry,
    conjTranspose_mul_delta_mul_eq_deriv_add_commutator hU_ana hΛ_ana hU_unit hdecomp t,
    subBlock_sub, subBlock_add, extract_blockDiagMat_block, dite_eq_left rfl, cast_eq,
    extract_comm_right_block, extract_comm_left_block]
  have hg := hgauge j t
  rw [matrixDeriv_colSlice, slice_prod_eq_block] at hg
  rw [hg, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero]

/-- Off-diagonal block Sylvester differential identity: for `i ≠ j`,
$U_i(t)^H \dot{U}_j(t) \Lambda_j(t) - \Lambda_i(t) U_i(t)^H \dot{U}_j(t) =
U_i(t)^H \Delta A U_j(t)$. -/
theorem offDiag_sylvester_ode_identity {k : ℕ} {r : Fin k → ℕ}
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    {i j : Fin k} (hij : i ≠ j) (t : ℝ) :
    (colSlice (U t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t * Λ j t -
      Λ i t * ((colSlice (U t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t) =
      (colSlice (U t) i)ᴴ * ΔA * colSlice (U t) j := by
  rw [extract_block_entry,
    conjTranspose_mul_delta_mul_eq_deriv_add_commutator hU_ana hΛ_ana hU_unit hdecomp t,
    subBlock_sub, subBlock_add, extract_blockDiagMat_block, dite_eq_right hij, zero_add,
    extract_comm_right_block, extract_comm_left_block, matrixDeriv_colSlice, slice_prod_eq_block]

/-! ### 3. Multi-Block Combined Perturbation Bounds -/

theorem frobNorm_left_slices_sq {k : ℕ} {r : Fin k → ℕ} {q : Type*} [Fintype q]
    {U : Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (∑ i, r i)) ℂ)
    (M : Matrix (Fin (∑ i, r i)) q ℂ) :
    frobNorm M ^ 2 = ∑ i : Fin k, frobNorm ((colSlice U i)ᴴ * M) ^ 2 := by
  have hUs : Uᴴ ∈ Matrix.unitaryGroup (Fin (∑ i, r i)) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  rw [← frobNorm_mem_unitaryGroup_mul hUs M, ← frobNorm_conjTranspose (Uᴴ * M),
    frobNorm_sq_eq_sum_colSlice ((Uᴴ * M)ᴴ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : colSlice (Uᴴ * M)ᴴ i = ((colSlice U i)ᴴ * M)ᴴ := by
    ext c a
    simp only [colSlice_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, star_sum, star_mul',
      star_star]
  rw [hrow, frobNorm_conjTranspose]

theorem single_block_deriv_sq_le {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0)
    (j : Fin k) (t : ℝ) :
    frobNorm (matrixDeriv (Λ j) t) ^ 2 +
      deltaBlock Λ j t ^ 2 * frobNorm (matrixDeriv (fun s ↦ colSlice (U s) j) t) ^ 2 ≤
      frobNorm (ΔA * colSlice (U t) j) ^ 2 := by
  have hΛ_herm : ∀ i, (Λ i t).IsHermitian :=
    fun i ↦ isHermitian_block_of_affine_decomp hA hΔA hU_unit hdecomp i t
  have hdU_decomp : frobNorm (matrixDeriv (fun s ↦ colSlice (U s) j) t) ^ 2 =
      ∑ i ∈ Finset.univ.erase j,
        frobNorm ((colSlice (U t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t) ^ 2 := by
    rw [frobNorm_left_slices_sq (hU_unit t), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      hgauge j t, frobNorm_zero, sq, mul_zero, zero_add]
  have hrhs_decomp : frobNorm (ΔA * colSlice (U t) j) ^ 2 =
      frobNorm (matrixDeriv (Λ j) t) ^ 2 +
        ∑ i ∈ Finset.univ.erase j, frobNorm ((colSlice (U t) i)ᴴ * ΔA * colSlice (U t) j) ^ 2 := by
    rw [frobNorm_left_slices_sq (hU_unit t)]
    simp_rw [← Matrix.mul_assoc]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← matrixDeriv_block_eq_diag_perturbation hU_ana hΛ_ana hU_unit hdecomp hgauge j t]
  rw [hdU_decomp, hrhs_decomp, Finset.mul_sum]
  gcongr with i hi
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  have hsylv := specGap_sq_mul_frobNorm_sq_le_commutator_sq (hr i) (hr j) (hΛ_herm i) (hΛ_herm j)
    ((colSlice (U t) i)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t)
  rw [offDiag_sylvester_ode_identity hU_ana hΛ_ana hU_unit hdecomp hij t] at hsylv
  have hgap : deltaBlock Λ j t ^ 2 ≤ specGap (Λ j t) (Λ i t) ^ 2 :=
    pow_le_pow_left₀ (deltaBlock_nonneg Λ j t) (deltaBlock_le_specGap Λ hij t) 2
  exact (mul_le_mul_of_nonneg_right hgap (sq_nonneg _)).trans hsylv

theorem contDiff_colSlice {k : ℕ} {r : Fin k → ℕ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    (hU_ana : IsEntrywiseAnalytic U) (j : Fin k) (a : Fin (∑ i, r i)) (c : Fin (r j)) :
    ContDiff ℝ 1 (fun s ↦ colSlice (U s) j a c) :=
  contDiff_of_analyticOnNhd_univ (by rwa [isEntrywiseAnalytic_def] at hU_ana)
    a ((blockEquiv r).symm ⟨j, c⟩)

theorem contDiff_delta_mul_colSlice {k : ℕ} {r : Fin k → ℕ}
    (ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ)
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    (hU_ana : IsEntrywiseAnalytic U) (j : Fin k) (a : Fin (∑ i, r i)) (c : Fin (r j)) :
    ContDiff ℝ 1 (fun s ↦ (ΔA * colSlice (U s) j) a c) :=
  contDiff_mul (X := fun _ ↦ ΔA) (fun _ _ ↦ contDiff_const) (contDiff_colSlice hU_ana j) a c

private theorem continuous_sum_univ_real {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous fun t ↦ ∑ i : ι, f i t := by
  classical
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s his ih ↦ ?_
  simp_rw [Finset.sum_insert his]
  exact (hf i).add ih

theorem continuous_frobNorm_sq_of_contDiff {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℂ} (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j)) :
    Continuous fun t ↦ frobNorm (X t) ^ 2 := by
  have hsum : (fun t ↦ frobNorm (X t) ^ 2) = fun t ↦ ∑ i : m, ∑ j : n, ‖X t i j‖ ^ 2 :=
    funext fun t ↦ frobNorm_sq_eq_sum_norm_sq (X t)
  rw [hsum]
  exact continuous_sum_univ_real fun i ↦
    continuous_sum_univ_real fun j ↦ ((hX i j).continuous.norm).pow 2

theorem single_block_integral_bound {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0)
    (j : Fin k) :
    frobNorm (Λ j 1 - Λ j 0) ^ 2 +
      deltaBlockMin Λ j ^ 2 * frobNorm (colSlice (U 1) j - colSlice (U 0) j) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, frobNorm (ΔA * colSlice (U t) j) ^ 2 := by
  have hΛ_cd : ∀ p q, ContDiff ℝ 1 (fun s ↦ Λ j s p q) :=
    contDiff_of_analyticOnNhd_univ (by have := hΛ_ana j; rwa [isEntrywiseAnalytic_def] at this)
  have hU_cd : ∀ a c, ContDiff ℝ 1 (fun s ↦ colSlice (U s) j a c) := contDiff_colSlice hU_ana j
  have hint_Λ : IntervalIntegrable (fun t ↦ frobNorm (matrixDeriv (Λ j) t) ^ 2) volume 0 1 :=
    (continuousOn_frobNorm_matrixDeriv_sq_of_contDiff hΛ_cd 0 1).intervalIntegrable_of_Icc
      zero_le_one
  have hint_U : IntervalIntegrable
      (fun t ↦ frobNorm (matrixDeriv (fun s ↦ colSlice (U s) j) t) ^ 2) volume 0 1 :=
    (continuousOn_frobNorm_matrixDeriv_sq_of_contDiff hU_cd 0 1).intervalIntegrable_of_Icc
      zero_le_one
  have hint_rhs : IntervalIntegrable (fun t ↦ frobNorm (ΔA * colSlice (U t) j) ^ 2) volume 0 1 :=
    (continuous_frobNorm_sq_of_contDiff
      (contDiff_delta_mul_colSlice ΔA hU_ana j)).intervalIntegrable 0 1
  have h1 := frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit hΛ_cd
  have h2 := frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit hU_cd
  calc frobNorm (Λ j 1 - Λ j 0) ^ 2 +
        deltaBlockMin Λ j ^ 2 * frobNorm (colSlice (U 1) j - colSlice (U 0) j) ^ 2
      ≤ (∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (Λ j) t) ^ 2) +
          deltaBlockMin Λ j ^ 2 *
            ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv (fun s ↦ colSlice (U s) j) t) ^ 2 :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    _ = ∫ t in (0 : ℝ)..1, (frobNorm (matrixDeriv (Λ j) t) ^ 2 +
          deltaBlockMin Λ j ^ 2 *
            frobNorm (matrixDeriv (fun s ↦ colSlice (U s) j) t) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hint_Λ (hint_U.const_mul _)]
    _ ≤ ∫ t in (0 : ℝ)..1, frobNorm (ΔA * colSlice (U t) j) ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hint_Λ.add (hint_U.const_mul _)) hint_rhs fun t ht ↦ ?_
        have hmin : deltaBlockMin Λ j ^ 2 ≤ deltaBlock Λ j t ^ 2 :=
          pow_le_pow_left₀ (deltaBlockMin_nonneg Λ j) (deltaBlockMin_le_deltaBlock Λ j ht) 2
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmin (sq_nonneg _))).trans
          (single_block_deriv_sq_le hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge j t)

/-- Intermediate block-diagonal combined perturbation bound:
`‖Λ(1) - Λ(0)‖_F^2 + ∑ j, δ_{j,min}^2 ‖U_j(1) - U_j(0)‖_F^2 ≤ ‖ΔA‖_F^2`. -/
theorem hermitian_multi_block_blockDiag_bound {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0) :
    frobNorm (blockDiagMat (fun j ↦ Λ j 1) - blockDiagMat (fun j ↦ Λ j 0)) ^ 2 +
      ∑ j : Fin k, deltaBlockMin Λ j ^ 2 * frobNorm (colSlice (U 1) j - colSlice (U 0) j) ^ 2 ≤
      frobNorm ΔA ^ 2 := by
  rw [← blockDiagMat_sub, frobNorm_blockDiagMat_sq, ← Finset.sum_add_distrib]
  have hint : ∀ j : Fin k,
      IntervalIntegrable (fun t ↦ frobNorm (ΔA * colSlice (U t) j) ^ 2) volume 0 1 :=
    fun j ↦ (continuous_frobNorm_sq_of_contDiff
      (contDiff_delta_mul_colSlice ΔA hU_ana j)).intervalIntegrable 0 1
  have hsum_eq : ∀ t : ℝ, ∑ j : Fin k, frobNorm (ΔA * colSlice (U t) j) ^ 2 = frobNorm ΔA ^ 2 := by
    intro t
    have h1 := frobNorm_sq_eq_sum_colSlice (ΔA * U t)
    simp_rw [colSlice_mul_left] at h1
    rw [← h1, frobNorm_mul_mem_unitaryGroup (hU_unit t)]
  calc ∑ j : Fin k, (frobNorm (Λ j 1 - Λ j 0) ^ 2 +
          deltaBlockMin Λ j ^ 2 * frobNorm (colSlice (U 1) j - colSlice (U 0) j) ^ 2)
      ≤ ∑ j : Fin k, ∫ t in (0 : ℝ)..1, frobNorm (ΔA * colSlice (U t) j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          single_block_integral_bound hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge j
    _ = ∫ t in (0 : ℝ)..1, ∑ j : Fin k, frobNorm (ΔA * colSlice (U t) j) ^ 2 :=
        (intervalIntegral.integral_finsetSum fun j _ ↦ hint j).symm
    _ = ∫ _ in (0 : ℝ)..1, frobNorm ΔA ^ 2 := by simp_rw [hsum_eq]
    _ = frobNorm ΔA ^ 2 := by simp

/-- **Combined multi-block Hermitian eigenvalue and eigenspace-basis perturbation bound**: along a
real-analytic unitary block factorization `A + t • ΔA = U(t) * blockDiagMat (Λ t) * U(t)ᴴ`
satisfying the parallel-transport gauge `U_j(t)ᴴ U'_j(t) = 0`,
`‖Eig^↓(A + ΔA) - Eig^↓(A)‖_F^2 + ∑ j, δ_{j,min}^2 ‖U_j(1) - U_j(0)‖_F^2 ≤ ‖ΔA‖_F^2`. -/
theorem hermitian_multi_block_combined_bound {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0) :
    frobNorm (eigDown (A + ΔA) - eigDown A) ^ 2 +
      ∑ j : Fin k, deltaBlockMin Λ j ^ 2 * frobNorm (colSlice (U 1) j - colSlice (U 0) j) ^ 2 ≤
      frobNorm ΔA ^ 2 := by
  have hΛ0_herm : (blockDiagMat (fun j ↦ Λ j 0)).IsHermitian :=
    isHermitian_blockDiagMat fun j ↦ isHermitian_block_of_affine_decomp hA hΔA hU_unit hdecomp j 0
  have hΛ1_herm : (blockDiagMat (fun j ↦ Λ j 1)).IsHermitian :=
    isHermitian_blockDiagMat fun j ↦ isHermitian_block_of_affine_decomp hA hΔA hU_unit hdecomp j 1
  have hA0 : A = U 0 * blockDiagMat (fun j ↦ Λ j 0) * (U 0)ᴴ := by simpa using hdecomp 0
  have hA1 : A + ΔA = U 1 * blockDiagMat (fun j ↦ Λ j 1) * (U 1)ᴴ := by simpa using hdecomp 1
  have hhw : frobNorm (eigDown (A + ΔA) - eigDown A) ^ 2 ≤
      frobNorm (blockDiagMat (fun j ↦ Λ j 1) - blockDiagMat (fun j ↦ Λ j 0)) ^ 2 := by
    rw [hA1, hA0, eigDown_unitary_conj (hU_unit 0) hΛ0_herm,
      eigDown_unitary_conj (hU_unit 1) hΛ1_herm]
    exact frobNorm_eigDown_sub_sq_le hΛ0_herm hΛ1_herm
  exact (add_le_add hhw le_rfl).trans
    (hermitian_multi_block_blockDiag_bound hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge)

/-! ### 4. Single-Block Degeneracy, Gap Lower Bounds, and Eigenvector Specialization -/

/-- When `k = 1`, the parallel-transport gauge condition `U_0(t)ᴴ U'_0(t) = 0` forces
`matrixDeriv U t = 0` and hence `U t = U 0` for all `t : ℝ` (in particular `U 1 = U 0`). -/
theorem unitary_path_const_of_single_block_gauge {r : Fin 1 → ℕ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    (hU_ana : IsEntrywiseAnalytic U)
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hgauge : ∀ (j : Fin 1) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0) :
    (∀ t : ℝ, matrixDeriv U t = 0) ∧ (∀ t : ℝ, U t = U 0) ∧ U 1 = U 0 := by
  have hdU : ∀ t : ℝ, matrixDeriv U t = 0 := by
    intro t
    have hg0 := hgauge 0 t
    rw [matrixDeriv_colSlice, slice_prod_eq_block] at hg0
    have hprod0 : (U t)ᴴ * matrixDeriv U t = 0 := by
      ext a b
      rcases hpa : blockEquiv r a with ⟨i, p⟩
      rcases hqb : blockEquiv r b with ⟨j, q⟩
      have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
      subst hi0; subst hj0
      have ha : (blockEquiv r).symm ⟨0, p⟩ = a := by rw [← hpa, Equiv.symm_apply_apply]
      have hb : (blockEquiv r).symm ⟨0, q⟩ = b := by rw [← hqb, Equiv.symm_apply_apply]
      have hent := congrFun (congrFun hg0 p) q
      dsimp only [subBlock, Matrix.of_apply, Matrix.zero_apply] at hent
      rwa [ha, hb] at hent
    have hUr : U t * (U t)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU_unit t)
    calc matrixDeriv U t = (U t * (U t)ᴴ) * matrixDeriv U t := by rw [hUr, Matrix.one_mul]
      _ = U t * ((U t)ᴴ * matrixDeriv U t) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hprod0, Matrix.mul_zero]
  have hconst : ∀ t : ℝ, U t = U 0 := fun t ↦ by
    ext a b
    exact is_const_of_deriv_eq_zero (fun s ↦ hU_ana.differentiableAt a b s)
      (fun s ↦ congrFun (congrFun (hdU s) a) b) t 0
  exact ⟨hdU, hconst, hconst 1⟩

/-- When `k = 1`, the multi-block combined bound reduces to the squared Hoffman–Wielandt bound
`frobNorm (eigDown (A + ΔA) - eigDown A) ^ 2 ≤ frobNorm ΔA ^ 2` with `U 1 = U 0`. -/
theorem hermitian_single_full_block_hoffman_wielandt {r : Fin 1 → ℕ}
    (hr : ∀ j : Fin 1, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin 1, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin 1) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0) :
    U 1 = U 0 ∧ frobNorm (eigDown (A + ΔA) - eigDown A) ^ 2 ≤ frobNorm ΔA ^ 2 := by
  have hU10 := (unitary_path_const_of_single_block_gauge hU_ana hU_unit hgauge).2.2
  have hcomb := hermitian_multi_block_combined_bound hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge
  rw [hU10] at hcomb
  simp only [sub_self, frobNorm_zero, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero,
    add_zero] at hcomb
  exact ⟨hU10, hcomb⟩

theorem spectrum_unitary_conj_complex {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    spectrum ℂ (U * M * Uᴴ) = spectrum ℂ M := by
  have hUr : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUl : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  let uU : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨U, Uᴴ, hUr, hUl⟩
  ext z; simp only [spectrum.mem_iff]
  have hconj : algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z - U * M * Uᴴ =
      uU.val * (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z - M) * uU⁻¹.val := by
    change algebraMap ℂ _ z - U * M * Uᴴ = U * (algebraMap ℂ _ z - M) * Uᴴ
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      smul_mul_assoc, Matrix.mul_one, hUr]
  rw [hconj, IsUnit.mul_iff, IsUnit.mul_iff]
  simp [uU.isUnit]

/-- **Weyl-homotopy spectral gap lower bound**: if `2 * opNorm ΔA < deltaBlock Λ j 0`, then
`deltaBlock Λ j 0 - 2 * opNorm ΔA ≤ deltaBlockMin Λ j` (and hence `0 < deltaBlockMin Λ j`). -/
theorem deltaBlock_sub_two_mul_opNorm_le_deltaBlockMin {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i)
    {A ΔA : Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ}
    {U : ℝ → Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ}
    {Λ : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hΛ_cont : ∀ i, Continuous (Λ i))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ i, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun i ↦ Λ i t) * (U t)ᴴ)
    {j : Fin k} (hgap : 2 * opNorm ΔA < deltaBlock Λ j 0) :
    deltaBlock Λ j 0 - 2 * opNorm ΔA ≤ deltaBlockMin Λ j := by
  have : ∀ i : Fin k, Nonempty (Fin (r i)) := fun i ↦ ⟨⟨0, hr i⟩⟩
  have hΛ_herm : ∀ i t, (Λ i t).IsHermitian :=
    fun i t ↦ isHermitian_block_of_affine_decomp hA hΔA hU_unit hdecomp i t
  have hpos_δ0 : 0 < deltaBlock Λ j 0 :=
    lt_of_le_of_lt (mul_nonneg zero_le_two (opNorm_nonneg ΔA)) hgap
  have hne_erase : (Finset.univ.erase j).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : deltaBlock Λ j 0 = 0 := by
      have hs : { d : ℝ | ∃ i : Fin k, i ≠ j ∧ d = specGap (Λ j 0) (Λ i 0) } = ∅ := by
        ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, hij, _⟩
        exact Finset.notMem_empty i (hemp ▸ Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      simp [deltaBlock_def, hs]
    linarith
  let Sj : Set ℝ :=
    ⋃ p : Fin (Fintype.card (Fin (r j))), { x : ℝ | |x - eigDownVec (Λ j 0) p| ≤ opNorm ΔA }
  let Snej : Set ℝ :=
    ⋃ (i : { i : Fin k // i ≠ j }) (q : Fin (Fintype.card (Fin (r i.1)))),
      { x : ℝ | |x - eigDownVec (Λ i.1 0) q| ≤ opNorm ΔA }
  have hSj_closed : IsClosed Sj := isClosed_iUnion_of_finite fun p ↦
    isClosed_le (continuous_id.sub continuous_const).abs continuous_const
  have hSnej_closed : IsClosed Snej := isClosed_iUnion_of_finite fun i ↦
    isClosed_iUnion_of_finite fun q ↦
      isClosed_le (continuous_id.sub continuous_const).abs continuous_const
  have hdisj : Sj ∩ Snej = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, hq⟩
    rw [Set.mem_iUnion] at hp hq
    rcases hp with ⟨p, hp⟩
    rcases hq with ⟨⟨i, hij⟩, hq⟩
    rw [Set.mem_iUnion] at hq
    rcases hq with ⟨q, hq⟩
    dsimp only [Set.mem_ofPred_eq] at hp hq
    have hp_mem : (eigDownVec (Λ j 0) p : ℂ) ∈ spectrum ℂ (Λ j 0) := by
      rw [spectrum_eq_range_eigDownVec (hΛ_herm j 0)]; exact ⟨p, rfl⟩
    have hq_mem : (eigDownVec (Λ i 0) q : ℂ) ∈ spectrum ℂ (Λ i 0) := by
      rw [spectrum_eq_range_eigDownVec (hΛ_herm i 0)]; exact ⟨q, rfl⟩
    have hsg : deltaBlock Λ j 0 ≤ |eigDownVec (Λ j 0) p - eigDownVec (Λ i 0) q| :=
      (deltaBlock_le_specGap Λ hij 0).trans
        (by simpa [← Complex.ofReal_sub, Complex.norm_real] using specGap_le_norm_sub hp_mem hq_mem)
    have htri : |eigDownVec (Λ j 0) p - eigDownVec (Λ i 0) q| ≤ 2 * opNorm ΔA := by
      calc |eigDownVec (Λ j 0) p - eigDownVec (Λ i 0) q|
          = |(eigDownVec (Λ j 0) p - x) + (x - eigDownVec (Λ i 0) q)| := by ring_nf
        _ ≤ |eigDownVec (Λ j 0) p - x| + |x - eigDownVec (Λ i 0) q| := abs_add_le _ _
        _ = |x - eigDownVec (Λ j 0) p| + |x - eigDownVec (Λ i 0) q| := by rw [abs_sub_comm]
        _ ≤ opNorm ΔA + opNorm ΔA := add_le_add hp hq
        _ = 2 * opNorm ΔA := by ring
    linarith
  have hmem_union : ∀ (l : Fin k) (p : Fin (Fintype.card (Fin (r l)))) {t : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → eigDownVec (Λ l t) p ∈ Sj ∪ Snej := by
    intro l p t ht
    have hAt : (A + (t : ℂ) • ΔA).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        RCLike.star_def, Complex.conj_ofReal, hA.eq, hΔA.eq]
    have hx_spec : (eigDownVec (Λ l t) p : ℂ) ∈ spectrum ℂ (A + (t : ℂ) • ΔA) := by
      rw [hdecomp t, spectrum_unitary_conj_complex (hU_unit t), spectrum_blockDiagMat,
        Set.mem_iUnion]
      refine ⟨l, ?_⟩
      rw [spectrum_eq_range_eigDownVec (hΛ_herm l t)]
      exact ⟨p, rfl⟩
    obtain ⟨ν, hν, hdist⟩ := exists_mem_spectrum_norm_sub_le_opNorm hA hAt hx_spec
    have hA0 : A = U 0 * blockDiagMat (fun i ↦ Λ i 0) * (U 0)ᴴ := by simpa using hdecomp 0
    rw [hA0, spectrum_unitary_conj_complex (hU_unit 0), spectrum_blockDiagMat,
      Set.mem_iUnion] at hν
    rcases hν with ⟨i, hi_spec⟩
    rw [spectrum_eq_range_eigDownVec (hΛ_herm i 0)] at hi_spec
    rcases hi_spec with ⟨q, rfl⟩
    have hop_le : opNorm ((A + (t : ℂ) • ΔA) - A) ≤ opNorm ΔA := by
      rw [add_sub_cancel_left, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (opNorm_nonneg ΔA) ht.2
    have habs : |eigDownVec (Λ l t) p - eigDownVec (Λ i 0) q| ≤ opNorm ΔA := by
      have h1 : ‖(eigDownVec (Λ l t) p : ℂ) - (eigDownVec (Λ i 0) q : ℂ)‖ =
          |eigDownVec (Λ l t) p - eigDownVec (Λ i 0) q| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (h1 ▸ hdist).trans hop_le
    by_cases hij : i = j
    · subst hij
      exact Or.inl (Set.mem_iUnion.mpr ⟨q, habs⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, Set.mem_iUnion.mpr ⟨q, habs⟩⟩)
  have htrap : ∀ {C₁ C₂ : Set ℝ} {f : ℝ → ℝ}, IsClosed C₁ → IsClosed C₂ → C₁ ∩ C₂ = ∅ →
      Continuous f → (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ C₁ ∪ C₂) → f 0 ∈ C₁ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ C₁ := by
    intro C₁ C₂ f hC₁ hC₂ hCdisj hf hcov hf0 t ht
    by_contra hnot₁
    have hcov_open : Set.Icc (0 : ℝ) 1 ⊆ (f ⁻¹' C₂)ᶜ ∪ (f ⁻¹' C₁)ᶜ := fun s _ ↦ by
      by_cases hs : f s ∈ C₂
      · right; intro hs1; exact Set.notMem_empty (f s) (hCdisj ▸ ⟨hs1, hs⟩)
      · exact Or.inl hs
    have h0_mem : (Set.Icc (0 : ℝ) 1 ∩ (f ⁻¹' C₂)ᶜ).Nonempty :=
      ⟨0, left_mem_Icc.mpr zero_le_one, fun h02 ↦ Set.notMem_empty (f 0) (hCdisj ▸ ⟨hf0, h02⟩)⟩
    obtain ⟨s, hsIcc, hs2, hs1⟩ := isPreconnected_Icc ((f ⁻¹' C₂)ᶜ) ((f ⁻¹' C₁)ᶜ)
      (hC₂.preimage hf).isOpen_compl (hC₁.preimage hf).isOpen_compl hcov_open h0_mem ⟨t, ht, hnot₁⟩
    exact (hcov s hsIcc).elim hs1 hs2
  have hne_Icc : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  rw [deltaBlockMin_def]
  refine le_csInf (hne_Icc.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hne_erase
  conv_rhs => rw [deltaBlock_def]
  refine le_csInf ⟨specGap (Λ j t) (Λ i₀ t), i₀, Finset.ne_of_mem_erase hi₀, rfl⟩ ?_
  rintro _ ⟨i, hij, rfl⟩
  rw [le_specGap_iff]
  intro z₁ hz₁ z₂ hz₂
  rw [spectrum_eq_range_eigDownVec (hΛ_herm j t)] at hz₁
  rw [spectrum_eq_range_eigDownVec (hΛ_herm i t)] at hz₂
  rcases hz₁ with ⟨p, rfl⟩
  rcases hz₂ with ⟨q, rfl⟩
  have hp_Sj : eigDownVec (Λ j t) p ∈ Sj :=
    htrap hSj_closed hSnej_closed hdisj
      (continuous_eigDownVec_of_continuous (hΛ_cont j) (hΛ_herm j) p)
      (fun s hs ↦ hmem_union j p hs)
      (Set.mem_iUnion.mpr ⟨p, by simp [opNorm_nonneg ΔA]⟩) t ht
  have hq_Snej : eigDownVec (Λ i t) q ∈ Snej :=
    htrap hSnej_closed hSj_closed (Set.inter_comm Snej Sj ▸ hdisj)
      (continuous_eigDownVec_of_continuous (hΛ_cont i) (hΛ_herm i) q)
      (fun s hs ↦ (Set.union_comm Sj Snej) ▸ hmem_union i q hs)
      (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, Set.mem_iUnion.mpr ⟨q, by simp [opNorm_nonneg ΔA]⟩⟩) t ht
  rw [Set.mem_iUnion] at hp_Sj hq_Snej
  rcases hp_Sj with ⟨p', hp'⟩
  rcases hq_Snej with ⟨⟨i', hi'j⟩, hq_Snej⟩
  rw [Set.mem_iUnion] at hq_Snej
  rcases hq_Snej with ⟨q', hq'⟩
  dsimp only [Set.mem_ofPred_eq] at hp' hq'
  have hp'_mem : (eigDownVec (Λ j 0) p' : ℂ) ∈ spectrum ℂ (Λ j 0) := by
    rw [spectrum_eq_range_eigDownVec (hΛ_herm j 0)]; exact ⟨p', rfl⟩
  have hq'_mem : (eigDownVec (Λ i' 0) q' : ℂ) ∈ spectrum ℂ (Λ i' 0) := by
    rw [spectrum_eq_range_eigDownVec (hΛ_herm i' 0)]; exact ⟨q', rfl⟩
  have h0_gap : deltaBlock Λ j 0 ≤ |eigDownVec (Λ j 0) p' - eigDownVec (Λ i' 0) q'| :=
    (deltaBlock_le_specGap Λ hi'j 0).trans
      (by simpa [← Complex.ofReal_sub, Complex.norm_real] using specGap_le_norm_sub hp'_mem hq'_mem)
  have hnorm_eq : ‖(eigDownVec (Λ j t) p : ℂ) - (eigDownVec (Λ i t) q : ℂ)‖ =
      |eigDownVec (Λ j t) p - eigDownVec (Λ i t) q| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have htri : |eigDownVec (Λ j 0) p' - eigDownVec (Λ i' 0) q'| ≤
      |eigDownVec (Λ j t) p - eigDownVec (Λ i t) q| +
        |eigDownVec (Λ j t) p - eigDownVec (Λ j 0) p'| +
        |eigDownVec (Λ i t) q - eigDownVec (Λ i' 0) q'| := by
    calc |eigDownVec (Λ j 0) p' - eigDownVec (Λ i' 0) q'|
        = |(eigDownVec (Λ j 0) p' - eigDownVec (Λ j t) p) +
            ((eigDownVec (Λ j t) p - eigDownVec (Λ i t) q) +
              (eigDownVec (Λ i t) q - eigDownVec (Λ i' 0) q'))| := by ring_nf
      _ ≤ |eigDownVec (Λ j 0) p' - eigDownVec (Λ j t) p| +
            |(eigDownVec (Λ j t) p - eigDownVec (Λ i t) q) +
              (eigDownVec (Λ i t) q - eigDownVec (Λ i' 0) q')| := abs_add_le _ _
      _ ≤ |eigDownVec (Λ j t) p - eigDownVec (Λ j 0) p'| +
            (|eigDownVec (Λ j t) p - eigDownVec (Λ i t) q| +
              |eigDownVec (Λ i t) q - eigDownVec (Λ i' 0) q'|) := by
          rw [abs_sub_comm (eigDownVec (Λ j 0) p')]
          exact add_le_add le_rfl (abs_add_le _ _)
      _ = _ := by ring
  linarith

/-- Strict positivity `0 < deltaBlockMin Λ j` whenever `2 * opNorm ΔA < deltaBlock Λ j 0`. -/
theorem deltaBlockMin_pos_of_two_mul_opNorm_lt {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ i : Fin k, 0 < r i)
    {A ΔA : Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ}
    {U : ℝ → Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ}
    {Λ : ∀ i : Fin k, ℝ → Matrix (Fin (r i)) (Fin (r i)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hΛ_cont : ∀ i, Continuous (Λ i))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ i, r i)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun i ↦ Λ i t) * (U t)ᴴ)
    {j : Fin k} (hgap : 2 * opNorm ΔA < deltaBlock Λ j 0) :
    0 < deltaBlockMin Λ j :=
  lt_of_lt_of_le (sub_pos.mpr hgap)
    (deltaBlock_sub_two_mul_opNorm_le_deltaBlockMin hr hA hΔA hΛ_cont hU_unit hdecomp hgap)

/-- Global-gap combined bound for the full unitary similarity matrix `U`:
`‖Eig^↓(A + ΔA) - Eig^↓(A)‖_F^2 + δ_{min}^2 ‖U(1) - U(0)‖_F^2 ≤ ‖ΔA‖_F^2`. -/
theorem hermitian_global_gap_combined_bound {k : ℕ} {r : Fin k → ℕ}
    (hr : ∀ j : Fin k, 0 < r j)
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin k) (t : ℝ),
      (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0) :
    frobNorm (eigDown (A + ΔA) - eigDown A) ^ 2 +
      deltaGlobalMin Λ ^ 2 * frobNorm (U 1 - U 0) ^ 2 ≤ frobNorm ΔA ^ 2 := by
  have hsumU : frobNorm (U 1 - U 0) ^ 2 =
      ∑ j : Fin k, frobNorm (colSlice (U 1) j - colSlice (U 0) j) ^ 2 := by
    simpa only [colSlice_sub] using frobNorm_sq_eq_sum_colSlice (U 1 - U 0)
  have hle : deltaGlobalMin Λ ^ 2 * frobNorm (U 1 - U 0) ^ 2 ≤
      ∑ j : Fin k, deltaBlockMin Λ j ^ 2 * frobNorm (colSlice (U 1) j - colSlice (U 0) j) ^ 2 := by
    rw [hsumU, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (deltaGlobalMin_nonneg Λ) (deltaGlobalMin_le_deltaBlockMin Λ j) 2)
      (sq_nonneg _)
  exact (add_le_add le_rfl hle).trans
    (hermitian_multi_block_combined_bound hr hA hΔA hU_ana hΛ_ana hU_unit hdecomp hgauge)

/-- Specialization to `k = n` rank-one eigenvector blocks (`r = fun _ : Fin n ↦ 1`): bounds all
eigenvalues together with both individual unit eigenvector columns and the full unitary matrix. -/
theorem hermitian_rank_one_blocks_combined_bound {n : ℕ}
    {A ΔA : Matrix (Fin (∑ _ : Fin n, 1)) (Fin (∑ _ : Fin n, 1)) ℂ}
    {U : ℝ → Matrix (Fin (∑ _ : Fin n, 1)) (Fin (∑ _ : Fin n, 1)) ℂ}
    {Λ : ∀ _ : Fin n, ℝ → Matrix (Fin 1) (Fin 1) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian)
    (hU_ana : IsEntrywiseAnalytic U) (hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j))
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ _ : Fin n, 1)) ℂ)
    (hdecomp : ∀ t : ℝ, A + (t : ℂ) • ΔA =
      U t * blockDiagMat (s := fun _ : Fin n ↦ 1) (fun j ↦ Λ j t) * (U t)ᴴ)
    (hgauge : ∀ (j : Fin n) (t : ℝ),
      (colSlice (s := fun _ : Fin n ↦ 1) (U t) j)ᴴ *
        matrixDeriv (fun s ↦ colSlice (s := fun _ : Fin n ↦ 1) (U s) j) t = 0) :
    frobNorm (eigDown (A + ΔA) - eigDown A) ^ 2 +
      ∑ j : Fin n, deltaBlockMin Λ j ^ 2 *
        frobNorm (colSlice (s := fun _ : Fin n ↦ 1) (U 1) j -
          colSlice (s := fun _ : Fin n ↦ 1) (U 0) j) ^ 2 ≤ frobNorm ΔA ^ 2 ∧
    frobNorm (eigDown (A + ΔA) - eigDown A) ^ 2 +
      deltaGlobalMin Λ ^ 2 * frobNorm (U 1 - U 0) ^ 2 ≤ frobNorm ΔA ^ 2 :=
  ⟨hermitian_multi_block_combined_bound (fun _ ↦ zero_lt_one) hA hΔA hU_ana hΛ_ana hU_unit
      hdecomp hgauge,
    hermitian_global_gap_combined_bound (fun _ ↦ zero_lt_one) hA hΔA hU_ana hΛ_ana hU_unit
      hdecomp hgauge⟩

end Papers.arxiv_2509_10688
end
