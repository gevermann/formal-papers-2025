module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jarosław Swaczyna, "The
   $\pi$-property of a Banach space along a filter", arXiv:2508.21242,
   https://arxiv.org/abs/2508.21242v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21242.CasazzaKalton
public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy

import Papers.arxiv_2508_21242.Perturbation
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Matrix Characterization of the $\mathcal{F}$-$\pi$-Property

This module formalizes the infinite-matrix space
$S \subseteq (\mathbb{K}^{\mathbb{N}^2})^{\mathbb{N}}$ and Lemma 3.1 of
Tomasz Kania and Jarosław Swaczyna, *"The $\pi$-property of a Banach space along a filter"*,
`arXiv:2508.21242v1`:

1. **Row-truncated infinite matrix sequences (`finiteRowMatrixSpace`)**: the set $S$ of sequences
   $(\sigma_n)_{n \in \mathbb{N}} \in (\mathbb{K}^{\mathbb{N} \times \mathbb{N}})^{\mathbb{N}}$
   such that for every $n$, $\sigma_n(i, j) = 0$ for all sufficiently large $j$ uniformly in $i$.
   We prove that $S$ is $\boldsymbol{\Pi}^0_3$ (a countable intersection of $F_\sigma$ sets), hence
   Effros/Borel measurable (`measurableSet_finiteRowMatrixSpace`) and $\boldsymbol{\Sigma}^1_1$
   (`isProjectiveSigma_one_finiteRowMatrixSpace`).
2. **Countable dense scalar grid and matrix action formulas**: over `[RCLike 𝕜]`, we parameterize
   $c_{00}(\mathbb{Q} + \mathbb{Q} i)$ by `List (ℚ × ℚ)` (`ratComplex`, `finiteRationalCombo`,
   `matrixActionCombo`, `matrixSqActionCombo`) and establish density of rational-complex
   linear combinations in any space with a dense sequence `x : ℕ → X`.
3. **Main characterization (`hasFilterPiProperty_iff_exists_matrix_witness`)**: for a Banach space
   $X$ over `[RCLike 𝕜]`, a filter $\mathcal{F}$ containing the Fréchet filter, and a dense
   sequence $(x_i)_{i \in \mathbb{N}}$ in $X$ (in particular, a linearly independent dense sequence
   as in Lemma 3.1), $X$ has the $\mathcal{F}$-$\pi$-property if and only if there exist
   $(\lambda_n)_{n \in \mathbb{N}} \in \mathbb{N}^{\mathbb{N}}$ and $\sigma \in S$ satisfying
   the operator-norm bound, the quasi-idempotence bound, and the $\mathcal{F}$-approximation
   condition on $B_X$.

## Main declarations

- `Papers.arxiv_2508_21242.finiteRowMatrixSpace`,
  `Papers.arxiv_2508_21242.measurableSet_finiteRowMatrixSpace`,
  `Papers.arxiv_2508_21242.isProjectiveSigma_one_finiteRowMatrixSpace`: the matrix space $S$ and
  its Borel / analytic measurability.
- `Papers.arxiv_2508_21242.ratComplex`,
  `Papers.arxiv_2508_21242.finiteRationalCombo`,
  `Papers.arxiv_2508_21242.matrixActionCombo`,
  `Papers.arxiv_2508_21242.matrixSqActionCombo`: finite rational-complex linear combinations and
  truncated matrix actions.
- `Papers.arxiv_2508_21242.HasMatrixNormBound`,
  `Papers.arxiv_2508_21242.HasMatrixIdemBound`,
  `Papers.arxiv_2508_21242.HasMatrixApproxProperty`,
  `Papers.arxiv_2508_21242.hasFilterPiProperty_iff_exists_matrix_witness`: Lemma 3.1
  characterizing `HasFilterPiProperty 𝕜 F X` via $(\lambda_n)$ and $\sigma \in S$.

## Source correspondence

- `Filter_pi_bases.tex`, Section 3 matrix space $S$ (lines 488–496):
  `finiteRowMatrixSpace`, `measurableSet_finiteRowMatrixSpace`,
  `isProjectiveSigma_one_finiteRowMatrixSpace`.
- `Filter_pi_bases.tex`, Lemma 3.1 (`\label{lem:main}`, lines 501–552):
  `HasMatrixNormBound`, `HasMatrixIdemBound`, `HasMatrixApproxProperty`,
  `hasFilterPiProperty_iff_exists_matrix_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace MeasureTheory Descriptive
open scoped Topology

namespace Papers.arxiv_2508_21242

/-! ### Row-bounded infinite matrix sequences $S \subseteq (\mathbb{K}^{\mathbb{N}^2})^{\mathbb{N}}$
-/

section MatrixSpace

/-- The subset $S \subseteq (\mathbb{K}^{\mathbb{N} \times \mathbb{N}})^{\mathbb{N}}$ of sequences
of matrices `σ n : ℕ → ℕ → 𝕜` whose columns vanish beyond a finite bound `m` depending only on `n`:
`∀ n, ∃ m, ∀ j ≥ m, ∀ i, σ n i j = 0`. -/
def finiteRowMatrixSpace (𝕜 : Type*) [Zero 𝕜] : Set (ℕ → ℕ → ℕ → 𝕜) :=
  {σ | ∀ n : ℕ, ∃ m : ℕ, ∀ j ≥ m, ∀ i : ℕ, σ n i j = 0}

lemma finiteRowMatrixSpace_def (𝕜 : Type*) [Zero 𝕜] :
    finiteRowMatrixSpace 𝕜 = {σ | ∀ n : ℕ, ∃ m : ℕ, ∀ j ≥ m, ∀ i : ℕ, σ n i j = 0} := rfl

@[simp, grind =]
lemma mem_finiteRowMatrixSpace_iff {𝕜 : Type*} [Zero 𝕜] {σ : ℕ → ℕ → ℕ → 𝕜} :
    σ ∈ finiteRowMatrixSpace 𝕜 ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ j ≥ m, ∀ i : ℕ, σ n i j = 0 := Iff.rfl

private def matrixColVanishSet (𝕜 : Type*) [Zero 𝕜] (n m : ℕ) : Set (ℕ → ℕ → ℕ → 𝕜) :=
  ⋂ (j : ℕ) (_ : m ≤ j) (i : ℕ), {σ : ℕ → ℕ → ℕ → 𝕜 | σ n i j = 0}

private lemma isClosed_matrixColVanishSet (𝕜 : Type*) [Zero 𝕜] [TopologicalSpace 𝕜] [T1Space 𝕜]
    (n m : ℕ) : IsClosed (matrixColVanishSet 𝕜 n m) := by
  refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun σ : ℕ → ℕ → ℕ → 𝕜 ↦ σ n i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply n))
  exact isClosed_singleton.preimage hcont

private lemma finiteRowMatrixSpace_eq_iInter_iUnion (𝕜 : Type*) [Zero 𝕜] :
    finiteRowMatrixSpace 𝕜 = ⋂ n : ℕ, ⋃ m : ℕ, matrixColVanishSet 𝕜 n m := by
  ext σ
  simp [finiteRowMatrixSpace, matrixColVanishSet]

/-- `finiteRowMatrixSpace 𝕜` is Borel measurable whenever `𝕜` is $T_1$ and second-countable. -/
theorem measurableSet_finiteRowMatrixSpace (𝕜 : Type*) [Zero 𝕜] [TopologicalSpace 𝕜]
    [T1Space 𝕜] [SecondCountableTopology 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    MeasurableSet (finiteRowMatrixSpace 𝕜) := by
  rw [finiteRowMatrixSpace_eq_iInter_iUnion]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦
    (isClosed_matrixColVanishSet 𝕜 n m).measurableSet

/-- `finiteRowMatrixSpace 𝕜` belongs to $\boldsymbol{\Sigma}^1_1$ (in fact $\boldsymbol{\Pi}^0_3$)
whenever `𝕜` is $T_1$. -/
theorem isProjectiveSigma_one_finiteRowMatrixSpace (𝕜 : Type*) [Zero 𝕜] [TopologicalSpace 𝕜]
    [T1Space 𝕜] : IsProjectiveSigma 1 (finiteRowMatrixSpace 𝕜) := by
  rw [finiteRowMatrixSpace_eq_iInter_iUnion]
  exact IsProjectiveSigma.iInter_nat fun n ↦
    isProjectiveSigma_one_iUnion_of_isClosed _ (isClosed_matrixColVanishSet 𝕜 n)

end MatrixSpace

/-! ### Countable dense rational-complex grid and finite matrix actions -/

section MatrixActions

/-- Embedding of `ℚ × ℚ` into `[RCLike 𝕜]` via `(q₁, q₂) ↦ (q₁ : 𝕜) + (q₂ : 𝕜) * I`. -/
noncomputable def ratComplex (𝕜 : Type*) [RCLike 𝕜] (q : ℚ × ℚ) : 𝕜 :=
  (q.1 : 𝕜) + (q.2 : 𝕜) * RCLike.I

lemma ratComplex_def (𝕜 : Type*) [RCLike 𝕜] (q : ℚ × ℚ) :
    ratComplex 𝕜 q = (q.1 : 𝕜) + (q.2 : 𝕜) * RCLike.I := rfl

/-- Density of `Set.range (ratComplex 𝕜)` in any `[RCLike 𝕜]` field. -/
theorem denseRange_ratComplex {𝕜 : Type*} [RCLike 𝕜] :
    DenseRange (ratComplex 𝕜) := by
  rw [Metric.denseRange_iff]
  intro z ε hε
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self (RCLike.re z) (half_pos hε))
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (sub_lt_self (RCLike.im z) (half_pos hε))
  have h1_lt : |(q₁ : ℝ) - RCLike.re z| < ε / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2_lt : |(q₂ : ℝ) - RCLike.im z| < ε / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨(q₁, q₂), ?_⟩
  rw [dist_eq_norm, norm_sub_rev, ratComplex_def]
  have hdecomp : ((q₁ : 𝕜) + (q₂ : 𝕜) * RCLike.I) - z =
      (((q₁ : ℝ) - RCLike.re z : ℝ) : 𝕜) + (((q₂ : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I := by
    have hz := (RCLike.re_add_im z).symm
    calc ((q₁ : 𝕜) + (q₂ : 𝕜) * RCLike.I) - z
        = ((q₁ : 𝕜) + (q₂ : 𝕜) * RCLike.I) -
            ((RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I) := by
          nth_rw 1 [hz]
      _ = ((q₁ : 𝕜) - (RCLike.re z : 𝕜)) + ((q₂ : 𝕜) - (RCLike.im z : 𝕜)) * RCLike.I := by ring
      _ = (((q₁ : ℝ) - RCLike.re z : ℝ) : 𝕜) +
            (((q₂ : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I := by simp
  rw [hdecomp]
  calc ‖(((q₁ : ℝ) - RCLike.re z : ℝ) : 𝕜) + (((q₂ : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I‖
      ≤ ‖(((q₁ : ℝ) - RCLike.re z : ℝ) : 𝕜)‖ +
          ‖(((q₂ : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ ≤ |(q₁ : ℝ) - RCLike.re z| + |(q₂ : ℝ) - RCLike.im z| * ‖(RCLike.I : 𝕜)‖ := by
        rw [RCLike.norm_ofReal]
        gcongr
        exact (norm_mul_le _ _).trans_eq (by rw [RCLike.norm_ofReal])
    _ ≤ |(q₁ : ℝ) - RCLike.re z| + |(q₂ : ℝ) - RCLike.im z| * 1 := by
        gcongr
        by_cases hI : (RCLike.I : 𝕜) = 0
        · simp [hI]
        · have h2 : ‖(RCLike.I : 𝕜)‖ * ‖(RCLike.I : 𝕜)‖ = 1 := by
            rw [← norm_mul, RCLike.I_mul_I.resolve_left hI, norm_neg, norm_one]
          nlinarith [norm_nonneg (RCLike.I : 𝕜)]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Finite linear combination `∑ i : Fin α.length, ratComplex 𝕜 (α[i]) • x i` encoded by a list
`α : List (ℚ × ℚ)`. -/
noncomputable def finiteRationalCombo (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (α : List (ℚ × ℚ)) : X :=
  ∑ i : Fin α.length, ratComplex 𝕜 (α[i]) • x i

lemma finiteRationalCombo_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (α : List (ℚ × ℚ)) :
    finiteRationalCombo 𝕜 x α = ∑ i : Fin α.length, ratComplex 𝕜 (α[i]) • x i := rfl

/-- Image of `finiteRationalCombo 𝕜 x α` under the truncated `n`-th matrix
`(σ n i j)_{i, j < m}`. -/
noncomputable def matrixActionCombo (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (σ : ℕ → ℕ → ℕ → 𝕜) (n m : ℕ) (α : List (ℚ × ℚ)) : X :=
  ∑ i : Fin α.length, ratComplex 𝕜 (α[i]) • ∑ j ∈ Finset.range m, σ n i j • x j

lemma matrixActionCombo_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (σ : ℕ → ℕ → ℕ → 𝕜) (n m : ℕ) (α : List (ℚ × ℚ)) :
    matrixActionCombo 𝕜 x σ n m α =
      ∑ i : Fin α.length, ratComplex 𝕜 (α[i]) • ∑ j ∈ Finset.range m, σ n i j • x j := rfl

/-- Image of `finiteRationalCombo 𝕜 x α` under the square of the truncated `n`-th matrix
`(σ n)_{i, j < m}`. -/
noncomputable def matrixSqActionCombo (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (σ : ℕ → ℕ → ℕ → 𝕜) (n m : ℕ) (α : List (ℚ × ℚ)) : X :=
  ∑ i : Fin α.length, ratComplex 𝕜 (α[i]) •
    ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, (σ n i j * σ n j t) • x t

lemma matrixSqActionCombo_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (σ : ℕ → ℕ → ℕ → 𝕜) (n m : ℕ) (α : List (ℚ × ℚ)) :
    matrixSqActionCombo 𝕜 x σ n m α =
      ∑ i : Fin α.length, ratComplex 𝕜 (α[i]) •
        ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, (σ n i j * σ n j t) • x t := rfl

/-- Condition `\eqref{L: ciaglosc}` of Lemma 3.1: operator-norm bound `(lam n + 1)` on
rational-complex combinations. -/
def HasMatrixNormBound (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    (x : ℕ → X) (lam : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → 𝕜) : Prop :=
  ∀ (n m : ℕ) (α : List (ℚ × ℚ)),
    (∀ j ≥ m, ∀ i : ℕ, σ n i j = 0) →
      ‖matrixActionCombo 𝕜 x σ n m α‖ ≤ ((lam n : ℝ) + 1) * ‖finiteRationalCombo 𝕜 x α‖

lemma hasMatrixNormBound_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (lam : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → 𝕜) :
    HasMatrixNormBound 𝕜 x lam σ =
      (∀ (n m : ℕ) (α : List (ℚ × ℚ)),
        (∀ j ≥ m, ∀ i : ℕ, σ n i j = 0) →
          ‖matrixActionCombo 𝕜 x σ n m α‖ ≤ ((lam n : ℝ) + 1) * ‖finiteRationalCombo 𝕜 x α‖) := rfl

@[simp, grind =]
lemma hasMatrixNormBound_iff {𝕜 : Type*} {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] {x : ℕ → X} {lam : ℕ → ℕ} {σ : ℕ → ℕ → ℕ → 𝕜} :
    HasMatrixNormBound 𝕜 x lam σ ↔
      ∀ (n m : ℕ) (α : List (ℚ × ℚ)),
        (∀ j ≥ m, ∀ i : ℕ, σ n i j = 0) →
          ‖matrixActionCombo 𝕜 x σ n m α‖ ≤
            ((lam n : ℝ) + 1) * ‖finiteRationalCombo 𝕜 x α‖ := Iff.rfl

/-- Condition `\eqref{L: norm T-T^2}` of Lemma 3.1: quasi-idempotence bound
`casazzaKaltonTheta (lam n + 1) (1 / (n + 1))` on rational-complex combinations. -/
def HasMatrixIdemBound (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    (x : ℕ → X) (lam : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → 𝕜) : Prop :=
  ∀ (n m : ℕ) (α : List (ℚ × ℚ)),
    (∀ j ≥ m, ∀ i : ℕ, σ n i j = 0) →
      ‖matrixActionCombo 𝕜 x σ n m α - matrixSqActionCombo 𝕜 x σ n m α‖ ≤
        casazzaKaltonTheta ((lam n : ℝ) + 1) (1 / ((n : ℝ) + 1)) * ‖finiteRationalCombo 𝕜 x α‖

lemma hasMatrixIdemBound_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (lam : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → 𝕜) :
    HasMatrixIdemBound 𝕜 x lam σ =
      (∀ (n m : ℕ) (α : List (ℚ × ℚ)),
        (∀ j ≥ m, ∀ i : ℕ, σ n i j = 0) →
          ‖matrixActionCombo 𝕜 x σ n m α - matrixSqActionCombo 𝕜 x σ n m α‖ ≤
            casazzaKaltonTheta ((lam n : ℝ) + 1) (1 / ((n : ℝ) + 1)) *
              ‖finiteRationalCombo 𝕜 x α‖) := rfl

@[simp, grind =]
lemma hasMatrixIdemBound_iff {𝕜 : Type*} {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] {x : ℕ → X} {lam : ℕ → ℕ} {σ : ℕ → ℕ → ℕ → 𝕜} :
    HasMatrixIdemBound 𝕜 x lam σ ↔
      ∀ (n m : ℕ) (α : List (ℚ × ℚ)),
        (∀ j ≥ m, ∀ i : ℕ, σ n i j = 0) →
          ‖matrixActionCombo 𝕜 x σ n m α - matrixSqActionCombo 𝕜 x σ n m α‖ ≤
            casazzaKaltonTheta ((lam n : ℝ) + 1) (1 / ((n : ℝ) + 1)) *
              ‖finiteRationalCombo 𝕜 x α‖ := Iff.rfl

/-- Condition `\eqref{L: baza}` of Lemma 3.1: $\mathcal{F}$-approximation on the closed unit ball
$B_X$ by basis elements `x i` nearly fixed by the `n`-th matrix action. -/
def HasMatrixApproxProperty (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (F : Filter ℕ) (lam : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → 𝕜) : Prop :=
  ∀ (y : X), ‖y‖ ≤ 1 → ∀ r : ℕ, ∃ A ∈ F, ∀ n ∈ A, ∃ (i m : ℕ),
    (∀ j ≥ m, ∀ k : ℕ, σ n k j = 0) ∧
    ‖y - x i‖ ≤ (1 / ((r : ℝ) + 1)) * (1 / (12 * ((lam n : ℝ) + 1))) ∧
    ‖x i - ∑ j ∈ Finset.range m, σ n i j • x j‖ < 1 / (4 * ((r : ℝ) + 1))

lemma hasMatrixApproxProperty_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (x : ℕ → X) (F : Filter ℕ) (lam : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → 𝕜) :
    HasMatrixApproxProperty 𝕜 x F lam σ =
      (∀ (y : X), ‖y‖ ≤ 1 → ∀ r : ℕ, ∃ A ∈ F, ∀ n ∈ A, ∃ (i m : ℕ),
        (∀ j ≥ m, ∀ k : ℕ, σ n k j = 0) ∧
        ‖y - x i‖ ≤ (1 / ((r : ℝ) + 1)) * (1 / (12 * ((lam n : ℝ) + 1))) ∧
        ‖x i - ∑ j ∈ Finset.range m, σ n i j • x j‖ < 1 / (4 * ((r : ℝ) + 1))) := rfl

@[simp, grind =]
lemma hasMatrixApproxProperty_iff {𝕜 : Type*} {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] {x : ℕ → X} {F : Filter ℕ} {lam : ℕ → ℕ} {σ : ℕ → ℕ → ℕ → 𝕜} :
    HasMatrixApproxProperty 𝕜 x F lam σ ↔
      ∀ (y : X), ‖y‖ ≤ 1 → ∀ r : ℕ, ∃ A ∈ F, ∀ n ∈ A, ∃ (i m : ℕ),
        (∀ j ≥ m, ∀ k : ℕ, σ n k j = 0) ∧
        ‖y - x i‖ ≤ (1 / ((r : ℝ) + 1)) * (1 / (12 * ((lam n : ℝ) + 1))) ∧
        ‖x i - ∑ j ∈ Finset.range m, σ n i j • x j‖ < 1 / (4 * ((r : ℝ) + 1)) := Iff.rfl

end MatrixActions

/-! ### Proof of Lemma 3.1 -/

section MainLemma

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma norm_linComb_le_of_ratComplex {N : ℕ} {u v : Fin N → X} {C : ℝ}
    (hrat : ∀ q : Fin N → ℚ × ℚ,
      ‖∑ i : Fin N, ratComplex 𝕜 (q i) • v i‖ ≤ C * ‖∑ i : Fin N, ratComplex 𝕜 (q i) • u i‖)
    (c : Fin N → 𝕜) :
    ‖∑ i : Fin N, c i • v i‖ ≤ C * ‖∑ i : Fin N, c i • u i‖ := by
  let f : (Fin N → 𝕜) → ℝ := fun a ↦ C * ‖∑ i : Fin N, a i • u i‖ - ‖∑ i : Fin N, a i • v i‖
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hdense : DenseRange (fun q : Fin N → ℚ × ℚ ↦ fun i : Fin N ↦ ratComplex 𝕜 (q i)) :=
    DenseRange.piMap fun _ ↦ denseRange_ratComplex
  have hsub : range (fun q : Fin N → ℚ × ℚ ↦ fun i : Fin N ↦ ratComplex 𝕜 (q i)) ⊆
      f ⁻¹' Ici 0 := by
    rintro _ ⟨q, rfl⟩
    exact sub_nonneg.mpr (hrat q)
  have hcl : (univ : Set (Fin N → 𝕜)) ⊆ f ⁻¹' Ici 0 :=
    hdense.closure_eq ▸ closure_minimal hsub (isClosed_Ici.preimage hf_cont)
  exact sub_nonneg.mp (hcl (mem_univ c))

omit [CompleteSpace X] in
private lemma denseRange_finsupp_linearCombination {x : ℕ → X} (hx : DenseRange x) :
    DenseRange (Finsupp.linearCombination 𝕜 x) := by
  rw [denseRange_iff_closure_range]
  refine Subset.antisymm (subset_univ _) ?_
  rw [← hx.closure_eq]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨i, rfl⟩
  exact subset_closure ⟨Finsupp.single i 1, by simp⟩

omit [CompleteSpace X] in
private lemma finsupp_linearCombination_eq_sum_fin {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y]
    (v : ℕ → Y) (c : ℕ →₀ 𝕜) :
    Finsupp.linearCombination 𝕜 v c = ∑ k : Fin (c.support.sup id + 1), c k • v k := by
  have hsub : c.support ⊆ Finset.range (c.support.sup id + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  rw [Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_subset hsub (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]),
    ← Fin.sum_univ_eq_sum_range]

private lemma sum_fin_list_ofFn {α : Type*} [AddCommMonoid α] {N : ℕ} (q : Fin N → ℚ × ℚ)
    (f : ℕ → ℚ × ℚ → α) :
    ∑ i : Fin (List.ofFn q).length, f i (List.ofFn q)[i] = ∑ i : Fin N, f i (q i) := by
  refine Finset.sum_bij (fun i _ ↦ Fin.cast List.length_ofFn i) (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ j _ hij ↦ Fin.cast_injective _ hij)
    (fun j _ ↦ ⟨Fin.cast List.length_ofFn.symm j, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ by simp; congr 2)

private noncomputable def basisLinearComb (v : ℕ → X) : (ℕ →₀ 𝕜) →ₗ[𝕜] X :=
  Finsupp.linearCombination 𝕜 v

private noncomputable def truncatedMatrixCLM (x : ℕ → X)
    (σ : ℕ → ℕ → ℕ → 𝕜) (n m : ℕ) : X →L[𝕜] X :=
  LinearMap.extendOfNorm (σ₁₂ := RingHom.id 𝕜)
    (basisLinearComb fun i : ℕ ↦ ∑ j ∈ Finset.range m, σ n i j • x j)
    (basisLinearComb x)

omit [CompleteSpace X] in
private lemma matrixNorm_bound_of_rat {x : ℕ → X}
    {σ : ℕ → ℕ → ℕ → 𝕜} {n m lam : ℕ}
    (hbound : ∀ α : List (ℚ × ℚ),
      ‖matrixActionCombo 𝕜 x σ n m α‖ ≤ ((lam : ℝ) + 1) * ‖finiteRationalCombo 𝕜 x α‖)
    (c : ℕ →₀ 𝕜) :
    ‖basisLinearComb (fun k : ℕ ↦ ∑ j ∈ Finset.range m, σ n k j • x j) c‖ ≤
      ((lam : ℝ) + 1) * ‖basisLinearComb x c‖ := by
  dsimp only [basisLinearComb]
  rw [finsupp_linearCombination_eq_sum_fin x c,
    finsupp_linearCombination_eq_sum_fin (fun k : ℕ ↦ ∑ j ∈ Finset.range m, σ n k j • x j) c]
  refine norm_linComb_le_of_ratComplex (fun q ↦ ?_)
    (fun k : Fin (c.support.sup id + 1) ↦ c k)
  have hb := hbound (List.ofFn q)
  dsimp only [matrixActionCombo, finiteRationalCombo] at hb
  rw [sum_fin_list_ofFn q (fun k z ↦ ratComplex 𝕜 z • ∑ j ∈ Finset.range m, σ n k j • x j),
    sum_fin_list_ofFn q (fun k z ↦ ratComplex 𝕜 z • x k)] at hb
  exact hb

private lemma truncatedMatrixCLM_apply_basis {x : ℕ → X} (hx : DenseRange x)
    {σ : ℕ → ℕ → ℕ → 𝕜} {n m lam : ℕ}
    (hbound : ∀ α : List (ℚ × ℚ),
      ‖matrixActionCombo 𝕜 x σ n m α‖ ≤ ((lam : ℝ) + 1) * ‖finiteRationalCombo 𝕜 x α‖)
    (i : ℕ) :
    truncatedMatrixCLM x σ n m (x i) = ∑ j ∈ Finset.range m, σ n i j • x j := by
  have h1 := LinearMap.extendOfNorm_eq (σ₁₂ := RingHom.id 𝕜)
    (f := basisLinearComb fun k : ℕ ↦ ∑ j ∈ Finset.range m, σ n k j • x j)
    (e := basisLinearComb x)
    (denseRange_finsupp_linearCombination hx)
    ⟨(lam : ℝ) + 1, matrixNorm_bound_of_rat hbound⟩ (Finsupp.single i 1)
  simpa [truncatedMatrixCLM, basisLinearComb] using h1

private lemma opNorm_truncatedMatrixCLM_le {x : ℕ → X} (hx : DenseRange x)
    {σ : ℕ → ℕ → ℕ → 𝕜} {n m lam : ℕ}
    (hbound : ∀ α : List (ℚ × ℚ),
      ‖matrixActionCombo 𝕜 x σ n m α‖ ≤ ((lam : ℝ) + 1) * ‖finiteRationalCombo 𝕜 x α‖) :
    ‖truncatedMatrixCLM x σ n m‖ ≤ (lam : ℝ) + 1 :=
  LinearMap.opNorm_extendOfNorm_le (σ₁₂ := RingHom.id 𝕜)
    (f := basisLinearComb fun k : ℕ ↦ ∑ j ∈ Finset.range m, σ n k j • x j)
    (e := basisLinearComb x)
    (denseRange_finsupp_linearCombination hx)
    (by positivity) (matrixNorm_bound_of_rat hbound)

private lemma range_truncatedMatrixCLM_finiteDimensional {x : ℕ → X} (hx : DenseRange x)
    {σ : ℕ → ℕ → ℕ → 𝕜} {n m lam : ℕ}
    (hbound : ∀ α : List (ℚ × ℚ),
      ‖matrixActionCombo 𝕜 x σ n m α‖ ≤ ((lam : ℝ) + 1) * ‖finiteRationalCombo 𝕜 x α‖) :
    FiniteDimensional 𝕜
      (LinearMap.range (truncatedMatrixCLM x σ n m : X →ₗ[𝕜] X)) := by
  let T : X →L[𝕜] X := truncatedMatrixCLM x σ n m
  let M : Submodule 𝕜 X := Submodule.span 𝕜 (x '' (Finset.range m : Set ℕ))
  have hM_fin : FiniteDimensional 𝕜 M :=
    FiniteDimensional.span_of_finite 𝕜 ((Finset.finite_toSet _).image x)
  have hM_closed : IsClosed (M : Set X) := M.isClosed_of_finiteDimensional
  have hle : LinearMap.range (T : X →ₗ[𝕜] X) ≤ M := by
    rintro _ ⟨y, rfl⟩
    change T y ∈ (M : Set X)
    refine (denseRange_finsupp_linearCombination (𝕜 := 𝕜) hx).induction ?_
      (hM_closed.preimage (ContinuousLinearMap.cont (R := 𝕜) T)) y
    rintro _ ⟨c, rfl⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem M fun i _ ↦ ?_
    rw [map_smul, truncatedMatrixCLM_apply_basis hx hbound i]
    exact M.smul_mem _ (Submodule.sum_mem M fun j hj ↦
      M.smul_mem _ (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩))
  exact Submodule.finiteDimensional_of_le hle

private lemma norm_sub_sq_truncatedMatrixCLM_le {x : ℕ → X} (hx : DenseRange x)
    {σ : ℕ → ℕ → ℕ → 𝕜} {n m lam : ℕ}
    (hbound : ∀ α : List (ℚ × ℚ),
      ‖matrixActionCombo 𝕜 x σ n m α‖ ≤ ((lam : ℝ) + 1) * ‖finiteRationalCombo 𝕜 x α‖)
    (hidem : ∀ α : List (ℚ × ℚ),
      ‖matrixActionCombo 𝕜 x σ n m α - matrixSqActionCombo 𝕜 x σ n m α‖ ≤
        casazzaKaltonTheta ((lam : ℝ) + 1) (1 / ((n : ℝ) + 1)) *
          ‖finiteRationalCombo 𝕜 x α‖) :
    ‖truncatedMatrixCLM x σ n m - (truncatedMatrixCLM x σ n m) ^ 2‖ ≤
      casazzaKaltonTheta ((lam : ℝ) + 1) (1 / ((n : ℝ) + 1)) := by
  let T : X →L[𝕜] X := truncatedMatrixCLM x σ n m
  have hT_basis : ∀ i : ℕ, T (x i) = ∑ j ∈ Finset.range m, σ n i j • x j :=
    truncatedMatrixCLM_apply_basis hx hbound
  have hT2_basis : ∀ i : ℕ, (T ^ 2) (x i) =
      ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, (σ n i j * σ n j t) • x t := fun i ↦ by
    change T (T (x i)) = _
    rw [hT_basis i, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hT_basis j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_smul]
  refine (T - T ^ 2).opNorm_le_bound
    (casazzaKaltonTheta_pos ((lam : ℝ) + 1) (by positivity)).le fun y ↦ ?_
  have hcont_lhs : Continuous fun z : X ↦ ‖(T - T ^ 2) z‖ :=
    (ContinuousLinearMap.cont (R := 𝕜) (T - T ^ 2)).norm
  have hcont_rhs : Continuous fun z : X ↦
      casazzaKaltonTheta ((lam : ℝ) + 1) (1 / ((n : ℝ) + 1)) * ‖z‖ :=
    continuous_const.mul continuous_norm
  refine (denseRange_finsupp_linearCombination (𝕜 := 𝕜) hx).induction ?_
    (isClosed_le hcont_lhs hcont_rhs) y
  rintro _ ⟨c, rfl⟩
  have hdiff_eq : (T - T ^ 2) (Finsupp.linearCombination 𝕜 x c) =
      (∑ k : Fin (c.support.sup id + 1), c k • ∑ j ∈ Finset.range m, σ n k j • x j) -
        (∑ k : Fin (c.support.sup id + 1), c k •
          ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, (σ n k j * σ n j t) • x t) := by
    rw [finsupp_linearCombination_eq_sum_fin x c]
    change T (∑ k : Fin (c.support.sup id + 1), c k • x k) -
      (T ^ 2) (∑ k : Fin (c.support.sup id + 1), c k • x k) = _
    simp only [map_sum, map_smul, hT_basis, hT2_basis]
  rw [hdiff_eq, finsupp_linearCombination_eq_sum_fin x c, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine norm_linComb_le_of_ratComplex (X := X) (fun q ↦ ?_)
    (fun k : Fin (c.support.sup id + 1) ↦ c k)
  have hi := hidem (List.ofFn q)
  dsimp only [matrixActionCombo, matrixSqActionCombo, finiteRationalCombo] at hi
  rw [sum_fin_list_ofFn q (fun k z ↦ ratComplex 𝕜 z • ∑ j ∈ Finset.range m, σ n k j • x j),
    sum_fin_list_ofFn q (fun k z ↦ ratComplex 𝕜 z •
      ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, (σ n k j * σ n j t) • x t),
    sum_fin_list_ofFn q (fun k z ↦ ratComplex 𝕜 z • x k),
    ← Finset.sum_sub_distrib] at hi
  simp_rw [← smul_sub] at hi
  exact hi

/-- **Lemma 3.1**: let $X$ be a Banach space over `[RCLike 𝕜]`, let
$\mathcal{F}$ be a filter on $\mathbb{N}$ containing the Fréchet filter (`F ≤ Filter.cofinite`),
and let `x : ℕ → X` be a dense sequence in $X$ (in particular, a linearly independent dense
sequence as in Lemma 3.1). Then $X$ has the $\mathcal{F}$-$\pi$-property if and only if there
exist $(\lambda_n)_{n \in \mathbb{N}} \in \mathbb{N}^{\mathbb{N}}$ and $\sigma \in S$
satisfying `HasMatrixNormBound 𝕜 x lam σ`, `HasMatrixIdemBound 𝕜 x lam σ`, and
`HasMatrixApproxProperty 𝕜 x F lam σ`. -/
theorem hasFilterPiProperty_iff_exists_matrix_witness
    {F : Filter ℕ} (hF : F ≤ Filter.cofinite) {x : ℕ → X} (hx : DenseRange x) :
    HasFilterPiProperty 𝕜 F X ↔
      ∃ (lam : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → 𝕜),
        σ ∈ finiteRowMatrixSpace 𝕜 ∧
        HasMatrixNormBound 𝕜 x lam σ ∧
        HasMatrixIdemBound 𝕜 x lam σ ∧
        HasMatrixApproxProperty 𝕜 x F lam σ := by
  constructor
  · intro hX
    obtain ⟨P', hP'_basis, hP'_span⟩ := hX.exists_isFilterPiBasis_range_le_span hF hx
    choose m hm using hP'_span
    have hcoeff : ∀ (n i : ℕ), ∃ c : Fin (m n) → 𝕜,
        P' n (x i) = ∑ j : Fin (m n), c j • x j := fun n i ↦ by
      have hmem : P' n (x i) ∈ Submodule.span 𝕜 (x '' (Finset.range (m n) : Set ℕ)) :=
        hm n ⟨x i, rfl⟩
      have himg : x '' (Finset.range (m n) : Set ℕ) = range (fun j : Fin (m n) ↦ x j.1) := by
        ext z; simp only [mem_image, Finset.mem_coe, Finset.mem_range, mem_range]
        exact ⟨fun ⟨j, hj, hz⟩ ↦ ⟨⟨j, hj⟩, hz⟩, fun ⟨⟨j, hj⟩, hz⟩ ↦ ⟨j, hj, hz⟩⟩
      rw [himg, Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc.symm⟩
    choose c hc using hcoeff
    let lam : ℕ → ℕ := fun n ↦ Nat.ceil ‖P' n‖
    let σ : ℕ → ℕ → ℕ → 𝕜 := fun n i j ↦
      if hj : j < m n then c n i ⟨j, hj⟩ else 0
    have hσ_mem : σ ∈ finiteRowMatrixSpace 𝕜 := fun n ↦
      ⟨m n, fun j hj i ↦ dite_eq_right (not_lt.mpr hj)⟩
    have hσ_eq_P' : ∀ (n m' i : ℕ), (∀ j ≥ m', ∀ k : ℕ, σ n k j = 0) →
        ∑ j ∈ Finset.range m', σ n i j • x j = P' n (x i) := fun n m' i hm' ↦ by
      rw [hc n i]
      have hsplit : (∑ j ∈ Finset.range m', σ n i j • x j) =
          ∑ j ∈ Finset.range (m n), σ n i j • x j := by
        rcases le_or_gt (m n) m' with hle | hgt
        · refine (Finset.sum_subset (Finset.range_mono hle) fun j _ hnot ↦ ?_).symm
          have hj_ge : m n ≤ j := not_lt.mp (Finset.mem_range.not.mp hnot)
          simp [σ, dite_eq_right (not_lt.mpr hj_ge)]
        · refine Finset.sum_subset (Finset.range_mono hgt.le) fun j _ hnot ↦ ?_
          have hj_ge : m' ≤ j := not_lt.mp (Finset.mem_range.not.mp hnot)
          simp [hm' j hj_ge i]
      rw [hsplit, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [σ, dite_eq_left j.2]
    have hnorm_le : ∀ n : ℕ, ‖P' n‖ ≤ (lam n : ℝ) + 1 := fun n ↦
      (Nat.le_ceil ‖P' n‖).trans (by linarith)
    refine ⟨lam, σ, hσ_mem, ?_, ?_, ?_⟩
    · dsimp only [HasMatrixNormBound]
      intro n m' α hm'
      have hact : matrixActionCombo 𝕜 x σ n m' α = P' n (finiteRationalCombo 𝕜 x α) := by
        simp only [matrixActionCombo, finiteRationalCombo, map_sum, map_smul, hσ_eq_P' n m' _ hm']
      rw [hact]
      exact (P' n).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hnorm_le n) (norm_nonneg _))
    · dsimp only [HasMatrixIdemBound]
      intro n m' α hm'
      have hact : matrixActionCombo 𝕜 x σ n m' α = P' n (finiteRationalCombo 𝕜 x α) := by
        simp only [matrixActionCombo, finiteRationalCombo, map_sum, map_smul, hσ_eq_P' n m' _ hm']
      have hsq_act : matrixSqActionCombo 𝕜 x σ n m' α =
          P' n (P' n (finiteRationalCombo 𝕜 x α)) := by
        simp only [matrixSqActionCombo, finiteRationalCombo, map_sum, map_smul]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg (ratComplex 𝕜 (α[i]) • ·) ?_
        rw [← hσ_eq_P' n m' i hm', map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, ← hσ_eq_P' n m' j hm', Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul]
      rw [hact, hsq_act, (hP'_basis.1 n).apply_idem, sub_self, norm_zero]
      exact mul_nonneg (casazzaKaltonTheta_pos ((lam n : ℝ) + 1) (by positivity)).le
        (norm_nonneg _)
    · dsimp only [HasMatrixApproxProperty]
      intro y hy1 r
      have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hA : {n : ℕ | ‖P' n y - y‖ < 1 / (8 * ((r : ℝ) + 1))} ∈ F :=
        (hP'_basis.tendsto_norm_sub y).eventually (gt_mem_nhds (by positivity))
      refine ⟨{n : ℕ | ‖P' n y - y‖ < 1 / (8 * ((r : ℝ) + 1))}, hA, fun n hn ↦ ?_⟩
      have hlam_pos : (0 : ℝ) < (lam n : ℝ) + 1 := by positivity
      let δ : ℝ := min (1 / (8 * ((r : ℝ) + 1) * (1 + ((lam n : ℝ) + 1))))
        ((1 / ((r : ℝ) + 1)) * (1 / (12 * ((lam n : ℝ) + 1))))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hx.closure_eq ▸ mem_univ y) δ hδ_pos
      rw [dist_eq_norm] at hi
      refine ⟨i, m n, fun j hj k ↦ dite_eq_right (not_lt.mpr hj),
        hi.le.trans (min_le_right _ _), ?_⟩
      rw [hσ_eq_P' n (m n) i (fun j hj k ↦ dite_eq_right (not_lt.mpr hj))]
      have htri : ‖x i - P' n (x i)‖ ≤
          ‖y - x i‖ + ‖y - P' n y‖ + ‖P' n y - P' n (x i)‖ := by
        have h1 : ‖(x i - y) + (y - P' n y) + (P' n y - P' n (x i))‖ ≤
            ‖x i - y‖ + ‖y - P' n y‖ + ‖P' n y - P' n (x i)‖ := norm_add₃_le
        have heq : x i - y + (y - P' n y) + (P' n y - P' n (x i)) = x i - P' n (x i) := by abel
        rw [norm_sub_rev (x i) y] at h1
        rwa [heq] at h1
      have hlip : ‖P' n y - P' n (x i)‖ ≤ ((lam n : ℝ) + 1) * ‖y - x i‖ := by
        rw [← map_sub]
        exact (P' n).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hnorm_le n) (norm_nonneg _))
      have hprod : (1 + ((lam n : ℝ) + 1)) * ‖y - x i‖ ≤ 1 / (8 * ((r : ℝ) + 1)) := by
        have hden : (0 : ℝ) < 8 * ((r : ℝ) + 1) * (1 + ((lam n : ℝ) + 1)) := by positivity
        calc (1 + ((lam n : ℝ) + 1)) * ‖y - x i‖
            ≤ (1 + ((lam n : ℝ) + 1)) *
                (1 / (8 * ((r : ℝ) + 1) * (1 + ((lam n : ℝ) + 1)))) :=
              mul_le_mul_of_nonneg_left (hi.le.trans (min_le_left _ _)) (by positivity)
          _ = 1 / (8 * ((r : ℝ) + 1)) := by field_simp [hden.ne']
      have hsum_yx : ‖y - x i‖ + ‖P' n y - P' n (x i)‖ ≤ 1 / (8 * ((r : ℝ) + 1)) := by
        have h1 : ‖y - x i‖ + ‖P' n y - P' n (x i)‖ ≤
            (1 + ((lam n : ℝ) + 1)) * ‖y - x i‖ := by linarith
        exact h1.trans hprod
      have hPy : ‖y - P' n y‖ < 1 / (8 * ((r : ℝ) + 1)) := by
        rw [norm_sub_rev]; exact mem_ofPred_eq.mp hn
      have h4 : 1 / (8 * ((r : ℝ) + 1)) + 1 / (8 * ((r : ℝ) + 1)) = 1 / (4 * ((r : ℝ) + 1)) := by
        field_simp [hr_pos.ne']
        norm_num
      calc ‖x i - P' n (x i)‖
          ≤ (‖y - x i‖ + ‖P' n y - P' n (x i)‖) + ‖y - P' n y‖ := by linarith [htri]
        _ < 1 / (8 * ((r : ℝ) + 1)) + 1 / (8 * ((r : ℝ) + 1)) :=
            add_lt_add_of_le_of_lt hsum_yx hPy
        _ = 1 / (4 * ((r : ℝ) + 1)) := h4
  · rintro ⟨lam, σ, hσ_mem, hnorm, hidem, happrox⟩
    choose m hm using hσ_mem
    let T : ℕ → X →L[𝕜] X := fun n ↦ truncatedMatrixCLM x σ n (m n)
    refine hasFilterPiProperty_of_casazzaKalton (x := x) (lam := fun n ↦ (lam n : ℝ) + 1) hF
      (fun n ↦ by linarith [(Nat.cast_nonneg (lam n) : (0 : ℝ) ≤ lam n)])
      (fun n ↦ range_truncatedMatrixCLM_finiteDimensional hx (hnorm n (m n) · (hm n)))
      (fun n ↦ opNorm_truncatedMatrixCLM_le hx (hnorm n (m n) · (hm n)))
      (fun n ↦ norm_sub_sq_truncatedMatrixCLM_le hx (hnorm n (m n) · (hm n))
        (hidem n (m n) · (hm n)))
      fun y hy1 {ε} hε ↦ ?_
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    obtain ⟨A, hAF, hA⟩ := happrox y hy1 r
    refine ⟨A, hAF, fun n hnA ↦ ?_⟩
    obtain ⟨i, m', hm', hxi_y, hxi_σ⟩ := hA n hnA
    have hsum_eq :
        ∑ j ∈ Finset.range m', σ n i j • x j = ∑ j ∈ Finset.range (m n), σ n i j • x j := by
      rcases le_or_gt (m n) m' with hle | hgt
      · refine (Finset.sum_subset (Finset.range_mono hle) fun j _ hnot ↦ ?_).symm
        have hj_ge : m n ≤ j := not_lt.mp (Finset.mem_range.not.mp hnot)
        simp [hm n j hj_ge i]
      · refine Finset.sum_subset (Finset.range_mono hgt.le) fun j _ hnot ↦ ?_
        have hj_ge : m' ≤ j := not_lt.mp (Finset.mem_range.not.mp hnot)
        simp [hm' j hj_ge i]
    have hTi : T n (x i) = ∑ j ∈ Finset.range (m n), σ n i j • x j :=
      truncatedMatrixCLM_apply_basis hx (hnorm n (m n) · (hm n)) i
    have hr_lt : 1 / ((r : ℝ) + 1) < ε := hr
    have hlam_pos : (0 : ℝ) < (lam n : ℝ) + 1 := by positivity
    refine ⟨i, ?_, ?_⟩
    · calc ‖y - x i‖ ≤ (1 / ((r : ℝ) + 1)) * (1 / (12 * ((lam n : ℝ) + 1))) := hxi_y
        _ ≤ ε * (1 / (12 * ((lam n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hr_lt.le (by positivity)
        _ = ε / (12 * ((lam n : ℝ) + 1)) := by ring
    · rw [hTi, ← hsum_eq]
      calc ‖x i - ∑ j ∈ Finset.range m', σ n i j • x j‖ ≤ 1 / (4 * ((r : ℝ) + 1)) := hxi_σ.le
        _ = (1 / ((r : ℝ) + 1)) / 4 := by field_simp
        _ ≤ ε / 4 := div_le_div_of_nonneg_right hr_lt.le (by norm_num)

end MainLemma

end Papers.arxiv_2508_21242
