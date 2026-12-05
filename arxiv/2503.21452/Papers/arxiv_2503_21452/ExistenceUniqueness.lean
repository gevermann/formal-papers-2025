module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Byankin, Aleksandr Tynda, Denis
   Sidorov, Aliona Dreglea, "Numerical solution of locally loaded Volterra integral equations",
   arXiv:2503.21452, https://arxiv.org/abs/2503.21452. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_21452.Resolvent

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/-!
# Existence, Uniqueness, and Singular Fredholm Theory for Locally Loaded Volterra Equations

This module formalizes the finite-dimensional load-system reduction, nonsingular existence and
uniqueness theory, small-parameter solvability, singular rank-nullity and Fredholm alternative
criteria, and standing-assumption-compliant sign counterexample for linear locally loaded Volterra
integral equations under standard Lean axioms, corresponding to Section 2 of Byankin, Tynda,
Sidorov, and Dreglea (`arXiv:2503.21452`):

* **Load SLAE matrix, right-hand side, reconstruction, and endpoint-augmentation bridge**
  (`loadMatrix`, `normalizedLoadMatrix`, `loadRHS`, `reconstructSolution`,
  `det_loadMatrix_snoc_zero`, `rank_loadMatrix_snoc_zero`, `nullity_loadMatrix_snoc_zero`):
  collocation of the resolvent-reduced equation at the load nodes $t_1, \dots, t_k$, exact
  bijection between continuous solutions $x \in C([t_0, T], \mathbb{R})$ and load vectors
  $c \in \mathbb{R}^k$ solving $A(\lambda) c = d(\lambda)$, and determinant/rank/nullity invariance
  under appending the right endpoint $t_m = T$ with zero load weight $a_m \equiv 0$.
* **Nonsingular existence, uniqueness, sharp converse, and small-parameter solvability**
  (`existsUnique_isLVIESolution_one_of_det_ne_zero`,
  `forall_existsUnique_isLVIESolution_one_iff_det_ne_zero`,
  `existsUnique_isLVIESolution_of_det_ne_zero`,
  `existsUnique_isPlusLVIESolution_one_of_det_ne_zero`,
  `exists_pos_forall_existsUnique_isLVIESolution_one`,
  `exists_pos_forall_existsUnique_isPlusLVIESolution_one`): unique solvability in
  $C([t_0, T], \mathbb{R})$ when $\mathrm{det}\,A(\lambda) \neq 0$, equivalence with nonvanishing
  determinant across continuous forcing functions, division by a nonvanishing leading coefficient
  $a_0$, and open-ball solvability around $\lambda = 0$ when $\mathrm{det}\,A(0) \neq 0$.
* **Singular rank-`r` nullity and Fredholm alternative for the load SLAE**
  (`finrank_ker_loadMatrix_eq`, `exists_loadSLAE_iff_forall_transpose_ker_dotProduct_eq_zero`,
  `not_exists_loadSLAE_of_not_orthogonal`, `exists_loadSLAE_parametric_family`): dimension
  $k - \mathrm{rank}\,A(\lambda)$ of the homogeneous load kernel, solvability if and only if
  $d(\lambda)$ is orthogonal to $\mathrm{ker}\,A(\lambda)^T$, and injective $(k - r)$-parameter
  affine parameterization of all load solutions.
* **Singular solvability and parametric families in $C([t_0, T], \mathbb{R})$**
  (`homLVIESubmodule`, `homLVIEEquivKerLoadMatrix`, `finrank_homLVIESubmodule_eq`,
  `exists_isLVIESolution_one_iff_loadSLAE`, `not_exists_isLVIESolution_one_of_not_loadSLAE`,
  `exists_isLVIESolution_one_parametric_family`,
  `exists_isPlusLVIESolution_one_parametric_family`): linear isomorphism between the continuous
  homogeneous LVIE solution space and $\mathrm{ker}\,A(\lambda)$, solvability transfer, and
  injective $(k - r)$-parameter affine families of continuous solutions.
* **Concrete singular witness and positive-resolvent sign counterexample**
  (`exists_singular_lvie_witness`, `erratum_plusLVIE_positive_resolvent_counterexample`):
  explicit constant-kernel examples on $[0, 1]$ with interior load nodes $1/3 < 1/2$ realizing a
  rank-$1$ singular system with both compatible and incompatible continuous forcings, and
  demonstrating that $\mathrm{det}\,A(+\lambda) \neq 0$ does not imply solvability of the
  $+\lambda$ equation without negating $\lambda$ in the resolvent.

## Main declarations

* `Papers.arxiv_2503_21452.loadMatrix`, `Papers.arxiv_2503_21452.normalizedLoadMatrix`,
  `Papers.arxiv_2503_21452.loadRHS`, `Papers.arxiv_2503_21452.reconstructSolution`,
  `Papers.arxiv_2503_21452.det_loadMatrix_snoc_zero`,
  `Papers.arxiv_2503_21452.rank_loadMatrix_snoc_zero`,
  `Papers.arxiv_2503_21452.nullity_loadMatrix_snoc_zero`.
* `Papers.arxiv_2503_21452.existsUnique_isLVIESolution_one_of_det_ne_zero`,
  `Papers.arxiv_2503_21452.forall_existsUnique_isLVIESolution_one_iff_det_ne_zero`,
  `Papers.arxiv_2503_21452.existsUnique_isLVIESolution_of_det_ne_zero`,
  `Papers.arxiv_2503_21452.existsUnique_isPlusLVIESolution_one_of_det_ne_zero`,
  `Papers.arxiv_2503_21452.exists_pos_forall_existsUnique_isLVIESolution_one`,
  `Papers.arxiv_2503_21452.exists_pos_forall_existsUnique_isPlusLVIESolution_one`.
* `Papers.arxiv_2503_21452.finrank_ker_loadMatrix_eq`,
  `Papers.arxiv_2503_21452.exists_loadSLAE_iff_forall_transpose_ker_dotProduct_eq_zero`,
  `Papers.arxiv_2503_21452.not_exists_loadSLAE_of_not_orthogonal`,
  `Papers.arxiv_2503_21452.exists_loadSLAE_parametric_family`.
* `Papers.arxiv_2503_21452.homLVIESubmodule`,
  `Papers.arxiv_2503_21452.homLVIEEquivKerLoadMatrix`,
  `Papers.arxiv_2503_21452.finrank_homLVIESubmodule_eq`,
  `Papers.arxiv_2503_21452.exists_isLVIESolution_one_iff_loadSLAE`,
  `Papers.arxiv_2503_21452.not_exists_isLVIESolution_one_of_not_loadSLAE`,
  `Papers.arxiv_2503_21452.not_exists_isLVIESolution_one_of_not_orthogonal`,
  `Papers.arxiv_2503_21452.exists_isLVIESolution_one_parametric_family`,
  `Papers.arxiv_2503_21452.exists_isPlusLVIESolution_one_parametric_family`.
* `Papers.arxiv_2503_21452.resolventTransform_const_kernel_const`,
  `Papers.arxiv_2503_21452.exists_singular_lvie_witness`,
  `Papers.arxiv_2503_21452.erratum_plusLVIE_positive_resolvent_counterexample`.

## Source correspondence

* Section 2, equation `\label{eqv2:4}` (`template.tex`,
  lines 135–142): `loadMatrix`, `normalizedLoadMatrix`, `loadRHS`, `reconstructSolution`,
  `loadMatrix_mulVec_of_isLVIESolution_one`, `eq_reconstructSolution_of_isLVIESolution_one`,
  `isLVIESolution_one_reconstructSolution_of_mulVec`, `reconstructSolution_eval_tNodes_of_mulVec`,
  `det_loadMatrix_snoc_zero`, `rank_loadMatrix_snoc_zero`, `nullity_loadMatrix_snoc_zero`.
* Section 2, Theorem 2.1 and Corollary 2.1
  (`template.tex`, lines 144–153):
  `existsUnique_isLVIESolution_one_of_det_ne_zero`,
  `forall_existsUnique_isLVIESolution_one_iff_det_ne_zero`,
  `existsUnique_isLVIESolution_of_det_ne_zero`,
  `existsUnique_isPlusLVIESolution_one_of_det_ne_zero`,
  `exists_pos_forall_existsUnique_isLVIESolution_one`,
  `exists_pos_forall_existsUnique_isPlusLVIESolution_one`.
* Section 2, Theorem 2.2 (`\label{thr2}`, lines 157–159): `finrank_ker_loadMatrix_eq`,
  `exists_linearIndependent_ker_loadMatrix`,
  `exists_loadSLAE_iff_forall_transpose_ker_dotProduct_eq_zero`,
  `not_exists_loadSLAE_of_not_orthogonal`, `exists_loadSLAE_parametric_family`,
  `exists_loadSLAE_parametric_family_of_det_eq_zero`.
* Section 2, Theorem 2.3 (`\label{thr3}`, lines 163–166): `homLVIESubmodule`,
  `homLVIEEquivKerLoadMatrix`, `finrank_homLVIESubmodule_eq`,
  `exists_isLVIESolution_one_iff_loadSLAE`, `not_exists_isLVIESolution_one_of_not_loadSLAE`,
  `not_exists_isLVIESolution_one_of_not_orthogonal`,
  `exists_isLVIESolution_one_parametric_family`,
  `exists_isLVIESolution_one_parametric_family_of_det_eq_zero`,
  `exists_isPlusLVIESolution_one_parametric_family`.

## Formalization Notes

* Section 2 states Theorem 2.1 for the $+\lambda$ equation `\label{eqv2:1}` under
  the condition $\mathrm{det}\,A(t_j, \lambda) \neq 0$ built from the positive-sign resolvent
  `\label{eqv2:2}`. Because `\label{eqv2:1}` carries $+\lambda \int_{t_0}^t K(t, s) x(s)\,ds$, its
  exact load matrix is `loadMatrix t₀ tNodes a K (-lam)`. The declaration
  `erratum_plusLVIE_positive_resolvent_counterexample` exhibits smooth constant data on $[0, 1]$
  with interior nodes $1/3 < 1/2$ and $\lambda = 1$ satisfying all standing assumptions, for which
  `(loadMatrix 0 ![1/3, 1/2] a K 1).det = 1 - Real.exp 1 ≠ 0` while `IsPlusLVIESolution` has no
  solution in `C(Set.Icc 0 1, ℝ)`. Both the $-\lambda$ theorems (`IsLVIESolution`, with
  `loadMatrix ... lam`) and the repaired $+\lambda$ theorems (`IsPlusLVIESolution`, with
  `loadMatrix ... (-lam)`) are proved.
* Theorem 2.2 writes $\mathrm{det}\,A(t, 0) = 0$ alongside
  $\mathrm{rank}\,A(t, \lambda) = r$ (a typographical slip for $\mathrm{det}\,A(t, \lambda) = 0$,
  cf. line 155 and Theorem 2.3). The rank-$r$ nullity and Fredholm alternative hold unconditionally
  for every $r = \mathrm{rank}\,A(t, \lambda)$, while $\mathrm{det}\,A(t, \lambda) = 0$
  additionally ensures $r < k$ so the $(k - r)$-parameter family is genuinely positive-dimensional.
-/

@[expose] public section

open Set Filter MeasureTheory Matrix
open scoped Topology

namespace Papers.arxiv_2503_21452

/-! ### 1. Load SLAE Matrix, Right-Hand Side, Solution Reconstruction, and Augmented Bridge -/

/-- The $k \times k$ load system matrix $A(\lambda)$ with entries $\delta_{ij} + b_j(t_i, \lambda)$,
where $b_j(t, \lambda) = \mathrm{resolventTransform}\,t_0\,K\,a_j\,t\,\lambda$. -/
noncomputable def loadMatrix (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a : Fin k → ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (lam : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  1 + Matrix.of fun i j ↦ resolventTransform t₀ K (a j) (tNodes i) lam

/-- Definitional equation for `loadMatrix`. -/
theorem loadMatrix_def (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a : Fin k → ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    loadMatrix t₀ tNodes a K lam =
      1 + Matrix.of fun i j ↦ resolventTransform t₀ K (a j) (tNodes i) lam := rfl

/-- Entrywise formula for `loadMatrix` in terms of the Kronecker delta and `resolventTransform`. -/
@[grind =]
theorem loadMatrix_apply (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a : Fin k → ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (lam : ℝ) (i j : Fin k) :
    loadMatrix t₀ tNodes a K lam i j =
      (if i = j then 1 else 0) + resolventTransform t₀ K (a j) (tNodes i) lam := by
  simp [loadMatrix_def, Matrix.one_apply]

@[simp, grind =]
theorem loadMatrix_zero_lam (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a : Fin k → ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) :
    loadMatrix t₀ tNodes a K 0 = 1 + Matrix.of fun i j ↦ a j (tNodes i) := by
  ext i j; simp [loadMatrix_def]

/-- Entrywise evaluation of `loadMatrix` at `lam = 0`. -/
theorem loadMatrix_zero_lam_apply (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a : Fin k → ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (i j : Fin k) :
    loadMatrix t₀ tNodes a K 0 i j = (if i = j then 1 else 0) + a j (tNodes i) := by
  rw [loadMatrix_apply, resolventTransform_zero_lam]

/-- Coordinatewise action of `loadMatrix` via matrix-vector multiplication. -/
theorem loadMatrix_mulVec_apply (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a : Fin k → ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (lam : ℝ) (c : Fin k → ℝ) (i : Fin k) :
    (loadMatrix t₀ tNodes a K lam *ᵥ c) i =
      c i + ∑ j, resolventTransform t₀ K (a j) (tNodes i) lam * c j := by
  rw [loadMatrix_def, Matrix.add_mulVec, Pi.add_apply, Matrix.one_mulVec]; rfl

/-- Continuity of `lam ↦ loadMatrix t₀ tNodes a K lam` on `ℝ` when all load nodes lie in `[t₀, T]`
and `a j`, `K` are continuous. -/
theorem continuous_loadMatrix_lam {t₀ T : ℝ} {k : ℕ} {tNodes : Fin k → ℝ}
    (htNodes : ∀ i, tNodes i ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) :
    Continuous fun lam ↦ loadMatrix t₀ tNodes a K lam := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [loadMatrix_apply]
  exact continuous_const.add (continuous_resolventTransform_lam hK (ha j) (htNodes i))

/-- Continuity of the determinant `lam ↦ (loadMatrix t₀ tNodes a K lam).det` on `ℝ`. -/
theorem continuous_det_loadMatrix_lam {t₀ T : ℝ} {k : ℕ} {tNodes : Fin k → ℝ}
    (htNodes : ∀ i, tNodes i ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) :
    Continuous fun lam ↦ (loadMatrix t₀ tNodes a K lam).det :=
  (continuous_loadMatrix_lam htNodes ha hK).matrix_det

/-- Load SLAE matrix associated with a general leading coefficient `a₀`, formed by normalizing
`a j` and `K` through division by `a₀`. -/
noncomputable def normalizedLoadMatrix (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a₀ : ℝ → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  loadMatrix t₀ tNodes (fun j t ↦ a j t / a₀ t) (fun t s ↦ K t s / a₀ t) lam

/-- Definitional equation for `normalizedLoadMatrix`. -/
theorem normalizedLoadMatrix_def (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a₀ : ℝ → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    normalizedLoadMatrix t₀ tNodes a₀ a K lam =
      loadMatrix t₀ tNodes (fun j t ↦ a j t / a₀ t) (fun t s ↦ K t s / a₀ t) lam := rfl

/-- Entrywise formula for `normalizedLoadMatrix`. -/
@[grind =]
theorem normalizedLoadMatrix_apply (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a₀ : ℝ → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) (i j : Fin k) :
    normalizedLoadMatrix t₀ tNodes a₀ a K lam i j =
      (if i = j then 1 else 0) +
        resolventTransform t₀ (fun t s ↦ K t s / a₀ t) (fun t ↦ a j t / a₀ t) (tNodes i) lam := by
  rw [normalizedLoadMatrix_def, loadMatrix_apply]

@[simp, grind =]
theorem normalizedLoadMatrix_one (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a : Fin k → ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    normalizedLoadMatrix t₀ tNodes (fun _ ↦ 1) a K lam = loadMatrix t₀ tNodes a K lam := by
  simp [normalizedLoadMatrix_def]

@[simp, grind =]
theorem normalizedLoadMatrix_zero_lam (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a₀ : ℝ → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) :
    normalizedLoadMatrix t₀ tNodes a₀ a K 0 =
      1 + Matrix.of fun i j ↦ a j (tNodes i) / a₀ (tNodes i) := by
  rw [normalizedLoadMatrix_def, loadMatrix_zero_lam]

/-- Continuity of `lam ↦ (normalizedLoadMatrix t₀ tNodes a₀ a K lam).det` for continuous
nonvanishing `a₀`. -/
theorem continuous_det_normalizedLoadMatrix_lam {t₀ T : ℝ} {k : ℕ} {tNodes : Fin k → ℝ}
    (htNodes : ∀ i, tNodes i ∈ Icc t₀ T)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc t₀ T)) (ha₀_ne : ∀ t ∈ Icc t₀ T, a₀ t ≠ 0)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) :
    Continuous fun lam ↦ (normalizedLoadMatrix t₀ tNodes a₀ a K lam).det :=
  continuous_det_loadMatrix_lam htNodes (fun j ↦ continuousOn_div_a0 (ha j) ha₀ ha₀_ne)
    (continuousOn_kernel_div_a0 hK ha₀ ha₀_ne)

/-- Right-hand side vector $d(\lambda) = (F(t_1, \lambda), \dots, F(t_k, \lambda))^T$ of the load
SLAE, where $F(t, \lambda) = \mathrm{resolventTransform}\,t_0\,K\,f\,t\,\lambda$. -/
noncomputable def loadRHS (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (lam : ℝ) : Fin k → ℝ :=
  fun i ↦ resolventTransform t₀ K f (tNodes i) lam

/-- Definitional equation for `loadRHS`. -/
theorem loadRHS_def (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (lam : ℝ) :
    loadRHS t₀ tNodes K f lam = fun i ↦ resolventTransform t₀ K f (tNodes i) lam := rfl

/-- Coordinatewise evaluation of `loadRHS`. -/
@[grind =]
theorem loadRHS_apply (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (lam : ℝ) (i : Fin k) :
    loadRHS t₀ tNodes K f lam i = resolventTransform t₀ K f (tNodes i) lam := rfl

@[simp, grind =]
theorem loadRHS_zero_lam (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    loadRHS t₀ tNodes K f 0 = fun i ↦ f (tNodes i) := by
  ext i; rw [loadRHS_apply, resolventTransform_zero_lam]

@[simp, grind =]
theorem loadRHS_zero_fun (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    loadRHS t₀ tNodes K 0 lam = 0 := by
  ext i; rw [loadRHS_apply, resolventTransform_zero_fun, Pi.zero_apply]

/-- Continuity of `lam ↦ loadRHS t₀ tNodes K f lam` on `ℝ`. -/
theorem continuous_loadRHS_lam {t₀ T : ℝ} {k : ℕ} {tNodes : Fin k → ℝ}
    (htNodes : ∀ i, tNodes i ∈ Icc t₀ T)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) :
    Continuous fun lam ↦ loadRHS t₀ tNodes K f lam :=
  continuous_pi fun i ↦ continuous_resolventTransform_lam hK hf (htNodes i)

/-- Reconstruct a continuous function on `[t₀, T]` from a candidate load vector `c : Fin k → ℝ` via
$x(t) = F(t, \lambda) - \sum_j b_j(t, \lambda) c_j$. -/
noncomputable def reconstructSolution {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    (lam : ℝ) (c : Fin k → ℝ) : C(Icc t₀ T, ℝ) :=
  restrictIcc (g := fun t ↦ resolventTransform t₀ K f t lam -
      ∑ j, resolventTransform t₀ K (a j) t lam * c j) <|
    (continuousOn_resolventTransform ht₀T hK hf lam).sub <|
      continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_resolventTransform ht₀T hK (ha j) lam).mul continuousOn_const

/-- Definitional equation for `reconstructSolution` in terms of `restrictIcc`. -/
theorem reconstructSolution_def {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) (lam : ℝ) (c : Fin k → ℝ) :
    reconstructSolution ht₀T ha hK hf lam c =
      restrictIcc (g := fun t ↦ resolventTransform t₀ K f t lam -
          ∑ j, resolventTransform t₀ K (a j) t lam * c j)
        ((continuousOn_resolventTransform ht₀T hK hf lam).sub
          (continuousOn_finsetSum Finset.univ fun j _ ↦
            (continuousOn_resolventTransform ht₀T hK (ha j) lam).mul continuousOn_const)) := rfl

@[simp, grind =]
theorem reconstructSolution_apply {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    (lam : ℝ) (c : Fin k → ℝ) (t : Icc t₀ T) :
    reconstructSolution ht₀T ha hK hf lam c t =
      resolventTransform t₀ K f t.1 lam -
        ∑ j, resolventTransform t₀ K (a j) t.1 lam * c j := rfl

/-- Affine decomposition of `reconstructSolution` at `c₀ + u` into the inhomogeneous reconstruction
at `c₀` plus the homogeneous reconstruction at `u`. -/
theorem reconstructSolution_add_zero_fun {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) (lam : ℝ) (c₀ u : Fin k → ℝ) :
    reconstructSolution ht₀T ha hK hf lam (c₀ + u) =
      reconstructSolution ht₀T ha hK hf lam c₀ +
        reconstructSolution ht₀T ha hK
          (by exact continuousOn_const : ContinuousOn 0 (Icc t₀ T)) lam u := by
  ext t
  simp only [reconstructSolution_apply, ContinuousMap.add_apply, resolventTransform_zero_fun,
    Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- **LVIE-to-SLAE trace lemma.** If `x` solves the normalized LVIE (`a₀ ≡ 1`), then its trace
vector `fun j ↦ x ⟨tNodes j, htNodes j⟩` solves the load SLAE `loadMatrix *ᵥ c = loadRHS`. -/
theorem loadMatrix_mulVec_of_isLVIESolution_one {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam : ℝ} {x : C(Icc t₀ T, ℝ)}
    (hx : IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x) :
    loadMatrix t₀ tNodes a K lam *ᵥ (fun j ↦ x ⟨tNodes j, htNodes j⟩) =
      loadRHS t₀ tNodes K f lam := by
  have hred := (isLVIESolution_one_iff_resolventTransform ht₀T tNodes ha hK hf lam x).mp hx
  ext i
  rw [loadMatrix_mulVec_apply, loadRHS_apply]
  have hi := hred ⟨tNodes i, htNodes i⟩
  have hsum : (∑ j, resolventTransform t₀ K (a j) (tNodes i) lam * IccExtend ht₀T x (tNodes j)) =
      ∑ j, resolventTransform t₀ K (a j) (tNodes i) lam * x ⟨tNodes j, htNodes j⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [IccExtend_of_mem ht₀T x (htNodes j)]
  rwa [hsum] at hi

/-- **LVIE reconstruction identity.** Any solution `x` of the normalized LVIE coincides with
`reconstructSolution` applied to its node-evaluation vector `fun j ↦ x ⟨tNodes j, htNodes j⟩`. -/
theorem eq_reconstructSolution_of_isLVIESolution_one {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam : ℝ} {x : C(Icc t₀ T, ℝ)}
    (hx : IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x) :
    x = reconstructSolution ht₀T ha hK hf lam (fun j ↦ x ⟨tNodes j, htNodes j⟩) := by
  have hred := (isLVIESolution_one_iff_resolventTransform ht₀T tNodes ha hK hf lam x).mp hx
  ext t
  rw [reconstructSolution_apply]
  have ht := hred t
  have hsum : (∑ j, resolventTransform t₀ K (a j) t.1 lam * IccExtend ht₀T x (tNodes j)) =
      ∑ j, resolventTransform t₀ K (a j) t.1 lam * x ⟨tNodes j, htNodes j⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [IccExtend_of_mem ht₀T x (htNodes j)]
  rw [hsum] at ht; linarith

/-- **SLAE-to-trace consistency.** If `c` solves `loadMatrix *ᵥ c = loadRHS`, then
`reconstructSolution ht₀T ha hK hf lam c` takes the exact value `c i` at `⟨tNodes i, htNodes i⟩`. -/
theorem reconstructSolution_eval_tNodes_of_mulVec {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam : ℝ} {c : Fin k → ℝ}
    (hc : loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam) (i : Fin k) :
    reconstructSolution ht₀T ha hK hf lam c ⟨tNodes i, htNodes i⟩ = c i := by
  have hi := congrFun hc i
  rw [loadMatrix_mulVec_apply, loadRHS_apply] at hi
  rw [reconstructSolution_apply]; linarith

/-- **SLAE-to-LVIE reconstruction theorem.** If `c` solves `loadMatrix *ᵥ c = loadRHS`, then
`reconstructSolution ht₀T ha hK hf lam c` solves the normalized LVIE on `[t₀, T]`. -/
theorem isLVIESolution_one_reconstructSolution_of_mulVec {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam : ℝ} {c : Fin k → ℝ}
    (hc : loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam) :
    IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam
      (reconstructSolution ht₀T ha hK hf lam c) := by
  rw [isLVIESolution_one_iff_resolventTransform ht₀T tNodes ha hK hf lam]
  intro t
  have hsum :
      (∑ j, resolventTransform t₀ K (a j) t.1 lam *
          IccExtend ht₀T (reconstructSolution ht₀T ha hK hf lam c) (tNodes j)) =
        ∑ j, resolventTransform t₀ K (a j) t.1 lam * c j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [IccExtend_of_mem ht₀T _ (htNodes j),
        reconstructSolution_eval_tNodes_of_mulVec ht₀T htNodes ha hK hf hc j]
  rw [hsum, reconstructSolution_apply]; ring

/-- Appending an extra node `s` with identically zero load weight `0` leaves `IsLVIESolution`
unchanged. -/
theorem isLVIESolution_snoc_zero_iff {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    (tNodes : Fin k → ℝ) (s : ℝ) (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ) (x : C(Icc t₀ T, ℝ)) :
    IsLVIESolution ht₀T (Fin.snoc tNodes s) a₀ (Fin.snoc a 0) K f lam x ↔
      IsLVIESolution ht₀T tNodes a₀ a K f lam x := by
  simp only [isLVIESolution_iff]
  refine forall_congr' fun t ↦ ?_
  rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Appending the endpoint `T` with zero load weight `a_m = 0` preserves the determinant of
`loadMatrix`, reconciling the `(m - 1)`-term load sum with the `m × m` load matrix. -/
theorem det_loadMatrix_snoc_zero (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (T : ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    (loadMatrix t₀ (Fin.snoc tNodes T) (Fin.snoc a 0) K lam).det =
      (loadMatrix t₀ tNodes a K lam).det := by
  let A' := loadMatrix t₀ (Fin.snoc tNodes T) (Fin.snoc a 0) K lam
  change A'.det = _
  rw [Matrix.det_succ_column A' (Fin.last k), Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin k, A' i.castSucc (Fin.last k) = 0 := fun i ↦ by
    simp [A', loadMatrix_apply, Fin.castSucc_ne_last, Fin.snoc_last]
  have hsum0 : (∑ i : Fin k,
      (-1 : ℝ) ^ ((i.castSucc : ℕ) + (Fin.last k : ℕ)) * A' i.castSucc (Fin.last k) *
        (A'.submatrix i.castSucc.succAbove (Fin.last k).succAbove).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hcast i, mul_zero, zero_mul]
  have hlast_entry : A' (Fin.last k) (Fin.last k) = 1 := by
    simp [A', loadMatrix_apply, Fin.snoc_last]
  have hsign : (-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
  have hsub : A'.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
      loadMatrix t₀ tNodes a K lam := by
    ext i j; simp [A', loadMatrix_apply, Fin.succAbove_last, Fin.snoc_castSucc]
  rw [hsum0, zero_add, hsign, hlast_entry, hsub, one_mul, one_mul]

/-- Linear isomorphism between the kernel of the endpoint-augmented `(k + 1) × (k + 1)` load matrix
and the kernel of the `k × k` load matrix. -/
noncomputable def kerLoadMatrixSnocZeroEquiv (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (T : ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    LinearMap.ker (loadMatrix t₀ (Fin.snoc tNodes T) (Fin.snoc a 0) K lam).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (loadMatrix t₀ tNodes a K lam).mulVecLin where
  toFun v := ⟨Fin.init v.1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hv := LinearMap.mem_ker.mp v.2
    rw [Matrix.mulVecLin_apply] at hv
    ext i
    have hi := congrFun hv i.castSucc
    rw [Pi.zero_apply, loadMatrix_mulVec_apply, Fin.sum_univ_castSucc] at hi
    simp only [Fin.snoc_castSucc, Fin.snoc_last, resolventTransform_zero_fun, zero_mul,
      add_zero] at hi
    simpa [loadMatrix_mulVec_apply, Fin.init_def] using hi⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  invFun u := ⟨Fin.snoc u.1 (-∑ j : Fin k, resolventTransform t₀ K (a j) T lam * u.1 j), by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hu := LinearMap.mem_ker.mp u.2
    rw [Matrix.mulVecLin_apply] at hu
    ext i
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · rw [Pi.zero_apply, loadMatrix_mulVec_apply, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, resolventTransform_zero_fun, zero_mul, add_zero]
      ring
    · have hi₀ := congrFun hu i₀
      rw [Pi.zero_apply, loadMatrix_mulVec_apply] at hi₀
      rw [Pi.zero_apply, loadMatrix_mulVec_apply, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, resolventTransform_zero_fun, zero_mul, add_zero]
      exact hi₀⟩
  left_inv v := by
    ext i
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · have hv := LinearMap.mem_ker.mp v.2
      rw [Matrix.mulVecLin_apply] at hv
      have hlast := congrFun hv (Fin.last k)
      rw [Pi.zero_apply, loadMatrix_mulVec_apply, Fin.sum_univ_castSucc] at hlast
      simp only [Fin.snoc_last, Fin.snoc_castSucc, resolventTransform_zero_fun, zero_mul,
        add_zero] at hlast
      simp only [Fin.snoc_last, Fin.init_def]; linarith
    · simp [Fin.snoc_castSucc, Fin.init_def]
  right_inv u := by ext i; simp [Fin.init_def, Fin.snoc_castSucc]

/-- Appending the endpoint `T` with zero load weight `a_m = 0` increases `Matrix.rank` by `1`. -/
theorem rank_loadMatrix_snoc_zero (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (T : ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    (loadMatrix t₀ (Fin.snoc tNodes T) (Fin.snoc a 0) K lam).rank =
      (loadMatrix t₀ tNodes a K lam).rank + 1 := by
  let A' := loadMatrix t₀ (Fin.snoc tNodes T) (Fin.snoc a 0) K lam
  let A := loadMatrix t₀ tNodes a K lam
  have h1 := A'.mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h1 h2
  have hker : Module.finrank ℝ (LinearMap.ker A'.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
    (kerLoadMatrixSnocZeroEquiv t₀ tNodes T a K lam).finrank_eq
  change Module.finrank ℝ (LinearMap.range A'.mulVecLin) =
    Module.finrank ℝ (LinearMap.range A.mulVecLin) + 1
  omega

/-- Appending the endpoint `T` with zero load weight `a_m = 0` preserves the nullity `m - rank`. -/
theorem nullity_loadMatrix_snoc_zero (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (T : ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    (k + 1) - (loadMatrix t₀ (Fin.snoc tNodes T) (Fin.snoc a 0) K lam).rank =
      k - (loadMatrix t₀ tNodes a K lam).rank := by
  rw [rank_loadMatrix_snoc_zero, Nat.add_sub_add_right]

/-! ### 2. Nonsingular Existence, Uniqueness, Sharp Converse, and Small-Parameter Solvability -/

private lemma existsUnique_mulVec_of_det_ne_zero {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hdet : A.det ≠ 0) (d : Fin k → ℝ) :
    ∃! c : Fin k → ℝ, A *ᵥ c = d := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨A⁻¹ *ᵥ d, ?_, fun c hc ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  · calc c = (A⁻¹ * A) *ᵥ c := by rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ c) := (Matrix.mulVec_mulVec c A⁻¹ A).symm
      _ = A⁻¹ *ᵥ d := by rw [hc]

/-- When `(loadMatrix t₀ tNodes a K lam).det ≠ 0`, the explicit vector `A⁻¹ *ᵥ d` uniquely solves
the load SLAE, and its reconstruction solves the normalized LVIE. -/
theorem isLVIESolution_one_reconstructSolution_inv {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    {lam : ℝ} (hdet : (loadMatrix t₀ tNodes a K lam).det ≠ 0) :
    IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam
      (reconstructSolution ht₀T ha hK hf lam
        ((loadMatrix t₀ tNodes a K lam)⁻¹ *ᵥ loadRHS t₀ tNodes K f lam)) := by
  have hunit : IsUnit (loadMatrix t₀ tNodes a K lam).det := isUnit_iff_ne_zero.mpr hdet
  refine isLVIESolution_one_reconstructSolution_of_mulVec ht₀T htNodes ha hK hf ?_
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- **Nonsingular existence and uniqueness for normalized LVIEs.** If all input functions are
continuous, all load nodes lie in `[t₀, T]`, `a₀ ≡ 1`, and `(loadMatrix t₀ tNodes a K lam).det ≠ 0`,
then the locally loaded Volterra integral equation has a unique continuous solution on `[t₀, T]`. -/
theorem existsUnique_isLVIESolution_one_of_det_ne_zero {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    {lam : ℝ} (hdet : (loadMatrix t₀ tNodes a K lam).det ≠ 0) :
    ∃! x : C(Icc t₀ T, ℝ), IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x := by
  obtain ⟨c₀, hc₀, hc_uniq⟩ :=
    existsUnique_mulVec_of_det_ne_zero hdet (loadRHS t₀ tNodes K f lam)
  refine ⟨reconstructSolution ht₀T ha hK hf lam c₀,
    isLVIESolution_one_reconstructSolution_of_mulVec ht₀T htNodes ha hK hf hc₀, fun x hx ↦ ?_⟩
  have hxc : (fun j ↦ x ⟨tNodes j, htNodes j⟩) = c₀ :=
    hc_uniq _ (loadMatrix_mulVec_of_isLVIESolution_one ht₀T htNodes ha hK hf hx)
  rw [eq_reconstructSolution_of_isLVIESolution_one ht₀T htNodes ha hK hf hx, hxc]

/-- **Homogeneous uniqueness criterion.** The homogeneous normalized LVIE (`f = 0`) has a unique
continuous solution on `[t₀, T]` if and only if `(loadMatrix t₀ tNodes a K lam).det ≠ 0`. -/
theorem existsUnique_isLVIESolution_one_zero_iff_det_ne_zero {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) (lam : ℝ) :
    (∃! x : C(Icc t₀ T, ℝ), IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K 0 lam x) ↔
      (loadMatrix t₀ tNodes a K lam).det ≠ 0 := by
  constructor
  · intro ⟨x₀, _, huniq⟩ hdet0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsol0 : IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K 0 lam 0 := by
      rw [isLVIESolution_iff]; intro t; simp [IccExtend_apply]
    have hc_rhs : loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K 0 lam := by
      rwa [loadRHS_zero_fun]
    have hsolc := isLVIESolution_one_reconstructSolution_of_mulVec ht₀T htNodes ha hK
      (f := 0) continuousOn_const hc_rhs
    have heq : reconstructSolution ht₀T ha hK (f := 0) continuousOn_const lam c = 0 :=
      (huniq _ hsolc).trans (huniq 0 hsol0).symm
    apply hc_ne; ext j
    have hj := reconstructSolution_eval_tNodes_of_mulVec ht₀T htNodes ha hK
      (f := 0) continuousOn_const hc_rhs j
    rw [heq, ContinuousMap.zero_apply] at hj; exact hj.symm
  · exact existsUnique_isLVIESolution_one_of_det_ne_zero ht₀T htNodes ha hK
      (f := 0) continuousOn_const

/-- **Sharp converse to nonsingular unique solvability.** Unique solvability of the normalized LVIE
holds for every continuous forcing `f` on `[t₀, T]` if and only if
`(loadMatrix t₀ tNodes a K lam).det ≠ 0`. -/
theorem forall_existsUnique_isLVIESolution_one_iff_det_ne_zero {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) (lam : ℝ) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc t₀ T) →
        ∃! x : C(Icc t₀ T, ℝ), IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x) ↔
      (loadMatrix t₀ tNodes a K lam).det ≠ 0 :=
  ⟨fun h ↦ (existsUnique_isLVIESolution_one_zero_iff_det_ne_zero ht₀T htNodes ha hK lam).mp
      (h 0 continuousOn_const),
    fun hdet _ hf ↦ existsUnique_isLVIESolution_one_of_det_ne_zero ht₀T htNodes ha hK hf hdet⟩

/-- **Nonsingular existence and uniqueness for general nonvanishing leading coefficient `a₀`.** -/
theorem existsUnique_isLVIESolution_of_det_ne_zero {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc t₀ T)) (ha₀_ne : ∀ t ∈ Icc t₀ T, a₀ t ≠ 0)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    {lam : ℝ} (hdet : (normalizedLoadMatrix t₀ tNodes a₀ a K lam).det ≠ 0) :
    ∃! x : C(Icc t₀ T, ℝ), IsLVIESolution ht₀T tNodes a₀ a K f lam x := by
  simp_rw [isLVIESolution_iff_div_a0 ht₀T tNodes ha₀_ne a K f lam]
  exact existsUnique_isLVIESolution_one_of_det_ne_zero ht₀T htNodes
    (fun j ↦ continuousOn_div_a0 (ha j) ha₀ ha₀_ne)
    (continuousOn_kernel_div_a0 hK ha₀ ha₀_ne) (continuousOn_div_a0 hf ha₀ ha₀_ne) hdet

/-- **Repaired nonsingular existence and uniqueness for `+ λ` LVIEs (`IsPlusLVIESolution`).**
Because `+ λ ∫ K x` reduces via the resolvent at `-lam`, unique solvability holds under
`(loadMatrix t₀ tNodes a K (-lam)).det ≠ 0`. -/
theorem existsUnique_isPlusLVIESolution_one_of_det_ne_zero {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    {lam : ℝ} (hdet : (loadMatrix t₀ tNodes a K (-lam)).det ≠ 0) :
    ∃! x : C(Icc t₀ T, ℝ), IsPlusLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x := by
  simp_rw [isPlusLVIESolution_iff_isLVIESolution_neg]
  exact existsUnique_isLVIESolution_one_of_det_ne_zero ht₀T htNodes ha hK hf hdet

/-- Sharp `iff` characterization of unique solvability for `IsPlusLVIESolution` across all
continuous forcings `f`. -/
theorem forall_existsUnique_isPlusLVIESolution_one_iff_det_ne_zero {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {k : ℕ} {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) (lam : ℝ) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc t₀ T) →
        ∃! x : C(Icc t₀ T, ℝ), IsPlusLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x) ↔
      (loadMatrix t₀ tNodes a K (-lam)).det ≠ 0 := by
  simp_rw [isPlusLVIESolution_iff_isLVIESolution_neg]
  exact forall_existsUnique_isLVIESolution_one_iff_det_ne_zero ht₀T htNodes ha hK (-lam)

/-- **Small-parameter unique solvability for normalized LVIEs.** If
`(loadMatrix t₀ tNodes a K 0).det ≠ 0`, then there exists `δ > 0` such that for all `|lam| < δ`,
`loadMatrix ... lam` is nonsingular, the load vector is uniquely determined, and the normalized
LVIE has a unique continuous solution given by `reconstructSolution` at `A⁻¹ *ᵥ d`. -/
theorem exists_pos_forall_existsUnique_isLVIESolution_one {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    (hdet0 : (loadMatrix t₀ tNodes a K 0).det ≠ 0) :
    ∃ δ > 0, ∀ lam : ℝ, |lam| < δ →
      (loadMatrix t₀ tNodes a K lam).det ≠ 0 ∧
      (∃! c : Fin k → ℝ, loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam) ∧
      (∃! x : C(Icc t₀ T, ℝ), IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x) ∧
      IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam
        (reconstructSolution ht₀T ha hK hf lam
          ((loadMatrix t₀ tNodes a K lam)⁻¹ *ᵥ loadRHS t₀ tNodes K f lam)) := by
  have hopen : IsOpen {lam : ℝ | (loadMatrix t₀ tNodes a K lam).det ≠ 0} :=
    isOpen_ne.preimage (continuous_det_loadMatrix_lam htNodes ha hK)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hdet0
  refine ⟨δ, hδ_pos, fun lam hlam ↦ ?_⟩
  have hdet : (loadMatrix t₀ tNodes a K lam).det ≠ 0 :=
    hball (by simpa [Metric.mem_ball, Real.dist_0_eq_abs] using hlam)
  exact ⟨hdet, existsUnique_mulVec_of_det_ne_zero hdet (loadRHS t₀ tNodes K f lam),
    existsUnique_isLVIESolution_one_of_det_ne_zero ht₀T htNodes ha hK hf hdet,
    isLVIESolution_one_reconstructSolution_inv ht₀T htNodes ha hK hf hdet⟩

/-- **Small-parameter unique solvability for `+ λ` LVIEs (`IsPlusLVIESolution`).** If
`(loadMatrix t₀ tNodes a K 0).det ≠ 0`, then for sufficiently small `|lam|`, `IsPlusLVIESolution`
has a unique continuous solution reconstructed at `-lam`. -/
theorem exists_pos_forall_existsUnique_isPlusLVIESolution_one {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    (hdet0 : (loadMatrix t₀ tNodes a K 0).det ≠ 0) :
    ∃ δ > 0, ∀ lam : ℝ, |lam| < δ →
      (loadMatrix t₀ tNodes a K (-lam)).det ≠ 0 ∧
      (∃! c : Fin k → ℝ,
        loadMatrix t₀ tNodes a K (-lam) *ᵥ c = loadRHS t₀ tNodes K f (-lam)) ∧
      (∃! x : C(Icc t₀ T, ℝ), IsPlusLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x) ∧
      IsPlusLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam
        (reconstructSolution ht₀T ha hK hf (-lam)
          ((loadMatrix t₀ tNodes a K (-lam))⁻¹ *ᵥ loadRHS t₀ tNodes K f (-lam))) := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_forall_existsUnique_isLVIESolution_one ht₀T htNodes ha hK hf hdet0
  refine ⟨δ, hδ_pos, fun lam hlam ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hδ (-lam) (by simpa only [abs_neg] using hlam)
  simp_rw [isPlusLVIESolution_iff_isLVIESolution_neg]
  exact ⟨h1, h2, h3, h4⟩

/-! ### 3. Singular Rank-Nullity Decomposition and Fredholm Alternative for the Load SLAE -/

/-- Rank-nullity dimension formula for any `k × k` real matrix `A`:
`finrank ℝ (ker A.mulVecLin) = k - A.rank`. -/
theorem finrank_ker_mulVecLin_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k - A.rank := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  change Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
    k - Module.finrank ℝ (LinearMap.range A.mulVecLin)
  omega

/-- A `k × k` real matrix `A` has zero determinant if and only if `A.rank < k`. -/
theorem det_eq_zero_iff_rank_lt {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    A.det = 0 ↔ A.rank < k := by
  constructor
  · intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hle : A.rank ≤ k := A.rank_le_width
    by_contra hnot
    have hrk : A.rank = k := by omega
    have hker0 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by
      rw [finrank_ker_mulVecLin_eq, hrk, Nat.sub_self]
    have hbot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
    exact hv_ne ((Submodule.eq_bot_iff _).mp hbot v (LinearMap.mem_ker.mpr hv0))
  · intro hlt
    by_contra hne
    have hunit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hne)
    have hrk : A.rank = k := by simpa using Matrix.rank_of_isUnit A hunit
    omega

/-- If `A : Matrix (Fin k) (Fin k) ℝ` has rank `r`, then `ker A.mulVecLin` admits a basis of
`k - r` linearly independent vectors in `Fin k → ℝ`. -/
theorem exists_linearIndependent_span_eq_ker_mulVecLin {k r : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (hr : A.rank = r) :
    ∃ v : Fin (k - r) → (Fin k → ℝ),
      LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) = LinearMap.ker A.mulVecLin := by
  let Ksub := LinearMap.ker A.mulVecLin
  have hfin : Module.finrank ℝ Ksub = k - r := by rw [finrank_ker_mulVecLin_eq, hr]
  let b : Module.Basis (Fin (k - r)) ℝ Ksub := Module.finBasisOfFinrankEq ℝ Ksub hfin
  refine ⟨fun j ↦ (b j : Fin k → ℝ), b.linearIndependent.map' Ksub.subtype Ksub.ker_subtype, ?_⟩
  have hrange : Set.range (fun j ↦ (b j : Fin k → ℝ)) = Ksub.subtype '' Set.range b := by
    ext x; simp
  rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- **Finite-dimensional Fredholm alternative for `m × n` real matrices.** The linear system
`A *ᵥ c = d` has a solution `c : Fin n → ℝ` if and only if `dotProduct d y = 0` for every vector
`y : Fin m → ℝ` solving the transpose homogeneous system `Aᵀ *ᵥ y = 0`. -/
theorem exists_mulVec_eq_iff_forall_transpose_ker_dotProduct_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) :
    (∃ c : Fin n → ℝ, A *ᵥ c = d) ↔
      ∀ y : Fin m → ℝ, Aᵀ *ᵥ y = 0 → dotProduct d y = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ y hy
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hy, dotProduct_zero]
  · intro horth
    change d ∈ LinearMap.range A.mulVecLin
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    let y : Fin m → ℝ := fun i ↦ φ (Pi.single i 1)
    have hφ_eq : ∀ u : Fin m → ℝ, φ u = dotProduct u y := fun u ↦ by
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
      simp only [dotProduct, y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsingle : Pi.single i (u i) = u i • (Pi.single i 1 : Fin m → ℝ) := by
        ext j; simp [Pi.single_apply]
      rw [hsingle, map_smul, smul_eq_mul]
    have hy_ker : Aᵀ *ᵥ y = 0 := by
      rw [← dotProduct_eq_zero_iff]
      intro c
      rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, dotProduct_comm, ← hφ_eq]
      exact (Submodule.mem_dualAnnihilator φ).mp hφ (A *ᵥ c) ⟨c, rfl⟩
    rw [hφ_eq d]
    exact horth y hy_ker

/-- If `A` has rank `r` and `d` is orthogonal to `ker Aᵀ`, then the solution set of `A *ᵥ c = d`
is parameterized injectively by `k - r` free real parameters. -/
theorem exists_mulVec_parametric_family {k r : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (hr : A.rank = r)
    (horth : ∀ y : Fin k → ℝ, Aᵀ *ᵥ y = 0 → dotProduct d y = 0) :
    ∃ (c₀ : Fin k → ℝ) (v : Fin (k - r) → Fin k → ℝ),
      LinearIndependent ℝ v ∧
      Function.Injective (fun p : Fin (k - r) → ℝ ↦ c₀ + ∑ j, p j • v j) ∧
      {c : Fin k → ℝ | A *ᵥ c = d} =
        Set.range (fun p : Fin (k - r) → ℝ ↦ c₀ + ∑ j, p j • v j) := by
  obtain ⟨c₀, hc₀⟩ :=
    (exists_mulVec_eq_iff_forall_transpose_ker_dotProduct_eq_zero A d).mpr horth
  let Ksub := LinearMap.ker A.mulVecLin
  have hfin : Module.finrank ℝ Ksub = k - r := by rw [finrank_ker_mulVecLin_eq, hr]
  let b : Module.Basis (Fin (k - r)) ℝ Ksub := Module.finBasisOfFinrankEq ℝ Ksub hfin
  let v : Fin (k - r) → Fin k → ℝ := fun j ↦ (b j : Fin k → ℝ)
  have hv_li : LinearIndependent ℝ v := b.linearIndependent.map' Ksub.subtype Ksub.ker_subtype
  have hv_ker : ∀ j, A *ᵥ v j = 0 := fun j ↦ LinearMap.mem_ker.mp (b j).2
  refine ⟨c₀, v, hv_li, ?_, ?_⟩
  · intro p₁ p₂ hp
    have hsum : ∑ j, p₁ j • v j = ∑ j, p₂ j • v j := add_left_cancel hp
    have hsub : ∑ j, (p₁ j - p₂ j) • v j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv_li (p₁ - p₂) hsub j)
  · ext c
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hc
      have hmem : c - c₀ ∈ Ksub := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hc, hc₀, sub_self]
      let p : Fin (k - r) → ℝ := b.repr ⟨c - c₀, hmem⟩
      refine ⟨p, ?_⟩
      have hrepr : Ksub.subtype (∑ j, p j • b j) = c - c₀ :=
        congrArg Ksub.subtype (b.sum_repr ⟨c - c₀, hmem⟩)
      rw [map_sum] at hrepr
      have hval : ∑ j, p j • v j = c - c₀ := by
        simpa only [map_smul, Submodule.coe_subtype] using hrepr
      rw [hval, add_sub_cancel]
    · rintro ⟨p, rfl⟩
      have hsum_zero : A *ᵥ (∑ j, p j • v j) = 0 := by
        change A.mulVecLin (∑ j, p j • v j) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [map_smul, Matrix.mulVecLin_apply, hv_ker j, smul_zero]
      rw [Matrix.mulVec_add, hc₀, hsum_zero, add_zero]

/-- **Homogeneous load SLAE nullity formula.** The solution space of
`loadMatrix t₀ tNodes a K lam *ᵥ c = 0` has dimension `k - (loadMatrix t₀ tNodes a K lam).rank`. -/
theorem finrank_ker_loadMatrix_eq (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ) (a : Fin k → ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    Module.finrank ℝ (LinearMap.ker (loadMatrix t₀ tNodes a K lam).mulVecLin) =
      k - (loadMatrix t₀ tNodes a K lam).rank :=
  finrank_ker_mulVecLin_eq (loadMatrix t₀ tNodes a K lam)

/-- Singularity characterization `(loadMatrix t₀ tNodes a K lam).det = 0 ↔ rank < k`. -/
theorem det_loadMatrix_eq_zero_iff_rank_lt (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) :
    (loadMatrix t₀ tNodes a K lam).det = 0 ↔ (loadMatrix t₀ tNodes a K lam).rank < k :=
  det_eq_zero_iff_rank_lt (loadMatrix t₀ tNodes a K lam)

/-- Existence of `k - r` linearly independent homogeneous solutions spanning the kernel of
`loadMatrix t₀ tNodes a K lam` when its rank is `r`. -/
theorem exists_linearIndependent_ker_loadMatrix (t₀ : ℝ) {k r : ℕ} (tNodes : Fin k → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (hr : (loadMatrix t₀ tNodes a K lam).rank = r) :
    ∃ v : Fin (k - r) → (Fin k → ℝ),
      LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) =
        LinearMap.ker (loadMatrix t₀ tNodes a K lam).mulVecLin :=
  exists_linearIndependent_span_eq_ker_mulVecLin (loadMatrix t₀ tNodes a K lam) hr

/-- **Fredholm solvability criterion for the inhomogeneous load SLAE.** A load solution `c` exists
if and only if `loadRHS` is orthogonal to every vector in the kernel of `(loadMatrix)ᵀ`. -/
theorem exists_loadSLAE_iff_forall_transpose_ker_dotProduct_eq_zero (t₀ : ℝ) {k : ℕ}
    (tNodes : Fin k → ℝ) (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    (∃ c : Fin k → ℝ, loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam) ↔
      ∀ y : Fin k → ℝ,
        (loadMatrix t₀ tNodes a K lam)ᵀ *ᵥ y = 0 →
          dotProduct (loadRHS t₀ tNodes K f lam) y = 0 :=
  exists_mulVec_eq_iff_forall_transpose_ker_dotProduct_eq_zero
    (loadMatrix t₀ tNodes a K lam) (loadRHS t₀ tNodes K f lam)

/-- **Inhomogeneous load SLAE non-solvability.** If `loadRHS` fails to be orthogonal to the
transpose homogeneous kernel, then the load SLAE has no solutions. -/
theorem not_exists_loadSLAE_of_not_orthogonal (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    (hnot : ¬ ∀ y : Fin k → ℝ,
      (loadMatrix t₀ tNodes a K lam)ᵀ *ᵥ y = 0 →
        dotProduct (loadRHS t₀ tNodes K f lam) y = 0) :
    ¬ ∃ c : Fin k → ℝ, loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam :=
  mt (exists_loadSLAE_iff_forall_transpose_ker_dotProduct_eq_zero t₀ tNodes a K f lam).mp hnot

/-- Explicit witness form of load SLAE non-solvability from a vector `y` with `Aᵀ *ᵥ y = 0` and
`dotProduct d y ≠ 0`. -/
theorem not_exists_loadSLAE_of_exists_transpose_ker (t₀ : ℝ) {k : ℕ} (tNodes : Fin k → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    {y : Fin k → ℝ} (hy : (loadMatrix t₀ tNodes a K lam)ᵀ *ᵥ y = 0)
    (hd : dotProduct (loadRHS t₀ tNodes K f lam) y ≠ 0) :
    ¬ ∃ c : Fin k → ℝ, loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam :=
  not_exists_loadSLAE_of_not_orthogonal t₀ tNodes a K f lam fun h ↦ hd (h y hy)

/-- **Parametric solution family for the rank-`r` inhomogeneous load SLAE.** When
`(loadMatrix t₀ tNodes a K lam).rank = r` and `loadRHS` is orthogonal to `ker (loadMatrix)ᵀ`, the
solution set of `loadMatrix *ᵥ c = loadRHS` is an injective `(k - r)`-parameter affine family. -/
theorem exists_loadSLAE_parametric_family (t₀ : ℝ) {k r : ℕ} (tNodes : Fin k → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    (hr : (loadMatrix t₀ tNodes a K lam).rank = r)
    (horth : ∀ y : Fin k → ℝ,
      (loadMatrix t₀ tNodes a K lam)ᵀ *ᵥ y = 0 →
        dotProduct (loadRHS t₀ tNodes K f lam) y = 0) :
    ∃ (c₀ : Fin k → ℝ) (v : Fin (k - r) → Fin k → ℝ),
      LinearIndependent ℝ v ∧
      Function.Injective (fun p : Fin (k - r) → ℝ ↦ c₀ + ∑ j, p j • v j) ∧
      {c : Fin k → ℝ | loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam} =
        Set.range (fun p : Fin (k - r) → ℝ ↦ c₀ + ∑ j, p j • v j) :=
  exists_mulVec_parametric_family (loadMatrix t₀ tNodes a K lam) (loadRHS t₀ tNodes K f lam)
    hr horth

/-- Singular specialization of `exists_loadSLAE_parametric_family` incorporating
`(loadMatrix t₀ tNodes a K lam).det = 0`, which guarantees `r < k` (`1 ≤ k - r` free parameters). -/
theorem exists_loadSLAE_parametric_family_of_det_eq_zero (t₀ : ℝ) {k r : ℕ} (tNodes : Fin k → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    (hdet : (loadMatrix t₀ tNodes a K lam).det = 0)
    (hr : (loadMatrix t₀ tNodes a K lam).rank = r)
    (horth : ∀ y : Fin k → ℝ,
      (loadMatrix t₀ tNodes a K lam)ᵀ *ᵥ y = 0 →
        dotProduct (loadRHS t₀ tNodes K f lam) y = 0) :
    r < k ∧
    ∃ (c₀ : Fin k → ℝ) (v : Fin (k - r) → Fin k → ℝ),
      LinearIndependent ℝ v ∧
      Function.Injective (fun p : Fin (k - r) → ℝ ↦ c₀ + ∑ j, p j • v j) ∧
      {c : Fin k → ℝ | loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam} =
        Set.range (fun p : Fin (k - r) → ℝ ↦ c₀ + ∑ j, p j • v j) :=
  ⟨hr ▸ (det_loadMatrix_eq_zero_iff_rank_lt t₀ tNodes a K lam).mp hdet,
    exists_loadSLAE_parametric_family t₀ tNodes a K f lam hr horth⟩

/-- Combined singular load-SLAE statement incorporating the literal `(loadMatrix ... 0).det = 0`
hypothesis together with `(loadMatrix ... lam).rank = r`. -/
theorem loadSLAE_singular_of_det_zero_lam_eq_zero (t₀ : ℝ) {k r : ℕ} (tNodes : Fin k → ℝ)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    (hdet0 : (loadMatrix t₀ tNodes a K 0).det = 0)
    (hr : (loadMatrix t₀ tNodes a K lam).rank = r) :
    (loadMatrix t₀ tNodes a K 0).rank < k ∧
    (∃ v : Fin (k - r) → (Fin k → ℝ),
      LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) =
        LinearMap.ker (loadMatrix t₀ tNodes a K lam).mulVecLin) ∧
    ((¬ ∀ y : Fin k → ℝ,
        (loadMatrix t₀ tNodes a K lam)ᵀ *ᵥ y = 0 →
          dotProduct (loadRHS t₀ tNodes K f lam) y = 0) →
      ¬ ∃ c : Fin k → ℝ, loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam) ∧
    ((∀ y : Fin k → ℝ,
        (loadMatrix t₀ tNodes a K lam)ᵀ *ᵥ y = 0 →
          dotProduct (loadRHS t₀ tNodes K f lam) y = 0) →
      ∃ (c₀ : Fin k → ℝ) (v : Fin (k - r) → Fin k → ℝ),
        LinearIndependent ℝ v ∧
        Function.Injective (fun p : Fin (k - r) → ℝ ↦ c₀ + ∑ j, p j • v j) ∧
        {c : Fin k → ℝ | loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam} =
          Set.range (fun p : Fin (k - r) → ℝ ↦ c₀ + ∑ j, p j • v j)) :=
  ⟨(det_loadMatrix_eq_zero_iff_rank_lt t₀ tNodes a K 0).mp hdet0,
    exists_linearIndependent_ker_loadMatrix t₀ tNodes a K lam hr,
    not_exists_loadSLAE_of_not_orthogonal t₀ tNodes a K f lam,
    exists_loadSLAE_parametric_family t₀ tNodes a K f lam hr⟩

/-! ### 4. Homogeneous Solution Subspace and Parametric Families in `C(Set.Icc t₀ T, ℝ)` -/

/-- The ℝ-submodule of `C(Set.Icc t₀ T, ℝ)` consisting of continuous solutions to the homogeneous
normalized LVIE (`a₀ ≡ 1`, `f = 0`). -/
noncomputable def homLVIESubmodule {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    (lam : ℝ) : Submodule ℝ C(Icc t₀ T, ℝ) where
  carrier := {x : C(Icc t₀ T, ℝ) | IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K 0 lam x}
  add_mem' {x y} hx hy := by
    change IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K 0 lam _ at hx hy ⊢
    have hclm := isLVIESolution_iff_loadedVolterraCLM_eq ht₀T tNodes
      (a₀ := fun _ ↦ 1) continuousOn_const ha hK (f := 0) continuousOn_const lam
    have hz : restrictIcc (g := 0) (continuousOn_const : ContinuousOn 0 (Icc t₀ T)) = 0 := by
      ext t; rfl
    rw [hclm, hz] at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isLVIESolution_iff]; intro t; simp [IccExtend_apply]
  smul_mem' α {x} hx := by
    change IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K 0 lam _ at hx ⊢
    have hclm := isLVIESolution_iff_loadedVolterraCLM_eq ht₀T tNodes
      (a₀ := fun _ ↦ 1) continuousOn_const ha hK (f := 0) continuousOn_const lam
    have hz : restrictIcc (g := 0) (continuousOn_const : ContinuousOn 0 (Icc t₀ T)) = 0 := by
      ext t; rfl
    rw [hclm, hz] at hx ⊢
    rw [map_smul, hx, smul_zero]

@[simp, grind =]
theorem mem_homLVIESubmodule_iff {t₀ T : ℝ} {ht₀T : t₀ ≤ T} {k : ℕ} {tNodes : Fin k → ℝ}
    {a : Fin k → ℝ → ℝ} {ha : ∀ j, ContinuousOn (a j) (Icc t₀ T)}
    {K : ℝ → ℝ → ℝ} {hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)}
    {lam : ℝ} {x : C(Icc t₀ T, ℝ)} :
    x ∈ homLVIESubmodule ht₀T tNodes ha hK lam ↔
      IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K 0 lam x := Iff.rfl

/-- **Linear equivalence between continuous homogeneous LVIE solutions and `ker loadMatrix`.**
Node evaluation sends `homLVIESubmodule` isomorphically onto
`LinearMap.ker (loadMatrix t₀ tNodes a K lam).mulVecLin`, with inverse `reconstructSolution`. -/
noncomputable def homLVIEEquivKerLoadMatrix {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) (lam : ℝ) :
    homLVIESubmodule ht₀T tNodes ha hK lam ≃ₗ[ℝ]
      LinearMap.ker (loadMatrix t₀ tNodes a K lam).mulVecLin where
  toFun x := ⟨fun j ↦ x.1 ⟨tNodes j, htNodes j⟩, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hc := loadMatrix_mulVec_of_isLVIESolution_one ht₀T htNodes ha hK
      (f := 0) continuousOn_const x.2
    rwa [loadRHS_zero_fun] at hc⟩
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  invFun c := ⟨reconstructSolution ht₀T ha hK (f := 0) continuousOn_const lam c.1, by
    rw [mem_homLVIESubmodule_iff]
    refine isLVIESolution_one_reconstructSolution_of_mulVec ht₀T htNodes ha hK
      (f := 0) continuousOn_const ?_
    rw [loadRHS_zero_fun]; exact LinearMap.mem_ker.mp c.2⟩
  left_inv x := by
    ext t
    have heq := eq_reconstructSolution_of_isLVIESolution_one ht₀T htNodes ha hK
      (f := 0) continuousOn_const x.2
    exact congrFun (congrArg DFunLike.coe heq.symm) t
  right_inv c := by
    ext j
    exact reconstructSolution_eval_tNodes_of_mulVec ht₀T htNodes ha hK
      (f := 0) continuousOn_const (by rw [loadRHS_zero_fun]; exact LinearMap.mem_ker.mp c.2) j

@[simp, grind =]
theorem homLVIEEquivKerLoadMatrix_apply {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    (lam : ℝ) (x : homLVIESubmodule ht₀T tNodes ha hK lam) (j : Fin k) :
    (homLVIEEquivKerLoadMatrix ht₀T htNodes ha hK lam x : Fin k → ℝ) j =
      x.1 ⟨tNodes j, htNodes j⟩ := rfl

@[simp, grind =]
theorem homLVIEEquivKerLoadMatrix_symm_apply {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    (lam : ℝ) (c : LinearMap.ker (loadMatrix t₀ tNodes a K lam).mulVecLin) :
    ((homLVIEEquivKerLoadMatrix ht₀T htNodes ha hK lam).symm c : C(Icc t₀ T, ℝ)) =
      reconstructSolution ht₀T ha hK (f := 0) continuousOn_const lam c.1 := rfl

/-- **Dimension of the continuous homogeneous LVIE solution space.** -/
theorem finrank_homLVIESubmodule_eq {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) (lam : ℝ) :
    Module.finrank ℝ (homLVIESubmodule ht₀T tNodes ha hK lam) =
      k - (loadMatrix t₀ tNodes a K lam).rank := by
  rw [(homLVIEEquivKerLoadMatrix ht₀T htNodes ha hK lam).finrank_eq, finrank_ker_loadMatrix_eq]

/-- **Exact solvability equivalence between the normalized LVIE and the load SLAE.** -/
theorem exists_isLVIESolution_one_iff_loadSLAE {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) (lam : ℝ) :
    (∃ x : C(Icc t₀ T, ℝ), IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x) ↔
      (∃ c : Fin k → ℝ, loadMatrix t₀ tNodes a K lam *ᵥ c = loadRHS t₀ tNodes K f lam) :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨fun j ↦ x ⟨tNodes j, htNodes j⟩,
      loadMatrix_mulVec_of_isLVIESolution_one ht₀T htNodes ha hK hf hx⟩,
    fun ⟨c, hc⟩ ↦ ⟨reconstructSolution ht₀T ha hK hf lam c,
      isLVIESolution_one_reconstructSolution_of_mulVec ht₀T htNodes ha hK hf hc⟩⟩

/-- Fredholm orthogonality criterion for existence of a continuous solution to the normalized LVIE.
-/
theorem exists_isLVIESolution_one_iff_forall_transpose_ker_dotProduct_eq_zero {t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) {k : ℕ} {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) (lam : ℝ) :
    (∃ x : C(Icc t₀ T, ℝ), IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x) ↔
      ∀ y : Fin k → ℝ,
        (loadMatrix t₀ tNodes a K lam)ᵀ *ᵥ y = 0 →
          dotProduct (loadRHS t₀ tNodes K f lam) y = 0 :=
  (exists_isLVIESolution_one_iff_loadSLAE ht₀T htNodes ha hK hf lam).trans
    (exists_loadSLAE_iff_forall_transpose_ker_dotProduct_eq_zero t₀ tNodes a K f lam)

/-- **LVIE non-solvability when the load SLAE has no solution.** -/
theorem not_exists_isLVIESolution_one_of_not_loadSLAE {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam₀ : ℝ}
    (hnot : ¬ ∃ c : Fin k → ℝ,
      loadMatrix t₀ tNodes a K lam₀ *ᵥ c = loadRHS t₀ tNodes K f lam₀) :
    ¬ ∃ x : C(Icc t₀ T, ℝ), IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam₀ x :=
  mt (exists_isLVIESolution_one_iff_loadSLAE ht₀T htNodes ha hK hf lam₀).mp hnot

/-- **LVIE non-solvability when `loadRHS` is not orthogonal to `ker (loadMatrix)ᵀ`.** -/
theorem not_exists_isLVIESolution_one_of_not_orthogonal {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam₀ : ℝ}
    (hnot : ¬ ∀ y : Fin k → ℝ,
      (loadMatrix t₀ tNodes a K lam₀)ᵀ *ᵥ y = 0 →
        dotProduct (loadRHS t₀ tNodes K f lam₀) y = 0) :
    ¬ ∃ x : C(Icc t₀ T, ℝ), IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam₀ x :=
  not_exists_isLVIESolution_one_of_not_loadSLAE ht₀T htNodes ha hK hf
    (not_exists_loadSLAE_of_not_orthogonal t₀ tNodes a K f lam₀ hnot)

/-- **Rank-`r` continuous parametric family of LVIE solutions.** When
`(loadMatrix t₀ tNodes a K lam₀).rank = r` and the SLAE orthogonality condition holds, the set of
continuous solutions in `C(Set.Icc t₀ T, ℝ)` is an injective `(k - r)`-parameter affine family
spanned over `x₀` by `k - r` linearly independent continuous functions `φ j`. -/
theorem exists_isLVIESolution_one_parametric_family {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k r : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam₀ : ℝ}
    (hr : (loadMatrix t₀ tNodes a K lam₀).rank = r)
    (horth : ∀ y : Fin k → ℝ,
      (loadMatrix t₀ tNodes a K lam₀)ᵀ *ᵥ y = 0 →
        dotProduct (loadRHS t₀ tNodes K f lam₀) y = 0) :
    ∃ (x₀ : C(Icc t₀ T, ℝ)) (φ : Fin (k - r) → C(Icc t₀ T, ℝ)),
      LinearIndependent ℝ φ ∧
      Function.Injective (fun p : Fin (k - r) → ℝ ↦ x₀ + ∑ j, p j • φ j) ∧
      {x : C(Icc t₀ T, ℝ) | IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam₀ x} =
        Set.range (fun p : Fin (k - r) → ℝ ↦ x₀ + ∑ j, p j • φ j) := by
  obtain ⟨c₀, v, hv_li, _, hv_set⟩ :=
    exists_loadSLAE_parametric_family t₀ tNodes a K f lam₀ hr horth
  have hmem_v : ∀ j, v j ∈ LinearMap.ker (loadMatrix t₀ tNodes a K lam₀).mulVecLin := fun j ↦ by
    let fAff : (Fin (k - r) → ℝ) → Fin k → ℝ := fun p ↦ c₀ + ∑ i, p i • v i
    have hc₀ : loadMatrix t₀ tNodes a K lam₀ *ᵥ c₀ = loadRHS t₀ tNodes K f lam₀ := by
      have h0 : fAff 0 ∈ Set.range fAff := Set.mem_range_self 0
      rw [← hv_set, Set.mem_ofPred_eq] at h0; simpa [fAff] using h0
    let pj : Fin (k - r) → ℝ := Pi.single j 1
    have hj : fAff pj ∈ Set.range fAff := Set.mem_range_self pj
    rw [← hv_set, Set.mem_ofPred_eq] at hj
    have hsingle : (∑ i : Fin (k - r), pj i • v i) = v j := by
      rw [Finset.sum_eq_single j]
      · simp [pj]
      · intro i _ hij; simp [pj, Pi.single_eq_of_ne hij]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    change loadMatrix t₀ tNodes a K lam₀ *ᵥ (c₀ + ∑ i, pj i • v i) = _ at hj
    rw [hsingle, Matrix.mulVec_add, hc₀] at hj
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext m; have hm := congrFun hj m; simp only [Pi.add_apply, Pi.zero_apply] at hm ⊢; linarith
  let hz0 : ContinuousOn (0 : ℝ → ℝ) (Icc t₀ T) := continuousOn_const
  let x₀ := reconstructSolution ht₀T ha hK hf lam₀ c₀
  let φ : Fin (k - r) → C(Icc t₀ T, ℝ) := fun j ↦
    reconstructSolution ht₀T ha hK hz0 lam₀ (v j)
  have hφ_eval : ∀ j i, φ j ⟨tNodes i, htNodes i⟩ = v j i := fun j i ↦
    reconstructSolution_eval_tNodes_of_mulVec ht₀T htNodes ha hK hz0
      (by rw [loadRHS_zero_fun]; exact LinearMap.mem_ker.mp (hmem_v j)) i
  have hφ_li : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]
    intro p hp
    have hv_sum : ∑ j, p j • v j = 0 := by
      ext i
      have hi := congrArg (fun g : C(Icc t₀ T, ℝ) ↦ g ⟨tNodes i, htNodes i⟩) hp
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        ContinuousMap.zero_apply, hφ_eval] at hi
      simpa using hi
    exact Fintype.linearIndependent_iff.mp hv_li p hv_sum
  have hrecon_aff : ∀ p : Fin (k - r) → ℝ,
      reconstructSolution ht₀T ha hK hf lam₀ (c₀ + ∑ j, p j • v j) =
        x₀ + ∑ j, p j • φ j := fun p ↦ by
    rw [reconstructSolution_add_zero_fun]; congr 1; ext t
    have hφ_t : ∀ j, φ j t = -∑ x, resolventTransform t₀ K (a x) t.1 lam₀ * v j x := fun j ↦ by
      dsimp only [φ]
      rw [reconstructSolution_apply, resolventTransform_zero_fun, zero_sub]
    rw [reconstructSolution_apply, resolventTransform_zero_fun, zero_sub,
      ContinuousMap.coe_sum, Finset.sum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, ContinuousMap.coe_smul, smul_eq_mul, hφ_t,
      mul_neg, Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  refine ⟨x₀, φ, hφ_li, ?_, ?_⟩
  · intro p₁ p₂ hp
    have hsum : ∑ j, p₁ j • φ j = ∑ j, p₂ j • φ j := add_left_cancel hp
    have hsub : ∑ j, (p₁ j - p₂ j) • φ j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hφ_li (p₁ - p₂) hsub j)
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hx
      have hc_mem : (fun j ↦ x ⟨tNodes j, htNodes j⟩) ∈
          {c : Fin k → ℝ | loadMatrix t₀ tNodes a K lam₀ *ᵥ c = loadRHS t₀ tNodes K f lam₀} :=
        loadMatrix_mulVec_of_isLVIESolution_one ht₀T htNodes ha hK hf hx
      rw [hv_set, Set.mem_range] at hc_mem
      obtain ⟨p, hp⟩ := hc_mem
      exact ⟨p, by
        rw [eq_reconstructSolution_of_isLVIESolution_one ht₀T htNodes ha hK hf hx,
          ← hp, hrecon_aff]⟩
    · rintro ⟨p, rfl⟩
      rw [← hrecon_aff p]
      have hc_mem : c₀ + ∑ j, p j • v j ∈
          {c : Fin k → ℝ | loadMatrix t₀ tNodes a K lam₀ *ᵥ c = loadRHS t₀ tNodes K f lam₀} := by
        rw [hv_set]; exact ⟨p, rfl⟩
      exact isLVIESolution_one_reconstructSolution_of_mulVec ht₀T htNodes ha hK hf hc_mem

/-- Variant of `exists_isLVIESolution_one_parametric_family` phrased directly in terms of load SLAE
solvability `∃ c, loadMatrix *ᵥ c = loadRHS`. -/
theorem exists_isLVIESolution_one_parametric_family_of_loadSLAE {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {k r : ℕ} {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam₀ : ℝ}
    (hr : (loadMatrix t₀ tNodes a K lam₀).rank = r)
    (hsolv : ∃ c : Fin k → ℝ, loadMatrix t₀ tNodes a K lam₀ *ᵥ c = loadRHS t₀ tNodes K f lam₀) :
    ∃ (x₀ : C(Icc t₀ T, ℝ)) (φ : Fin (k - r) → C(Icc t₀ T, ℝ)),
      LinearIndependent ℝ φ ∧
      Function.Injective (fun p : Fin (k - r) → ℝ ↦ x₀ + ∑ j, p j • φ j) ∧
      {x : C(Icc t₀ T, ℝ) | IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam₀ x} =
        Set.range (fun p : Fin (k - r) → ℝ ↦ x₀ + ∑ j, p j • φ j) :=
  exists_isLVIESolution_one_parametric_family ht₀T htNodes ha hK hf hr
    ((exists_loadSLAE_iff_forall_transpose_ker_dotProduct_eq_zero t₀ tNodes a K f lam₀).mp hsolv)

/-- Singular specialization of `exists_isLVIESolution_one_parametric_family` incorporating
`(loadMatrix t₀ tNodes a K lam₀).det = 0`, ensuring `r < k` (`1 ≤ k - r` free parameters). -/
theorem exists_isLVIESolution_one_parametric_family_of_det_eq_zero {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {k r : ℕ} {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam₀ : ℝ}
    (hdet : (loadMatrix t₀ tNodes a K lam₀).det = 0)
    (hr : (loadMatrix t₀ tNodes a K lam₀).rank = r)
    (horth : ∀ y : Fin k → ℝ,
      (loadMatrix t₀ tNodes a K lam₀)ᵀ *ᵥ y = 0 →
        dotProduct (loadRHS t₀ tNodes K f lam₀) y = 0) :
    r < k ∧
    ∃ (x₀ : C(Icc t₀ T, ℝ)) (φ : Fin (k - r) → C(Icc t₀ T, ℝ)),
      LinearIndependent ℝ φ ∧
      Function.Injective (fun p : Fin (k - r) → ℝ ↦ x₀ + ∑ j, p j • φ j) ∧
      {x : C(Icc t₀ T, ℝ) | IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam₀ x} =
        Set.range (fun p : Fin (k - r) → ℝ ↦ x₀ + ∑ j, p j • φ j) :=
  ⟨hr ▸ (det_loadMatrix_eq_zero_iff_rank_lt t₀ tNodes a K lam₀).mp hdet,
    exists_isLVIESolution_one_parametric_family ht₀T htNodes ha hK hf hr horth⟩

/-- **Rank-`r` continuous parametric family for `+ λ` LVIEs (`IsPlusLVIESolution`).** -/
theorem exists_isPlusLVIESolution_one_parametric_family {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k r : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam₀ : ℝ}
    (hr : (loadMatrix t₀ tNodes a K (-lam₀)).rank = r)
    (horth : ∀ y : Fin k → ℝ,
      (loadMatrix t₀ tNodes a K (-lam₀))ᵀ *ᵥ y = 0 →
        dotProduct (loadRHS t₀ tNodes K f (-lam₀)) y = 0) :
    ∃ (x₀ : C(Icc t₀ T, ℝ)) (φ : Fin (k - r) → C(Icc t₀ T, ℝ)),
      LinearIndependent ℝ φ ∧
      Function.Injective (fun p : Fin (k - r) → ℝ ↦ x₀ + ∑ j, p j • φ j) ∧
      {x : C(Icc t₀ T, ℝ) | IsPlusLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam₀ x} =
        Set.range (fun p : Fin (k - r) → ℝ ↦ x₀ + ∑ j, p j • φ j) := by
  simp_rw [isPlusLVIESolution_iff_isLVIESolution_neg]
  exact exists_isLVIESolution_one_parametric_family ht₀T htNodes ha hK hf hr horth

/-- Non-solvability of `IsPlusLVIESolution` when the `-lam₀` load SLAE fails orthogonality. -/
theorem not_exists_isPlusLVIESolution_one_of_not_orthogonal {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    {tNodes : Fin k → ℝ} (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T)) {lam₀ : ℝ}
    (hnot : ¬ ∀ y : Fin k → ℝ,
      (loadMatrix t₀ tNodes a K (-lam₀))ᵀ *ᵥ y = 0 →
        dotProduct (loadRHS t₀ tNodes K f (-lam₀)) y = 0) :
    ¬ ∃ x : C(Icc t₀ T, ℝ), IsPlusLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam₀ x := by
  simp_rw [isPlusLVIESolution_iff_isLVIESolution_neg]
  exact not_exists_isLVIESolution_one_of_not_orthogonal ht₀T htNodes ha hK hf hnot

/-! ### 5. Closed-Form Constant-Kernel Witness and Positive-Resolvent Sign Counterexample -/

/-- Closed-form evaluation of `resolventTransform` for a constant kernel `fun _ _ ↦ c` applied to a
constant function `fun _ ↦ α`:
`resolventTransform t₀ (fun _ _ ↦ c) (fun _ ↦ α) t lam = α * Real.exp (lam * c * (t - t₀))`. -/
theorem resolventTransform_const_kernel_const (t₀ c α t lam : ℝ) :
    resolventTransform t₀ (fun _ _ ↦ c) (fun _ ↦ α) t lam =
      α * Real.exp (lam * c * (t - t₀)) := by
  rw [resolventTransform_apply]
  have hrew : (fun s ↦ resolventKernel (fun _ _ ↦ c) t s lam * α) =
      fun s ↦ α * (lam * c * Real.exp (lam * c * (t - s))) := by
    ext s; rw [resolventKernel_const]; ring
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (lam * c * (t - x)))
        (lam * c * Real.exp (lam * c * (t - s))) s := by
    intro s
    have hd : HasDerivAt (fun x : ℝ ↦ lam * c * (t - x)) (-(lam * c)) s := by
      have hd1 := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (lam * c)
      rwa [show lam * c * (0 - 1) = -(lam * c) by ring] at hd1
    have hexp := hd.exp.neg
    rwa [show -(Real.exp (lam * c * (t - s)) * -(lam * c)) =
      lam * c * Real.exp (lam * c * (t - s)) by ring] at hexp
  have hint : IntervalIntegrable
      (fun s ↦ lam * c * Real.exp (lam * c * (t - s))) volume t₀ t :=
    (by fun_prop : Continuous fun s ↦ lam * c * Real.exp (lam * c * (t - s))).intervalIntegrable
      t₀ t
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint]
  simp only [sub_self, mul_zero, Real.exp_zero]; ring

/-- **Concrete singular rank-`1` LVIE witness on `[0, 1]`.** With interior load nodes
`tNodes = ![1/3, 1/2]`, constant kernel `K ≡ 1`, `lam = 1`, and load weights
`a = ![0, fun _ ↦ -Real.exp (-1/2)]`, the `2 × 2` load matrix has determinant `0` and rank `1`,
admits an injective `1`-parameter continuous solution family for the nonzero compatible forcing
`t ↦ t ^ 2 - 3 * t + 1`, and admits no continuous solutions for `f ≡ 1`. -/
theorem exists_singular_lvie_witness :
    let ht₀T : (0 : ℝ) ≤ 1 := by norm_num
    let tNodes : Fin 2 → ℝ := ![1 / 3, 1 / 2]
    let a : Fin 2 → ℝ → ℝ := ![0, fun _ ↦ -Real.exp (-1 / 2)]
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let fCompat : ℝ → ℝ := fun t ↦ t ^ 2 - 3 * t + 1
    let fIncompat : ℝ → ℝ := fun _ ↦ 1
    (∀ j, tNodes j ∈ Icc (0 : ℝ) 1) ∧
    (loadMatrix 0 tNodes a K 1).det = 0 ∧
    (loadMatrix 0 tNodes a K 1).rank = 1 ∧
    fCompat 0 ≠ 0 ∧
    (∃ (x₀ : C(Icc (0 : ℝ) 1, ℝ)) (φ : Fin 1 → C(Icc (0 : ℝ) 1, ℝ)),
      LinearIndependent ℝ φ ∧
      Function.Injective (fun p : Fin 1 → ℝ ↦ x₀ + ∑ j, p j • φ j) ∧
      {x : C(Icc (0 : ℝ) 1, ℝ) | IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K fCompat 1 x} =
        Set.range (fun p : Fin 1 → ℝ ↦ x₀ + ∑ j, p j • φ j)) ∧
    ¬ ∃ x : C(Icc (0 : ℝ) 1, ℝ), IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K fIncompat 1 x := by
  intro ht₀T tNodes a K fCompat fIncompat
  have ht0 : tNodes 0 = 1 / 3 := rfl
  have ht1 : tNodes 1 = 1 / 2 := rfl
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = fun _ ↦ -Real.exp (-1 / 2) := rfl
  have htNodes : ∀ j, tNodes j ∈ Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> [change tNodes 0 ∈ _; change tNodes 1 ∈ _] <;> [rw [ht0]; rw [ht1]] <;> norm_num
  have ha : ∀ j, ContinuousOn (a j) (Icc (0 : ℝ) 1) := fun j ↦ by
    fin_cases j <;> [change ContinuousOn (a 0) _; change ContinuousOn (a 1) _] <;>
      [rw [ha0]; rw [ha1]] <;> exact continuousOn_const
  have hK : ContinuousOn K.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := continuousOn_const
  have hfCompat : ContinuousOn fCompat (Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fCompat).continuousOn
  have hfIncompat : ContinuousOn fIncompat (Icc (0 : ℝ) 1) := continuousOn_const
  let A := loadMatrix 0 tNodes a K 1
  have hA00 : A 0 0 = 1 := by
    change loadMatrix 0 tNodes a K 1 0 0 = 1; rw [loadMatrix_apply, ha0]; simp
  have hA10 : A 1 0 = 0 := by
    change loadMatrix 0 tNodes a K 1 1 0 = 0; rw [loadMatrix_apply, ha0]; simp
  have hA01 : A 0 1 = -Real.exp (-1 / 6) := by
    change loadMatrix 0 tNodes a K 1 0 1 = -Real.exp (-1 / 6)
    rw [loadMatrix_apply, ha1, ht0]
    simp only [Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_add, K]
    rw [resolventTransform_const_kernel_const, neg_mul, ← Real.exp_add]; ring_nf
  have hA11 : A 1 1 = 0 := by
    change loadMatrix 0 tNodes a K 1 1 1 = 0
    rw [loadMatrix_apply, ha1, ht1]; simp only [↓reduceIte, K]
    rw [resolventTransform_const_kernel_const]
    have hmul : -Real.exp (-1 / 2) * Real.exp (1 * 1 * (1 / 2 - 0)) = -1 := by
      rw [neg_mul, ← Real.exp_add]; norm_num
    linarith
  have hdet : A.det = 0 := by rw [Matrix.det_fin_two, hA00, hA11, hA01, hA10]; ring
  have hrange : LinearMap.range A.mulVecLin = Submodule.span ℝ {![1, 0]} := by
    ext w; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩; refine ⟨c 0 - Real.exp (-1 / 6) * c 1, ?_⟩; ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]
    · rintro ⟨α, rfl⟩; refine ⟨![α, 0], ?_⟩; ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]
  have hrk : A.rank = 1 := by
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) = 1
    rw [hrange, finrank_span_singleton]; intro h0; have h00 := congrFun h0 0; norm_num at h00
  let ulin : C(Icc (0 : ℝ) 1, ℝ) := restrictIcc (g := fun s : ℝ ↦ 1 - 2 * s) (by fun_prop)
  have hu_sol : ∀ t : Icc (0 : ℝ) 1,
      ulin t - 1 * (∫ s in (0 : ℝ)..t.1, K t.1 s * IccExtend ht₀T ulin s) = fCompat t.1 := by
    intro t
    have hsub : Set.uIcc (0 : ℝ) t.1 ⊆ Icc (0 : ℝ) 1 :=
      Set.uIcc_of_le t.2.1 ▸ Set.Icc_subset_Icc_right t.2.2
    have hcongr : (∫ s in (0 : ℝ)..t.1, K t.1 s * IccExtend ht₀T ulin s) =
        ∫ s in (0 : ℝ)..t.1, (1 - 2 * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [iccExtend_restrictIcc ht₀T _ (hsub hs)]; simp [K]
    have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * s) s := fun s ↦ by
      have hd := (hasDerivAt_id' s).sub (hasDerivAt_pow 2 s)
      rwa [show (1 : ℝ) - (2 : ℕ) * s ^ (2 - 1) = 1 - 2 * s by ring] at hd
    have hint : (∫ s in (0 : ℝ)..t.1, (1 - 2 * s)) = t.1 - t.1 ^ 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        ((by fun_prop : Continuous fun s : ℝ ↦ 1 - 2 * s).intervalIntegrable 0 t.1)]; ring
    rw [restrictIcc_apply, hcongr, hint]; dsimp [fCompat]; ring
  have htrCompat : ∀ t : Icc (0 : ℝ) 1, resolventTransform 0 K fCompat t.1 1 = 1 - 2 * t.1 :=
    fun t ↦ (((sub_lam_integral_eq_iff_resolventTransform ht₀T hK hfCompat 1 ulin).mp
      hu_sol) t).symm
  have horthCompat : ∀ y : Fin 2 → ℝ,
      Aᵀ *ᵥ y = 0 → dotProduct (loadRHS 0 tNodes K fCompat 1) y = 0 := by
    intro y hy
    have hy0 : y 0 = 0 := by
      have h0 := congrFun hy 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        hA00, hA10, Pi.zero_apply] at h0; linarith
    have hd1 : loadRHS 0 tNodes K fCompat 1 1 = 0 := by
      rw [loadRHS_apply, ht1]
      have hhalf := htrCompat ⟨1 / 2, by norm_num⟩
      change resolventTransform 0 K fCompat (1 / 2) 1 = 1 - 2 * (1 / 2) at hhalf; linarith
    simp [dotProduct, Fin.sum_univ_two, hy0, hd1]
  have hfam := exists_isLVIESolution_one_parametric_family ht₀T htNodes ha hK hfCompat
    hrk horthCompat
  have hnoIncompat : ¬ ∃ x : C(Icc (0 : ℝ) 1, ℝ),
      IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K fIncompat 1 x := by
    refine not_exists_isLVIESolution_one_of_not_loadSLAE ht₀T htNodes ha hK hfIncompat ?_
    refine not_exists_loadSLAE_of_exists_transpose_ker 0 tNodes a K fIncompat 1 (y := ![0, 1]) ?_ ?_
    · ext i; fin_cases i
      · change (Aᵀ *ᵥ ![0, 1]) 0 = 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10]
      · change (Aᵀ *ᵥ ![0, 1]) 1 = 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA11]
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, mul_zero,
        Matrix.cons_val_one, mul_one, zero_add, loadRHS_apply, ht1, fIncompat, K]
      rw [resolventTransform_const_kernel_const]; positivity
  exact ⟨htNodes, hdet, hrk, by norm_num [fCompat], hfam, hnoIncompat⟩

/-- **Standing-assumption-compliant counterexample to the positive-resolvent criterion for `+ λ`
LVIEs (`IsPlusLVIESolution`).** On `[0, 1]` with interior nodes `tNodes = ![1/3, 1/2]`
(`0 < 1/3 < 1/2 < 1`), leading coefficient `a₀ ≡ 1`, continuous weights
`a = ![0, fun _ ↦ -Real.exp (1/2)]`, continuous kernel `K ≡ 1`, continuous forcing `f ≡ 1`, and
`lam = 1`, the positive-sign load matrix `loadMatrix 0 tNodes a K 1` has nonzero determinant
`1 - Real.exp 1 ≠ 0`, yet `IsPlusLVIESolution` has **no** solution in `C(Set.Icc 0 1, ℝ)`. -/
theorem erratum_plusLVIE_positive_resolvent_counterexample :
    let ht₀T : (0 : ℝ) ≤ 1 := by norm_num
    let tNodes : Fin 2 → ℝ := ![1 / 3, 1 / 2]
    let a : Fin 2 → ℝ → ℝ := ![0, fun _ ↦ -Real.exp (1 / 2)]
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let f : ℝ → ℝ := fun _ ↦ 1
    (0 < tNodes 0 ∧ tNodes 0 < tNodes 1 ∧ tNodes 1 < 1) ∧
    (loadMatrix 0 tNodes a K 1).det ≠ 0 ∧
    ¬ ∃ x : C(Icc (0 : ℝ) 1, ℝ), IsPlusLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f 1 x := by
  intro ht₀T tNodes a K f
  have ht0 : tNodes 0 = 1 / 3 := rfl
  have ht1 : tNodes 1 = 1 / 2 := rfl
  have ha0 : a 0 = 0 := rfl
  have ha1 : a 1 = fun _ ↦ -Real.exp (1 / 2) := rfl
  have hord : 0 < tNodes 0 ∧ tNodes 0 < tNodes 1 ∧ tNodes 1 < 1 := by rw [ht0, ht1]; norm_num
  have htNodes : ∀ j, tNodes j ∈ Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> [change tNodes 0 ∈ _; change tNodes 1 ∈ _] <;> [rw [ht0]; rw [ht1]] <;> norm_num
  have ha : ∀ j, ContinuousOn (a j) (Icc (0 : ℝ) 1) := fun j ↦ by
    fin_cases j <;> [change ContinuousOn (a 0) _; change ContinuousOn (a 1) _] <;>
      [rw [ha0]; rw [ha1]] <;> exact continuousOn_const
  have hK : ContinuousOn K.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := continuousOn_const
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) := continuousOn_const
  have hdet_pos : (loadMatrix 0 tNodes a K 1).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have h00 : loadMatrix 0 tNodes a K 1 0 0 = 1 := by rw [loadMatrix_apply, ha0]; simp
    have h10 : loadMatrix 0 tNodes a K 1 1 0 = 0 := by rw [loadMatrix_apply, ha0]; simp
    have h11 : loadMatrix 0 tNodes a K 1 1 1 = 1 - Real.exp 1 := by
      rw [loadMatrix_apply, ha1, ht1]; simp only [↓reduceIte, K]
      rw [resolventTransform_const_kernel_const]
      have hexp : -Real.exp (1 / 2) * Real.exp (1 * 1 * (1 / 2 - 0)) = -Real.exp 1 := by
        rw [neg_mul, ← Real.exp_add]; ring_nf
      linarith
    rw [h00, h11, h10, mul_zero, sub_zero, one_mul]
    linarith [Real.one_lt_exp_iff.mpr (zero_lt_one : (0 : ℝ) < 1)]
  have hnosol : ¬ ∃ x : C(Icc (0 : ℝ) 1, ℝ),
      IsPlusLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f 1 x := by
    refine not_exists_isPlusLVIESolution_one_of_not_orthogonal ht₀T htNodes ha hK hf ?_
    intro horth
    let Aneg := loadMatrix 0 tNodes a K (-1)
    have hAneg10 : Aneg 1 0 = 0 := by
      change loadMatrix 0 tNodes a K (-1) 1 0 = 0; rw [loadMatrix_apply, ha0]; simp
    have hAneg11 : Aneg 1 1 = 0 := by
      change loadMatrix 0 tNodes a K (-1) 1 1 = 0
      rw [loadMatrix_apply, ha1, ht1]; simp only [↓reduceIte, K]
      rw [resolventTransform_const_kernel_const]
      have hexp : -Real.exp (1 / 2) * Real.exp (-1 * 1 * (1 / 2 - 0)) = -1 := by
        rw [neg_mul, ← Real.exp_add]; norm_num
      linarith
    have hy : Anegᵀ *ᵥ ![0, 1] = 0 := by
      ext i; fin_cases i
      · change (Anegᵀ *ᵥ ![0, 1]) 0 = 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hAneg10]
      · change (Anegᵀ *ᵥ ![0, 1]) 1 = 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hAneg11]
    have hd := horth ![0, 1] hy
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, mul_zero,
      Matrix.cons_val_one, mul_one, zero_add, loadRHS_apply, ht1, f, K] at hd
    rw [resolventTransform_const_kernel_const] at hd
    have hpos : 0 < 1 * Real.exp (-1 * 1 * (1 / 2 - 0)) := by positivity
    linarith
  exact ⟨hord, hdet_pos, hnosol⟩

end Papers.arxiv_2503_21452
