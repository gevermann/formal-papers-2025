module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh, "A
   Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of
   Polynomial Optimization", arXiv:2512.06359 (v1), https://arxiv.org/abs/2512.06359, DOI:
   https://doi.org/10.1007/s10107-026-02395-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06359.Defs
public import Papers.arxiv_2512_06359.FacialStructure
public import Papers.arxiv_2512_06359.DualRecoveryAndProjection
public import PaperLib.Optimization.VariationalAnalysis.ConvexPartlySmooth
public import PaperLib.Optimization.Conic.FixedRankManifold
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Facial Partial Smoothness and Finite-Step Rank Identification

This module formalizes Section 3.4 (`\label{subsec-rank-identification}`, `main.tex:1398-1525`)
of `arXiv:2512.06359v1` inside `namespace Papers.arxiv_2512_06359` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Composite convex subproblem `(CVX)` and facial fixed-rank manifold (`\eqref{eq-CVX-short}`,
   `\eqref{eq:Psi}`, `\eqref{eq:M2}`, `main.tex:1400-1445`)**:
   `facialPsdIndicator`, `cvxCompositeObj`, `facialFixedRankPsdSet`, optimality equivalence
   `isMinOn_cvxCompositeObj_univ_iff`, affine-span-direction partial smoothness bridge
   `isPartlySmoothAt_iff_affineSpan_direction`, and Lewis's positive semidefinite partial
   smoothness `isPartlySmoothAt_psdCone_fixedRank`.
2. **Partial smoothness of the facial indicator `Ψ` (Lemma 1 `\label{lem:partly-smooth-face-psd}`,
   `main.tex:1440-1499`)**:
   kernel-basis geometric transport identities `facialLiftMap_image_fixedRankPsdSet`,
   `isEmbeddedSubmanifold_facialFixedRankPsdSet`,
   `submanifoldTangentSubspace_facialFixedRankPsdSet`,
   `orthogonal_submanifoldTangentSubspace_facialFixedRankPsdSet`,
   `erealSubdifferential_facialPsdIndicator_eq_theta`,
   `erealSubdifferential_facialPsdIndicator_eq_preimage`, and
   `image_adjoint_erealSubdifferential_facialPsdIndicator`, culminating in
   `lem_partly_smooth_face_psd` and
   `direction_affineSpan_erealSubdifferential_facialPsdIndicator`.
3. **Composite subdifferential sum rule and relative-interior pullback**:
   `erealSubdifferential_cvxCompositeObj`,
   `zero_mem_intrinsicInterior_erealSubdifferential_cvxCompositeObj_iff`, and
   `mem_intrinsicInterior_normalCone_facial_iff`.
4. **Convergence and finite-step rank identification (Theorem 3 `\label{thm:identify}`,
   `main.tex:1503-1524`)**:
   `thm_identify_part1`, `thm_identify_part2`, `thm_identify`, and the augmented Lagrangian
   subproblem specialization `thm_identify_almSubObj`.
5. **Index-shift counterexample and intended-domain rank-drop witness on `Fin 3`**:
   `thm_identify_index_shift_counterexample` and `thm_identify_fin3_rank_drop_witness`.

## Formalization notes

In Theorem 3 (`\label{thm:identify}`, `main.tex:1510-1522`), for a subsequence
`\{\widehat{X}^{i_t}\}_t` converging to an optimal solution `X^*` of `\eqref{eq-CVX-short}`,
part `(i)` writes `X^{i_t} \to X^*` (matching the same-index pairing
`\widehat{X}^{i+1} \mapsto X^{i+1}` in Algorithm 1 `\label{alg1}`, lines 6--7), whereas part
`(ii)` writes `\mathrm{rank}(X^{i_t+1}) = \mathrm{rank}(X^*)` (matching the shifted indexing in
`\eqref{CVX-stop}`, `main.tex:1380`). Both conclusions hold for the projected-gradient iterate
obtained from `\widehat{X}^{i_t}`, formalized in `thm_identify` and `thm_identify_almSubObj`;
`thm_identify_index_shift_counterexample` exhibits a nondegenerate `Fin 3` `almSubObj` instance
satisfying `A R^i = 0`, `\eqref{LR-stop}`, and `\eqref{CVX-stop}` at every step on which `(i)` for
`X^{i_t}` and `(ii)` for `X^{i_t+1}` cannot hold simultaneously under a single sequence indexing.
-/

public section

namespace Papers.arxiv_2512_06359

open Filter Function Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix NNReal Pointwise

/-! ### 1. Composite Objective, Facial Indicator, and Facial Fixed-Rank Manifold -/

/-- Extended-real indicator $\Psi(X) = \delta_{\mathcal{F} \cap \mathbb{S}_+^\iota}(X)$ of the
exposed face `(facialSubspace A) ∩ (ProperCone.psdCone ι)`. -/
noncomputable def facialPsdIndicator {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    Matrix.SymmFrobenius ι → EReal :=
  Optimization.erealIndicator ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))

/-- Unapplied definitional formula for `facialPsdIndicator`. -/
theorem facialPsdIndicator_def {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    facialPsdIndicator A =
      Optimization.erealIndicator
        ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) := by
  dsimp [facialPsdIndicator]

/-- Pointwise definitional formula for `facialPsdIndicator`. -/
theorem facialPsdIndicator_apply {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ)
    (X : Matrix.SymmFrobenius ι) :
    facialPsdIndicator A X =
      Optimization.erealIndicator ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
        X := by
  dsimp [facialPsdIndicator]

/-- On `(facialSubspace A) ∩ (ProperCone.psdCone ι)`, `facialPsdIndicator A` evaluates to `0`. -/
@[simp] theorem facialPsdIndicator_of_mem {m ι : Type*} [Fintype ι] {A : Matrix m ι ℝ}
    {X : Matrix.SymmFrobenius ι}
    (hX : X ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) :
    facialPsdIndicator A X = 0 :=
  Optimization.erealIndicator_of_mem hX

/-- Outside `(facialSubspace A) ∩ (ProperCone.psdCone ι)`, `facialPsdIndicator A` evaluates to
`⊤`. -/
@[simp] theorem facialPsdIndicator_of_notMem {m ι : Type*} [Fintype ι] {A : Matrix m ι ℝ}
    {X : Matrix.SymmFrobenius ι}
    (hX : X ∉ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) :
    facialPsdIndicator A X = ⊤ :=
  Optimization.erealIndicator_of_notMem hX

/-- `facialPsdIndicator A X` is never `⊥`. -/
@[simp] theorem facialPsdIndicator_ne_bot {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ)
    (X : Matrix.SymmFrobenius ι) : facialPsdIndicator A X ≠ ⊥ :=
  Optimization.erealIndicator_ne_bot _ X

/-- Epigraph convexity of `facialPsdIndicator A`. -/
theorem convex_epigraph_facialPsdIndicator {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    Convex ℝ {p : Matrix.SymmFrobenius ι × ℝ | facialPsdIndicator A p.1 ≤ (p.2 : EReal)} :=
  Optimization.convex_epigraph_erealIndicator
    ((facialSubspace A).convex.inter (ProperCone.psdCone ι).convex)

/-- Subdifferential of `facialPsdIndicator A` equals the normal cone to
`(facialSubspace A) ∩ (ProperCone.psdCone ι)`. -/
theorem erealSubdifferential_facialPsdIndicator {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ)
    (X : Matrix.SymmFrobenius ι) :
    Optimization.erealSubdifferential (facialPsdIndicator A) X =
      Optimization.normalCone ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) X :=
  Optimization.erealSubdifferential_erealIndicator_eq_normalCone _ X

/-- Extended-real composite convex subproblem objective $F(X) = \phi(X) + \Psi(X)$. -/
noncomputable def cvxCompositeObj {m ι : Type*} [Fintype ι]
    (φ : Matrix.SymmFrobenius ι → ℝ) (A : Matrix m ι ℝ) (X : Matrix.SymmFrobenius ι) : EReal :=
  (φ X : EReal) + facialPsdIndicator A X

/-- Unapplied definitional formula for `cvxCompositeObj`. -/
theorem cvxCompositeObj_def {m ι : Type*} [Fintype ι]
    (φ : Matrix.SymmFrobenius ι → ℝ) (A : Matrix m ι ℝ) :
    cvxCompositeObj φ A = fun X ↦ (φ X : EReal) + facialPsdIndicator A X := by
  ext X; dsimp [cvxCompositeObj]

/-- Pointwise evaluation formula for `cvxCompositeObj`. -/
@[simp] theorem cvxCompositeObj_apply {m ι : Type*} [Fintype ι]
    (φ : Matrix.SymmFrobenius ι → ℝ) (A : Matrix m ι ℝ) (X : Matrix.SymmFrobenius ι) :
    cvxCompositeObj φ A X = (φ X : EReal) + facialPsdIndicator A X := by
  dsimp [cvxCompositeObj]

/-- On `(facialSubspace A) ∩ (ProperCone.psdCone ι)`, `cvxCompositeObj φ A X` equals `(φ X)`. -/
theorem cvxCompositeObj_of_mem {m ι : Type*} [Fintype ι]
    (φ : Matrix.SymmFrobenius ι → ℝ) {A : Matrix m ι ℝ} {X : Matrix.SymmFrobenius ι}
    (hX : X ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) :
    cvxCompositeObj φ A X = (φ X : EReal) := by simp [hX]

/-- Outside `(facialSubspace A) ∩ (ProperCone.psdCone ι)`, `cvxCompositeObj φ A X` equals `⊤`. -/
theorem cvxCompositeObj_of_notMem {m ι : Type*} [Fintype ι]
    (φ : Matrix.SymmFrobenius ι → ℝ) {A : Matrix m ι ℝ} {X : Matrix.SymmFrobenius ι}
    (hX : X ∉ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) :
    cvxCompositeObj φ A X = ⊤ := by
  rw [cvxCompositeObj_apply, facialPsdIndicator_of_notMem hX, EReal.coe_add_top]

/-- Global optimality of `XStar` for `cvxCompositeObj φ A` on `Set.univ` is equivalent to
feasibility `XStar ∈ (facialSubspace A) ∩ (ProperCone.psdCone ι)` together with constrained
optimality of `XStar` for `φ` on `(facialSubspace A) ∩ (ProperCone.psdCone ι)`. -/
theorem isMinOn_cvxCompositeObj_univ_iff {m ι : Type*} [Fintype ι]
    (φ : Matrix.SymmFrobenius ι → ℝ) (A : Matrix m ι ℝ) (XStar : Matrix.SymmFrobenius ι) :
    IsMinOn (cvxCompositeObj φ A) Set.univ XStar ↔
      XStar ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _) ∧
        IsMinOn φ ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) XStar := by
  let Ω := (facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩ (ProperCone.psdCone ι : Set _)
  have h0 : (0 : Matrix.SymmFrobenius ι) ∈ Ω :=
    ⟨(facialSubspace A).zero_mem, (ProperCone.psdCone ι).zero_mem⟩
  refine ⟨fun hmin ↦ ?_, fun ⟨hXStar, hmin⟩ Y _ ↦ ?_⟩
  · have hXStar : XStar ∈ Ω := by
      by_contra hnot
      have hle : cvxCompositeObj φ A XStar ≤ cvxCompositeObj φ A 0 := hmin (mem_univ 0)
      rw [cvxCompositeObj_of_notMem φ hnot, cvxCompositeObj_of_mem φ h0] at hle
      exact not_lt_of_ge hle (EReal.coe_lt_top (φ 0))
    refine ⟨hXStar, fun Y hY ↦ ?_⟩
    have hle : cvxCompositeObj φ A XStar ≤ cvxCompositeObj φ A Y := hmin (mem_univ Y)
    rw [cvxCompositeObj_of_mem φ hXStar, cvxCompositeObj_of_mem φ hY] at hle
    exact EReal.coe_le_coe_iff.mp hle
  · by_cases hY : Y ∈ Ω
    · change cvxCompositeObj φ A XStar ≤ cvxCompositeObj φ A Y
      rw [cvxCompositeObj_of_mem φ hXStar, cvxCompositeObj_of_mem φ hY]
      exact EReal.coe_le_coe_iff.mpr (hmin hY)
    · change cvxCompositeObj φ A XStar ≤ cvxCompositeObj φ A Y
      rw [cvxCompositeObj_of_notMem φ hY]; exact le_top

/-- Facial fixed-rank positive semidefinite manifold
$\mathcal{M}_+^{\mathcal{F}}(r) = \{Y \in \mathcal{F} \cap \mathbb{S}_+^\iota \mid
\mathrm{rank}(Y) = r\}$. -/
def facialFixedRankPsdSet {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) (r : ℕ) :
    Set (Matrix.SymmFrobenius ι) :=
  {Y ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _) | Y.toMatrix.rank = r}

/-- Definitional formula for `facialFixedRankPsdSet`. -/
theorem facialFixedRankPsdSet_def {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) (r : ℕ) :
    facialFixedRankPsdSet A r =
      {Y ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _) |
        Y.toMatrix.rank = r} := by
  dsimp [facialFixedRankPsdSet]

/-- Membership characterization for `facialFixedRankPsdSet A r`. -/
@[simp] theorem mem_facialFixedRankPsdSet_iff {m ι : Type*} [Fintype ι]
    {A : Matrix m ι ℝ} {r : ℕ} {Y : Matrix.SymmFrobenius ι} :
    Y ∈ facialFixedRankPsdSet A r ↔
      Y ∈ facialSubspace A ∧ Y ∈ ProperCone.psdCone ι ∧ Y.toMatrix.rank = r := by
  simp [facialFixedRankPsdSet, and_assoc]

/-- Equivalence between `facialFixedRankPsdSet A r` and `(facialSubspace A) ∩ fixedRankPsdSet`. -/
theorem facialFixedRankPsdSet_eq_inter_fixedRankPsdSet {m ι : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) (r : ℕ) :
    facialFixedRankPsdSet A r = (facialSubspace A : Set _) ∩ ProperCone.fixedRankPsdSet ι r := by
  ext Y; simp [ProperCone.mem_fixedRankPsdSet_iff]

/-- Inclusion of `facialFixedRankPsdSet A r` into `(facialSubspace A) ∩ (ProperCone.psdCone ι)`.
-/
theorem facialFixedRankPsdSet_subset_facial_inter_psdCone {m ι : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) (r : ℕ) :
    facialFixedRankPsdSet A r ⊆ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _) :=
  fun _ hY ↦ ⟨hY.1.1, hY.1.2⟩

/-- On `facialFixedRankPsdSet A r`, `facialPsdIndicator A` vanishes identically. -/
theorem facialPsdIndicator_eq_zero_on_facialFixedRankPsdSet {m ι : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) (r : ℕ) {Y : Matrix.SymmFrobenius ι} (hY : Y ∈ facialFixedRankPsdSet A r) :
    facialPsdIndicator A Y = 0 :=
  facialPsdIndicator_of_mem (facialFixedRankPsdSet_subset_facial_inter_psdCone A r hY)

/-- Equivalence of `Optimization.IsPartlySmoothAt` with the affine-span-direction formulation in
which `(affineSpan ℝ (erealSubdifferential Ψ XStar)).direction` equals the normal space to `M` at
`XStar`. -/
theorem isPartlySmoothAt_iff_affineSpan_direction {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Ψ : H → EReal) (M : Set H) (XStar : H) :
    Optimization.IsPartlySmoothAt Ψ M XStar ↔
      XStar ∈ M ∧
        Convex ℝ {p : H × ℝ | Ψ p.1 ≤ (p.2 : EReal)} ∧
        (Optimization.erealSubdifferential Ψ XStar).Nonempty ∧
        (∃ (O : Set H) (d : ℕ) (g : H → ℝ),
          IsOpen O ∧ XStar ∈ O ∧
          Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, H) (2 : ℕ∞ω) d (M ∩ O) ∧
          ContDiffOn ℝ 2 g O ∧ ∀ x ∈ M ∩ O, Ψ x = (g x : EReal)) ∧
        (affineSpan ℝ (Optimization.erealSubdifferential Ψ XStar)).direction =
          Submodule.orthogonal (E := H) (Manifold.submanifoldTangentSubspace 𝓘(ℝ, H) M XStar) ∧
        Optimization.IsSetContinuousWithinAt (Optimization.erealSubdifferential Ψ) M XStar := by
  rw [Optimization.isPartlySmoothAt_iff, Optimization.direction_affineSpan_eq_vectorSpan]

/-- Partial smoothness of the positive semidefinite cone indicator at any
`XStar ∈ ProperCone.psdCone ι` relative to `ProperCone.fixedRankPsdSet ι XStar.toMatrix.rank`. -/
theorem isPartlySmoothAt_psdCone_fixedRank {ι : Type*} [Fintype ι]
    {XStar : Matrix.SymmFrobenius ι} (hXStar : XStar ∈ ProperCone.psdCone ι) :
    Optimization.IsPartlySmoothAt
      (Optimization.erealIndicator (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)))
      (ProperCone.fixedRankPsdSet ι XStar.toMatrix.rank) XStar :=
  ProperCone.isPartlySmoothAt_erealIndicator_psdCone hXStar

/-! ### 2. Facial Partial Smoothness and Kernel-Basis Geometric Transport -/

/-- Under `IsKernelBasisMatrix A U`, `facialLiftMap U` maps `ProperCone.fixedRankPsdSet k r` onto
`facialFixedRankPsdSet A r`. -/
theorem facialLiftMap_image_fixedRankPsdSet {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U) (r : ℕ) :
    facialLiftMap U '' ProperCone.fixedRankPsdSet k r = facialFixedRankPsdSet A r := by
  ext Y; refine ⟨?_, ?_⟩
  · rintro ⟨Θ, hΘ, rfl⟩
    obtain ⟨hΘ_psd, hΘ_rk⟩ := ProperCone.mem_fixedRankPsdSet_iff.mp hΘ
    have hmem : facialLiftMap U Θ ∈
        (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _) := by
      rw [← image_facialLiftMap_psdCone hU]; exact mem_image_of_mem (facialLiftMap U) hΘ_psd
    exact mem_facialFixedRankPsdSet_iff.mpr
      ⟨hmem.1, hmem.2, (rank_toMatrix_facialLiftMap hU Θ).trans hΘ_rk⟩
  · intro hY
    obtain ⟨hYF, hYP, hY_rk⟩ := mem_facialFixedRankPsdSet_iff.mp hY
    have hmem : Y ∈ facialLiftMap U '' (ProperCone.psdCone k : Set _) := by
      rw [image_facialLiftMap_psdCone hU]; exact ⟨hYF, hYP⟩
    rcases hmem with ⟨Θ, hΘ_psd, rfl⟩
    refine ⟨Θ, ProperCone.mem_fixedRankPsdSet_iff.mpr ⟨hΘ_psd, ?_⟩, rfl⟩
    rwa [← rank_toMatrix_facialLiftMap hU Θ]

/-- Given `IsKernelBasisMatrix A U` and `r ≤ Fintype.card k`, `facialFixedRankPsdSet A r` is a
smooth (`⊤ : ℕ∞ω`) embedded submanifold of `Matrix.SymmFrobenius ι` of dimension
`r * (r + 1) / 2 + r * (Fintype.card k - r)`. -/
theorem isEmbeddedSubmanifold_facialFixedRankPsdSet {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    {r : ℕ} (hr : r ≤ Fintype.card k) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix.SymmFrobenius ι) ⊤
      (r * (r + 1) / 2 + r * (Fintype.card k - r)) (facialFixedRankPsdSet A r) := by
  rw [← facialLiftMap_image_fixedRankPsdSet hU r]
  exact Optimization.isEmbeddedSubmanifold_image_linearMap (facialLiftMap U)
    (facialLiftMap_injective hU) (ProperCone.isEmbeddedSubmanifold_fixedRankPsdSet k hr)

/-- Tangent subspace pushforward: under `IsKernelBasisMatrix A U` and
`ΘStar ∈ ProperCone.psdCone k`, the tangent subspace of
`facialFixedRankPsdSet A (facialLiftMap U ΘStar).toMatrix.rank` at `facialLiftMap U ΘStar` is the
image under `facialLiftMap U` of the tangent subspace of
`ProperCone.fixedRankPsdSet k ΘStar.toMatrix.rank` at `ΘStar`. -/
theorem submanifoldTangentSubspace_facialFixedRankPsdSet {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    {ΘStar : Matrix.SymmFrobenius k} (hΘStar : ΘStar ∈ ProperCone.psdCone k) :
    Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius ι)
        (facialFixedRankPsdSet A (facialLiftMap U ΘStar).toMatrix.rank)
        (facialLiftMap U ΘStar) =
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius k)
        (ProperCone.fixedRankPsdSet k ΘStar.toMatrix.rank) ΘStar).map (facialLiftMap U) := by
  let r := ΘStar.toMatrix.rank
  have hr_eq : (facialLiftMap U ΘStar).toMatrix.rank = r := rank_toMatrix_facialLiftMap hU ΘStar
  have hr_le : r ≤ Fintype.card k := Matrix.rank_le_card_width ΘStar.toMatrix
  have hman : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix.SymmFrobenius k) (2 : ℕ∞ω)
      (r * (r + 1) / 2 + r * (Fintype.card k - r))
      (ProperCone.fixedRankPsdSet k r ∩ Set.univ) := by
    rw [inter_univ]
    exact Manifold.isEmbeddedSubmanifold_mono_regularity le_top
      (ProperCone.isEmbeddedSubmanifold_fixedRankPsdSet k hr_le)
  have hθ_mem : ΘStar ∈ ProperCone.fixedRankPsdSet k r ∩ Set.univ :=
    ⟨ProperCone.mem_fixedRankPsdSet_iff.mpr ⟨hΘStar, rfl⟩, mem_univ ΘStar⟩
  rw [hr_eq, ← facialLiftMap_image_fixedRankPsdSet hU r]
  exact Optimization.submanifoldTangentSubspace_image_linearMap (facialLiftMap U)
    (facialLiftMap_injective hU) isOpen_univ hman hθ_mem

/-- Normal space characterization for `facialFixedRankPsdSet A` at `XStar = facialLiftMap U ΘStar`
(`ΘStar ∈ ProperCone.psdCone k`): `S` belongs to the orthogonal complement of the tangent subspace
if and only if `LinearMap.adjoint (facialLiftMap U) S` lies in the normal space of
`ProperCone.fixedRankPsdSet k ΘStar.toMatrix.rank` at `ΘStar`, equivalently
`(U * S.toMatrix * Uᵀ) * ΘStar.toMatrix = 0`. -/
theorem orthogonal_submanifoldTangentSubspace_facialFixedRankPsdSet {m k ι : Type*}
    [Fintype k] [Fintype ι] {A : Matrix m ι ℝ} {U : Matrix k ι ℝ}
    (hU : IsKernelBasisMatrix A U) {ΘStar : Matrix.SymmFrobenius k}
    (hΘStar : ΘStar ∈ ProperCone.psdCone k) :
    let XStar := facialLiftMap U ΘStar
    let N_ι := Submodule.orthogonal (E := Matrix.SymmFrobenius ι)
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius ι)
        (facialFixedRankPsdSet A XStar.toMatrix.rank) XStar)
    let N_k := Submodule.orthogonal (E := Matrix.SymmFrobenius k)
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius k)
        (ProperCone.fixedRankPsdSet k ΘStar.toMatrix.rank) ΘStar)
    (N_ι : Set (Matrix.SymmFrobenius ι)) =
        {S : Matrix.SymmFrobenius ι | LinearMap.adjoint (facialLiftMap U) S ∈ N_k} ∧
      (N_ι : Set (Matrix.SymmFrobenius ι)) =
        {S : Matrix.SymmFrobenius ι | (U * S.toMatrix * Uᵀ) * ΘStar.toMatrix = 0} := by
  let T_k := Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius k)
    (ProperCone.fixedRankPsdSet k ΘStar.toMatrix.rank) ΘStar
  have h1 : ((Submodule.orthogonal (E := Matrix.SymmFrobenius ι)
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius ι)
        (facialFixedRankPsdSet A (facialLiftMap U ΘStar).toMatrix.rank)
        (facialLiftMap U ΘStar))) : Set (Matrix.SymmFrobenius ι)) =
      {S : Matrix.SymmFrobenius ι | LinearMap.adjoint (facialLiftMap U) S ∈ T_kᗮ} := by
    rw [submanifoldTangentSubspace_facialFixedRankPsdSet hU hΘStar]
    ext S; simp only [SetLike.mem_coe, Submodule.mem_orthogonal, Set.mem_ofPred_eq]
    refine ⟨fun h H hH ↦ ?_, fun h W hW ↦ ?_⟩
    · rw [LinearMap.adjoint_inner_right]
      exact h (facialLiftMap U H) (Submodule.mem_map_of_mem hH)
    · rcases Submodule.mem_map.mp hW with ⟨H, hH, rfl⟩
      rw [← LinearMap.adjoint_inner_right]; exact h H hH
  refine ⟨h1, h1.trans ?_⟩
  ext S
  have hmem_k := Set.ext_iff.mp
    (ProperCone.orthogonal_submanifoldTangentSubspace_fixedRankPsdSet hΘStar)
    (LinearMap.adjoint (facialLiftMap U) S)
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe] at hmem_k ⊢
  rw [hmem_k, toMatrix_adjoint_facialLiftMap]

private theorem adjoint_facialLiftMap_comp_adjoint_facialInvMap {m k ι : Type*}
    [Fintype k] [DecidableEq k] [Fintype ι] {A : Matrix m ι ℝ} {U : Matrix k ι ℝ}
    (hU : IsKernelBasisMatrix A U) (Z : Matrix.SymmFrobenius k) :
    LinearMap.adjoint (facialLiftMap U) (LinearMap.adjoint (facialInvMap U) Z) = Z := by
  apply ext_inner_right ℝ; intro W
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, facialInvMap_facialLiftMap hU]

/-- Explicit characterization of `erealSubdifferential (facialPsdIndicator A)` at
`facialLiftMap U Θ` (`Θ ∈ ProperCone.psdCone k`) via `-U S Uᵀ ⪰ 0` and `(U S Uᵀ) Θ = 0`. -/
theorem erealSubdifferential_facialPsdIndicator_eq_theta {m k ι : Type*}
    [Fintype k] [Fintype ι] {A : Matrix m ι ℝ} {U : Matrix k ι ℝ}
    (hU : IsKernelBasisMatrix A U) {Θ : Matrix.SymmFrobenius k} (hΘ : Θ ∈ ProperCone.psdCone k) :
    Optimization.erealSubdifferential (facialPsdIndicator A) (facialLiftMap U Θ) =
      {S : Matrix.SymmFrobenius ι |
        -LinearMap.adjoint (facialLiftMap U) S ∈ ProperCone.psdCone k ∧
          (U * S.toMatrix * Uᵀ) * Θ.toMatrix = 0} := by
  rw [erealSubdifferential_facialPsdIndicator, normalCone_facial_inter_psdCone_eq_theta hU hΘ]

/-- Subdifferential pullback identity: `erealSubdifferential (facialPsdIndicator A)` at
`facialLiftMap U Θ` (`Θ ∈ ProperCone.psdCone k`) equals the preimage under
`LinearMap.adjoint (facialLiftMap U)` of `erealSubdifferential (erealIndicator (psdCone k)) Θ`. -/
theorem erealSubdifferential_facialPsdIndicator_eq_preimage {m k ι : Type*}
    [Fintype k] [Fintype ι] {A : Matrix m ι ℝ} {U : Matrix k ι ℝ}
    (hU : IsKernelBasisMatrix A U) {Θ : Matrix.SymmFrobenius k} (hΘ : Θ ∈ ProperCone.psdCone k) :
    Optimization.erealSubdifferential (facialPsdIndicator A) (facialLiftMap U Θ) =
      LinearMap.adjoint (facialLiftMap U) ⁻¹'
        Optimization.erealSubdifferential
          (Optimization.erealIndicator (ProperCone.psdCone k : Set _)) Θ := by
  rw [erealSubdifferential_facialPsdIndicator,
    Optimization.erealSubdifferential_erealIndicator_eq_normalCone,
    normalCone_facial_inter_psdCone_eq_preimage_adjoint hU hΘ]; rfl

/-- Surjective adjoint image identity: pushing `erealSubdifferential (facialPsdIndicator A)` at
`facialLiftMap U Θ` (`Θ ∈ ProperCone.psdCone k`) forward by `LinearMap.adjoint (facialLiftMap U)`
recovers `erealSubdifferential (erealIndicator (psdCone k)) Θ`. -/
theorem image_adjoint_erealSubdifferential_facialPsdIndicator {m k ι : Type*}
    [Fintype k] [Fintype ι] {A : Matrix m ι ℝ} {U : Matrix k ι ℝ}
    (hU : IsKernelBasisMatrix A U) {Θ : Matrix.SymmFrobenius k} (hΘ : Θ ∈ ProperCone.psdCone k) :
    LinearMap.adjoint (facialLiftMap U) ''
        Optimization.erealSubdifferential (facialPsdIndicator A) (facialLiftMap U Θ) =
      Optimization.erealSubdifferential
        (Optimization.erealIndicator (ProperCone.psdCone k : Set _)) Θ := by
  classical
  rw [erealSubdifferential_facialPsdIndicator_eq_preimage hU hΘ]
  exact Set.image_preimage_eq _ fun Z ↦
    ⟨LinearMap.adjoint (facialInvMap U) Z, adjoint_facialLiftMap_comp_adjoint_facialInvMap hU Z⟩

/-- Partial smoothness of the facial positive semidefinite indicator: for every matrix
`A : Matrix m ι ℝ` and every `XStar ∈ (facialSubspace A) ∩ (ProperCone.psdCone ι)`, the indicator
`facialPsdIndicator A` is partly smooth at `XStar` relative to
`facialFixedRankPsdSet A XStar.toMatrix.rank`. -/
theorem lem_partly_smooth_face_psd {m ι : Type*} [Finite m] [Fintype ι]
    (A : Matrix m ι ℝ) {XStar : Matrix.SymmFrobenius ι}
    (hXStar : XStar ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) :
    Optimization.IsPartlySmoothAt (facialPsdIndicator A)
      (facialFixedRankPsdSet A XStar.toMatrix.rank) XStar := by
  cases nonempty_fintype m
  classical
  let U := orthonormalKernelBasisMatrix A
  have hU : IsKernelBasisMatrix A U := (isKernelBasisMatrix_orthonormalKernelBasisMatrix A).1
  let k := Fin (Module.finrank ℝ (LinearMap.ker A.mulVecLin))
  let ΘStar : Matrix.SymmFrobenius k := facialInvMap U XStar
  have hX_eq : facialLiftMap U ΘStar = XStar :=
    facialLiftMap_facialInvMap_of_mem_facialSubspace hU hXStar.1
  have hΘ_psd : ΘStar ∈ ProperCone.psdCone k :=
    (facialLiftMap_mem_psdCone_iff hU).mp (hX_eq.symm ▸ hXStar.2)
  have hrank : XStar.toMatrix.rank = ΘStar.toMatrix.rank := by
    rw [← hX_eq, rank_toMatrix_facialLiftMap hU]
  have hΘ_mem : ΘStar ∈ ProperCone.fixedRankPsdSet k ΘStar.toMatrix.rank :=
    ProperCone.mem_fixedRankPsdSet_iff.mpr ⟨hΘ_psd, rfl⟩
  have hps := Optimization.IsPartlySmoothAt.erealIndicator_image_linearMap
    (facialLiftMap U) (facialLiftMap_injective hU) (ProperCone.psdCone k).convex
    (ProperCone.fixedRankPsdSet_subset_psdCone k ΘStar.toMatrix.rank) hΘ_mem
    (ProperCone.isPartlySmoothAt_erealIndicator_psdCone hΘ_psd)
  rwa [image_facialLiftMap_psdCone hU, facialLiftMap_image_fixedRankPsdSet hU, hX_eq, ← hrank,
    ← facialPsdIndicator_def] at hps

/-- Normal sharpness of `facialPsdIndicator A`: at any feasible `XStar`, the direction of the
affine span of `erealSubdifferential (facialPsdIndicator A) XStar` coincides with the normal space
to `facialFixedRankPsdSet A XStar.toMatrix.rank` at `XStar`. -/
theorem direction_affineSpan_erealSubdifferential_facialPsdIndicator {m ι : Type*}
    [Finite m] [Fintype ι] (A : Matrix m ι ℝ) {XStar : Matrix.SymmFrobenius ι}
    (hXStar : XStar ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) :
    (affineSpan ℝ (Optimization.erealSubdifferential (facialPsdIndicator A) XStar)).direction =
      Submodule.orthogonal (E := Matrix.SymmFrobenius ι)
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix.SymmFrobenius ι)
          (facialFixedRankPsdSet A XStar.toMatrix.rank) XStar) :=
  ((isPartlySmoothAt_iff_affineSpan_direction _ _ _).mp
    (lem_partly_smooth_face_psd A hXStar)).2.2.2.2.1

/-! ### 3. Composite Subdifferential Sum Rule and Relative-Interior Pullback -/

private theorem deriv_nonneg_of_Ioo_ge {g : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt g d 0) (hle : ∀ t, 0 < t → t ≤ 1 / 2 → g 0 ≤ g t) : 0 ≤ d := by
  by_contra hneg
  push Not at hneg
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp hd).def (show 0 < -d / 2 by linarith))
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_dist : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hb := hball ht_dist
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht_pos] at hb
  nlinarith [le_abs_self (g t - g 0 - t * d), hle t ht_pos (min_le_right _ _)]

private theorem hasDerivAt_line_of_hasGradientAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {x g : H} (hgrad : HasGradientAt φ g x) (y : H) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • (y - x))) (inner ℝ g (y - x)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have h2 : HasFDerivAt φ (InnerProductSpace.toDual ℝ H g) (x + (0 : ℝ) • (y - x)) := by
    rw [zero_smul, add_zero]; exact hgrad.hasFDerivAt
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h2.comp_hasDerivAt 0 h1

private theorem first_order_convex_ineq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ) {x g : H} (hgrad : HasGradientAt φ g x) (y : H) :
    φ x + inner ℝ g (y - x) ≤ φ y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * φ x + t * φ y) (φ y - φ x) 0 := by
    have heq : (fun t : ℝ ↦ (1 - t) * φ x + t * φ y) = fun t ↦ φ x + t * (φ y - φ x) :=
      funext fun t ↦ by ring
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (φ y - φ x)).const_add (φ x)
  have hd := hlin.sub (hasDerivAt_line_of_hasGradientAt hgrad y)
  have hnn := deriv_nonneg_of_Ioo_ge hd fun t ht0 htle ↦ by
    simp only [Pi.sub_apply, sub_zero, one_mul, zero_mul, add_zero, zero_smul, sub_self,
      sub_nonneg]
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
    exact heq ▸ hconv.2 trivial trivial (by linarith) ht0.le (sub_add_cancel 1 t)
  linarith

/-- Subdifferential sum rule for `cvxCompositeObj φ A`: if `φ` is convex on `Set.univ` and has
gradient `gradStar` at `XStar ∈ (facialSubspace A) ∩ (ProperCone.psdCone ι)`, then
`erealSubdifferential (cvxCompositeObj φ A) XStar` equals
`{gradStar} + normalCone ((facialSubspace A) ∩ (ProperCone.psdCone ι)) XStar`. -/
theorem erealSubdifferential_cvxCompositeObj {m ι : Type*} [Fintype ι]
    {φ : Matrix.SymmFrobenius ι → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (A : Matrix m ι ℝ) {XStar gradStar : Matrix.SymmFrobenius ι}
    (hXStar : XStar ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
    (hgrad : HasGradientAt φ gradStar XStar) :
    Optimization.erealSubdifferential (cvxCompositeObj φ A) XStar =
      ({gradStar} : Set _) +
        Optimization.normalCone ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
          XStar := by
  let Ω := (facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩ (ProperCone.psdCone ι : Set _)
  have hconvΩ : Convex ℝ Ω := (facialSubspace A).convex.inter (ProperCone.psdCone ι).convex
  have hne_bot : cvxCompositeObj φ A XStar ≠ ⊥ := by
    rw [cvxCompositeObj_of_mem φ hXStar]; exact EReal.coe_ne_bot _
  have hne_top : cvxCompositeObj φ A XStar ≠ ⊤ := by
    rw [cvxCompositeObj_of_mem φ hXStar]; exact EReal.coe_ne_top _
  ext v
  rw [Optimization.mem_erealSubdifferential_iff, Set.singleton_add, Set.mem_image]
  refine ⟨fun ⟨_, _, hv⟩ ↦ ⟨v - gradStar, ?_, add_sub_cancel gradStar v⟩, ?_⟩
  · rw [Optimization.mem_normalCone_iff]
    refine ⟨hXStar, fun Y hY ↦ ?_⟩
    have hlin : HasDerivAt (fun t : ℝ ↦ φ XStar + t * inner ℝ v (Y - XStar))
        (inner ℝ v (Y - XStar)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ v (Y - XStar))).const_add (φ XStar)
    have hd := (hasDerivAt_line_of_hasGradientAt hgrad Y).sub hlin
    have hnn := deriv_nonneg_of_Ioo_ge hd fun t ht0 htle ↦ by
      simp only [Pi.sub_apply, zero_smul, add_zero, zero_mul, sub_self, sub_nonneg]
      have hXt : XStar + t • (Y - XStar) ∈ Ω := by
        have heq : XStar + t • (Y - XStar) = (1 - t) • XStar + t • Y := by module
        exact heq ▸ hconvΩ hXStar hY (by linarith) ht0.le (sub_add_cancel 1 t)
      have hv_t := hv (XStar + t • (Y - XStar))
      rwa [cvxCompositeObj_of_mem φ hXStar, cvxCompositeObj_of_mem φ hXt, add_sub_cancel_left,
        real_inner_smul_right, ← EReal.coe_add, EReal.coe_le_coe_iff] at hv_t
    rw [inner_sub_left]; linarith
  · rintro ⟨w, hw, rfl⟩
    refine ⟨hne_bot, hne_top, fun Y ↦ ?_⟩
    by_cases hY : Y ∈ Ω
    · rw [cvxCompositeObj_of_mem φ hXStar, cvxCompositeObj_of_mem φ hY, ← EReal.coe_add,
        EReal.coe_le_coe_iff, inner_add_left]
      linarith [first_order_convex_ineq hconv hgrad Y,
        (Optimization.mem_normalCone_iff.mp hw).2 Y hY]
    · rw [cvxCompositeObj_of_notMem φ hY]; exact le_top

/-- Nondegeneracy equivalence for `cvxCompositeObj φ A`: `0` lies in the relative interior of
`erealSubdifferential (cvxCompositeObj φ A) XStar` if and only if `-gradStar` lies in the relative
interior of `normalCone ((facialSubspace A) ∩ (ProperCone.psdCone ι)) XStar`. -/
theorem zero_mem_intrinsicInterior_erealSubdifferential_cvxCompositeObj_iff
    {m ι : Type*} [Fintype ι] {φ : Matrix.SymmFrobenius ι → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (A : Matrix m ι ℝ) {XStar gradStar : Matrix.SymmFrobenius ι}
    (hXStar : XStar ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
    (hgrad : HasGradientAt φ gradStar XStar) :
    (0 : Matrix.SymmFrobenius ι) ∈
        intrinsicInterior ℝ (Optimization.erealSubdifferential (cvxCompositeObj φ A) XStar) ↔
      -gradStar ∈ intrinsicInterior ℝ
        (Optimization.normalCone ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
          XStar) := by
  let S := Optimization.normalCone
    ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) XStar
  let e : Matrix.SymmFrobenius ι ≃ᴬ[ℝ] Matrix.SymmFrobenius ι :=
    ContinuousAffineEquiv.constVAdd ℝ (Matrix.SymmFrobenius ι) gradStar
  have himg : ({gradStar} : Set (Matrix.SymmFrobenius ι)) + S = e '' S := by
    rw [Set.singleton_add]; rfl
  rw [erealSubdifferential_cvxCompositeObj hconv A hXStar hgrad, himg,
    ContinuousAffineEquiv.intrinsicInterior_image, Set.mem_image]
  refine ⟨?_, fun h ↦ ⟨-gradStar, h, add_neg_cancel gradStar⟩⟩
  rintro ⟨w, hw, hw0⟩
  rwa [← eq_neg_of_add_eq_zero_right hw0]

/-- Surjective-adjoint relative-interior pullback: for `IsKernelBasisMatrix A U` and
`ΘStar ∈ ProperCone.psdCone k`, a matrix `V : Matrix.SymmFrobenius ι` belongs to the relative
interior of `normalCone ((facialSubspace A) ∩ (ProperCone.psdCone ι)) (facialLiftMap U ΘStar)` if
and only if `LinearMap.adjoint (facialLiftMap U) V` belongs to the relative interior of
`normalCone (ProperCone.psdCone k) ΘStar`. -/
theorem mem_intrinsicInterior_normalCone_facial_iff {m k ι : Type*} [Fintype k] [Fintype ι]
    {A : Matrix m ι ℝ} {U : Matrix k ι ℝ} (hU : IsKernelBasisMatrix A U)
    {ΘStar : Matrix.SymmFrobenius k} (hΘStar : ΘStar ∈ ProperCone.psdCone k)
    {V : Matrix.SymmFrobenius ι} :
    V ∈ intrinsicInterior ℝ
        (Optimization.normalCone ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
          (facialLiftMap U ΘStar)) ↔
      LinearMap.adjoint (facialLiftMap U) V ∈
        intrinsicInterior ℝ (Optimization.normalCone (ProperCone.psdCone k : Set _) ΘStar) := by
  classical
  let Λ : Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius k :=
    LinearMap.adjoint (facialLiftMap U)
  let R_adj : Matrix.SymmFrobenius k →ₗ[ℝ] Matrix.SymmFrobenius ι :=
    LinearMap.adjoint (facialInvMap U)
  have hΛR : ∀ Z : Matrix.SymmFrobenius k, Λ (R_adj Z) = Z :=
    adjoint_facialLiftMap_comp_adjoint_facialInvMap hU
  let K := LinearMap.ker Λ
  let Llin : Matrix.SymmFrobenius ι ≃ₗ[ℝ] (Matrix.SymmFrobenius k × K) :=
    { toFun := fun S ↦ (Λ S, ⟨S - R_adj (Λ S), by rw [LinearMap.mem_ker, map_sub, hΛR, sub_self]⟩)
      invFun := fun p ↦ R_adj p.1 + (p.2 : Matrix.SymmFrobenius ι)
      left_inv := fun S ↦ by dsimp only; abel
      right_inv := fun ⟨Z, W⟩ ↦ by
        have h1 : Λ (R_adj Z + (W : Matrix.SymmFrobenius ι)) = Z := by
          rw [map_add, hΛR, W.2, add_zero]
        exact Prod.ext h1 (Subtype.ext (by dsimp only; rw [h1]; abel))
      map_add' := fun S₁ S₂ ↦ Prod.ext (map_add Λ S₁ S₂) (Subtype.ext <| by
        change (S₁ + S₂) - R_adj (Λ (S₁ + S₂)) = (S₁ - R_adj (Λ S₁)) + (S₂ - R_adj (Λ S₂))
        rw [map_add, map_add]; abel)
      map_smul' := fun c S ↦ Prod.ext (map_smul Λ c S) (Subtype.ext <| by
        change c • S - R_adj (Λ (c • S)) = c • (S - R_adj (Λ S))
        rw [map_smul, map_smul, smul_sub]) }
  let L : Matrix.SymmFrobenius ι ≃ᴬ[ℝ] (Matrix.SymmFrobenius k × K) :=
    Llin.toContinuousLinearEquiv.toContinuousAffineEquiv
  let C : Set (Matrix.SymmFrobenius k) :=
    Optimization.normalCone (ProperCone.psdCone k : Set _) ΘStar
  have hpre_eq : Optimization.normalCone
      ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) (facialLiftMap U ΘStar) =
      Λ ⁻¹' C := normalCone_facial_inter_psdCone_eq_preimage_adjoint hU hΘStar
  have himg_eq : L '' (Λ ⁻¹' C) = C ×ˢ (Set.univ : Set K) := by
    ext ⟨Z, W⟩
    refine ⟨?_, fun ⟨hZ, _⟩ ↦ ⟨L.symm (Z, W), ?_, L.apply_symm_apply (Z, W)⟩⟩
    · rintro ⟨S, hS, hLS⟩; exact ⟨congrArg Prod.fst hLS ▸ hS, mem_univ W⟩
    · change Λ (R_adj Z + (W : Matrix.SymmFrobenius ι)) ∈ C
      rw [map_add, hΛR, W.2, add_zero]; exact hZ
  have hri_img : L '' intrinsicInterior ℝ (Λ ⁻¹' C) =
      intrinsicInterior ℝ C ×ˢ (Set.univ : Set K) := by
    rw [← ContinuousAffineEquiv.intrinsicInterior_image, himg_eq, intrinsicInterior_prod_eq,
      TauCeti.intrinsicInterior_univ]
  rw [hpre_eq]
  calc V ∈ intrinsicInterior ℝ (Λ ⁻¹' C)
      _ ↔ L V ∈ L '' intrinsicInterior ℝ (Λ ⁻¹' C) :=
        ⟨fun h ↦ mem_image_of_mem L h, fun ⟨S, hS, hEq⟩ ↦ L.injective hEq ▸ hS⟩
      _ ↔ L V ∈ intrinsicInterior ℝ C ×ˢ (Set.univ : Set K) := by rw [hri_img]
      _ ↔ Λ V ∈ intrinsicInterior ℝ C := by
        change (Λ V, _) ∈ intrinsicInterior ℝ C ×ˢ (Set.univ : Set K) ↔ _; simp

/-! ### 4. Subsequence Convergence and Finite-Step Rank Identification -/

private theorem neg_grad_mem_normalCone_of_isMinOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hconvΩ : Convex ℝ Ω) {φ : H → ℝ}
    {x g : H} (hx : x ∈ Ω) (hmin : IsMinOn φ Ω x) (hgrad : HasGradientAt φ g x) :
    -g ∈ Optimization.normalCone Ω x := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  rw [inner_neg_left, Right.neg_nonpos_iff]
  refine deriv_nonneg_of_Ioo_ge (hasDerivAt_line_of_hasGradientAt hgrad y) fun t ht0 htle ↦ ?_
  simp only [zero_smul, add_zero]
  have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
  exact hmin (heq ▸ hconvΩ hx hy (by linarith) ht0.le (sub_add_cancel 1 t))

/-- Projected-gradient subsequence convergence: if `XHat (idx k)` converges to an optimal solution
`XStar` of `cvxCompositeObj φ A` and `X i` is obtained from `XHat i` by a projected-gradient step
with bounded positive step size `t i ∈ [tMin, tMax]`, then `X (idx k)` converges to `XStar`. -/
theorem thm_identify_part1 {m ι : Type*} [Fintype ι]
    {φ : Matrix.SymmFrobenius ι → ℝ} {gradφ : Matrix.SymmFrobenius ι → Matrix.SymmFrobenius ι}
    (A : Matrix m ι ℝ) (hgrad : ∀ X, HasGradientAt φ (gradφ X) X) (hcont : Continuous gradφ)
    {XHat X : ℕ → Matrix.SymmFrobenius ι} {t : ℕ → ℝ} {tMin tMax : ℝ}
    (htMin : 0 < tMin) (ht : ∀ i, tMin ≤ t i ∧ t i ≤ tMax)
    (hPG : ∀ i, X i = Optimization.metricProj
      ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
      (XHat i - t i • gradφ (XHat i)))
    {idx : ℕ → ℕ} {XStar : Matrix.SymmFrobenius ι}
    (hOpt : IsMinOn (cvxCompositeObj φ A) Set.univ XStar)
    (hLim : Filter.Tendsto (fun k ↦ XHat (idx k)) Filter.atTop (𝓝 XStar)) :
    Filter.Tendsto (fun k ↦ X (idx k)) Filter.atTop (𝓝 XStar) := by
  let Ω := (facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩ (ProperCone.psdCone ι : Set _)
  have hne : Ω.Nonempty := ⟨0, (facialSubspace A).zero_mem, (ProperCone.psdCone ι).zero_mem⟩
  have hcl : IsClosed Ω :=
    (Submodule.isClosed_of_finiteDimensional (facialSubspace A)).inter
      (ProperCone.psdCone ι).isClosed
  have hcv : Convex ℝ Ω := (facialSubspace A).convex.inter (ProperCone.psdCone ι).convex
  obtain ⟨hXStar, hminφ⟩ := (isMinOn_cvxCompositeObj_univ_iff φ A XStar).mp hOpt
  have hneg_mem : -gradφ XStar ∈ Optimization.normalCone Ω XStar :=
    neg_grad_mem_normalCone_of_isMinOn hcv hXStar hminφ (hgrad XStar)
  have hfixed : ∀ i : ℕ, Optimization.metricProj Ω (XStar - t i • gradφ XStar) = XStar :=
    fun i ↦ by
      symm; rw [Optimization.eq_metricProj_iff hne hcl hcv]
      refine ⟨hXStar, fun Y hY ↦ ?_⟩
      have hdiff : (XStar - t i • gradφ XStar) - XStar = t i • (-gradφ XStar) := by module
      rw [hdiff]
      exact (Optimization.mem_normalCone_iff.mp
        (Optimization.smul_mem_normalCone (le_trans htMin.le (ht i).1) hneg_mem)).2 Y hY
  have hbound : ∀ k : ℕ, ‖X (idx k) - XStar‖ ≤
      ‖XHat (idx k) - XStar‖ + tMax * ‖gradφ (XHat (idx k)) - gradφ XStar‖ := fun k ↦ by
    have hLHS : ‖X (idx k) - XStar‖ =
        ‖Optimization.metricProj Ω (XHat (idx k) - t (idx k) • gradφ (XHat (idx k))) -
          Optimization.metricProj Ω (XStar - t (idx k) • gradφ XStar)‖ := by
      rw [hPG (idx k), hfixed (idx k)]
    rw [hLHS]
    have h1 := (Optimization.lipschitzWith_one_metricProj Ω).dist_le_mul
      (XHat (idx k) - t (idx k) • gradφ (XHat (idx k))) (XStar - t (idx k) • gradφ XStar)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h1
    have hrewrite : (XHat (idx k) - t (idx k) • gradφ (XHat (idx k))) -
        (XStar - t (idx k) • gradφ XStar) =
        (XHat (idx k) - XStar) - t (idx k) • (gradφ (XHat (idx k)) - gradφ XStar) := by module
    rw [hrewrite] at h1
    calc ‖Optimization.metricProj Ω (XHat (idx k) - t (idx k) • gradφ (XHat (idx k))) -
            Optimization.metricProj Ω (XStar - t (idx k) • gradφ XStar)‖
        _ ≤ ‖(XHat (idx k) - XStar) - t (idx k) • (gradφ (XHat (idx k)) - gradφ XStar)‖ := h1
        _ ≤ ‖XHat (idx k) - XStar‖ + ‖t (idx k) • (gradφ (XHat (idx k)) - gradφ XStar)‖ :=
          norm_sub_le _ _
        _ = ‖XHat (idx k) - XStar‖ + t (idx k) * ‖gradφ (XHat (idx k)) - gradφ XStar‖ := by
          rw [norm_smul, Real.norm_of_nonneg (le_trans htMin.le (ht (idx k)).1)]
        _ ≤ ‖XHat (idx k) - XStar‖ + tMax * ‖gradφ (XHat (idx k)) - gradφ XStar‖ := by
          gcongr; exact (ht (idx k)).2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim1 := tendsto_iff_norm_sub_tendsto_zero.mp hLim
  have hlim2 := tendsto_iff_norm_sub_tendsto_zero.mp ((hcont.tendsto XStar).comp hLim)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (by simpa using hlim1.add (hlim2.const_mul tMax))

/-- Finite-step rank and manifold identification: under the nondegeneracy condition
`0 ∈ intrinsicInterior ℝ (erealSubdifferential (cvxCompositeObj φ A) XStar)`, there exists `k₀`
such that for all `k ≥ k₀`, `X (idx k)` lies in `facialFixedRankPsdSet A XStar.toMatrix.rank` and
has rank equal to `XStar.toMatrix.rank`. -/
theorem thm_identify_part2 {m ι : Type*} [Finite m] [Fintype ι]
    {φ : Matrix.SymmFrobenius ι → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {gradφ : Matrix.SymmFrobenius ι → Matrix.SymmFrobenius ι}
    (A : Matrix m ι ℝ) (hgrad : ∀ X, HasGradientAt φ (gradφ X) X) (hcont : Continuous gradφ)
    {XHat X : ℕ → Matrix.SymmFrobenius ι} {t : ℕ → ℝ} {tMin tMax : ℝ}
    (htMin : 0 < tMin) (ht : ∀ i, tMin ≤ t i ∧ t i ≤ tMax)
    (hPG : ∀ i, X i = Optimization.metricProj
      ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
      (XHat i - t i • gradφ (XHat i)))
    {idx : ℕ → ℕ} {XStar : Matrix.SymmFrobenius ι}
    (hOpt : IsMinOn (cvxCompositeObj φ A) Set.univ XStar)
    (hLim : Filter.Tendsto (fun k ↦ XHat (idx k)) Filter.atTop (𝓝 XStar))
    (hNondegen : (0 : Matrix.SymmFrobenius ι) ∈
      intrinsicInterior ℝ (Optimization.erealSubdifferential (cvxCompositeObj φ A) XStar)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (X (idx k)).toMatrix.rank = XStar.toMatrix.rank ∧
        X (idx k) ∈ facialFixedRankPsdSet A XStar.toMatrix.rank := by
  cases nonempty_fintype m
  classical
  let Ω := (facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩ (ProperCone.psdCone ι : Set _)
  have hne : Ω.Nonempty := ⟨0, (facialSubspace A).zero_mem, (ProperCone.psdCone ι).zero_mem⟩
  have hcl : IsClosed Ω :=
    (Submodule.isClosed_of_finiteDimensional (facialSubspace A)).inter
      (ProperCone.psdCone ι).isClosed
  have hcv : Convex ℝ Ω := (facialSubspace A).convex.inter (ProperCone.psdCone ι).convex
  obtain ⟨hXStar, _⟩ := (isMinOn_cvxCompositeObj_univ_iff φ A XStar).mp hOpt
  have hX_lim := thm_identify_part1 A hgrad hcont htMin ht hPG hOpt hLim
  have hX_mem : ∀ k : ℕ, X (idx k) ∈ Ω := fun k ↦ by
    rw [hPG (idx k)]; exact Optimization.metricProj_mem hne hcl hcv _
  let V : ℕ → Matrix.SymmFrobenius ι := fun k ↦
    (t (idx k))⁻¹ • ((XHat (idx k) - t (idx k) • gradφ (XHat (idx k))) - X (idx k))
  have hV_mem : ∀ k : ℕ, V k ∈ Optimization.normalCone Ω (X (idx k)) := fun k ↦ by
    have ht_pos : 0 < t (idx k) := lt_of_lt_of_le htMin (ht (idx k)).1
    refine Optimization.smul_mem_normalCone (inv_nonneg.mpr ht_pos.le)
      (Optimization.mem_normalCone_iff.mpr ⟨hX_mem k, fun Y hY ↦ ?_⟩)
    rw [hPG (idx k)]; exact Optimization.inner_sub_metricProj_le_zero hne hcl hcv _ hY
  have hV_eq : ∀ k : ℕ,
      V k = (t (idx k))⁻¹ • (XHat (idx k) - X (idx k)) - gradφ (XHat (idx k)) := fun k ↦ by
    have ht_ne : t (idx k) ≠ 0 := ne_of_gt (lt_of_lt_of_le htMin (ht (idx k)).1)
    dsimp only [V]
    have hsplit : (XHat (idx k) - t (idx k) • gradφ (XHat (idx k))) - X (idx k) =
        (XHat (idx k) - X (idx k)) - t (idx k) • gradφ (XHat (idx k)) := by abel
    rw [hsplit, smul_sub, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
  have hsmul_zero : Filter.Tendsto
      (fun k ↦ (t (idx k))⁻¹ • (XHat (idx k) - X (idx k))) Filter.atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_zero : Filter.Tendsto (fun k ↦ ‖XHat (idx k) - X (idx k)‖) Filter.atTop (𝓝 0) := by
      simpa [sub_self] using (hLim.sub hX_lim).norm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hdiff_zero.const_mul tMin⁻¹)
    have ht_pos : 0 < t (idx k) := lt_of_lt_of_le htMin (ht (idx k)).1
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ htMin (ht (idx k)).1) (norm_nonneg _)
  have hV_lim : Filter.Tendsto V Filter.atTop (𝓝 (-gradφ XStar)) := by
    have hsub := hsmul_zero.sub ((hcont.tendsto XStar).comp hLim)
    rw [zero_sub] at hsub; exact hsub.congr fun k ↦ (hV_eq k).symm
  have hri_Ω : -gradφ XStar ∈ intrinsicInterior ℝ (Optimization.normalCone Ω XStar) :=
    (zero_mem_intrinsicInterior_erealSubdifferential_cvxCompositeObj_iff
      hconv A hXStar (hgrad XStar)).mp hNondegen
  let U := orthonormalKernelBasisMatrix A
  have hU : IsKernelBasisMatrix A U := (isKernelBasisMatrix_orthonormalKernelBasisMatrix A).1
  let kDim := Fin (Module.finrank ℝ (LinearMap.ker A.mulVecLin))
  let ΘStar : Matrix.SymmFrobenius kDim := facialInvMap U XStar
  have hXStar_lift : facialLiftMap U ΘStar = XStar :=
    facialLiftMap_facialInvMap_of_mem_facialSubspace hU hXStar.1
  have hΘStar_psd : ΘStar ∈ ProperCone.psdCone kDim :=
    (facialLiftMap_mem_psdCone_iff hU).mp (hXStar_lift.symm ▸ hXStar.2)
  let Λ : Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius kDim :=
    LinearMap.adjoint (facialLiftMap U)
  have hri_Ω' : -gradφ XStar ∈
      intrinsicInterior ℝ (Optimization.normalCone Ω (facialLiftMap U ΘStar)) := by
    rwa [hXStar_lift]
  have hri_k : Λ (-gradφ XStar) ∈ intrinsicInterior ℝ
      (Optimization.normalCone (ProperCone.psdCone kDim : Set _) ΘStar) :=
    (mem_intrinsicInterior_normalCone_facial_iff hU hΘStar_psd).mp hri_Ω'
  let Θ : ℕ → Matrix.SymmFrobenius kDim := fun k ↦ facialInvMap U (X (idx k))
  have hΘ_lift : ∀ k : ℕ, facialLiftMap U (Θ k) = X (idx k) := fun k ↦
    facialLiftMap_facialInvMap_of_mem_facialSubspace hU (hX_mem k).1
  have hΘ_psd : ∀ k : ℕ, Θ k ∈ ProperCone.psdCone kDim := fun k ↦
    (facialLiftMap_mem_psdCone_iff hU).mp ((hΘ_lift k).symm ▸ (hX_mem k).2)
  have hΘ_lim : Filter.Tendsto Θ Filter.atTop (𝓝 ΘStar) :=
    ((facialInvMap U).toContinuousLinearMap.continuous.tendsto XStar).comp hX_lim
  have hΛV_lim : Filter.Tendsto (fun k ↦ Λ (V k)) Filter.atTop (𝓝 (Λ (-gradφ XStar))) :=
    (Λ.toContinuousLinearMap.continuous.tendsto (-gradφ XStar)).comp hV_lim
  have hΛV_mem : ∀ k : ℕ, Λ (V k) ∈
      Optimization.normalCone (ProperCone.psdCone kDim : Set _) (Θ k) := fun k ↦ by
    have hv := hV_mem k
    rwa [← hΘ_lift k, normalCone_facial_inter_psdCone_eq_preimage_adjoint hU (hΘ_psd k)] at hv
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    (ProperCone.eventually_rank_eq_of_tendsto_intrinsicInterior_normalCone_psdCone
      hΘStar_psd hri_k (Filter.Eventually.of_forall hΘ_psd) hΘ_lim
      (Filter.Eventually.of_forall hΛV_mem) hΛV_lim)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hrk : (X (idx k)).toMatrix.rank = XStar.toMatrix.rank := by
    rw [← hΘ_lift k, rank_toMatrix_facialLiftMap hU, hk₀ k hk,
      ← rank_toMatrix_facialLiftMap hU ΘStar, hXStar_lift]
  exact ⟨hrk, mem_facialFixedRankPsdSet_iff.mpr ⟨(hX_mem k).1, (hX_mem k).2, hrk⟩⟩

/-- Combined subsequence convergence and finite-step rank identification for the convex lifting
step on `cvxCompositeObj φ A`. -/
theorem thm_identify {m ι : Type*} [Finite m] [Fintype ι]
    {φ : Matrix.SymmFrobenius ι → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {gradφ : Matrix.SymmFrobenius ι → Matrix.SymmFrobenius ι}
    (A : Matrix m ι ℝ) (hgrad : ∀ X, HasGradientAt φ (gradφ X) X) (hcont : Continuous gradφ)
    {XHat X : ℕ → Matrix.SymmFrobenius ι} {t : ℕ → ℝ} {tMin tMax : ℝ}
    (htMin : 0 < tMin) (ht : ∀ i, tMin ≤ t i ∧ t i ≤ tMax)
    (hPG : ∀ i, X i = Optimization.metricProj
      ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
      (XHat i - t i • gradφ (XHat i)))
    {idx : ℕ → ℕ} {XStar : Matrix.SymmFrobenius ι}
    (hOpt : IsMinOn (cvxCompositeObj φ A) Set.univ XStar)
    (hLim : Filter.Tendsto (fun k ↦ XHat (idx k)) Filter.atTop (𝓝 XStar)) :
    Filter.Tendsto (fun k ↦ X (idx k)) Filter.atTop (𝓝 XStar) ∧
      ((0 : Matrix.SymmFrobenius ι) ∈
          intrinsicInterior ℝ (Optimization.erealSubdifferential (cvxCompositeObj φ A) XStar) →
        ∃ k₀ : ℕ, ∀ k ≥ k₀,
          (X (idx k)).toMatrix.rank = XStar.toMatrix.rank ∧
            X (idx k) ∈ facialFixedRankPsdSet A XStar.toMatrix.rank) :=
  ⟨thm_identify_part1 A hgrad hcont htMin ht hPG hOpt hLim,
    thm_identify_part2 hconv A hgrad hcont htMin ht hPG hOpt hLim⟩

/-- Specialization of subsequence convergence and finite-step rank identification to the concrete
augmented Lagrangian subproblem objective `almSubObj C Q b P σ y W` with Lipschitz gradient
`almSubGrad C Q b P σ y W`. -/
theorem thm_identify_almSubObj {m ι d : Type*} [Finite m] [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (A : Matrix m ι ℝ)
    (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ}
    (hσ : 0 ≤ σ) (hne : P.Nonempty) (hclosed : IsClosed P) (hconvP : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    {XHat X : ℕ → Matrix.SymmFrobenius ι} {t : ℕ → ℝ} {tMin tMax : ℝ}
    (htMin : 0 < tMin) (ht : ∀ i, tMin ≤ t i ∧ t i ≤ tMax)
    (hPG : ∀ i, X i = Optimization.metricProj
      ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
      (XHat i - t i • almSubGrad C Q b P σ y W (XHat i)))
    {idx : ℕ → ℕ} {XStar : Matrix.SymmFrobenius ι}
    (hXStar : XStar ∈ (facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _))
    (hMin : IsMinOn (almSubObj C Q b P σ y W)
      ((facialSubspace A : Set _) ∩ (ProperCone.psdCone ι : Set _)) XStar)
    (hLim : Filter.Tendsto (fun k ↦ XHat (idx k)) Filter.atTop (𝓝 XStar)) :
    Filter.Tendsto (fun k ↦ X (idx k)) Filter.atTop (𝓝 XStar) ∧
      ((0 : Matrix.SymmFrobenius ι) ∈ intrinsicInterior ℝ
          (Optimization.erealSubdifferential
            (cvxCompositeObj (almSubObj C Q b P σ y W) A) XStar) →
        ∃ k₀ : ℕ, ∀ k ≥ k₀,
          (X (idx k)).toMatrix.rank = XStar.toMatrix.rank ∧
            X (idx k) ∈ facialFixedRankPsdSet A XStar.toMatrix.rank) :=
  thm_identify (convexOn_almSubObj C Q b hσ hne hclosed hconvP y W) A
    (hasGradientAt_almSubObj C Q b hne hclosed hconvP y W)
    (lipschitzWith_almSubGrad C Q b hσ hne hclosed hconvP y W).continuous
    htMin ht hPG ((isMinOn_cvxCompositeObj_univ_iff _ A XStar).mpr ⟨hXStar, hMin⟩) hLim

/-! ### 5. Index-Shift Counterexample and Intended-Domain Rank-Drop Witness on `Fin 3` -/

private def fin3FaceMatrix : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private noncomputable def fin3Diag (b c : ℝ) : Matrix.SymmFrobenius (Fin 3) :=
  b • Matrix.SymmFrobenius.symmSingle 1 1 + c • Matrix.SymmFrobenius.symmSingle 2 2

private theorem toMatrix_fin3Diag (b c : ℝ) :
    (fin3Diag b c).toMatrix = Matrix.diagonal ![0, b, c] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fin3Diag, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

private theorem fin3Diag_zero_zero : fin3Diag 0 0 = 0 := by simp [fin3Diag]

private theorem fin3Diag_sub (b₁ c₁ b₂ c₂ : ℝ) :
    fin3Diag b₁ c₁ - fin3Diag b₂ c₂ = fin3Diag (b₁ - b₂) (c₁ - c₂) := by
  simp only [fin3Diag]; module

private theorem tendsto_fin3Diag {α : Type*} {l : Filter α} {b c : α → ℝ} {b₀ c₀ : ℝ}
    (hb : Filter.Tendsto b l (𝓝 b₀)) (hc : Filter.Tendsto c l (𝓝 c₀)) :
    Filter.Tendsto (fun k ↦ fin3Diag (b k) (c k)) l (𝓝 (fin3Diag b₀ c₀)) :=
  (hb.smul_const _).add (hc.smul_const _)

private theorem inner_fin3Diag_left (b c : ℝ) (Y : Matrix.SymmFrobenius (Fin 3)) :
    inner ℝ (fin3Diag b c) Y = b * Y.toMatrix 1 1 + c * Y.toMatrix 2 2 := by
  simp [fin3Diag, inner_add_left, real_inner_smul_left,
    Matrix.SymmFrobenius.inner_symmSingle_self_left]

private def fin3MidEntryMap : Matrix.SymmFrobenius (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun X := WithLp.toLp 2 ![X.toMatrix 1 1]
  map_add' X₁ X₂ := by ext i; fin_cases i; simp
  map_smul' c X := by ext i; fin_cases i; simp

private noncomputable def fin3DualTarget : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]

private theorem hasFullRowRank_fin3FaceMatrix : HasFullRowRank fin3FaceMatrix := by
  rw [hasFullRowRank_iff]
  exact fun y ↦ ⟨![y 0, 0, 0], by
    ext i; fin_cases i; simp [fin3FaceMatrix, Matrix.mulVec, dotProduct]⟩

private theorem fin3Diag_mem_facialSubspace (b c : ℝ) :
    fin3Diag b c ∈ facialSubspace fin3FaceMatrix := by
  rw [mem_facialSubspace_iff, toMatrix_fin3Diag]
  ext i j; fin_cases i; fin_cases j <;> simp [fin3FaceMatrix, Matrix.mul_apply]

private theorem fin3Diag_mem_psdCone {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    fin3Diag b c ∈ ProperCone.psdCone (Fin 3) :=
  (ProperCone.psdCone (Fin 3)).add_mem
    ((ProperCone.psdCone (Fin 3)).smul_mem
      (ProperCone.symmSingle_self_mem_psdCone (1 : Fin 3)) hb)
    ((ProperCone.psdCone (Fin 3)).smul_mem
      (ProperCone.symmSingle_self_mem_psdCone (2 : Fin 3)) hc)

private theorem diag_nonneg_of_mem_psdCone_fin3 {Y : Matrix.SymmFrobenius (Fin 3)}
    (hY : Y ∈ ProperCone.psdCone (Fin 3)) (i : Fin 3) : 0 ≤ Y.toMatrix i i := by
  simpa [star_trivial, Matrix.mulVec, dotProduct, Pi.single_apply] using
    (ProperCone.mem_psdCone_iff.mp hY).dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))

private theorem metricProj_fin3Face_diag (b c : ℝ) :
    Optimization.metricProj
        ((facialSubspace fin3FaceMatrix : Set _) ∩ (ProperCone.psdCone (Fin 3) : Set _))
        (fin3Diag b c) =
      fin3Diag (max b 0) (max c 0) := by
  let Ω := (facialSubspace fin3FaceMatrix : Set (Matrix.SymmFrobenius (Fin 3))) ∩
    (ProperCone.psdCone (Fin 3) : Set _)
  have hne : Ω.Nonempty := ⟨0, (facialSubspace _).zero_mem, (ProperCone.psdCone _).zero_mem⟩
  have hcl : IsClosed Ω :=
    (Submodule.isClosed_of_finiteDimensional (facialSubspace _)).inter
      (ProperCone.psdCone _).isClosed
  have hcv : Convex ℝ Ω := (facialSubspace _).convex.inter (ProperCone.psdCone _).convex
  symm; rw [Optimization.eq_metricProj_iff hne hcl hcv]
  refine ⟨⟨fin3Diag_mem_facialSubspace _ _,
    fin3Diag_mem_psdCone (le_max_right _ _) (le_max_right _ _)⟩, fun Y hY ↦ ?_⟩
  have h1 : (b - max b 0) * (Y.toMatrix 1 1 - max b 0) ≤ 0 := by
    by_cases hb : 0 ≤ b
    · rw [max_eq_left hb, sub_self, zero_mul]
    · rw [max_eq_right (le_of_not_ge hb), sub_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb)
        (diag_nonneg_of_mem_psdCone_fin3 hY.2 1)
  have h2 : (c - max c 0) * (Y.toMatrix 2 2 - max c 0) ≤ 0 := by
    by_cases hc : 0 ≤ c
    · rw [max_eq_left hc, sub_self, zero_mul]
    · rw [max_eq_right (le_of_not_ge hc), sub_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc)
        (diag_nonneg_of_mem_psdCone_fin3 hY.2 2)
  rw [fin3Diag_sub, inner_fin3Diag_left, map_sub, toMatrix_fin3Diag]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linarith

private theorem adjoint_fin3MidEntryMap (u : EuclideanSpace ℝ (Fin 1)) :
    LinearMap.adjoint fin3MidEntryMap u = fin3Diag (u.ofLp 0) 0 := by
  apply ext_inner_right ℝ; intro X
  rw [LinearMap.adjoint_inner_left, inner_fin3Diag_left, PiLp.inner_apply]
  simp [fin3MidEntryMap, RCLike.inner_apply, mul_comm]

private theorem fin3AlmObj_eq (X : Matrix.SymmFrobenius (Fin 3)) :
    almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 X =
      (1 / 2 : ℝ) * (X.toMatrix 1 1 + 1) ^ 2 := by
  rw [almSubObj_def, Optimization.metricProj_eq_self (mem_univ _), sub_self, norm_zero]
  have hnorm : ‖(1 : ℝ)⁻¹ • fin3DualTarget - (fin3MidEntryMap X - 0)‖ ^ 2 =
      (X.toMatrix 1 1 + 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, inv_one, one_smul, sub_zero,
      WithLp.ofLp_sub]
    dsimp [fin3DualTarget, fin3MidEntryMap]; ring
  rw [hnorm, inner_zero_left]; ring

private theorem fin3AlmGrad_eq (X : Matrix.SymmFrobenius (Fin 3)) :
    almSubGrad 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 X =
      fin3Diag (X.toMatrix 1 1 + 1) 0 := by
  rw [almSubGrad_apply, Optimization.metricProj_eq_self (mem_univ _), sub_self, smul_zero,
    add_zero, zero_add, one_smul, adjoint_fin3MidEntryMap]
  congr 1; simp [fin3DualTarget, fin3MidEntryMap]

private theorem rank_fin3Diag_zero_pos {c : ℝ} (hc : c ≠ 0) :
    (fin3Diag 0 c).toMatrix.rank = 1 := by
  classical
  rw [toMatrix_fin3Diag, Matrix.rank_diagonal, Fintype.card_subtype]
  have hflt : (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, c] i) ≠ 0) = {2} := by
    ext i; fin_cases i <;> simp [hc]
  rw [hflt, Finset.card_singleton]

private theorem rank_fin3Diag_pos_pos {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    (fin3Diag b c).toMatrix.rank = 2 := by
  classical
  rw [toMatrix_fin3Diag, Matrix.rank_diagonal, Fintype.card_subtype]
  have hflt : (Finset.univ.filter fun i : Fin 3 ↦ (![0, b, c] i) ≠ 0) = {1, 2} := by
    ext i; fin_cases i <;> simp [hb, hc]
  rw [hflt]; decide

private def fin3KerBasis : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.succ = j then 1 else 0

private theorem isKernelBasisMatrix_fin3KerBasis :
    IsKernelBasisMatrix fin3FaceMatrix fin3KerBasis := by
  rw [isKernelBasisMatrix_iff]
  refine ⟨fun u v huv ↦ ?_, ?_⟩
  · ext i
    have hi : (fin3KerBasisᵀ *ᵥ u) i.succ = (fin3KerBasisᵀ *ᵥ v) i.succ := congrFun huv i.succ
    fin_cases i <;>
      simpa [fin3KerBasis, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hi
  · ext x; rw [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hx0 ↦ ⟨![x 1, x 2], ?_⟩⟩
    · rintro ⟨w, rfl⟩; ext i; fin_cases i
      change (fin3FaceMatrix *ᵥ (fin3KerBasisᵀ *ᵥ w)) 0 = 0
      simp [fin3FaceMatrix, fin3KerBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have hx_zero : x 0 = 0 := by
        simpa [fin3FaceMatrix, Matrix.mulVec, dotProduct] using congrFun hx0 0
      ext j; change (fin3KerBasisᵀ *ᵥ ![x 1, x 2]) j = x j
      fin_cases j <;> simp [fin3KerBasis, Matrix.mulVec, dotProduct, hx_zero]

private theorem fin3OptStar_properties :
    fin3Diag 0 1 ∈
        (facialSubspace fin3FaceMatrix : Set _) ∩ (ProperCone.psdCone (Fin 3) : Set _) ∧
      (fin3Diag 0 1).toMatrix.rank = 1 ∧
      IsMinOn
        (cvxCompositeObj (almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0)
          fin3FaceMatrix)
        Set.univ (fin3Diag 0 1) ∧
      (0 : Matrix.SymmFrobenius (Fin 3)) ∈ intrinsicInterior ℝ
        (Optimization.erealSubdifferential
          (cvxCompositeObj (almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0)
            fin3FaceMatrix)
          (fin3Diag 0 1)) := by
  let Ω := (facialSubspace fin3FaceMatrix : Set (Matrix.SymmFrobenius (Fin 3))) ∩
    (ProperCone.psdCone (Fin 3) : Set _)
  have hXStar_mem : fin3Diag 0 1 ∈ Ω :=
    ⟨fin3Diag_mem_facialSubspace 0 1, fin3Diag_mem_psdCone le_rfl zero_le_one⟩
  have hXStar_rk : (fin3Diag 0 1).toMatrix.rank = 1 := rank_fin3Diag_zero_pos one_ne_zero
  have hX11 : (fin3Diag 0 1).toMatrix 1 1 = 0 := by simp [toMatrix_fin3Diag]
  have hminφ : IsMinOn (almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0) Ω
      (fin3Diag 0 1) := fun Y hY ↦ by
    change almSubObj _ _ _ _ _ _ _ (fin3Diag 0 1) ≤ almSubObj _ _ _ _ _ _ _ Y
    rw [fin3AlmObj_eq, fin3AlmObj_eq, hX11]
    nlinarith [diag_nonneg_of_mem_psdCone_fin3 hY.2 1]
  have hOpt := (isMinOn_cvxCompositeObj_univ_iff _ fin3FaceMatrix (fin3Diag 0 1)).mpr
    ⟨hXStar_mem, hminφ⟩
  have hconvφ := convexOn_almSubObj 0 fin3MidEntryMap 0 zero_le_one univ_nonempty isClosed_univ
    convex_univ fin3DualTarget 0
  have hgradStar := hasGradientAt_almSubObj (σ := 1) 0 fin3MidEntryMap 0 univ_nonempty
    isClosed_univ convex_univ fin3DualTarget 0 (fin3Diag 0 1)
  let ΘStar : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![(0 : ℝ), 1]) (Matrix.isSymm_diagonal _)
  have hΘStar_mat : ΘStar.toMatrix = Matrix.diagonal ![(0 : ℝ), 1] :=
    Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
  have hΘStar_psd : ΘStar ∈ ProperCone.psdCone (Fin 2) := by
    rw [ProperCone.mem_psdCone_iff, hΘStar_mat]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hLift : facialLiftMap fin3KerBasis ΘStar = fin3Diag 0 1 := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_facialLiftMap, hΘStar_mat, toMatrix_fin3Diag]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fin3KerBasis, Matrix.mul_apply, Fin.sum_univ_two]
  let S₂ := LinearMap.adjoint (facialLiftMap fin3KerBasis)
    (-almSubGrad 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3Diag 0 1))
  have hS₂_mat : S₂.toMatrix = Matrix.diagonal ![(-1 : ℝ), 0] := by
    dsimp [S₂]; rw [toMatrix_adjoint_facialLiftMap, map_neg, fin3AlmGrad_eq, hX11, zero_add,
      toMatrix_fin3Diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [fin3KerBasis, Matrix.mul_apply]
  have hS₂_ri : S₂ ∈ intrinsicInterior ℝ
      (Optimization.normalCone (ProperCone.psdCone (Fin 2) : Set _) ΘStar) := by
    rw [ProperCone.mem_intrinsicInterior_normalCone_psdCone_iff hΘStar_psd,
      normalCone_psdCone hΘStar_psd]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [ProperCone.mem_psdCone_iff, map_neg, hS₂_mat]
      have hpos : -Matrix.diagonal ![(-1 : ℝ), 0] = Matrix.diagonal ![(1 : ℝ), 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hpos]; exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · rw [hS₂_mat, hΘStar_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · have hId : (ΘStar - S₂).toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [map_sub, hΘStar_mat, hS₂_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hId]; exact Matrix.PosDef.one
  have hri_lift : -almSubGrad 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3Diag 0 1) ∈
      intrinsicInterior ℝ (Optimization.normalCone Ω (facialLiftMap fin3KerBasis ΘStar)) :=
    (mem_intrinsicInterior_normalCone_facial_iff isKernelBasisMatrix_fin3KerBasis hΘStar_psd).mpr
      hS₂_ri
  rw [hLift] at hri_lift
  exact ⟨hXStar_mem, hXStar_rk, hOpt,
    (zero_mem_intrinsicInterior_erealSubdifferential_cvxCompositeObj_iff hconvφ fin3FaceMatrix
      hXStar_mem hgradStar).mpr hri_lift⟩

private def fin3RStar : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 2 then 1 else 0

private noncomputable def fin3ShiftR (i : ℕ) : Matrix (Fin 3) (Fin 1) ℝ := by
  classical exact if Even i then fin3RStar else 0

private noncomputable def fin3ShiftXHat (i : ℕ) : Matrix.SymmFrobenius (Fin 3) :=
  bmOuter (fin3ShiftR i)

private noncomputable def fin3ShiftXSame (i : ℕ) : Matrix.SymmFrobenius (Fin 3) :=
  Optimization.metricProj
    ((facialSubspace fin3FaceMatrix : Set _) ∩ (ProperCone.psdCone (Fin 3) : Set _))
    (fin3ShiftXHat i -
      almSubGrad 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftXHat i))

private noncomputable def fin3ShiftXShift : ℕ → Matrix.SymmFrobenius (Fin 3)
  | 0 => 0
  | i + 1 => fin3ShiftXSame i

/-- Genuine-carrier index-shift counterexample on `Fin 3`: for a full-row-rank facial constraint
`A`, a smooth convex `almSubObj` instance admitting a nondegenerate rank-`1` global minimizer
`XStar` (`0 ∈ intrinsicInterior ℝ (erealSubdifferential F XStar)`), constant step size `t_i = 1`,
and low-rank / convex-lifting iterates satisfying `A * R i = 0`, non-increasing `bmSubObj`, and
the convex-lifting sufficient-decrease condition at every step, along `idx k = 2 * k`:
(1) under same-index `X i = metricProj Ω (XHat i - gradφ (XHat i))`, `X (idx k) → XStar` holds
whereas `(X (idx k + 1)).toMatrix.rank = 0 ≠ 1 = XStar.toMatrix.rank` for every `k`;
(2) under shifted `X (i + 1) = metricProj Ω (XHat i - gradφ (XHat i))`,
`(X (idx k + 1)).toMatrix.rank = XStar.toMatrix.rank` holds for every `k` whereas `X (idx k)`
fails to converge to `XStar`. -/
theorem thm_identify_index_shift_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 3) ℝ)
      (Q : Matrix.SymmFrobenius (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (y : EuclideanSpace ℝ (Fin 1))
      (XStar : Matrix.SymmFrobenius (Fin 3))
      (R : ℕ → Matrix (Fin 3) (Fin 1) ℝ)
      (XHat XSame XShift : ℕ → Matrix.SymmFrobenius (Fin 3))
      (idx : ℕ → ℕ),
      let Ω := (facialSubspace A : Set _) ∩ (ProperCone.psdCone (Fin 3) : Set _)
      let φ := almSubObj 0 Q 0 Set.univ 1 y 0
      let gradφ := almSubGrad 0 Q 0 Set.univ 1 y 0
      HasFullRowRank A ∧
        XStar ∈ Ω ∧
        XStar.toMatrix.rank = 1 ∧
        IsMinOn (cvxCompositeObj φ A) Set.univ XStar ∧
        (0 : Matrix.SymmFrobenius (Fin 3)) ∈
          intrinsicInterior ℝ (Optimization.erealSubdifferential (cvxCompositeObj φ A) XStar) ∧
        StrictMono idx ∧
        Filter.Tendsto (fun k ↦ XHat (idx k)) Filter.atTop (𝓝 XStar) ∧
        (∀ i, A * R i = 0 ∧ XHat i = bmOuter (R i) ∧
          bmSubObj 0 Q 0 Set.univ 1 y 0 (R (i + 1)) ≤ bmSubObj 0 Q 0 Set.univ 1 y 0 (R i)) ∧
        (∀ i, XSame i = Optimization.metricProj Ω (XHat i - gradφ (XHat i)) ∧
          φ (XSame (i + 1)) ≤ φ (XSame i) +
            inner ℝ (gradφ (XHat i)) (XSame (i + 1) - XHat i) +
            (1 / 2 : ℝ) * ‖XSame (i + 1) - XHat i‖ ^ 2) ∧
        Filter.Tendsto (fun k ↦ XSame (idx k)) Filter.atTop (𝓝 XStar) ∧
        (∀ k, (XSame (idx k + 1)).toMatrix.rank = 0 ∧
          (XSame (idx k + 1)).toMatrix.rank ≠ XStar.toMatrix.rank) ∧
        (∀ i, XShift (i + 1) = Optimization.metricProj Ω (XHat i - gradφ (XHat i)) ∧
          φ (XShift (i + 1)) ≤ φ (XShift i) +
            inner ℝ (gradφ (XHat i)) (XShift (i + 1) - XHat i) +
            (1 / 2 : ℝ) * ‖XShift (i + 1) - XHat i‖ ^ 2) ∧
        (∀ k, (XShift (idx k + 1)).toMatrix.rank = XStar.toMatrix.rank) ∧
        ¬ Filter.Tendsto (fun k ↦ XShift (idx k)) Filter.atTop (𝓝 XStar) := by
  classical
  refine ⟨fin3FaceMatrix, fin3MidEntryMap, fin3DualTarget, fin3Diag 0 1, fin3ShiftR,
    fin3ShiftXHat, fin3ShiftXSame, fin3ShiftXShift, fun k ↦ 2 * k, ?_⟩
  dsimp only
  obtain ⟨hXStar_mem, hXStar_rk, hOpt, hri⟩ := fin3OptStar_properties
  have hbm_RStar : bmOuter fin3RStar = fin3Diag 0 1 := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_bmOuter, toMatrix_fin3Diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [fin3RStar, Matrix.mul_apply]
  have hbm_zero : bmOuter (0 : Matrix (Fin 3) (Fin 1) ℝ) = 0 := by
    apply Matrix.SymmFrobenius.toMatrix_injective; rw [toMatrix_bmOuter, Matrix.zero_mul]; rfl
  have hXHat_val : ∀ i : ℕ, fin3ShiftXHat i = if Even i then fin3Diag 0 1 else 0 := fun i ↦ by
    simp only [fin3ShiftXHat, fin3ShiftR]; split_ifs <;> simp [hbm_RStar, hbm_zero]
  have hXHat_11 : ∀ i : ℕ, (fin3ShiftXHat i).toMatrix 1 1 = 0 := fun i ↦ by
    rw [hXHat_val i]; split_ifs <;> simp [toMatrix_fin3Diag]
  have hphi_XHat : ∀ i : ℕ,
      almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftXHat i) = 1 / 2 :=
    fun i ↦ by rw [fin3AlmObj_eq, hXHat_11 i]; norm_num
  have hPG_fixed : ∀ i : ℕ, fin3ShiftXSame i = fin3ShiftXHat i := fun i ↦ by
    rw [fin3ShiftXSame, fin3AlmGrad_eq, hXHat_11 i, zero_add, hXHat_val i]
    split_ifs
    · rw [fin3Diag_sub, zero_sub, sub_zero, metricProj_fin3Face_diag,
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), max_eq_left zero_le_one]
    · rw [← fin3Diag_zero_zero, fin3Diag_sub, zero_sub, sub_zero, metricProj_fin3Face_diag,
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), max_self]
  have hodd_two : ∀ k : ℕ, ¬ Even (2 * k + 1) := fun k ↦ by rw [Nat.even_iff]; omega
  have hLim_XHat : Filter.Tendsto (fun k ↦ fin3ShiftXHat (2 * k)) Filter.atTop
      (𝓝 (fin3Diag 0 1)) := by
    have heq : (fun k ↦ fin3ShiftXHat (2 * k)) = fun _ ↦ fin3Diag 0 1 := funext fun k ↦ by
      rw [hXHat_val (2 * k), ite_eq_left_iff.mpr (fun h ↦ False.elim (h (even_two_mul k)))]
    rw [heq]; exact tendsto_const_nhds
  have hLR : ∀ i, fin3FaceMatrix * fin3ShiftR i = 0 ∧ fin3ShiftXHat i = bmOuter (fin3ShiftR i) ∧
      bmSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftR (i + 1)) ≤
        bmSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftR i) := fun i ↦ by
    refine ⟨?_, rfl, ?_⟩
    · simp only [fin3ShiftR]; split_ifs
      · ext a b; fin_cases a; fin_cases b; simp [fin3FaceMatrix, fin3RStar, Matrix.mul_apply]
      · simp
    · rw [bmSubObj_def, bmSubObj_def, ← fin3ShiftXHat, ← fin3ShiftXHat, hphi_XHat, hphi_XHat]
  have hSame_step : ∀ i, fin3ShiftXSame i = Optimization.metricProj _ _ ∧
      almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftXSame (i + 1)) ≤
        almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftXSame i) +
          inner ℝ (almSubGrad 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftXHat i))
            (fin3ShiftXSame (i + 1) - fin3ShiftXHat i) +
          (1 / 2 : ℝ) * ‖fin3ShiftXSame (i + 1) - fin3ShiftXHat i‖ ^ 2 := fun i ↦ by
    refine ⟨rfl, ?_⟩
    rw [hPG_fixed (i + 1), hPG_fixed i, hphi_XHat, hphi_XHat, fin3AlmGrad_eq, hXHat_11 i,
      zero_add, inner_fin3Diag_left, map_sub]
    simp only [Matrix.sub_apply, hXHat_11 (i + 1), hXHat_11 i, sub_self, mul_zero, zero_mul,
      add_zero]
    linarith [show 0 ≤ (1 / 2 : ℝ) * ‖fin3ShiftXHat (i + 1) - fin3ShiftXHat i‖ ^ 2 by positivity]
  have hSame_lim : Filter.Tendsto (fun k ↦ fin3ShiftXSame (2 * k)) Filter.atTop
      (𝓝 (fin3Diag 0 1)) := hLim_XHat.congr fun k ↦ (hPG_fixed (2 * k)).symm
  have hSame_rk : ∀ k, (fin3ShiftXSame (2 * k + 1)).toMatrix.rank = 0 ∧
      (fin3ShiftXSame (2 * k + 1)).toMatrix.rank ≠ (fin3Diag 0 1).toMatrix.rank := fun k ↦ by
    have h0 : fin3ShiftXSame (2 * k + 1) = 0 := by
      rw [hPG_fixed (2 * k + 1), hXHat_val (2 * k + 1),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd_two k h))]
    rw [h0, map_zero, Matrix.rank_zero, hXStar_rk]; exact ⟨rfl, Nat.zero_ne_one⟩
  have hShift_step : ∀ i, fin3ShiftXShift (i + 1) = Optimization.metricProj _ _ ∧
      almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftXShift (i + 1)) ≤
        almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftXShift i) +
          inner ℝ (almSubGrad 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3ShiftXHat i))
            (fin3ShiftXShift (i + 1) - fin3ShiftXHat i) +
          (1 / 2 : ℝ) * ‖fin3ShiftXShift (i + 1) - fin3ShiftXHat i‖ ^ 2 := fun i ↦ by
    have hphi_sh : almSubObj 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0
        (fin3ShiftXShift i) = 1 / 2 := by
      cases i with
      | zero => rw [fin3ShiftXShift, fin3AlmObj_eq]; simp
      | succ m => rw [fin3ShiftXShift, hPG_fixed m, hphi_XHat m]
    refine ⟨rfl, ?_⟩
    rw [fin3ShiftXShift, hPG_fixed i, sub_self, inner_zero_right, norm_zero, hphi_XHat i, hphi_sh]
    norm_num
  have hShift_rk : ∀ k, (fin3ShiftXShift (2 * k + 1)).toMatrix.rank =
      (fin3Diag 0 1).toMatrix.rank := fun k ↦ by
    rw [fin3ShiftXShift, hPG_fixed (2 * k), hXHat_val (2 * k),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (even_two_mul k)))]
  have hShift_not_lim :
      ¬ Filter.Tendsto (fun k ↦ fin3ShiftXShift (2 * k)) Filter.atTop (𝓝 (fin3Diag 0 1)) := by
    have hzero_seq : ∀ k : ℕ, fin3ShiftXShift (2 * k) = 0 := fun k ↦ by
      cases k with
      | zero => rfl
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, fin3ShiftXShift, hPG_fixed (2 * m + 1),
          hXHat_val (2 * m + 1), ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd_two m h))]
    have hlim0 : Filter.Tendsto (fun k ↦ fin3ShiftXShift (2 * k)) Filter.atTop (𝓝 0) := by
      rw [funext hzero_seq]; exact tendsto_const_nhds
    intro hlimStar
    have h0eq : (0 : Matrix.SymmFrobenius (Fin 3)) = fin3Diag 0 1 :=
      tendsto_nhds_unique hlim0 hlimStar
    have h22 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h0eq) 2) 2
    simp [toMatrix_fin3Diag] at h22
  exact ⟨hasFullRowRank_fin3FaceMatrix, hXStar_mem, hXStar_rk, hOpt, hri,
    fun _ _ hab ↦ by dsimp only; omega, hLim_XHat, hLR, hSame_step, hSame_lim, hSame_rk,
    hShift_step, hShift_rk, hShift_not_lim⟩

private noncomputable def fin3DropXHat (k : ℕ) : Matrix.SymmFrobenius (Fin 3) :=
  fin3Diag (((k : ℝ) + 1)⁻¹ ^ 2) (1 + ((k : ℝ) + 1)⁻¹)

private noncomputable def fin3DropX (k : ℕ) : Matrix.SymmFrobenius (Fin 3) :=
  Optimization.metricProj
    ((facialSubspace fin3FaceMatrix : Set _) ∩ (ProperCone.psdCone (Fin 3) : Set _))
    (fin3DropXHat k -
      almSubGrad 0 fin3MidEntryMap 0 Set.univ 1 fin3DualTarget 0 (fin3DropXHat k))

/-- Intended-domain non-vacuity witness on `Fin 3` with genuine rank drop: on the full-row-rank
`Fin 3` `almSubObj` problem with nondegenerate rank-`1` minimizer `XStar = diag(0, 0, 1)`, the
feasible sequence `XHat k = diag(0, (k + 1)⁻² , 1 + (k + 1)⁻¹)` satisfies `(XHat k).rank = 2 > 1`
and `XHat k → XStar`, while a single projected-gradient step produces `X k ≠ XStar` converging to
`XStar` along `facialFixedRankPsdSet A 1` with `(X k).rank = 1 = XStar.rank` for every `k`. -/
theorem thm_identify_fin3_rank_drop_witness :
    ∃ (A : Matrix (Fin 1) (Fin 3) ℝ)
      (Q : Matrix.SymmFrobenius (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (y : EuclideanSpace ℝ (Fin 1))
      (XStar : Matrix.SymmFrobenius (Fin 3))
      (XHat X : ℕ → Matrix.SymmFrobenius (Fin 3)),
      let Ω := (facialSubspace A : Set _) ∩ (ProperCone.psdCone (Fin 3) : Set _)
      let φ := almSubObj 0 Q 0 Set.univ 1 y 0
      let gradφ := almSubGrad 0 Q 0 Set.univ 1 y 0
      HasFullRowRank A ∧
        XStar ∈ Ω ∧
        XStar.toMatrix.rank = 1 ∧
        Optimization.IsPartlySmoothAt (facialPsdIndicator A) (facialFixedRankPsdSet A 1) XStar ∧
        IsMinOn (cvxCompositeObj φ A) Set.univ XStar ∧
        (0 : Matrix.SymmFrobenius (Fin 3)) ∈
          intrinsicInterior ℝ (Optimization.erealSubdifferential (cvxCompositeObj φ A) XStar) ∧
        (∀ k, XHat k ∈ Ω ∧ (XHat k).toMatrix.rank = 2 ∧ XHat k ≠ XStar) ∧
        Filter.Tendsto XHat Filter.atTop (𝓝 XStar) ∧
        (∀ k, X k = Optimization.metricProj Ω (XHat k - gradφ (XHat k))) ∧
        (∀ k, X k ≠ XStar ∧ (X k).toMatrix.rank = 1 ∧ X k ∈ facialFixedRankPsdSet A 1) ∧
        Filter.Tendsto X Filter.atTop (𝓝 XStar) := by
  refine ⟨fin3FaceMatrix, fin3MidEntryMap, fin3DualTarget, fin3Diag 0 1, fin3DropXHat, fin3DropX,
    ?_⟩
  dsimp only
  obtain ⟨hXStar_mem, hXStar_rk, hOpt, hri⟩ := fin3OptStar_properties
  have hps : Optimization.IsPartlySmoothAt (facialPsdIndicator fin3FaceMatrix)
      (facialFixedRankPsdSet fin3FaceMatrix 1) (fin3Diag 0 1) := by
    have h := lem_partly_smooth_face_psd fin3FaceMatrix hXStar_mem
    rwa [hXStar_rk] at h
  have hε_pos : ∀ k : ℕ, 0 < ((k : ℝ) + 1)⁻¹ := fun k ↦ inv_pos.mpr (by positivity)
  have hε_lim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hX_explicit : ∀ k : ℕ, fin3DropX k = fin3Diag 0 (1 + ((k : ℝ) + 1)⁻¹) := fun k ↦ by
    rw [fin3DropX, fin3DropXHat]
    have h11 : (fin3Diag (((k : ℝ) + 1)⁻¹ ^ 2) (1 + ((k : ℝ) + 1)⁻¹)).toMatrix 1 1 =
        ((k : ℝ) + 1)⁻¹ ^ 2 := by simp [toMatrix_fin3Diag]
    rw [fin3AlmGrad_eq, h11, fin3Diag_sub,
      show ((k : ℝ) + 1)⁻¹ ^ 2 - (((k : ℝ) + 1)⁻¹ ^ 2 + 1) = -1 by ring, sub_zero,
      metricProj_fin3Face_diag, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
      max_eq_left (by linarith [hε_pos k] : 0 ≤ 1 + ((k : ℝ) + 1)⁻¹)]
  have hXHat_props : ∀ k, fin3DropXHat k ∈
        (facialSubspace fin3FaceMatrix : Set _) ∩ (ProperCone.psdCone (Fin 3) : Set _) ∧
      (fin3DropXHat k).toMatrix.rank = 2 ∧ fin3DropXHat k ≠ fin3Diag 0 1 := fun k ↦ by
    have hrk2 : (fin3DropXHat k).toMatrix.rank = 2 :=
      rank_fin3Diag_pos_pos (pow_ne_zero 2 (hε_pos k).ne') (by linarith [hε_pos k])
    refine ⟨⟨fin3Diag_mem_facialSubspace _ _,
      fin3Diag_mem_psdCone (sq_nonneg _) (by linarith [hε_pos k])⟩, hrk2, fun hEq ↦ ?_⟩
    have h2 := congrArg (fun M : Matrix.SymmFrobenius (Fin 3) ↦ M.toMatrix.rank) hEq
    rw [hrk2, hXStar_rk] at h2; omega
  have hXHat_lim : Filter.Tendsto fin3DropXHat Filter.atTop (𝓝 (fin3Diag 0 1)) :=
    tendsto_fin3Diag (by simpa using hε_lim.pow 2) (by simpa using tendsto_const_nhds.add hε_lim)
  have hX_props : ∀ k, fin3DropX k ≠ fin3Diag 0 1 ∧ (fin3DropX k).toMatrix.rank = 1 ∧
      fin3DropX k ∈ facialFixedRankPsdSet fin3FaceMatrix 1 := fun k ↦ by
    have hrk1 : (fin3DropX k).toMatrix.rank = 1 := by
      rw [hX_explicit k]; exact rank_fin3Diag_zero_pos (by linarith [hε_pos k])
    refine ⟨fun hEq ↦ ?_, hrk1, mem_facialFixedRankPsdSet_iff.mpr ⟨?_, ?_, hrk1⟩⟩
    · have h22 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hEq) 2) 2
      rw [hX_explicit k] at h22; simp [toMatrix_fin3Diag] at h22; linarith [hε_pos k]
    · rw [hX_explicit k]; exact fin3Diag_mem_facialSubspace _ _
    · rw [hX_explicit k]; exact fin3Diag_mem_psdCone le_rfl (by linarith [hε_pos k])
  have hX_lim : Filter.Tendsto fin3DropX Filter.atTop (𝓝 (fin3Diag 0 1)) :=
    (tendsto_fin3Diag tendsto_const_nhds (by simpa using tendsto_const_nhds.add hε_lim)).congr
      fun k ↦ (hX_explicit k).symm
  exact ⟨hasFullRowRank_fin3FaceMatrix, hXStar_mem, hXStar_rk, hps, hOpt, hri,
    hXHat_props, hXHat_lim, fun _ ↦ rfl, hX_props, hX_lim⟩

end Papers.arxiv_2512_06359
