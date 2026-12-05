module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kang Liu, Wei Peng, and Jianchen Hu, "Learning
based convex approximation for constrained parametric optimization", arXiv:2505.04037 (v1),
https://arxiv.org/abs/2505.04037v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.Optimization.InputConvexNetwork.UniversalApprox
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Strong

/-!
# Stability of Parametric Optimal Solution Mappings and ICNN Approximation Effectiveness

This module formalizes Section 5.2 and Appendix A.2 of Kang Liu, Wei Peng, and Jianchen Hu,
"Learning based convex approximation for constrained parametric optimization"
(`arXiv:2505.04037v1`):

1. **Berge Continuity for Parametric Minimization**:
   Minimization value function `correspondenceInf` and argmin correspondence
   `argminCorrespondence`, one-sided upper and lower semicontinuity under lower and upper
   hemicontinuity, full Berge value continuity and argmin upper hemicontinuity
   (`berge_min_continuous_and_upperHemicontinuous`), and continuity of unique optimal selectors
   (`continuous_of_argminCorrespondence_eq_singleton`).
2. **Linear-Strongly Convex Solution Mapping Sensitivity and Smoothness**:
   For $F_x(y) = \langle A x + b, y \rangle + \phi(y)$ with $m$-strongly convex $\phi$ ($m > 0$) on
   $Y \subseteq \mathbb{R}^d$, differentiability-free uniqueness and
   $(\lVert A \rVert_{\mathrm{op}} / m)$-Lipschitz sensitivity
   (`eq_of_isMinOn_linearStrongConvexObj`, `norm_sub_le_of_isMinOn_linearStrongConvexObj`), global
   attainment on nonempty closed convex $Y$ under lower semicontinuity
   (`existsUnique_isMinOn_linearStrongConvexObj`) and unconditionally on $\mathbb{R}^d$
   (`existsUnique_isMinOn_linearStrongConvexObj_univ`), global $C^1$ regularity with
   inverse-Hessian Jacobian formula in the unconstrained $C^2$ case
   (`contDiff_one_linearStrongConvexSol_univ`), and closed-form affine convex-and-concave solution
   mapping in the positive-definite quadratic case (`linearStrongConvexSol_quadratic_eq_affine`).
3. **ICNN Training as Best Empirical Convex Regression**:
   Empirical mean-squared error `empiricalMseLoss` on nonempty finite datasets, inclusion of
   nonnegative-weight ReLU `Ficnn`s in `contConvexMapSetOn` and `convexMapSetOn`, and
   arbitrary-accuracy approximation of optimal convex regression loss on compact convex domains
   (`exists_ficnn_empiricalMseLoss_le_add`, `sInf_icnnMapSet_eq_sInf_contConvexMapSetOn`) and
   globally on $\mathbb{R}^p$ (`exists_ficnn_empiricalMseLoss_le_add_univ`,
   `sInf_icnnMapSet_eq_sInf_convexMapSetOn_univ`).

## Main declarations

- `correspondenceInf`, `argminCorrespondence`, `upperSemicontinuous_correspondenceInf`,
  `lowerSemicontinuous_correspondenceInf`, `berge_min_continuous_and_upperHemicontinuous`,
  `continuous_of_argminCorrespondence_eq_singleton`.
- `linearStrongConvexObj`, `norm_sub_le_of_isMinOn_linearStrongConvexObj`,
  `existsUnique_isMinOn_linearStrongConvexObj`, `existsUnique_isMinOn_linearStrongConvexObj_univ`,
  `linearStrongConvexSol`, `lipschitzWith_linearStrongConvexSol`,
  `lipschitzWith_linearStrongConvexSol_matrix`,
  `counterexample_strongConvexOn_compact_no_minimizer`, `gradFDerivEquiv`,
  `contDiff_one_linearStrongConvexSol_univ`, `quadraticLinearStrongConvexAffineMap`,
  `linearStrongConvexSol_quadratic_eq_affine`.
- `empiricalMseLoss`, `convexMapSetOn`, `contConvexMapSetOn`, `icnnMapSet`,
  `exists_ficnn_empiricalMseLoss_le_add`, `sInf_icnnMapSet_eq_sInf_contConvexMapSetOn`,
  `exists_ficnn_empiricalMseLoss_le_add_univ`, `sInf_icnnMapSet_eq_sInf_convexMapSetOn_univ`.

## Source correspondence

Source file: `neurips_2025.tex` (`arXiv:2505.04037v1`), Section 5.2
(lines 390–401) and Appendix A.2 (`\label{app:effectiveness_proofs}`, lines 751–914):

- Theorem A.8 (`\label{thm:berge_corollary_app}`, lines 760–808; Section 5.2, line 393):
  `correspondenceInf`, `argminCorrespondence`, `argminCorrespondence_nonempty`,
  `isCompact_argminCorrespondence`, `upperSemicontinuous_correspondenceInf`,
  `lowerSemicontinuous_correspondenceInf`, `berge_min_continuous_and_upperHemicontinuous`,
  `berge_min_continuous_and_upperHemicontinuous_of_continuousOn_graph`,
  `continuous_of_argminCorrespondence_eq_singleton`.
- Theorem A.9 (`\label{thm:convex_mapping_app}`, lines 814–865; Section 5.2, line 396):
  `linearStrongConvexObj`, `eq_of_isMinOn_linearStrongConvexObj`,
  `norm_sub_le_of_isMinOn_linearStrongConvexObj`, `existsUnique_isMinOn_linearStrongConvexObj`,
  `existsUnique_isMinOn_linearStrongConvexObj_univ`, `linearStrongConvexSol`,
  `lipschitzWith_linearStrongConvexSol`, `norm_linearStrongConvexSol_matrix_sub_le`,
  `lipschitzWith_linearStrongConvexSol_matrix`,
  `counterexample_strongConvexOn_compact_no_minimizer`,
  `contDiff_one_linearStrongConvexSol_univ`, `linearStrongConvexSol_quadratic_eq_affine`.
- Theorem A.10 (`\label{thm:icnn_convex_regression_app}`, lines 867–913; Section 5.2, lines
  398–400): `empiricalMseLoss`, `convexMapSetOn`, `contConvexMapSetOn`, `icnnMapSet`,
  `icnnMapSet_subset_contConvexMapSetOn`, `sInf_convexMapSetOn_le_sInf_icnnMapSet`,
  `exists_ficnn_empiricalMseLoss_le_add`, `exists_ficnn_empiricalMseLoss_le_add_of_isMinOn`,
  `sInf_icnnMapSet_eq_sInf_contConvexMapSetOn`, `exists_ficnn_empiricalMseLoss_le_add_univ`,
  `sInf_icnnMapSet_eq_sInf_convexMapSetOn_univ`.

## Formalization Notes

- **Boundary lower semicontinuity for constrained attainment in Theorem A.9**
  (`arXiv:2505.04037v1`, Appendix A.2, Theorem A.9, lines
  818–819 and 827): on a general closed or compact convex subset $Y \subseteq \mathbb{R}^d$ with
  boundary, $m$-strong convexity ($m > 0$) alone permits upward boundary jumps that prevent minimum
  attainment, as witnessed by `counterexample_strongConvexOn_compact_no_minimizer` on
  $Y = [0, 1] \subseteq \mathbb{R}^1$ with
  $\phi(y) = \tfrac{1}{2}\lVert y \rVert^2 + \mathbf{1}_{y_0 = 0}$. Uniqueness and the
  $(\lVert A \rVert_{\mathrm{op}} / m)$-Lipschitz bound hold for any attained minimizers without
  extra regularity (`norm_sub_le_of_isMinOn_linearStrongConvexObj`), constrained global attainment
  holds under `LowerSemicontinuousOn φ Y` (`existsUnique_isMinOn_linearStrongConvexObj`), and
  unconstrained attainment on $Y = \mathbb{R}^d$ holds unconditionally
  (`existsUnique_isMinOn_linearStrongConvexObj_univ`).
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped Gradient NNReal

namespace Papers.arxiv_2505_04037

open Optimization

/-! ### 1. Continuity Properties of Parametric Minimization from Berge's Theorem -/

section BergeMinimization

section BasicAPI
variable {X A : Type*}

/-- Optimal value function $v(x) = \inf \{f(x, y) \mid y \in Y(x)\}$ of a parametric minimization
problem, guarded in order bounds via `(Y x).Nonempty` and `BddBelow` or `IsCompact (Y x)`. -/
noncomputable def correspondenceInf (Y : X → Set A) (f : X → A → ℝ) (x : X) : ℝ :=
  sInf (f x '' Y x)

lemma correspondenceInf_def (Y : X → Set A) (f : X → A → ℝ) :
    correspondenceInf Y f = fun x ↦ sInf (f x '' Y x) := rfl

@[simp, grind =]
lemma correspondenceInf_apply (Y : X → Set A) (f : X → A → ℝ) (x : X) :
    correspondenceInf Y f x = sInf (f x '' Y x) := rfl

/-- Duality bridge expressing `Optimization.correspondenceInf` via `MeasureTheory.correspondenceSup`
for the negated objective. -/
lemma correspondenceInf_eq_neg_correspondenceSup (Y : X → Set A) (f : X → A → ℝ) (x : X) :
    correspondenceInf Y f x = -MeasureTheory.correspondenceSup Y (fun x y ↦ -f x y) x := by
  rw [correspondenceInf_apply, MeasureTheory.correspondenceSup_apply, Real.sInf_def]
  congr 2; ext r; simp only [Set.mem_neg, mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by linarith⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by linarith⟩⟩

/-- Optimal solution correspondence
$S(x) = \{y \in Y(x) \mid \mathrm{IsMinOn}\ (f\ x)\ (Y\ x)\ y\}$. -/
def argminCorrespondence (Y : X → Set A) (f : X → A → ℝ) (x : X) : Set A :=
  {y : A | y ∈ Y x ∧ IsMinOn (f x) (Y x) y}

lemma argminCorrespondence_def (Y : X → Set A) (f : X → A → ℝ) (x : X) :
    argminCorrespondence Y f x = {y : A | y ∈ Y x ∧ IsMinOn (f x) (Y x) y} := rfl

@[simp, grind =]
lemma mem_argminCorrespondence_iff {Y : X → Set A} {f : X → A → ℝ} {x : X} {y : A} :
    y ∈ argminCorrespondence Y f x ↔ y ∈ Y x ∧ IsMinOn (f x) (Y x) y := Iff.rfl

/-- Duality bridge identifying `Optimization.argminCorrespondence` with
`MeasureTheory.argmaxCorrespondence` for the negated objective. -/
lemma argminCorrespondence_eq_argmaxCorrespondence (Y : X → Set A) (f : X → A → ℝ) (x : X) :
    argminCorrespondence Y f x = MeasureTheory.argmaxCorrespondence Y (fun x y ↦ -f x y) x := by
  ext y; simp only [mem_argminCorrespondence_iff, MeasureTheory.mem_argmaxCorrespondence_iff,
    isMinOn_iff, isMaxOn_iff, neg_le_neg_iff]

/-- Lower bound $c \le \mathrm{correspondenceInf}\ Y\ f\ x$ on a nonempty feasible fiber $Y(x)$. -/
lemma le_correspondenceInf_of_forall_le {Y : X → Set A} {f : X → A → ℝ} {x : X} {c : ℝ}
    (hne : (Y x).Nonempty) (h : ∀ y ∈ Y x, c ≤ f x y) : c ≤ correspondenceInf Y f x :=
  le_csInf (hne.image (f x)) (forall_mem_image.mpr h)

/-- Upper bound $\mathrm{correspondenceInf}\ Y\ f\ x \le f(x, y)$ when $f(x, Y(x))$ is bounded
below and $y \in Y(x)$. -/
lemma correspondenceInf_le_of_mem_of_bddBelow {Y : X → Set A} {f : X → A → ℝ} {x : X} {y : A}
    (hbdd : BddBelow (f x '' Y x)) (hy : y ∈ Y x) : correspondenceInf Y f x ≤ f x y :=
  csInf_le hbdd (mem_image_of_mem (f x) hy)
end BasicAPI

section CompactSlice
variable {X A : Type*} [TopologicalSpace A] {Y : X → Set A} {f : X → A → ℝ} {x : X} {y : A}

/-- If $Y(x)$ is compact and $f(x, \cdot)$ is continuous on $Y(x)$, then $y \in S(x)$ if and only
if $y \in Y(x)$ and $f(x, y) = \mathrm{correspondenceInf}\ Y\ f\ x$. -/
theorem mem_argminCorrespondence_iff_eq_correspondenceInf (hcomp : IsCompact (Y x))
    (hf : ContinuousOn (f x) (Y x)) :
    y ∈ argminCorrespondence Y f x ↔ y ∈ Y x ∧ f x y = correspondenceInf Y f x := by
  have hle : ∀ z ∈ Y x, correspondenceInf Y f x ≤ f x z := fun _ hz ↦
    correspondenceInf_le_of_mem_of_bddBelow (hcomp.bddBelow_image hf) hz
  refine ⟨fun hy ↦ ⟨hy.1, le_antisymm (le_correspondenceInf_of_forall_le ⟨y, hy.1⟩ hy.2)
    (hle y hy.1)⟩, fun ⟨hy, heq⟩ ↦ ⟨hy, isMinOn_iff.mpr fun z hz ↦ heq ▸ hle z hz⟩⟩

/-- Weierstrass nonemptiness of $S(x)$ on a nonempty compact feasible fiber $Y(x)$. -/
theorem argminCorrespondence_nonempty (hne : (Y x).Nonempty) (hcomp : IsCompact (Y x))
    (hf : ContinuousOn (f x) (Y x)) : (argminCorrespondence Y f x).Nonempty :=
  (hcomp.exists_isMinOn hne hf).imp fun _ hy ↦ hy

/-- Compactness of $S(x)$ when $Y(x)$ is compact and $f(x, \cdot)$ is continuous on $Y(x)$. -/
theorem isCompact_argminCorrespondence (hcomp : IsCompact (Y x)) (hf : ContinuousOn (f x) (Y x)) :
    IsCompact (argminCorrespondence Y f x) := by
  have hclosed_sub : IsClosed {z : ↥(Y x) | f x z.1 ≤ correspondenceInf Y f x} :=
    isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  have : CompactSpace ↥(Y x) := isCompact_iff_compactSpace.mp hcomp
  have heq : Subtype.val '' {z : ↥(Y x) | f x z.1 ≤ correspondenceInf Y f x} =
      argminCorrespondence Y f x := by
    ext z; rw [mem_image, mem_argminCorrespondence_iff_eq_correspondenceInf hcomp hf]
    exact ⟨fun ⟨⟨z, hzY⟩, hle, hzv⟩ ↦ hzv ▸ ⟨hzY, le_antisymm hle
      (correspondenceInf_le_of_mem_of_bddBelow (hcomp.bddBelow_image hf) hzY)⟩,
      fun ⟨hzY, heq⟩ ↦ ⟨⟨z, hzY⟩, heq.le, rfl⟩⟩
  exact heq ▸ hclosed_sub.isCompact.image continuous_subtype_val
end CompactSlice

section SemicontinuityAndBerge
variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] {Y : X → Set A} {f : X → A → ℝ}

private lemma exists_open_prod_of_continuousOn_graph {g : X × A → ℝ}
    (hg : ContinuousOn g (SetValuedMap.graph Y)) {x : X} {y : A} (hy : y ∈ Y x)
    {W : Set ℝ} (hW : W ∈ 𝓝 (g (x, y))) :
    ∃ (Vx : Set X) (Uy : Set A), IsOpen Vx ∧ x ∈ Vx ∧ IsOpen Uy ∧ y ∈ Uy ∧
      ∀ x' ∈ Vx, ∀ y' ∈ Y x' ∩ Uy, g (x', y') ∈ W := by
  obtain ⟨O, hO, hO_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hg (x, y) (SetValuedMap.mem_graph_iff.mpr hy) hW)
  obtain ⟨Vx, Uy, hVx_open, hxVx, hUy_open, hyUy, hprod⟩ := mem_nhds_prod_iff'.mp hO
  exact ⟨Vx, Uy, hVx_open, hxVx, hUy_open, hyUy, fun _ hx' _ hy' ↦
    hO_sub ⟨hprod ⟨hx', hy'.2⟩, SetValuedMap.mem_graph_iff.mpr hy'.1⟩⟩

/-- Upper semicontinuity of $v(x) = \inf_{y \in Y(x)} f(x, y)$ when $Y$ has nonempty fibers, each
fiber image $f(x, Y(x))$ is bounded below, $Y$ is lower hemicontinuous, and $f$ is continuous on
$\mathrm{graph}(Y)$. -/
theorem upperSemicontinuous_correspondenceInf_of_bddBelow (hne : ∀ x, (Y x).Nonempty)
    (hbdd : ∀ x, BddBelow (f x '' Y x)) (hlhc : LowerHemicontinuous Y)
    (hf : ContinuousOn (Function.uncurry f) (SetValuedMap.graph Y)) :
    UpperSemicontinuous (correspondenceInf Y f) := by
  intro x b hb
  obtain ⟨_, ⟨y, hyY, rfl⟩, hy_lt⟩ := Real.lt_sInf_add_pos ((hne x).image (f x)) (sub_pos.mpr hb)
  have hfy_lt : Function.uncurry f (x, y) < b := by
    change f x y < b; linarith [correspondenceInf_apply Y f x]
  obtain ⟨Vx, Uy, hVx_open, hxVx, hUy_open, hyUy, hsub⟩ :=
    exists_open_prod_of_continuousOn_graph hf hyY (isOpen_Iio.mem_nhds hfy_lt)
  filter_upwards [hVx_open.mem_nhds hxVx,
      (lowerHemicontinuousAt_iff.mp (hlhc x)) Uy hUy_open ⟨y, hyY, hyUy⟩] with
    x' hx'Vx ⟨y', hy'Y, hy'Uy⟩
  exact (correspondenceInf_le_of_mem_of_bddBelow (hbdd x') hy'Y).trans_lt
    (hsub x' hx'Vx y' ⟨hy'Y, hy'Uy⟩)

/-- Upper semicontinuity of $v(x) = \inf_{y \in Y(x)} f(x, y)$ for nonempty compact-valued lower
hemicontinuous correspondences and jointly continuous objectives. -/
theorem upperSemicontinuous_correspondenceInf (hne : ∀ x, (Y x).Nonempty)
    (hcomp : ∀ x, IsCompact (Y x)) (hlhc : LowerHemicontinuous Y)
    (hf : Continuous (Function.uncurry f)) : UpperSemicontinuous (correspondenceInf Y f) :=
  upperSemicontinuous_correspondenceInf_of_bddBelow hne
    (fun x ↦ (hcomp x).bddBelow_image
      (MeasureTheory.continuousOn_slice_of_continuousOn_graph hf.continuousOn x))
    hlhc hf.continuousOn

/-- Lower semicontinuity of $v(x) = \inf_{y \in Y(x)} f(x, y)$ when $Y$ has nonempty compact
fibers, $Y$ is upper hemicontinuous, and $f$ is continuous on $\mathrm{graph}(Y)$. -/
theorem lowerSemicontinuous_correspondenceInf_of_continuousOn_graph (hne : ∀ x, (Y x).Nonempty)
    (hcomp : ∀ x, IsCompact (Y x)) (huhc : UpperHemicontinuous Y)
    (hf : ContinuousOn (Function.uncurry f) (SetValuedMap.graph Y)) :
    LowerSemicontinuous (correspondenceInf Y f) := by
  intro x a ha
  let c : ℝ := (a + correspondenceInf Y f x) / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hcv : c < correspondenceInf Y f x := by dsimp only [c]; linarith
  have hlocal : ∀ y : A, ∃ (Vx : Set X) (Uy : Set A), IsOpen Vx ∧ x ∈ Vx ∧ IsOpen Uy ∧
      (y ∈ Y x → y ∈ Uy ∧ ∀ x' ∈ Vx, ∀ y' ∈ Y x' ∩ Uy, c ≤ f x' y') := fun y ↦ by
    by_cases hy : y ∈ Y x
    · have hle := correspondenceInf_le_of_mem_of_bddBelow ((hcomp x).bddBelow_image
        (MeasureTheory.continuousOn_slice_of_continuousOn_graph hf x)) hy
      obtain ⟨Vx, Uy, hVx, hx, hUy, hyUy, hsub⟩ :=
        exists_open_prod_of_continuousOn_graph hf hy (isOpen_Ioi.mem_nhds (hcv.trans_le hle))
      exact ⟨Vx, Uy, hVx, hx, hUy, fun _ ↦ ⟨hyUy, fun x' hx' y' hy' ↦ (hsub x' hx' y' hy').le⟩⟩
    · exact ⟨univ, univ, isOpen_univ, mem_univ x, isOpen_univ, fun h ↦ (hy h).elim⟩
  choose Vx Uy hVx_open hxVx hUy_open hbound using hlocal
  obtain ⟨s, hs_sub, hs_fin, hs_cover⟩ := (hcomp x).elim_finite_subcover_image
    (fun y _ ↦ hUy_open y) (fun y hy ↦ mem_biUnion hy (hbound y hy).1)
  filter_upwards [huhc.forall_isOpen x (⋃ y ∈ s, Uy y)
      (_root_.isOpen_biUnion fun y _ ↦ hUy_open y) hs_cover,
    (biInter_mem hs_fin).mpr fun y _ ↦ (hVx_open y).mem_nhds (hxVx y)] with x' hx'₀ hx'₁
  refine hac.trans_le (le_correspondenceInf_of_forall_le (hne x') fun y' hy' ↦ ?_)
  obtain ⟨y, hys, hy'Uy⟩ := mem_iUnion₂.mp (hx'₀ hy')
  exact (hbound y (hs_sub hys)).2 x' (mem_iInter₂.mp hx'₁ y hys) y' ⟨hy', hy'Uy⟩

/-- Lower semicontinuity of $v(x) = \inf_{y \in Y(x)} f(x, y)$ for nonempty compact-valued upper
hemicontinuous correspondences and jointly continuous objectives. -/
theorem lowerSemicontinuous_correspondenceInf (hne : ∀ x, (Y x).Nonempty)
    (hcomp : ∀ x, IsCompact (Y x)) (huhc : UpperHemicontinuous Y)
    (hf : Continuous (Function.uncurry f)) : LowerSemicontinuous (correspondenceInf Y f) :=
  lowerSemicontinuous_correspondenceInf_of_continuousOn_graph hne hcomp huhc hf.continuousOn

/-- **Berge's theorem for parametric minimization (graph continuity)**: if
$Y : X \to \mathcal{P}(A)$ is a continuous correspondence and $f : X \to A \to \mathbb{R}$ is
continuous on $\mathrm{graph}(Y)$, then every argmin fiber $S(x)$ is nonempty and compact, $v(x)$
is continuous on $X$, and $S(x)$ is upper hemicontinuous. -/
theorem berge_min_continuous_and_upperHemicontinuous_of_continuousOn_graph
    (hY : MeasureTheory.IsContinuousCorrespondence Y)
    (hf : ContinuousOn (Function.uncurry f) (SetValuedMap.graph Y)) :
    (∀ x, (argminCorrespondence Y f x).Nonempty ∧ IsCompact (argminCorrespondence Y f x)) ∧
      Continuous (correspondenceInf Y f) ∧ UpperHemicontinuous (argminCorrespondence Y f) := by
  refine ⟨fun x ↦
      ⟨argminCorrespondence_nonempty (hY.nonempty x) (hY.isCompact x)
          (MeasureTheory.continuousOn_slice_of_continuousOn_graph hf x),
        isCompact_argminCorrespondence (hY.isCompact x)
          (MeasureTheory.continuousOn_slice_of_continuousOn_graph hf x)⟩,
    continuous_iff_lower_upperSemicontinuous.mpr
      ⟨lowerSemicontinuous_correspondenceInf_of_continuousOn_graph hY.nonempty hY.isCompact
          hY.upperHemicontinuous hf,
        upperSemicontinuous_correspondenceInf_of_bddBelow hY.nonempty
          (fun x ↦ (hY.isCompact x).bddBelow_image
            (MeasureTheory.continuousOn_slice_of_continuousOn_graph hf x))
          hY.lowerHemicontinuous hf⟩, ?_⟩
  rw [show argminCorrespondence Y f = MeasureTheory.argmaxCorrespondence Y (fun x y ↦ -f x y) from
    funext fun x ↦ argminCorrespondence_eq_argmaxCorrespondence Y f x]
  exact MeasureTheory.upperHemicontinuous_argmaxCorrespondence_of_continuousOn_graph hY
    (F := fun x y ↦ -f x y) hf.neg

/-- **Berge's theorem for parametric minimization**: if $Y : X \to \mathcal{P}(A)$ is a continuous
correspondence and $f : X \to A \to \mathbb{R}$ is jointly continuous on $X \times A$, then every
argmin fiber $S(x)$ is nonempty and compact, $v(x)$ is continuous on $X$, and $S(x)$ is upper
hemicontinuous. -/
theorem berge_min_continuous_and_upperHemicontinuous
    (hY : MeasureTheory.IsContinuousCorrespondence Y) (hf : Continuous (Function.uncurry f)) :
    (∀ x, (argminCorrespondence Y f x).Nonempty ∧ IsCompact (argminCorrespondence Y f x)) ∧
      Continuous (correspondenceInf Y f) ∧ UpperHemicontinuous (argminCorrespondence Y f) :=
  berge_min_continuous_and_upperHemicontinuous_of_continuousOn_graph hY hf.continuousOn

/-- If $Y$ is a continuous correspondence, $f$ is continuous on $\mathrm{graph}(Y)$, and
$S(x) = \{y^*(x)\}$ is a singleton for every $x \in X$, then $y^* : X \to A$ is continuous. -/
theorem continuous_of_argminCorrespondence_eq_singleton_of_continuousOn_graph {yStar : X → A}
    (hY : MeasureTheory.IsContinuousCorrespondence Y)
    (hf : ContinuousOn (Function.uncurry f) (SetValuedMap.graph Y))
    (hyStar : ∀ x, argminCorrespondence Y f x = {yStar x}) : Continuous yStar :=
  MeasureTheory.continuous_of_argmaxCorrespondence_eq_singleton_of_continuousOn_graph hY
    (F := fun x y ↦ -f x y) hf.neg
    fun x ↦ by rw [← argminCorrespondence_eq_argmaxCorrespondence, hyStar x]

/-- If $Y$ is a continuous correspondence, $f$ is jointly continuous on $X \times A$, and
$S(x) = \{y^*(x)\}$ is a singleton for every $x \in X$, then $y^* : X \to A$ is continuous. -/
theorem continuous_of_argminCorrespondence_eq_singleton {yStar : X → A}
    (hY : MeasureTheory.IsContinuousCorrespondence Y) (hf : Continuous (Function.uncurry f))
    (hyStar : ∀ x, argminCorrespondence Y f x = {yStar x}) : Continuous yStar :=
  continuous_of_argminCorrespondence_eq_singleton_of_continuousOn_graph hY hf.continuousOn hyStar
end SemicontinuityAndBerge

end BergeMinimization

/-! ### 2. Solution Mapping Properties for Linear-Strongly Convex Parametric Problems -/

section LinearStronglyConvex

section ObjectiveAndSensitivity
variable {p d : ℕ}

/-- Parametric linear-strongly convex objective $F_x(y) = \langle A x + b, y \rangle + \phi(y)$
for $x \in \mathbb{R}^p$ (`EuclideanSpace ℝ (Fin p)`) and $y \in \mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`). -/
noncomputable def linearStrongConvexObj
    (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ (A x + b) y + φ y

lemma linearStrongConvexObj_def (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin d)) :
    linearStrongConvexObj A b φ x y = inner ℝ (A x + b) y + φ y := rfl

@[simp, grind =]
lemma linearStrongConvexObj_apply (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin d)) :
    linearStrongConvexObj A b φ x y = inner ℝ (A x + b) y + φ y := rfl

section FixedOperator
variable {A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : EuclideanSpace ℝ (Fin d)} {Y : Set (EuclideanSpace ℝ (Fin d))} {m : ℝ}
  {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Adding $y \mapsto \langle A x + b, y \rangle$ preserves $m$-strong convexity on $Y$. -/
theorem strongConvexOn_linearStrongConvexObj
    (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (hφ : StrongConvexOn Y m φ) (x : EuclideanSpace ℝ (Fin p)) :
    StrongConvexOn Y m (linearStrongConvexObj A b φ x) := by
  refine ⟨hφ.1, fun u hu v hv α β hα hβ hαβ ↦ ?_⟩
  have hsc := hφ.2 hu hv hα hβ hαβ
  simp only [linearStrongConvexObj_apply, inner_add_right, real_inner_smul_right, smul_eq_mul]
    at hsc ⊢
  linarith

/-- **Differentiability-free Lipschitz sensitivity of minimizers**: for $0 < m$, any $m$-strongly
convex $\phi$ on $Y \subseteq \mathbb{R}^d$, and any minimizers $y_1 \in Y$ at $x_1$ and
$y_2 \in Y$ at $x_2$ of `linearStrongConvexObj A b φ`, one has
$\lVert y_1 - y_2 \rVert \le (\lVert A \rVert / m) \lVert x_1 - x_2 \rVert$. -/
theorem norm_sub_le_of_isMinOn_linearStrongConvexObj {x₁ x₂ : EuclideanSpace ℝ (Fin p)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hφ : StrongConvexOn Y m φ)
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (hmin₁ : IsMinOn (linearStrongConvexObj A b φ x₁) Y y₁)
    (hmin₂ : IsMinOn (linearStrongConvexObj A b φ x₂) Y y₂) :
    ‖y₁ - y₂‖ ≤ (‖A‖ / m) * ‖x₁ - x₂‖ := by
  set S : ℝ := m * ‖y₁ - y₂‖ ^ 2
  set R : ℝ := inner ℝ (A (x₁ - x₂)) (y₂ - y₁)
  have hSR_t : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) * S ≤ R := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    let z₁ := (1 - t) • y₁ + t • y₂; let z₂ := (1 - t) • y₂ + t • y₁
    have hopt₁ := isMinOn_iff.mp hmin₁ z₁ (hφ.1 hy₁ hy₂ ht1 ht0 hsum)
    have hopt₂ := isMinOn_iff.mp hmin₂ z₂ (hφ.1 hy₂ hy₁ ht1 ht0 hsum)
    have hsc₁ := hφ.2 hy₁ hy₂ ht1 ht0 hsum
    have hsc₂ := hφ.2 hy₂ hy₁ ht1 ht0 hsum
    simp only [linearStrongConvexObj_apply] at hopt₁ hopt₂
    simp only [smul_eq_mul, norm_sub_rev y₂ y₁] at hsc₁ hsc₂
    have hin₁ : inner ℝ (A x₁ + b) z₁ - inner ℝ (A x₁ + b) y₁ =
        t * inner ℝ (A x₁ + b) (y₂ - y₁) := by
      rw [← inner_sub_right, show z₁ - y₁ = t • (y₂ - y₁) by dsimp only [z₁]; module,
        real_inner_smul_right]
    have hin₂ : inner ℝ (A x₂ + b) z₂ - inner ℝ (A x₂ + b) y₂ =
        -t * inner ℝ (A x₂ + b) (y₂ - y₁) := by
      rw [← inner_sub_right, show z₂ - y₂ = (-t) • (y₂ - y₁) by dsimp only [z₂]; module,
        real_inner_smul_right]
    have hin_diff : inner ℝ (A x₁ + b) (y₂ - y₁) - inner ℝ (A x₂ + b) (y₂ - y₁) = R := by
      rw [← inner_sub_left, show (A x₁ + b) - (A x₂ + b) = A (x₁ - x₂) by rw [map_sub]; abel]
    have hmul : t * ((1 - t) * S) ≤ t * R := by
      dsimp only [S]; nlinarith [hopt₁, hopt₂, hsc₁, hsc₂, hin₁, hin₂, hin_diff]
    exact le_of_mul_le_mul_left hmul ht.1
  have hSR : S ≤ R := by
    by_contra hlt; push Not at hlt
    have hhalf := hSR_t (1 / 2) ⟨by norm_num, by norm_num⟩
    have hS_pos : 0 < S := by linarith
    let t₀ : ℝ := (S - R) / (2 * S)
    have ht₀_eval : (1 - t₀) * S = S - (S - R) / 2 := by dsimp only [t₀]; field_simp
    have hcontra := hSR_t t₀ ⟨div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩
    linarith [ht₀_eval]
  have hR_bound : R ≤ (‖A‖ * ‖x₁ - x₂‖) * ‖y₁ - y₂‖ :=
    calc R = inner ℝ (A (x₁ - x₂)) (y₂ - y₁) := rfl
      _ ≤ ‖A (x₁ - x₂)‖ * ‖y₂ - y₁‖ := real_inner_le_norm _ _
      _ = ‖A (x₁ - x₂)‖ * ‖y₁ - y₂‖ := by rw [norm_sub_rev]
      _ ≤ (‖A‖ * ‖x₁ - x₂‖) * ‖y₁ - y₂‖ :=
          mul_le_mul_of_nonneg_right (A.le_opNorm (x₁ - x₂)) (norm_nonneg _)
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp only [sub_self, norm_zero]; positivity
  · have hsq : (m * ‖y₁ - y₂‖) * ‖y₁ - y₂‖ ≤ (‖A‖ * ‖x₁ - x₂‖) * ‖y₁ - y₂‖ := by
      simpa only [S, sq, mul_assoc] using hSR.trans hR_bound
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
    exact le_of_mul_le_mul_right hsq (norm_sub_pos_iff.mpr hne)

/-- **Uniqueness of minimizers**: for $0 < m$ and $m$-strongly convex $\phi$ on $Y$,
`linearStrongConvexObj A b φ x` admits at most one minimizer on $Y$. -/
theorem eq_of_isMinOn_linearStrongConvexObj {x : EuclideanSpace ℝ (Fin p)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hφ : StrongConvexOn Y m φ)
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (hmin₁ : IsMinOn (linearStrongConvexObj A b φ x) Y y₁)
    (hmin₂ : IsMinOn (linearStrongConvexObj A b φ x) Y y₂) : y₁ = y₂ := by
  have hle := norm_sub_le_of_isMinOn_linearStrongConvexObj hm hφ hy₁ hy₂ hmin₁ hmin₂
  simp only [sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Any two parametric solution selectors minimizing `linearStrongConvexObj A b φ` on $Y$ for all
$x$ are identical. -/
theorem eq_of_forall_isMinOn_linearStrongConvexObj
    {yStar₁ yStar₂ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hφ : StrongConvexOn Y m φ)
    (h₁ : ∀ x, yStar₁ x ∈ Y ∧ IsMinOn (linearStrongConvexObj A b φ x) Y (yStar₁ x))
    (h₂ : ∀ x, yStar₂ x ∈ Y ∧ IsMinOn (linearStrongConvexObj A b φ x) Y (yStar₂ x)) :
    yStar₁ = yStar₂ :=
  funext fun x ↦ eq_of_isMinOn_linearStrongConvexObj hm hφ (h₁ x).1 (h₂ x).1 (h₁ x).2 (h₂ x).2

/-- Any parametric optimal selector $y^* : \mathbb{R}^p \to \mathbb{R}^d$ satisfying
$y^*(x) \in Y$ and `IsMinOn (linearStrongConvexObj A b φ x) Y (yStar x)` for all $x$ is globally
Lipschitz with constant $\lVert A \rVert / m$. -/
theorem lipschitzWith_of_forall_isMinOn_linearStrongConvexObj
    {yStar : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hφ : StrongConvexOn Y m φ)
    (hyStar : ∀ x, yStar x ∈ Y ∧ IsMinOn (linearStrongConvexObj A b φ x) Y (yStar x)) :
    LipschitzWith ⟨‖A‖ / m, div_nonneg (norm_nonneg A) hm.le⟩ yStar :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_of_isMinOn_linearStrongConvexObj hm hφ
      (hyStar x₁).1 (hyStar x₂).1 (hyStar x₁).2 (hyStar x₂).2
end FixedOperator

/-- **Global existence and uniqueness on nonempty closed convex sets**: if
$Y \subseteq \mathbb{R}^d$ is nonempty and closed, $0 < m$, $\phi$ is $m$-strongly convex on $Y$,
and $\phi$ is lower semicontinuous on $Y$, then `linearStrongConvexObj A b φ x` admits a unique
minimizer on $Y$ for every $x \in \mathbb{R}^p$. -/
theorem existsUnique_isMinOn_linearStrongConvexObj
    (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {Y : Set (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hne : Y.Nonempty) (hclosed : IsClosed Y) (hm : 0 < m)
    (hφ : StrongConvexOn Y m φ) (hlsc : LowerSemicontinuousOn φ Y)
    (x : EuclideanSpace ℝ (Fin p)) :
    ∃! y, y ∈ Y ∧ IsMinOn (linearStrongConvexObj A b φ x) Y y := by
  obtain ⟨y₀, hy₀⟩ := hne
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ y - m / (2 : ℝ) * ‖y‖ ^ 2
  have hψ_conv : ConvexOn ℝ Y ψ := strongConvexOn_iff_convex.mp hφ
  have hquad_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ -(m / (2 : ℝ) * ‖y‖ ^ 2)) := by
    fun_prop
  have hψ_lsc : LowerSemicontinuousOn ψ Y := by
    simpa only [ψ, sub_eq_add_neg] using
      hlsc.add (hquad_cont.lowerSemicontinuous.lowerSemicontinuousOn Y)
  have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)
  have hψ'_conv : ConvexOn ℝ ((WithLp.toLp 2) ⁻¹' Y) (fun v : Fin d → ℝ ↦ ψ (WithLp.toLp 2 v)) :=
    ⟨fun _ hu _ hv _ _ hα hβ hαβ ↦ hφ.1 hu hv hα hβ hαβ,
      fun _ hu _ hv _ _ hα hβ hαβ ↦ hψ_conv.2 hu hv hα hβ hαβ⟩
  obtain ⟨a₀, c₀, hminor, -⟩ := exists_affine_strict_lt_of_convexOn_closed
    (hclosed.preimage htoLp_cont) hψ'_conv (hψ_lsc.comp htoLp_cont.continuousOn fun _ hv ↦ hv)
    hy₀ zero_lt_one
  let F : EuclideanSpace ℝ (Fin d) → ℝ := linearStrongConvexObj A b φ x
  have hF_lsc : LowerSemicontinuousOn F Y :=
    ((continuous_const.inner continuous_id).lowerSemicontinuous.lowerSemicontinuousOn Y).add hlsc
  let w : EuclideanSpace ℝ (Fin d) := A x + b + WithLp.toLp 2 a₀
  have hcoercive : ∀ y ∈ Y, m / (2 : ℝ) * ‖y‖ ^ 2 - ‖w‖ * ‖y‖ + c₀ ≤ F y := fun y hy ↦ by
    have hlt : dotProduct a₀ (WithLp.ofLp y) + c₀ < φ y - m / (2 : ℝ) * ‖y‖ ^ 2 :=
      hminor (WithLp.ofLp y) hy
    have hdot : dotProduct a₀ (WithLp.ofLp y) = inner ℝ (WithLp.toLp 2 a₀) y := by
      rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hin_w : inner ℝ (A x + b) y + dotProduct a₀ (WithLp.ofLp y) = inner ℝ w y := by
      rw [hdot, ← inner_add_left]
    have hcs : -‖w‖ * ‖y‖ ≤ inner ℝ w y := by
      have h := real_inner_le_norm (-w) y; rw [inner_neg_left, norm_neg] at h; linarith
    have hFy : F y = inner ℝ (A x + b) y + φ y := rfl
    linarith
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ Y | F y ≤ F y₀}
  let M₀ : ℝ := F y₀ - c₀
  let R : ℝ := max 1 ((2 * ‖w‖ + 2 * |M₀| + 2) / m)
  have hS_sub : S ⊆ Metric.closedBall 0 R := fun y hyS ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
    have hr1 : 1 < ‖y‖ := (le_max_left _ _).trans_lt hgt
    have hmr : 2 * ‖w‖ + 2 * |M₀| + 2 < ‖y‖ * m :=
      (div_lt_iff₀ hm).mp ((le_max_right _ _).trans_lt hgt)
    have hquad_gt : (‖w‖ + |M₀| + 1) * ‖y‖ ≤ (m / 2) * ‖y‖ ^ 2 := by
      simpa only [sq, mul_assoc] using
        mul_le_mul_of_nonneg_right (by linarith : ‖w‖ + |M₀| + 1 ≤ (m / 2) * ‖y‖) (norm_nonneg y)
    have h1_mul : |M₀| + 1 ≤ (|M₀| + 1) * ‖y‖ := le_mul_of_one_le_right (by positivity) hr1.le
    nlinarith [le_abs_self M₀, hcoercive y hyS.1, hyS.2]
  have hS_closed : IsClosed S := by
    have himg : Subtype.val '' {z : ↥Y | F z.1 ≤ F y₀} = S := by
      ext y; exact ⟨by rintro ⟨⟨z, hz⟩, hFz, rfl⟩; exact ⟨hz, hFz⟩,
        fun ⟨hy, hFy⟩ ↦ ⟨⟨y, hy⟩, hFy, rfl⟩⟩
    exact himg ▸ hclosed.isClosedEmbedding_subtypeVal.isClosedMap _
      ((lowerSemicontinuous_restrict_iff.mpr hF_lsc).isClosed_preimage (F y₀))
  obtain ⟨yStar, hyStarS, hminS⟩ :=
    LowerSemicontinuousOn.exists_isMinOn (⟨y₀, hy₀, le_rfl⟩ : S.Nonempty)
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset hS_closed hS_sub)
      (hF_lsc.mono fun _ hy ↦ hy.1)
  have hminY : IsMinOn F Y yStar := isMinOn_iff.mpr fun y hyY ↦ by
    rcases le_or_gt (F y) (F y₀) with hle | hgt
    · exact isMinOn_iff.mp hminS y ⟨hyY, hle⟩
    · exact (isMinOn_iff.mp hminS y₀ ⟨hy₀, le_rfl⟩).trans hgt.le
  exact ⟨yStar, ⟨hyStarS.1, hminY⟩, fun z ⟨hzY, hminz⟩ ↦
    eq_of_isMinOn_linearStrongConvexObj hm hφ hzY hyStarS.1 hminz hminY⟩

/-- **Unconditional global existence and uniqueness on $\mathbb{R}^d$**: when $Y = \mathbb{R}^d$,
$0 < m$, and $\phi$ is $m$-strongly convex on $\mathbb{R}^d$, $\phi$ is automatically continuous
and `linearStrongConvexObj A b φ x` admits a unique global minimizer for every $x \in \mathbb{R}^p$
without any auxiliary regularity hypothesis. -/
theorem existsUnique_isMinOn_linearStrongConvexObj_univ
    (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ) (x : EuclideanSpace ℝ (Fin p)) :
    ∃! y, IsMinOn (linearStrongConvexObj A b φ x) Set.univ y := by
  have hφ_cont : Continuous φ := (hφ.convexOn fun _ ↦ by positivity).locallyLipschitz.continuous
  obtain ⟨y, ⟨-, hmin⟩, huniq⟩ := existsUnique_isMinOn_linearStrongConvexObj A b
    ⟨0, mem_univ 0⟩ isClosed_univ hm hφ (hφ_cont.lowerSemicontinuous.lowerSemicontinuousOn univ) x
  exact ⟨y, hmin, fun z hz ↦ huniq z ⟨mem_univ z, hz⟩⟩

/-- Canonical parametric optimal solution map $y^*(x)$ for `linearStrongConvexObj A b φ x` over
$Y$, selecting the unique minimizer whenever a minimizer exists and defaulting to $0$ otherwise. -/
noncomputable def linearStrongConvexSol
    (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (Y : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃ y, y ∈ Y ∧ IsMinOn (linearStrongConvexObj A b φ x) Y y)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

lemma linearStrongConvexSol_def (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (Y : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    linearStrongConvexSol A b Y φ x =
      @dite _ (∃ y, y ∈ Y ∧ IsMinOn (linearStrongConvexObj A b φ x) Y y)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

section SolutionMapAPI
variable {A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : EuclideanSpace ℝ (Fin d)} {Y : Set (EuclideanSpace ℝ (Fin d))} {m : ℝ}
  {φ : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma linearStrongConvexSol_spec_of_exists {x : EuclideanSpace ℝ (Fin p)}
    (hex : ∃ y, y ∈ Y ∧ IsMinOn (linearStrongConvexObj A b φ x) Y y) :
    linearStrongConvexSol A b Y φ x ∈ Y ∧
      IsMinOn (linearStrongConvexObj A b φ x) Y (linearStrongConvexSol A b Y φ x) := by
  rw [linearStrongConvexSol_def]; split
  · next h => exact h.choose_spec
  · next h => exact (h hex).elim

/-- Feasibility and optimality of `linearStrongConvexSol` on nonempty closed convex $Y$ under
$m$-strong convexity ($0 < m$) and lower semicontinuity of $\phi$. -/
theorem linearStrongConvexSol_spec (hne : Y.Nonempty) (hclosed : IsClosed Y) (hm : 0 < m)
    (hφ : StrongConvexOn Y m φ) (hlsc : LowerSemicontinuousOn φ Y)
    (x : EuclideanSpace ℝ (Fin p)) :
    linearStrongConvexSol A b Y φ x ∈ Y ∧
      IsMinOn (linearStrongConvexObj A b φ x) Y (linearStrongConvexSol A b Y φ x) :=
  linearStrongConvexSol_spec_of_exists
    (existsUnique_isMinOn_linearStrongConvexObj A b hne hclosed hm hφ hlsc x).exists

/-- Uniqueness characterization of `linearStrongConvexSol`: any feasible minimizer $y \in Y$ at $x$
equals `linearStrongConvexSol A b Y φ x`. -/
theorem linearStrongConvexSol_unique {x : EuclideanSpace ℝ (Fin p)} {y : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hφ : StrongConvexOn Y m φ) (hy : y ∈ Y)
    (hmin : IsMinOn (linearStrongConvexObj A b φ x) Y y) :
    y = linearStrongConvexSol A b Y φ x := by
  have hspec := linearStrongConvexSol_spec_of_exists ⟨y, hy, hmin⟩
  exact eq_of_isMinOn_linearStrongConvexObj hm hφ hy hspec.1 hmin hspec.2

/-- Global `LipschitzWith` continuity of `linearStrongConvexSol` with constant
$\lVert A \rVert / m$ on nonempty closed convex $Y$. -/
theorem lipschitzWith_linearStrongConvexSol (hne : Y.Nonempty) (hclosed : IsClosed Y) (hm : 0 < m)
    (hφ : StrongConvexOn Y m φ) (hlsc : LowerSemicontinuousOn φ Y) :
    LipschitzWith ⟨‖A‖ / m, div_nonneg (norm_nonneg A) hm.le⟩
      (linearStrongConvexSol A b Y φ) :=
  lipschitzWith_of_forall_isMinOn_linearStrongConvexObj hm hφ
    (linearStrongConvexSol_spec hne hclosed hm hφ hlsc)
end SolutionMapAPI

section UnconstrainedSolutionMapAPI
variable {A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : EuclideanSpace ℝ (Fin d)} {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Unconstrained optimality of `linearStrongConvexSol A b Set.univ φ` under $0 < m$ and
`StrongConvexOn Set.univ m φ` alone. -/
theorem isMinOn_linearStrongConvexSol_univ (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ)
    (x : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (linearStrongConvexObj A b φ x) Set.univ (linearStrongConvexSol A b Set.univ φ x) := by
  obtain ⟨y, hmin, -⟩ := existsUnique_isMinOn_linearStrongConvexObj_univ A b hm hφ x
  exact (linearStrongConvexSol_spec_of_exists ⟨y, mem_univ y, hmin⟩).2

/-- Unconstrained global `LipschitzWith` continuity of `linearStrongConvexSol A b Set.univ φ` with
constant $\lVert A \rVert / m$. -/
theorem lipschitzWith_linearStrongConvexSol_univ (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ) :
    LipschitzWith ⟨‖A‖ / m, div_nonneg (norm_nonneg A) hm.le⟩
      (linearStrongConvexSol A b Set.univ φ) :=
  lipschitzWith_of_forall_isMinOn_linearStrongConvexObj hm hφ
    fun x ↦ ⟨mem_univ _, isMinOn_linearStrongConvexSol_univ hm hφ x⟩
end UnconstrainedSolutionMapAPI

section MatrixSpecialization
open scoped Matrix.Norms.L2Operator

/-- Matrix specialization of the $(\lVert A \rVert_{\mathrm{op}} / m)$-Lipschitz sensitivity bound
under `Matrix.Norms.L2Operator`. -/
theorem norm_linearStrongConvexSol_matrix_sub_le (A : Matrix (Fin d) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) {Y : Set (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hne : Y.Nonempty) (hclosed : IsClosed Y) (hm : 0 < m)
    (hφ : StrongConvexOn Y m φ) (hlsc : LowerSemicontinuousOn φ Y)
    (x₁ x₂ : EuclideanSpace ℝ (Fin p)) :
    ‖linearStrongConvexSol (Matrix.toEuclideanLin A).toContinuousLinearMap b Y φ x₁ -
        linearStrongConvexSol (Matrix.toEuclideanLin A).toContinuousLinearMap b Y φ x₂‖ ≤
      (‖A‖ / m) * ‖x₁ - x₂‖ := by
  have hop : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ = ‖A‖ :=
    (Matrix.l2_opNorm_def A).symm
  have h₁ := linearStrongConvexSol_spec (A := (Matrix.toEuclideanLin A).toContinuousLinearMap)
    (b := b) hne hclosed hm hφ hlsc x₁
  have h₂ := linearStrongConvexSol_spec (A := (Matrix.toEuclideanLin A).toContinuousLinearMap)
    (b := b) hne hclosed hm hφ hlsc x₂
  exact hop ▸ norm_sub_le_of_isMinOn_linearStrongConvexObj hm hφ h₁.1 h₂.1 h₁.2 h₂.2

/-- Matrix specialization of global `LipschitzWith` continuity with constant
$\lVert A \rVert_{\mathrm{op}} / m$ under `Matrix.Norms.L2Operator`. -/
theorem lipschitzWith_linearStrongConvexSol_matrix (A : Matrix (Fin d) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) {Y : Set (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hne : Y.Nonempty) (hclosed : IsClosed Y) (hm : 0 < m)
    (hφ : StrongConvexOn Y m φ) (hlsc : LowerSemicontinuousOn φ Y) :
    LipschitzWith ⟨‖A‖ / m, div_nonneg (norm_nonneg A) hm.le⟩
      (linearStrongConvexSol (Matrix.toEuclideanLin A).toContinuousLinearMap b Y φ) := by
  have hop : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ = ‖A‖ :=
    (Matrix.l2_opNorm_def A).symm
  simpa only [hop] using
    lipschitzWith_linearStrongConvexSol (A := (Matrix.toEuclideanLin A).toContinuousLinearMap)
      (b := b) hne hclosed hm hφ hlsc
end MatrixSpecialization

private lemma indicator_zero_convex_step {u₀ v₀ a b : ℝ} (hu : 0 ≤ u₀) (hv : 0 ≤ v₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (if a * u₀ + b * v₀ = 0 then (1 : ℝ) else 0) ≤
      a * (if u₀ = 0 then 1 else 0) + b * (if v₀ = 0 then 1 else 0) := by
  by_cases hs : a * u₀ + b * v₀ = 0
  · simp only [hs, ↓reduceIte]
    have hau : a ≤ a * (if u₀ = 0 then 1 else 0) := by
      by_cases hu0 : u₀ = 0
      · simp [hu0]
      · have ha0 : a = 0 := by nlinarith [lt_of_le_of_ne hu (Ne.symm hu0)]
        simp [ha0]
    have hbv : b ≤ b * (if v₀ = 0 then 1 else 0) := by
      by_cases hv0 : v₀ = 0
      · simp [hv0]
      · have hb0 : b = 0 := by nlinarith [lt_of_le_of_ne hv (Ne.symm hv0)]
        simp [hb0]
    linarith
  · simp only [hs, ↓reduceIte]
    have h1 : 0 ≤ (if u₀ = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h2 : 0 ≤ (if v₀ = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    positivity

/-- **Sharpness counterexample for constrained strong convexity without lower semicontinuity**:
on the nonempty compact convex interval $Y = \{y \in \mathbb{R}^1 \mid y_0 \in [0, 1]\}$,
$\phi(y) = \tfrac{1}{2} \lVert y \rVert^2 + \mathbf{1}_{y_0 = 0}$ is $1$-strongly convex on $Y$,
yet `linearStrongConvexObj 0 0 φ 0` attains no minimum on $Y$. -/
theorem counterexample_strongConvexOn_compact_no_minimizer :
    let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Icc (0 : ℝ) 1}
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + if y 0 = 0 then 1 else 0
    Y.Nonempty ∧ IsCompact Y ∧ IsClosed Y ∧ Convex ℝ Y ∧ StrongConvexOn Y 1 φ ∧
      ¬ ∃ y ∈ Y, IsMinOn
        (linearStrongConvexObj (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 φ 0)
        Y y := by
  intro Y φ
  have hY_comp : IsCompact Y := by
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
    have himg : e '' Icc (0 : ℝ) 1 = Y := by
      ext y; simp only [mem_image, Y, mem_ofPred_eq, e]
      refine ⟨fun ⟨t, ht, hty⟩ ↦ hty ▸ ht, fun hy ↦ ⟨y 0, hy, ?_⟩⟩; ext i; fin_cases i; rfl
    exact himg ▸ isCompact_Icc.image
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))
  have hY_conv : Convex ℝ Y := fun _ hu _ hv _ _ ha hb hab ↦ convex_Icc (0 : ℝ) 1 hu hv ha hb hab
  have hφ_sc : StrongConvexOn Y 1 φ := by
    rw [strongConvexOn_iff_convex]; refine ⟨hY_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
    have hdiff : ∀ z : EuclideanSpace ℝ (Fin 1),
        φ z - 1 / (2 : ℝ) * ‖z‖ ^ 2 = if z 0 = 0 then 1 else 0 := fun _ ↦ by dsimp only [φ]; ring
    simp only [hdiff, smul_eq_mul]; exact indicator_zero_convex_step hu.1 hv.1 ha hb hab
  refine ⟨⟨0, by simp [Y]⟩, hY_comp, hY_comp.isClosed, hY_conv, hφ_sc, ?_⟩
  rintro ⟨y, hyY, hmin⟩
  have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = (z 0) ^ 2 := fun z ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  by_cases hy0 : y 0 = 0
  · have hle := isMinOn_iff.mp hmin (WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))) (by simp [Y]; norm_num)
    simp only [linearStrongConvexObj_apply, map_zero, add_zero, inner_zero_left, zero_add, φ,
      hnorm_sq, hy0, ↓reduceIte] at hle
    change (1 / 2 : ℝ) * (1 / 2) ^ 2 + (if (1 / 2 : ℝ) = 0 then 1 else 0) ≥ _ at hle
    norm_num at hle
  · let z : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • y
    have hy_pos : 0 < y 0 := lt_of_le_of_ne hyY.1 (Ne.symm hy0)
    have hz0 : z 0 = (1 / 2 : ℝ) * y 0 := rfl
    have hhalf_ne : (1 / 2 : ℝ) * y 0 ≠ 0 := by positivity
    have hle := isMinOn_iff.mp hmin z ⟨by rw [hz0]; linarith, by rw [hz0]; linarith [hyY.2]⟩
    simp only [linearStrongConvexObj_apply, map_zero, add_zero, inner_zero_left, zero_add, φ,
      hnorm_sq, hy0, hz0, hhalf_ne, ↓reduceIte] at hle
    nlinarith [sq_pos_of_pos hy_pos]
end ObjectiveAndSensitivity

/-! #### Unconstrained $C^2$ Case: Global $C^1$ Solution Mapping and Implicit Jacobian Formula -/

section UnconstrainedSmoothCase
variable {p d : ℕ}

private lemma contDiff_one_gradient {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_smooth : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (∇ φ) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
    (hφ_smooth.fderiv_right (m := 1) (by norm_num))

private lemma isMinOn_univ_linearStrongConvexObj_iff_grad_eq_zero
    (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ) (hφ_diff : Differentiable ℝ φ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (linearStrongConvexObj A b φ x) Set.univ y ↔ A x + b + ∇ φ y = 0 := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have hF_fderiv : HasFDerivAt (linearStrongConvexObj A b φ x) (L (A x + b + ∇ φ y)) y := by
    have hsum := (L (A x + b)).hasFDerivAt.add
      (hasGradientAt_iff_hasFDerivAt.mp (hφ_diff y).hasGradientAt)
    rw [← map_add] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp only [Pi.add_apply, L, InnerProductSpace.toDual_apply_apply,
        linearStrongConvexObj_apply])
  refine ⟨fun hmin ↦ L.map_eq_zero_iff.mp
    ((hmin.isLocalMin univ_mem).hasFDerivAt_eq_zero hF_fderiv), fun hzero ↦
    isMinOn_iff.mpr fun z _ ↦ ?_⟩
  have htan := hφ.add_add_le_of_hasFDerivWithinAt (mem_univ y) (mem_univ z)
    (hφ_diff y).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply] at htan
  rw [eq_neg_of_add_eq_zero_right hzero, inner_neg_left, inner_sub_right] at htan
  have hnn : 0 ≤ m / 2 * ‖z - y‖ ^ 2 := by positivity
  simp only [linearStrongConvexObj_apply]; linarith

private lemma stronglyMonotone_gradient {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : StrongConvexOn Set.univ m φ) (hφ_diff : Differentiable ℝ φ)
    (u v : EuclideanSpace ℝ (Fin d)) : m * ‖u - v‖ ^ 2 ≤ inner ℝ (∇ φ u - ∇ φ v) (u - v) := by
  have h₁ := hφ.add_add_le_of_hasFDerivWithinAt (mem_univ u) (mem_univ v)
    (hφ_diff u).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have h₂ := hφ.add_add_le_of_hasFDerivWithinAt (mem_univ v) (mem_univ u)
    (hφ_diff v).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply] at h₁ h₂
  rw [show v - u = -(u - v) by abel, inner_neg_right, norm_neg] at h₁
  rw [inner_sub_left]; linarith

/-- Coercivity $m \lVert w \rVert^2 \le \langle D(\nabla \phi)(y) w, w \rangle$ of the Hessian
operator on $\mathbb{R}^d$ for any $C^2$ $m$-strongly convex potential $\phi$. -/
theorem fderiv_gradient_coercive {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : StrongConvexOn Set.univ m φ) (hφ_smooth : ContDiff ℝ 2 φ)
    (y w : EuclideanSpace ℝ (Fin d)) : m * ‖w‖ ^ 2 ≤ inner ℝ (fderiv ℝ (∇ φ) y w) w := by
  have hg_diff : Differentiable ℝ (∇ φ) :=
    (contDiff_one_gradient hφ_smooth).differentiable one_ne_zero
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by norm_num)
  have hcomp : HasDerivAt (fun t : ℝ ↦ ∇ φ (y + t • w)) (fderiv ℝ (∇ φ) y w) 0 :=
    (hg_diff y).hasFDerivAt.hasLineDerivAt w
  have hslope : Tendsto (slope (fun t : ℝ ↦ ∇ φ (y + t • w)) 0) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ (∇ φ) y w)) :=
    (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  refine ge_of_tendsto (hslope.inner tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hmon := stronglyMonotone_gradient hφ hφ_diff (y + t • w) y
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
    real_inner_smul_right] at hmon
  have hdiv : m * ‖w‖ ^ 2 ≤ t⁻¹ * inner ℝ (∇ φ (y + t • w) - ∇ φ y) w := by
    have h1 : m * ‖w‖ ^ 2 ≤ (t * inner ℝ (∇ φ (y + t • w) - ∇ φ y) w) / t ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos ht)).mpr (by linarith)
    rwa [show (t * inner ℝ (∇ φ (y + t • w) - ∇ φ y) w) / t ^ 2 =
      t⁻¹ * inner ℝ (∇ φ (y + t • w) - ∇ φ y) w by field_simp [ht.ne']] at h1
  simpa [slope_def_module, real_inner_smul_left] using hdiv

/-- Bijectivity of $D(\nabla \phi)(y)$ on $\mathbb{R}^d$ for $C^2$ $m$-strongly convex $\phi$
($0 < m$). -/
theorem bijective_fderiv_gradient {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ) (hφ_smooth : ContDiff ℝ 2 φ)
    (y : EuclideanSpace ℝ (Fin d)) : Function.Bijective (fderiv ℝ (∇ φ) y) := by
  have hinj : Function.Injective (fderiv ℝ (∇ φ) y).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    have hcoer := fderiv_gradient_coercive hφ hφ_smooth y w
    change fderiv ℝ (∇ φ) y w = 0 at hw; rw [hw, inner_zero_left] at hcoer
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hcoer hm) (sq_nonneg ‖w‖)))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Bundled `ContinuousLinearEquiv` representing the invertible Hessian operator
$\nabla^2 \phi(y) = D(\nabla \phi)(y)$ on $\mathbb{R}^d$ for $C^2$ $m$-strongly convex $\phi$
($0 < m$). -/
noncomputable def gradFDerivEquiv {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ) (hφ_smooth : ContDiff ℝ 2 φ)
    (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.ofBijective (fderiv ℝ (∇ φ) y)
    (LinearMap.ker_eq_bot.mpr (bijective_fderiv_gradient hm hφ hφ_smooth y).1)
    (LinearMap.range_eq_top.mpr (bijective_fderiv_gradient hm hφ hφ_smooth y).2)

lemma gradFDerivEquiv_def {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ) (hφ_smooth : ContDiff ℝ 2 φ)
    (y : EuclideanSpace ℝ (Fin d)) :
    gradFDerivEquiv hm hφ hφ_smooth y =
      ContinuousLinearEquiv.ofBijective (fderiv ℝ (∇ φ) y)
        (LinearMap.ker_eq_bot.mpr (bijective_fderiv_gradient hm hφ hφ_smooth y).1)
        (LinearMap.range_eq_top.mpr (bijective_fderiv_gradient hm hφ hφ_smooth y).2) := rfl

@[simp, grind =]
lemma coe_gradFDerivEquiv {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ) (hφ_smooth : ContDiff ℝ 2 φ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (gradFDerivEquiv hm hφ hφ_smooth y :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = fderiv ℝ (∇ φ) y :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

@[simp, grind =]
lemma gradFDerivEquiv_apply {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ) (hφ_smooth : ContDiff ℝ 2 φ)
    (y w : EuclideanSpace ℝ (Fin d)) :
    gradFDerivEquiv hm hφ hφ_smooth y w = fderiv ℝ (∇ φ) y w := rfl

/-- **Unconstrained $C^2$ regularity and implicit-function Jacobian identity**: when
$Y = \mathbb{R}^d$, $0 < m$, $\phi$ is $m$-strongly convex on $\mathbb{R}^d$, and
$\phi \in C^2(\mathbb{R}^d)$, `yStar := linearStrongConvexSol A b Set.univ φ` satisfies
$A x + b + \nabla \phi(y^*(x)) = 0$, `ContDiff ℝ 1 yStar`,
$D(\nabla \phi)(y^*(x)) \circ D y^*(x) = -A$, and
$D y^*(x) = -[\nabla^2 \phi(y^*(x))]^{-1} A$ for every $x \in \mathbb{R}^p$. -/
theorem contDiff_one_linearStrongConvexSol_univ
    (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {m : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 0 < m) (hφ : StrongConvexOn Set.univ m φ) (hφ_smooth : ContDiff ℝ 2 φ) :
    let yStar := linearStrongConvexSol A b Set.univ φ
    (∀ x, A x + b + ∇ φ (yStar x) = 0) ∧ ContDiff ℝ 1 yStar ∧
      (∀ x, (fderiv ℝ (∇ φ) (yStar x)).comp (fderiv ℝ yStar x) = -A) ∧
      (∀ x, fderiv ℝ yStar x =
        -(gradFDerivEquiv hm hφ hφ_smooth (yStar x)).symm.toContinuousLinearMap.comp A) := by
  intro yStar
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by norm_num)
  have hg_smooth : ContDiff ℝ 1 (∇ φ) := contDiff_one_gradient hφ_smooth
  have hg_diff : Differentiable ℝ (∇ φ) := hg_smooth.differentiable one_ne_zero
  have hstat : ∀ x, A x + b + ∇ φ (yStar x) = 0 := fun x ↦
    (isMinOn_univ_linearStrongConvexObj_iff_grad_eq_zero A b hm hφ hφ_diff x (yStar x)).mp
      (isMinOn_linearStrongConvexSol_univ hm hφ x)
  have hg_bij : Function.Bijective (∇ φ) := by
    refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
    · have hmon := stronglyMonotone_gradient hφ hφ_diff u v
      rw [huv, sub_self, inner_zero_left] at hmon
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hmon hm) (sq_nonneg _))))
    · obtain ⟨y, hmin, -⟩ := existsUnique_isMinOn_linearStrongConvexObj_univ
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin d)) (-w) hm hφ 0
      have h0 := (isMinOn_univ_linearStrongConvexObj_iff_grad_eq_zero
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin d)) (-w) hm hφ hφ_diff 0 y).mp
        hmin
      simp only [map_zero, zero_add] at h0; exact ⟨y, (neg_add_eq_zero.mp h0).symm⟩
  let e_g : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d) := Equiv.ofBijective (∇ φ) hg_bij
  have hyStar_eq : yStar = fun x ↦ e_g.symm (-(A x + b)) := funext fun x ↦
    e_g.injective ((eq_neg_of_add_eq_zero_right (hstat x)).trans (e_g.apply_symm_apply _).symm)
  have he_symm_cd : ContDiff ℝ 1 e_g.symm := contDiff_iff_contDiffAt.mpr fun z ↦ by
    let y := e_g.symm z
    have hf' : HasFDerivAt (∇ φ) (gradFDerivEquiv hm hφ hφ_smooth y :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y := by
      rw [coe_gradFDerivEquiv]; exact (hg_diff y).hasFDerivAt
    have hstrict := hg_smooth.contDiffAt.hasStrictFDerivAt hf' one_ne_zero
    have hev := hstrict.localInverse_unique (Eventually.of_forall fun u ↦ e_g.symm_apply_apply u)
    rw [← e_g.apply_symm_apply z]
    exact (hg_smooth.contDiffAt.to_localInverse hf' one_ne_zero).congr_of_eventuallyEq hev
  have hyStar_cd : ContDiff ℝ 1 yStar :=
    hyStar_eq ▸ he_symm_cd.comp (A.contDiff.add contDiff_const).neg
  have hfderiv_yStar : ∀ x, fderiv ℝ yStar x =
      -(gradFDerivEquiv hm hφ hφ_smooth (yStar x)).symm.toContinuousLinearMap.comp A := fun x ↦ by
    let y := yStar x
    have hf' : HasFDerivAt (∇ φ) (gradFDerivEquiv hm hφ hφ_smooth y :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y := by
      rw [coe_gradFDerivEquiv]; exact (hg_diff y).hasFDerivAt
    have hstrict := hg_smooth.contDiffAt.hasStrictFDerivAt hf' one_ne_zero
    have hinv_fderiv : HasFDerivAt e_g.symm
        ((gradFDerivEquiv hm hφ hφ_smooth y).symm.toContinuousLinearMap) (-(A x + b)) := by
      rw [← eq_neg_of_add_eq_zero_right (hstat x)]
      exact (hstrict.to_local_left_inverse
        (Eventually.of_forall fun u ↦ e_g.symm_apply_apply u)).hasFDerivAt
    have hcomp : HasFDerivAt yStar
        (((gradFDerivEquiv hm hφ hφ_smooth y).symm.toContinuousLinearMap).comp (-A)) x :=
      hyStar_eq ▸ hinv_fderiv.comp x (A.hasFDerivAt.add_const b).neg
    rw [hcomp.fderiv, ContinuousLinearMap.comp_neg]
  have hchain : ∀ x, (fderiv ℝ (∇ φ) (yStar x)).comp (fderiv ℝ yStar x) = -A := fun x ↦ by
    rw [hfderiv_yStar x, ContinuousLinearMap.comp_neg, ← coe_gradFDerivEquiv hm hφ hφ_smooth,
      ← ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.comp_coe,
      ContinuousLinearEquiv.symm_trans_self]
    ext v; rfl
  exact ⟨hstat, hyStar_cd, hchain, hfderiv_yStar⟩
end UnconstrainedSmoothCase

/-! #### Unconstrained Positive-Definite Quadratic Case: Affine Convex-and-Concave Solution Map -/

section UnconstrainedQuadraticCase
variable {p d : ℕ}

/-- Explicit `AffineMap` $x \mapsto -Q^{-1} A x - Q^{-1} (b + c)$ on Euclidean spaces realizing
the optimal solution map of the unconstrained positive-definite quadratic parametric problem. -/
noncomputable def quadraticLinearStrongConvexAffineMap
    (Q : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin p) ℝ) (b c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin p) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (-(Q⁻¹ *ᵥ (A *ᵥ WithLp.ofLp x)) - Q⁻¹ *ᵥ (b + c))
  linear := -(Matrix.toEuclideanLin (Q⁻¹ * A))
  map_vadd' x v := by
    ext j
    have hv_lin : ((Matrix.toEuclideanLin (Q⁻¹ * A)) v).ofLp = (Q⁻¹ * A) *ᵥ v.ofLp := rfl
    simp only [vadd_eq_add, WithLp.ofLp_add, Matrix.mulVec_add, Pi.sub_apply, Pi.neg_apply,
      Pi.add_apply, LinearMap.neg_apply, WithLp.ofLp_neg, hv_lin, Matrix.mulVec_mulVec]
    ring

lemma quadraticLinearStrongConvexAffineMap_def
    (Q : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin p) ℝ) (b c : Fin d → ℝ) :
    ⇑(quadraticLinearStrongConvexAffineMap Q A b c) =
      fun x ↦ WithLp.toLp 2 (-(Q⁻¹ *ᵥ (A *ᵥ WithLp.ofLp x)) - Q⁻¹ *ᵥ (b + c)) := rfl

@[simp, grind =]
lemma quadraticLinearStrongConvexAffineMap_apply
    (Q : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin p) ℝ) (b c : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    WithLp.ofLp (quadraticLinearStrongConvexAffineMap Q A b c x) =
      -(Q⁻¹ *ᵥ (A *ᵥ WithLp.ofLp x)) - Q⁻¹ *ᵥ (b + c) := rfl

private lemma dotProduct_symm_of_isHermitian {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsHermitian) (u v : Fin d → ℝ) : dotProduct u (Q *ᵥ v) = dotProduct v (Q *ᵥ u) := by
  have hsymm : Qᵀ = Q := by have h := hQ.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hsymm]

/-- **Unconstrained positive-definite quadratic case**: for any positive-definite matrix
$Q \in \mathbb{R}^{d \times d}$ (`Q.PosDef`), $A \in \mathbb{R}^{d \times p}$,
$b, c \in \mathbb{R}^d$, $d_0 \in \mathbb{R}$, and quadratic potential
$\phi(y) = \tfrac{1}{2} y^T Q y + c^T y + d_0$:
1. There exists $m > 0$ such that $\phi$ is $m$-strongly convex on $\mathbb{R}^d$;
2. For every $x \in \mathbb{R}^p$, $y^*(x) = -Q^{-1} A x - Q^{-1} (b + c)$;
3. `yStar` equals `quadraticLinearStrongConvexAffineMap Q A b c`; and
4. Every coordinate $x \mapsto y^*(x)_j$ is both convex and concave on $\mathbb{R}^p$. -/
theorem linearStrongConvexSol_quadratic_eq_affine
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosDef)
    (A : Matrix (Fin d) (Fin p) ℝ) (b c : Fin d → ℝ) (d₀ : ℝ) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * dotProduct (WithLp.ofLp y) (Q *ᵥ WithLp.ofLp y) +
        dotProduct c (WithLp.ofLp y) + d₀
    let yStar := linearStrongConvexSol
      (Matrix.toEuclideanLin A).toContinuousLinearMap (WithLp.toLp 2 b) Set.univ φ
    (∃ m > 0, StrongConvexOn Set.univ m φ) ∧
      (∀ x : EuclideanSpace ℝ (Fin p),
        WithLp.ofLp (yStar x) = -(Q⁻¹ *ᵥ (A *ᵥ WithLp.ofLp x)) - Q⁻¹ *ᵥ (b + c)) ∧
      (∀ x : EuclideanSpace ℝ (Fin p),
        yStar x = quadraticLinearStrongConvexAffineMap Q A b c x) ∧
      (∀ j : Fin d, ConvexOn ℝ Set.univ (fun x ↦ (yStar x) j) ∧
        ConcaveOn ℝ Set.univ (fun x ↦ (yStar x) j)) := by
  intro φ yStar
  have hex_coer : ∃ m > 0, ∀ w : EuclideanSpace ℝ (Fin d),
      m * ‖w‖ ^ 2 ≤ dotProduct (WithLp.ofLp w) (Q *ᵥ WithLp.ofLp w) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨1, zero_lt_one, fun w ↦ ?_⟩; rw [Subsingleton.elim w 0]; simp
    · let u₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ (1 : ℝ))
      have hu₀_mem : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖u₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [u₀, Pi.single_apply]
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u₀])
      let q : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun w ↦ dotProduct (WithLp.ofLp w) (Q *ᵥ WithLp.ofLp w)
      have hq_cont : Continuous q := by simp only [q, dotProduct, Matrix.mulVec]; fun_prop
      obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        |>.exists_isMinOn ⟨u₀, hu₀_mem⟩ hq_cont.continuousOn
      have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_mem
      have hw₀_ne : WithLp.ofLp w₀ ≠ 0 := fun h0 ↦ by
        have hw0 : w₀ = 0 := by ext i; exact congrFun h0 i
        rw [hw0, norm_zero] at hw₀_norm; norm_num at hw₀_norm
      refine ⟨q w₀, by simpa [q] using hQ.dotProduct_mulVec_pos hw₀_ne, fun w ↦ ?_⟩
      rcases eq_or_ne w 0 with rfl | hw_ne
      · simp [q]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
        have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
            inv_mul_cancel₀ hw_pos.ne']
        have hle := isMinOn_iff.mp hw₀_min u hu_mem
        have hqu : q u = (‖w‖ ^ 2)⁻¹ * q w := by
          dsimp only [q, u]; rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
            smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
        rw [hqu] at hle; rw [mul_comm]; exact (le_inv_mul_iff₀ (sq_pos_of_pos hw_pos)).mp hle
  obtain ⟨m, hm_pos, hm_coer⟩ := hex_coer
  have hφ_sc : StrongConvexOn Set.univ m φ := by
    refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
    have hsymm := dotProduct_symm_of_isHermitian hQ.isHermitian (WithLp.ofLp v) (WithLp.ofLp u)
    have hβ_eq : β = 1 - α := eq_sub_of_add_eq' hαβ
    have hquad_id : (1 / 2 : ℝ) * dotProduct (α • WithLp.ofLp u + β • WithLp.ofLp v)
          (Q *ᵥ (α • WithLp.ofLp u + β • WithLp.ofLp v)) =
        α * ((1 / 2 : ℝ) * dotProduct (WithLp.ofLp u) (Q *ᵥ WithLp.ofLp u)) +
          β * ((1 / 2 : ℝ) * dotProduct (WithLp.ofLp v) (Q *ᵥ WithLp.ofLp v)) -
          α * β * ((1 / 2 : ℝ) *
            dotProduct (WithLp.ofLp (u - v)) (Q *ᵥ WithLp.ofLp (u - v))) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub,
        sub_dotProduct, smul_eq_mul, hsymm, hβ_eq]; ring
    have haff_id : dotProduct c (α • WithLp.ofLp u + β • WithLp.ofLp v) + d₀ =
        α * (dotProduct c (WithLp.ofLp u) + d₀) + β * (dotProduct c (WithLp.ofLp v) + d₀) := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hβ_eq]; ring
    have hmul_coer : α * β * (m / 2 * ‖u - v‖ ^ 2) ≤
        α * β * ((1 / 2 : ℝ) * dotProduct (WithLp.ofLp (u - v)) (Q *ᵥ WithLp.ofLp (u - v))) :=
      mul_le_mul_of_nonneg_left (by linarith [hm_coer (u - v)]) (mul_nonneg hα hβ)
    dsimp only [φ]; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
    linarith [hquad_id, haff_id, hmul_coer]
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hyStar_aff : ∀ x : EuclideanSpace ℝ (Fin p),
      yStar x = quadraticLinearStrongConvexAffineMap Q A b c x := fun x ↦ by
    symm
    refine linearStrongConvexSol_unique hm_pos hφ_sc (mem_univ _) (isMinOn_iff.mpr fun y _ ↦ ?_)
    let y₀ := quadraticLinearStrongConvexAffineMap Q A b c x
    let w₀ : Fin d → ℝ := WithLp.ofLp y₀; let δ : Fin d → ℝ := WithLp.ofLp y - w₀
    have hy_decomp : WithLp.ofLp y = w₀ + δ := by simp [δ]
    have hQinv : ∀ v : Fin d → ℝ, Q *ᵥ (Q⁻¹ *ᵥ v) = v := fun v ↦ by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ_det, Matrix.one_mulVec]
    have hQw₀ : Q *ᵥ w₀ = -(A *ᵥ WithLp.ofLp x) - (b + c) := by
      dsimp only [w₀, y₀]; rw [quadraticLinearStrongConvexAffineMap_apply, Matrix.mulVec_sub,
        Matrix.mulVec_neg, hQinv, hQinv]
    have hin_eq : ∀ z : EuclideanSpace ℝ (Fin d),
        inner ℝ ((Matrix.toEuclideanLin A).toContinuousLinearMap x + WithLp.toLp 2 b) z =
          dotProduct (A *ᵥ WithLp.ofLp x + b) (WithLp.ofLp z) := fun z ↦ by
      rw [PiLp.inner_apply, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change z i * (A *ᵥ WithLp.ofLp x + b) i = (A *ᵥ WithLp.ofLp x + b) i * z i; ring
    have hsymm_δ := dotProduct_symm_of_isHermitian hQ.isHermitian w₀ δ
    have hcomm_δ : dotProduct δ (Q *ᵥ w₀) = dotProduct (Q *ᵥ w₀) δ := dotProduct_comm _ _
    have hdiff_obj : linearStrongConvexObj (Matrix.toEuclideanLin A).toContinuousLinearMap
          (WithLp.toLp 2 b) φ x y -
        linearStrongConvexObj (Matrix.toEuclideanLin A).toContinuousLinearMap
          (WithLp.toLp 2 b) φ x y₀ =
        dotProduct (A *ᵥ WithLp.ofLp x + b + (Q *ᵥ w₀ + c)) δ +
          (1 / 2 : ℝ) * dotProduct δ (Q *ᵥ δ) := by
      simp only [linearStrongConvexObj_apply, hin_eq, φ]
      change dotProduct (A *ᵥ WithLp.ofLp x + b) (WithLp.ofLp y) +
          ((1 / 2 : ℝ) * dotProduct (WithLp.ofLp y) (Q *ᵥ WithLp.ofLp y) +
            dotProduct c (WithLp.ofLp y) + d₀) -
        (dotProduct (A *ᵥ WithLp.ofLp x + b) w₀ +
          ((1 / 2 : ℝ) * dotProduct w₀ (Q *ᵥ w₀) + dotProduct c w₀ + d₀)) = _
      rw [hy_decomp]
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsymm_δ, hcomm_δ]; ring
    have hstat_zero : A *ᵥ WithLp.ofLp x + b + (Q *ᵥ w₀ + c) = 0 := by rw [hQw₀]; abel
    have hpsd : 0 ≤ dotProduct δ (Q *ᵥ δ) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg δ
    have hdot0 : dotProduct (A *ᵥ WithLp.ofLp x + b + (Q *ᵥ w₀ + c)) δ = 0 := by
      rw [hstat_zero, zero_dotProduct]
    linarith [hdiff_obj, hdot0]
  have hyStar_vec : ∀ x : EuclideanSpace ℝ (Fin p),
      WithLp.ofLp (yStar x) = -(Q⁻¹ *ᵥ (A *ᵥ WithLp.ofLp x)) - Q⁻¹ *ᵥ (b + c) := fun x ↦ by
    rw [hyStar_aff x, quadraticLinearStrongConvexAffineMap_apply]
  have hcoord : ∀ j : Fin d, ConvexOn ℝ Set.univ (fun x ↦ (yStar x) j) ∧
      ConcaveOn ℝ Set.univ (fun x ↦ (yStar x) j) := fun j ↦ by
    have hcomb : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin p)) {α β : ℝ}, α + β = 1 →
        (yStar (α • x₁ + β • x₂)) j = α * (yStar x₁) j + β * (yStar x₂) j :=
      fun x₁ x₂ α β hαβ ↦ by
        have h1 := congrFun (hyStar_vec (α • x₁ + β • x₂)) j
        have h2 := congrFun (hyStar_vec x₁) j; have h3 := congrFun (hyStar_vec x₂) j
        have hβ : β = 1 - α := eq_sub_of_add_eq' hαβ
        change (yStar (α • x₁ + β • x₂)) j = _ at h1
        change (yStar x₁) j = _ at h2; change (yStar x₂) j = _ at h3
        rw [h1, h2, h3, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ]; ring
    exact ⟨⟨convex_univ, fun x₁ _ x₂ _ α β _ _ hαβ ↦ by simp [smul_eq_mul, hcomb x₁ x₂ hαβ]⟩,
      ⟨convex_univ, fun x₁ _ x₂ _ α β _ _ hαβ ↦ by simp [smul_eq_mul, hcomb x₁ x₂ hαβ]⟩⟩
  exact ⟨⟨m, hm_pos, hφ_sc⟩, hyStar_vec, hyStar_aff, hcoord⟩
end UnconstrainedQuadraticCase

end LinearStronglyConvex

/-! ### 3. ICNN Training as Best Empirical Convex Regression -/

section IcnnConvexRegression

section DefinitionsAndInclusion
variable {p d N : ℕ}

/-- Empirical mean-squared error loss
$L(f) = \frac{1}{N} \sum_{i=1}^N \lVert f(x_i) - y_i^* \rVert_2^2$ on a finite dataset
$\{(x_i, y_i^*)\}_{i=1}^N$ (order and approximation theorems guard positivity via `[NeZero N]`). -/
noncomputable def empiricalMseLoss (xData : Fin N → (Fin p → ℝ))
    (yData : Fin N → (Fin d → ℝ)) (f : (Fin p → ℝ) → (Fin d → ℝ)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (f (xData i) - yData i)‖ ^ 2

theorem empiricalMseLoss_def (xData : Fin N → (Fin p → ℝ))
    (yData : Fin N → (Fin d → ℝ)) (f : (Fin p → ℝ) → (Fin d → ℝ)) :
    empiricalMseLoss xData yData f =
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (f (xData i) - yData i)‖ ^ 2 := rfl

@[simp, grind =]
theorem empiricalMseLoss_apply (xData : Fin N → (Fin p → ℝ))
    (yData : Fin N → (Fin d → ℝ)) (f : (Fin p → ℝ) → (Fin d → ℝ)) :
    empiricalMseLoss xData yData f =
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (f (xData i) - yData i)‖ ^ 2 := rfl

/-- Nonnegativity $0 \le L(f)$ of the empirical mean-squared error loss. -/
theorem empiricalMseLoss_nonneg (xData : Fin N → (Fin p → ℝ))
    (yData : Fin N → (Fin d → ℝ)) (f : (Fin p → ℝ) → (Fin d → ℝ)) :
    0 ≤ empiricalMseLoss xData yData f := by rw [empiricalMseLoss_apply]; positivity

/-- Class of vector-valued mappings $f : \mathbb{R}^p \to \mathbb{R}^d$ whose coordinates are
convex on $X \subseteq \mathbb{R}^p$. -/
def convexMapSetOn (X : Set (Fin p → ℝ)) : Set ((Fin p → ℝ) → (Fin d → ℝ)) :=
  {f | ∀ j, ConvexOn ℝ X (fun x ↦ f x j)}

theorem convexMapSetOn_def (X : Set (Fin p → ℝ)) :
    convexMapSetOn (d := d) X = {f | ∀ j, ConvexOn ℝ X (fun x ↦ f x j)} := rfl

@[simp, grind =]
theorem mem_convexMapSetOn_iff {X : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → (Fin d → ℝ)} :
    f ∈ convexMapSetOn X ↔ ∀ j, ConvexOn ℝ X (fun x ↦ f x j) := Iff.rfl

/-- Class of vector-valued mappings $f : \mathbb{R}^p \to \mathbb{R}^d$ whose coordinates are both
convex and continuous on $X \subseteq \mathbb{R}^p$. -/
def contConvexMapSetOn (X : Set (Fin p → ℝ)) : Set ((Fin p → ℝ) → (Fin d → ℝ)) :=
  {f | ∀ j, ConvexOn ℝ X (fun x ↦ f x j) ∧ ContinuousOn (fun x ↦ f x j) X}

theorem contConvexMapSetOn_def (X : Set (Fin p → ℝ)) :
    contConvexMapSetOn (d := d) X =
      {f | ∀ j, ConvexOn ℝ X (fun x ↦ f x j) ∧ ContinuousOn (fun x ↦ f x j) X} := rfl

@[simp, grind =]
theorem mem_contConvexMapSetOn_iff {X : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → (Fin d → ℝ)} :
    f ∈ contConvexMapSetOn X ↔
      ∀ j, ConvexOn ℝ X (fun x ↦ f x j) ∧ ContinuousOn (fun x ↦ f x j) X := Iff.rfl

/-- Class $\mathcal{F}_{\mathrm{ICNN}}$ of mappings $\mathbb{R}^p \to \mathbb{R}^d$ realizable by a
nonnegative-weight ReLU `Ficnn` of arbitrary depth and width profile. -/
def icnnMapSet (p d : ℕ) : Set ((Fin p → ℝ) → (Fin d → ℝ)) :=
  {g | ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) p d width),
    net.IsNonnegWeights ∧ g = net.eval Real.relu}

theorem icnnMapSet_def (p d : ℕ) :
    icnnMapSet p d = {g | ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) p d width),
      net.IsNonnegWeights ∧ g = net.eval Real.relu} := rfl

@[simp, grind =]
theorem mem_icnnMapSet_iff {g : (Fin p → ℝ) → (Fin d → ℝ)} :
    g ∈ icnnMapSet p d ↔ ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) p d width),
      net.IsNonnegWeights ∧ g = net.eval Real.relu := Iff.rfl

/-- `icnnMapSet p d` is nonempty (witnessed by `Ficnn.ofMaxAffine 0 0 0`). -/
theorem icnnMapSet_nonempty (p d : ℕ) : (icnnMapSet p d).Nonempty :=
  ⟨(Ficnn.ofMaxAffine 0 (0 : Fin d → Fin 1 → Fin p → ℝ) 0).eval Real.relu,
    0, fun _ ↦ d, Ficnn.ofMaxAffine 0 0 0, Ficnn.isNonnegWeights_ofMaxAffine 0 0 0, rfl⟩

/-- Every nonnegative-weight ReLU `Ficnn` realization is coordinatewise convex and continuous on
any convex subset $X \subseteq \mathbb{R}^p$. -/
theorem icnnMapSet_subset_contConvexMapSetOn {X : Set (Fin p → ℝ)} (hX : Convex ℝ X) :
    icnnMapSet p d ⊆ contConvexMapSetOn X := by
  rintro g ⟨k, width, net, hW, rfl⟩ j
  exact ⟨(net.convexOn_eval_relu hW j).subset (subset_univ X) hX,
    ((continuous_apply j).comp net.continuous_eval_relu).continuousOn⟩

/-- Every nonnegative-weight ReLU `Ficnn` realization is coordinatewise convex on any convex subset
$X \subseteq \mathbb{R}^p$ (and in particular on `Set.univ`). -/
theorem icnnMapSet_subset_convexMapSetOn {X : Set (Fin p → ℝ)} (hX : Convex ℝ X) :
    icnnMapSet p d ⊆ convexMapSetOn X :=
  fun _ hg j ↦ (icnnMapSet_subset_contConvexMapSetOn hX hg j).1

private lemma bddBelow_image_empiricalMseLoss (xData : Fin N → (Fin p → ℝ))
    (yData : Fin N → (Fin d → ℝ)) (S : Set ((Fin p → ℝ) → (Fin d → ℝ))) :
    BddBelow (empiricalMseLoss xData yData '' S) :=
  ⟨0, by rintro _ ⟨f, -, rfl⟩; exact empiricalMseLoss_nonneg xData yData f⟩

/-- Empirical MSE infimum lower bound over `contConvexMapSetOn X`. -/
theorem sInf_contConvexMapSetOn_le_sInf_icnnMapSet (xData : Fin N → (Fin p → ℝ))
    (yData : Fin N → (Fin d → ℝ)) {X : Set (Fin p → ℝ)} (hX : Convex ℝ X) :
    sInf (empiricalMseLoss xData yData '' contConvexMapSetOn X) ≤
      sInf (empiricalMseLoss xData yData '' icnnMapSet p d) :=
  csInf_le_csInf (bddBelow_image_empiricalMseLoss xData yData _)
    ((icnnMapSet_nonempty p d).image _) (image_mono (icnnMapSet_subset_contConvexMapSetOn hX))

/-- Empirical MSE infimum lower bound over `convexMapSetOn X`. -/
theorem sInf_convexMapSetOn_le_sInf_icnnMapSet (xData : Fin N → (Fin p → ℝ))
    (yData : Fin N → (Fin d → ℝ)) {X : Set (Fin p → ℝ)} (hX : Convex ℝ X) :
    sInf (empiricalMseLoss xData yData '' convexMapSetOn X) ≤
      sInf (empiricalMseLoss xData yData '' icnnMapSet p d) :=
  csInf_le_csInf (bddBelow_image_empiricalMseLoss xData yData _)
    ((icnnMapSet_nonempty p d).image _) (image_mono (icnnMapSet_subset_convexMapSetOn hX))
end DefinitionsAndInclusion

section ApproximationOfBestConvexRegression
variable {p d N : ℕ} [NeZero N] (xData : Fin N → (Fin p → ℝ)) (yData : Fin N → (Fin d → ℝ))

private lemma empiricalMseLoss_lt_add_of_pointwise_lt (f g : (Fin p → ℝ) → (Fin d → ℝ))
    {δ : ℝ} (hδ : 0 < δ)
    (hpt : ∀ i, ‖WithLp.toLp 2 (g (xData i) - f (xData i))‖ <
      min 1 (δ / (2 * ((1 / (N : ℝ)) *
        ∑ j : Fin N, ‖WithLp.toLp 2 (f (xData j) - yData j)‖) + 2))) :
    empiricalMseLoss xData yData g < empiricalMseLoss xData yData f + δ := by
  let C : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (f (xData i) - yData i)‖
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  let ε : ℝ := min 1 (δ / (2 * C + 2))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos N))
  have hterm : ∀ i : Fin N, ‖WithLp.toLp 2 (g (xData i) - yData i)‖ ^ 2 <
      ‖WithLp.toLp 2 (f (xData i) - yData i)‖ ^ 2 + ε ^ 2 +
        2 * ε * ‖WithLp.toLp 2 (f (xData i) - yData i)‖ := fun i ↦ by
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (g (xData i) - f (xData i))
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (f (xData i) - yData i)
    have hsplit : WithLp.toLp 2 (g (xData i) - yData i) = u + v := by ext j; simp [u, v]
    have hu_lt : ‖u‖ < ε := hpt i
    have htri := (norm_add_le u v).trans_lt (add_lt_add_of_lt_of_le hu_lt le_rfl)
    rw [hsplit]; nlinarith [norm_nonneg (u + v), norm_nonneg v]
  have hmul := mul_lt_mul_of_pos_left
    (Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ hterm i) (one_div_pos.mpr hN_pos)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hmul
  have hN_cancel : (1 / (N : ℝ)) * ((N : ℝ) * ε ^ 2) = ε ^ 2 := by field_simp [hN_pos.ne']
  have hC_rew : (1 / (N : ℝ)) *
      ((2 * ε) * ∑ i : Fin N, ‖WithLp.toLp 2 (f (xData i) - yData i)‖) = 2 * ε * C := by
    dsimp only [C]; ring
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_prod : ε * (2 * C + 2) ≤ δ := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  rw [empiricalMseLoss_apply, empiricalMseLoss_apply]; nlinarith [hmul, hN_cancel, hC_rew]

/-- **ICNN empirical convex regression bound on compact convex domains**: if
$X \subseteq \mathbb{R}^p$ is compact and convex with $x_i \in X$ for all $i$, then for any
$f^* \in \mathrm{contConvexMapSetOn}\ X$ and $\delta > 0$ there exists a nonnegative-weight ReLU
`Ficnn` satisfying $L(f_\theta) < L(f^*) + \delta$ and $L(f_\theta) \le L(f^*) + \delta$. -/
theorem exists_ficnn_empiricalMseLoss_le_add {X : Set (Fin p → ℝ)} (hX_comp : IsCompact X)
    (hxData : ∀ i, xData i ∈ X) {fStar : (Fin p → ℝ) → (Fin d → ℝ)}
    (hfStar : fStar ∈ contConvexMapSetOn X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) p d width),
      net.IsNonnegWeights ∧
      empiricalMseLoss xData yData (net.eval Real.relu) <
        empiricalMseLoss xData yData fStar + δ ∧
      empiricalMseLoss xData yData (net.eval Real.relu) ≤
        empiricalMseLoss xData yData fStar + δ := by
  let C : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (fStar (xData i) - yData i)‖
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hε_pos : 0 < min 1 (δ / (2 * C + 2)) := lt_min zero_lt_one (div_pos hδ (by linarith))
  obtain ⟨k, width, net, hW, -, -, hl2⟩ := exists_ficnn_eval_norm_sub_lt_of_convexOn_compact
    hX_comp (fun j ↦ (hfStar j).1) (fun j ↦ (hfStar j).2) hε_pos
  have hlt := empiricalMseLoss_lt_add_of_pointwise_lt xData yData fStar (net.eval Real.relu) hδ
    fun i ↦ hl2 (xData i) (hxData i)
  exact ⟨k, width, net, hW, hlt, hlt.le⟩

/-- If $f^*_{\mathrm{convex}} \in \mathrm{contConvexMapSetOn}\ X$ minimizes the empirical MSE loss
over `contConvexMapSetOn X` with optimal value $L^* = L(f^*_{\mathrm{convex}})$, then for every
$\delta > 0$ there exists a nonnegative-weight ReLU `Ficnn` achieving empirical loss in
$[L^*, L^* + \delta]$. -/
theorem exists_ficnn_empiricalMseLoss_le_add_of_isMinOn {X : Set (Fin p → ℝ)}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hxData : ∀ i, xData i ∈ X)
    {fStar : (Fin p → ℝ) → (Fin d → ℝ)} (hfStar : fStar ∈ contConvexMapSetOn X)
    (hmin : IsMinOn (empiricalMseLoss xData yData) (contConvexMapSetOn X) fStar)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) p d width),
      net.IsNonnegWeights ∧
      empiricalMseLoss xData yData fStar ≤ empiricalMseLoss xData yData (net.eval Real.relu) ∧
      empiricalMseLoss xData yData (net.eval Real.relu) ≤
        empiricalMseLoss xData yData fStar + δ := by
  obtain ⟨k, width, net, hW, -, hle⟩ :=
    exists_ficnn_empiricalMseLoss_le_add xData yData hX_comp hxData hfStar hδ
  exact ⟨k, width, net, hW,
    isMinOn_iff.mp hmin _ (icnnMapSet_subset_contConvexMapSetOn hX_conv ⟨k, width, net, hW, rfl⟩),
    hle⟩

/-- **Exact infimum identity on compact convex domains**: when $X \subseteq \mathbb{R}^p$ is
compact and convex and contains all training inputs $x_i$, the infimum empirical MSE loss over
nonnegative-weight ReLU `Ficnn`s equals the infimum empirical MSE loss over all continuous convex
mappings on $X$. -/
theorem sInf_icnnMapSet_eq_sInf_contConvexMapSetOn {X : Set (Fin p → ℝ)}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hxData : ∀ i, xData i ∈ X) :
    sInf (empiricalMseLoss xData yData '' icnnMapSet p d) =
      sInf (empiricalMseLoss xData yData '' contConvexMapSetOn X) := by
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
    (sInf_contConvexMapSetOn_le_sInf_icnnMapSet xData yData hX_conv)
  have hcont_ne := (icnnMapSet_nonempty p d).mono (icnnMapSet_subset_contConvexMapSetOn hX_conv)
  obtain ⟨_, ⟨fStar, hfStar, rfl⟩, hfStar_lt⟩ :=
    Real.lt_sInf_add_pos (hcont_ne.image (empiricalMseLoss xData yData)) (half_pos hδ)
  obtain ⟨k, width, net, hW, hnet_lt, -⟩ :=
    exists_ficnn_empiricalMseLoss_le_add xData yData hX_comp hxData hfStar (half_pos hδ)
  have hinf_le := csInf_le (bddBelow_image_empiricalMseLoss xData yData (icnnMapSet p d))
    ⟨net.eval Real.relu, ⟨k, width, net, hW, rfl⟩, rfl⟩
  linarith

/-- **Global empirical convex regression bound on $\mathbb{R}^p$**: without any domain compactness
or continuity assumption, for every $f^* \in \mathrm{convexMapSetOn}\ \mathrm{Set.univ}$ and
$\delta > 0$, there exists a nonnegative-weight ReLU `Ficnn` satisfying
$L(f_\theta) < L(f^*) + \delta$ and $L(f_\theta) \le L(f^*) + \delta$. -/
theorem exists_ficnn_empiricalMseLoss_le_add_univ
    {fStar : (Fin p → ℝ) → (Fin d → ℝ)} (hfStar : fStar ∈ convexMapSetOn Set.univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) p d width),
      net.IsNonnegWeights ∧
      empiricalMseLoss xData yData (net.eval Real.relu) <
        empiricalMseLoss xData yData fStar + δ ∧
      empiricalMseLoss xData yData (net.eval Real.relu) ≤
        empiricalMseLoss xData yData fStar + δ := by
  let C : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (fStar (xData i) - yData i)‖
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hε_pos : 0 < min 1 (δ / (2 * C + 2)) := lt_min zero_lt_one (div_pos hδ (by linarith))
  obtain ⟨k, width, net, hW, -, -, hl2⟩ := exists_ficnn_eval_norm_sub_lt_of_convexOn_univ_compact
    (finite_range xData).isCompact hfStar hε_pos
  have hlt := empiricalMseLoss_lt_add_of_pointwise_lt xData yData fStar (net.eval Real.relu) hδ
    fun i ↦ hl2 (xData i) (mem_range_self i)
  exact ⟨k, width, net, hW, hlt, hlt.le⟩

/-- **Global infimum identity on $\mathbb{R}^p$**: for any nonempty finite dataset
$\{(x_i, y_i^*)\}_{i=1}^N$, the infimum empirical MSE loss over nonnegative-weight ReLU `Ficnn`s
equals the infimum empirical MSE loss over all globally convex mappings
$\mathbb{R}^p \to \mathbb{R}^d$. -/
theorem sInf_icnnMapSet_eq_sInf_convexMapSetOn_univ :
    sInf (empiricalMseLoss xData yData '' icnnMapSet p d) =
      sInf (empiricalMseLoss xData yData '' convexMapSetOn Set.univ) := by
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
    (sInf_convexMapSetOn_le_sInf_icnnMapSet xData yData convex_univ)
  have hconv_ne := (icnnMapSet_nonempty p d).mono (icnnMapSet_subset_convexMapSetOn convex_univ)
  obtain ⟨_, ⟨fStar, hfStar, rfl⟩, hfStar_lt⟩ :=
    Real.lt_sInf_add_pos (hconv_ne.image (empiricalMseLoss xData yData)) (half_pos hδ)
  obtain ⟨k, width, net, hW, hnet_lt, -⟩ :=
    exists_ficnn_empiricalMseLoss_le_add_univ xData yData hfStar (half_pos hδ)
  have hinf_le := csInf_le (bddBelow_image_empiricalMseLoss xData yData (icnnMapSet p d))
    ⟨net.eval Real.relu, ⟨k, width, net, hW, rfl⟩, rfl⟩
  linarith
end ApproximationOfBestConvexRegression

end IcnnConvexRegression

end Papers.arxiv_2505_04037
