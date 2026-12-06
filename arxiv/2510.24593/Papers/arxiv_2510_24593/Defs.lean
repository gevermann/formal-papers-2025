module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karen Habermann, Emmanuel Hartman,
   "Brownian motion on spaces of discrete regular curves", arXiv:2510.24593,
   https://arxiv.org/abs/2510.24593v1, DOI: https://doi.org/10.1214/26-ECP768. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.ContDiffZPow
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Spaces of Discrete Regular Curves and Discrete Sobolev Metrics

This module formalizes the geometric carriers and discrete Sobolev Riemannian metrics studied
in Habermann and Hartman, *Brownian motion on spaces of discrete regular curves*
(`arXiv:2510.24593v1`, DOI `10.1214/26-ECP768`). All declarations in this module are proved under
standard Lean axioms.

## Main declarations

- `CurveAmbient d n`, `curveStdOrthonormalBasis d n`, and `finrank_curveAmbient`: the ambient
  Euclidean space $\mathbb{R}^{d \times n}$ of $n$ ordered vertices in $\mathbb{R}^d$.
- `cyclicNext`, `cyclicPrev`, and `cyclicNextEquiv`: cyclic shifts on $\mathbb{Z}/n\mathbb{Z}$.
- `discreteRegularCurvesOpens d n` and `DiscreteRegularCurves d n`: the open submanifold
  $\mathbb{R}_*^{d \times n}$ of closed polygonal curves with distinct adjacent vertices.
- `curveEdge`, `edgeLength`, `curveLength`, `arcLengthDeriv`, `sobolevWeight`, and
  `sobolevForm`: discrete edges $e_i(v)$, edge lengths $|e_i(v)|$, total perimeter $l(v)$,
  recursive arc-length derivatives $\mathrm{D}_s^m h$, quadrature weights $\mu_i$, and the
  discrete Sobolev inner product $g_v^m(h, k)$.
- `sobolevMetric d n m`, `SobolevCurveSpace d n m`, `geodesicBall`, `regularPolygon`,
  `isPathConnected_univ_discreteRegularCurves`, and `RegularCurveManifold`: the smooth
  Riemannian metric $g^m$, regular $n$-gon witnesses, global path-connectedness for $d \ge 2$
  and $n \ge 3$, and the connected Riemannian manifold carrier.

## Source correspondence

Informal source: `main.tex` (`arXiv:2510.24593v1`):

- Section 1 definitions (lines 133–153): `CurveAmbient`, `DiscreteRegularCurves`, `curveEdge`,
  `edgeLength`, `curveLength`, `arcLengthDeriv`, `sobolevWeight`, `sobolevForm`,
  `sobolevMetric`, `SobolevCurveSpace`, `RegularCurveManifold`.
- Geodesic balls $B_{g^m}(v_0, r)$ (line 227): `geodesicBall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_24593

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

/-! ### 1. Ambient Euclidean Space of Ordered Vertices -/

/-- Ambient Euclidean space $\mathbb{R}^{d \times n}$ of $n$ ordered points in $\mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
abbrev CurveAmbient (d n : ℕ) : Type :=
  PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))

/-- Canonical standard orthonormal basis of `CurveAmbient d n` indexed by `Fin n × Fin d`. -/
@[nolint defsWithUnderscore]
def curveStdOrthonormalBasis (d n : ℕ) :
    OrthonormalBasis (Fin n × Fin d) ℝ (CurveAmbient d n) :=
  (Pi.orthonormalBasis fun _ : Fin n ↦ EuclideanSpace.basisFun (Fin d) ℝ).reindex
    (Equiv.sigmaEquivProd (Fin n) (Fin d))

theorem curveStdOrthonormalBasis_def (d n : ℕ) :
    curveStdOrthonormalBasis d n =
      (Pi.orthonormalBasis fun _ : Fin n ↦ EuclideanSpace.basisFun (Fin d) ℝ).reindex
        (Equiv.sigmaEquivProd (Fin n) (Fin d)) := by rfl

@[simp]
theorem curveStdOrthonormalBasis_apply (d n : ℕ) (p : Fin n × Fin d) (j : Fin n) (k : Fin d) :
    curveStdOrthonormalBasis d n p j k = if j = p.1 ∧ k = p.2 then 1 else 0 := by
  rw [curveStdOrthonormalBasis_def, OrthonormalBasis.reindex_apply]
  change Pi.orthonormalBasis (fun _ : Fin n ↦ EuclideanSpace.basisFun (Fin d) ℝ)
      ⟨p.1, p.2⟩ j k = _
  rw [Pi.orthonormalBasis_apply, EuclideanSpace.basisFun_apply]
  by_cases hj : j = p.1
  · subst hj; simp [PiLp.single_apply]
  · simp [hj]

@[simp]
theorem curveStdOrthonormalBasis_repr_apply (d n : ℕ) (v : CurveAmbient d n)
    (p : Fin n × Fin d) :
    (curveStdOrthonormalBasis d n).repr v p = v p.1 p.2 := by
  rw [curveStdOrthonormalBasis_def, OrthonormalBasis.repr_reindex]; rfl

theorem finrank_curveAmbient (d n : ℕ) : Module.finrank ℝ (CurveAmbient d n) = n * d := by
  rw [Module.finrank_eq_card_basis (curveStdOrthonormalBasis d n).toBasis, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

theorem finrank_curveAmbient_eq_mul_comm (d n : ℕ) :
    Module.finrank ℝ (CurveAmbient d n) = d * n := by
  rw [finrank_curveAmbient, Nat.mul_comm]

/-! ### 2. Cyclic Vertex Indexing on `Fin n` -/

/-- Cyclic successor `i + 1 mod n` on `Fin n`. -/
@[nolint defsWithUnderscore]
def cyclicNext {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

theorem cyclicNext_def {n : ℕ} :
    @cyclicNext n = fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp] theorem val_cyclicNext {n : ℕ} (i : Fin n) : (cyclicNext i).val = (i.val + 1) % n := by rfl

/-- Cyclic predecessor `i - 1 mod n` on `Fin n`. -/
@[nolint defsWithUnderscore]
def cyclicPrev {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩

theorem cyclicPrev_def {n : ℕ} :
    @cyclicPrev n = fun i ↦ ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp]
theorem val_cyclicPrev {n : ℕ} (i : Fin n) : (cyclicPrev i).val = (i.val + n - 1) % n := by rfl

@[simp]
theorem cyclicNext_cyclicPrev {n : ℕ} (i : Fin n) : cyclicNext (cyclicPrev i) = i := by
  ext; have hn : 1 ≤ n := i.pos
  calc ((i.val + n - 1) % n + 1) % n = (i.val + n - 1 + 1) % n := Nat.mod_add_mod _ _ _
    _ = (i.val + n) % n := by rw [Nat.sub_add_cancel (by omega)]
    _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp]
theorem cyclicPrev_cyclicNext {n : ℕ} (i : Fin n) : cyclicPrev (cyclicNext i) = i := by
  ext
  by_cases h : i.val + 1 < n
  · rw [val_cyclicPrev, val_cyclicNext, Nat.mod_eq_of_lt h,
      show i.val + 1 + n - 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · rw [val_cyclicPrev, val_cyclicNext, show i.val + 1 = n by omega, Nat.mod_self, Nat.zero_add,
      show n - 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic vertex shift `i ↦ i + 1 mod n` as a permutation of `Fin n`. -/
@[nolint defsWithUnderscore]
def cyclicNextEquiv (n : ℕ) : Equiv.Perm (Fin n) :=
  ⟨cyclicNext, cyclicPrev, cyclicPrev_cyclicNext, cyclicNext_cyclicPrev⟩

theorem cyclicNextEquiv_def (n : ℕ) :
    cyclicNextEquiv n = ⟨cyclicNext, cyclicPrev, cyclicPrev_cyclicNext, cyclicNext_cyclicPrev⟩ := by
  rfl

@[simp]
theorem cyclicNextEquiv_apply (n : ℕ) (i : Fin n) : cyclicNextEquiv n i = cyclicNext i := by rfl

@[simp]
theorem cyclicNextEquiv_symm_apply (n : ℕ) (i : Fin n) :
    (cyclicNextEquiv n).symm i = cyclicPrev i := by rfl

theorem cyclicNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cyclicNext i ≠ i := by
  intro h; have hval : (i.val + 1) % n = i.val := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at hval; omega

theorem sum_comp_cyclicNext {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ i : Fin n, f (cyclicNext i)) = ∑ i : Fin n, f i := Equiv.sum_comp (cyclicNextEquiv n) f

theorem sum_comp_cyclicPrev {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ i : Fin n, f (cyclicPrev i)) = ∑ i : Fin n, f i :=
  Equiv.sum_comp (cyclicNextEquiv n).symm f

/-! ### 3. Open Submanifold of Discrete Regular Curves -/

/-- Open subset $\mathbb{R}_*^{d \times n} \subseteq \mathbb{R}^{d \times n}$ of closed polygonal
curves with distinct adjacent vertices. -/
@[nolint defsWithUnderscore]
def discreteRegularCurvesOpens (d n : ℕ) : Opens (CurveAmbient d n) where
  carrier := {v : CurveAmbient d n | ∀ i : Fin n, v i ≠ v (cyclicNext i)}
  is_open' := by
    rw [show {v : CurveAmbient d n | ∀ i : Fin n, v i ≠ v (cyclicNext i)} =
      ⋂ i : Fin n, {v : CurveAmbient d n | v i ≠ v (cyclicNext i)} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_ne_fun (PiLp.continuous_apply 2 _ i) (PiLp.continuous_apply 2 _ (cyclicNext i))

@[simp]
theorem coe_discreteRegularCurvesOpens (d n : ℕ) :
    (discreteRegularCurvesOpens d n : Set (CurveAmbient d n)) =
      {v : CurveAmbient d n | ∀ i : Fin n, v i ≠ v (cyclicNext i)} := by rfl

@[simp]
theorem mem_discreteRegularCurvesOpens {d n : ℕ} {v : CurveAmbient d n} :
    v ∈ discreteRegularCurvesOpens d n ↔ ∀ i : Fin n, v i ≠ v (cyclicNext i) := Iff.rfl

/-- Manifold of discrete regular closed curves $\mathbb{R}_*^{d \times n}$ in $\mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def DiscreteRegularCurves (d n : ℕ) : Type := discreteRegularCurvesOpens d n

namespace DiscreteRegularCurves

@[nolint defsWithUnderscore]
instance instTopologicalSpace (d n : ℕ) : TopologicalSpace (DiscreteRegularCurves d n) :=
  inferInstanceAs (TopologicalSpace (discreteRegularCurvesOpens d n))
instance instT3Space (d n : ℕ) : T3Space (DiscreteRegularCurves d n) :=
  inferInstanceAs (T3Space (discreteRegularCurvesOpens d n))
instance instSecondCountableTopology (d n : ℕ) :
    SecondCountableTopology (DiscreteRegularCurves d n) :=
  inferInstanceAs (SecondCountableTopology (discreteRegularCurvesOpens d n))
instance instLindelofSpace (d n : ℕ) : LindelofSpace (DiscreteRegularCurves d n) := inferInstance
@[nolint defsWithUnderscore]
instance instMeasurableSpace (d n : ℕ) : MeasurableSpace (DiscreteRegularCurves d n) :=
  borel (DiscreteRegularCurves d n)
instance instBorelSpace (d n : ℕ) : BorelSpace (DiscreteRegularCurves d n) := ⟨rfl⟩
@[nolint defsWithUnderscore]
instance instChartedSpace (d n : ℕ) : ChartedSpace (CurveAmbient d n) (DiscreteRegularCurves d n) :=
  inferInstanceAs (ChartedSpace (CurveAmbient d n) (discreteRegularCurvesOpens d n))
instance instIsManifold (d n : ℕ) {k : ℕ∞ω} :
    IsManifold 𝓘(ℝ, CurveAmbient d n) k (DiscreteRegularCurves d n) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, CurveAmbient d n) k (discreteRegularCurvesOpens d n))

/-- Ambient tuple in `CurveAmbient d n` represented by a discrete regular curve. -/
@[coe, nolint defsWithUnderscore] def coe {d n : ℕ} (v : DiscreteRegularCurves d n) :
    CurveAmbient d n :=
  (show discreteRegularCurvesOpens d n from v).1

@[nolint defsWithUnderscore]
instance instCoeOut (d n : ℕ) : CoeOut (DiscreteRegularCurves d n) (CurveAmbient d n) := ⟨coe⟩

/-- Build a discrete regular curve from an ambient tuple with distinct adjacent vertices. -/
@[nolint defsWithUnderscore]
def mk {d n : ℕ} (v : CurveAmbient d n) (hv : ∀ i : Fin n, v i ≠ v (cyclicNext i)) :
    DiscreteRegularCurves d n := (⟨v, hv⟩ : discreteRegularCurvesOpens d n)

@[simp] theorem coe_mk {d n : ℕ} (v : CurveAmbient d n)
    (hv : ∀ i : Fin n, v i ≠ v (cyclicNext i)) : (mk v hv : CurveAmbient d n) = v := by rfl

theorem coe_injective {d n : ℕ} :
    Function.Injective (coe : DiscreteRegularCurves d n → CurveAmbient d n) := Subtype.val_injective

@[simp] theorem coe_inj {d n : ℕ} {x y : DiscreteRegularCurves d n} :
    (x : CurveAmbient d n) = (y : CurveAmbient d n) ↔ x = y := coe_injective.eq_iff

@[ext] theorem ext {d n : ℕ} {x y : DiscreteRegularCurves d n}
    (h : (x : CurveAmbient d n) = (y : CurveAmbient d n)) : x = y := coe_injective h

theorem vertex_ne_next {d n : ℕ} (v : DiscreteRegularCurves d n) (i : Fin n) :
    (v : CurveAmbient d n) i ≠ (v : CurveAmbient d n) (cyclicNext i) :=
  (show discreteRegularCurvesOpens d n from v).2 i

@[simp] theorem mk_coe {d n : ℕ} (v : DiscreteRegularCurves d n) :
    mk (v : CurveAmbient d n) (vertex_ne_next v) = v := by rfl

@[simp] theorem range_coe (d n : ℕ) :
    Set.range (coe : DiscreteRegularCurves d n → CurveAmbient d n) =
      {v : CurveAmbient d n | ∀ i : Fin n, v i ≠ v (cyclicNext i)} :=
  Subtype.range_val

theorem isOpenEmbedding_coe {d n : ℕ} :
    Topology.IsOpenEmbedding (coe : DiscreteRegularCurves d n → CurveAmbient d n) :=
  (discreteRegularCurvesOpens d n).2.isOpenEmbedding_subtypeVal

theorem measurableEmbedding_coe {d n : ℕ} :
    MeasurableEmbedding (coe : DiscreteRegularCurves d n → CurveAmbient d n) :=
  isOpenEmbedding_coe.measurableEmbedding

theorem contMDiff_coe {d n : ℕ} {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) k
      (coe : DiscreteRegularCurves d n → CurveAmbient d n) :=
  contMDiff_subtype_val (U := discreteRegularCurvesOpens d n)

@[simp]
theorem contMDiff_coe_comp_iff {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}
    {d n : ℕ} {f : M → DiscreteRegularCurves d n} :
    ContMDiff IM 𝓘(ℝ, CurveAmbient d n) k (coe ∘ f) ↔ ContMDiff IM 𝓘(ℝ, CurveAmbient d n) k f :=
  TauCeti.ContMDiff.subtypeVal_comp_iff (discreteRegularCurvesOpens d n)
    (f : M → discreteRegularCurvesOpens d n)

@[simp] theorem chartAt_source {d n : ℕ} (α : DiscreteRegularCurves d n) :
    (chartAt (CurveAmbient d n) α).source = Set.univ := by
  let y : discreteRegularCurvesOpens d n := α
  change (chartAt (CurveAmbient d n) y).source = Set.univ
  rw [Opens.chartAt_eq]
  simp

@[simp] theorem chartAt_apply {d n : ℕ} (α x : DiscreteRegularCurves d n) :
    chartAt (CurveAmbient d n) α x = (x : CurveAmbient d n) := by rfl

end DiscreteRegularCurves

/-- Adjacent vertices of a discrete regular curve are distinct. -/
theorem vertex_ne_next {d n : ℕ} (v : DiscreteRegularCurves d n) (i : Fin n) :
    (v : CurveAmbient d n) i ≠ (v : CurveAmbient d n) (cyclicNext i) :=
  DiscreteRegularCurves.vertex_ne_next v i

/-! ### 4. Edges, Edge Lengths, Total Length, Arc-Length Derivatives & Sobolev Form -/

/-- Directed edge vector $e_i(v) = v_{i+1} - v_i$. -/
@[nolint defsWithUnderscore]
def curveEdge {d n : ℕ} (v : CurveAmbient d n) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  v (cyclicNext i) - v i

theorem curveEdge_def {d n : ℕ} : @curveEdge d n = fun v i ↦ v (cyclicNext i) - v i := by rfl

@[simp] theorem curveEdge_apply {d n : ℕ} (v : CurveAmbient d n) (i : Fin n) :
    curveEdge v i = v (cyclicNext i) - v i := by rfl

/-- Continuous linear map sending $v$ to its $i$-th edge vector $e_i(v)$. -/
@[nolint defsWithUnderscore]
def curveEdgeCLM (d n : ℕ) (i : Fin n) : CurveAmbient d n →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) (cyclicNext i) -
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) i

theorem curveEdgeCLM_def (d n : ℕ) (i : Fin n) :
    curveEdgeCLM d n i =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) (cyclicNext i) -
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) i := by rfl

@[simp] theorem curveEdgeCLM_apply (d n : ℕ) (i : Fin n) (v : CurveAmbient d n) :
    curveEdgeCLM d n i v = curveEdge v i := by rfl

theorem curveEdge_ne_zero {d n : ℕ} (v : DiscreteRegularCurves d n) (i : Fin n) :
    curveEdge (v : CurveAmbient d n) i ≠ 0 := sub_ne_zero.mpr (vertex_ne_next v i).symm

theorem sum_curveEdge_eq_zero {d n : ℕ} (v : CurveAmbient d n) :
    (∑ i : Fin n, curveEdge v i) = 0 := by
  simp only [curveEdge_apply, Finset.sum_sub_distrib, sum_comp_cyclicNext, sub_self]

/-- Euclidean length $|e_i(v)|$ of the $i$-th edge. -/
@[nolint defsWithUnderscore]
def edgeLength {d n : ℕ} (v : CurveAmbient d n) (i : Fin n) : ℝ := ‖curveEdge v i‖

theorem edgeLength_def {d n : ℕ} : @edgeLength d n = fun v i ↦ ‖curveEdge v i‖ := by rfl

@[simp] theorem edgeLength_apply {d n : ℕ} (v : CurveAmbient d n) (i : Fin n) :
    edgeLength v i = ‖curveEdge v i‖ := by rfl

theorem edgeLength_nonneg {d n : ℕ} (v : CurveAmbient d n) (i : Fin n) : 0 ≤ edgeLength v i :=
  norm_nonneg _

theorem edgeLength_pos {d n : ℕ} (v : DiscreteRegularCurves d n) (i : Fin n) :
    0 < edgeLength (v : CurveAmbient d n) i := norm_pos_iff.mpr (curveEdge_ne_zero v i)

theorem contDiffAt_edgeLength {d n : ℕ} {k : ℕ∞ω} {v : CurveAmbient d n} {i : Fin n}
    (hv : v i ≠ v (cyclicNext i)) :
    ContDiffAt ℝ k (fun w : CurveAmbient d n ↦ edgeLength w i) v :=
  ((curveEdgeCLM d n i).contDiff (n := k)).contDiffAt.norm ℝ (sub_ne_zero.mpr hv.symm)

/-- Total perimeter $l(v) = \sum_{i=0}^{n-1} |e_i(v)|$ of a discrete curve. -/
@[nolint defsWithUnderscore]
def curveLength {d n : ℕ} (v : CurveAmbient d n) : ℝ := ∑ i : Fin n, edgeLength v i

theorem curveLength_def {d n : ℕ} :
    @curveLength d n = fun v ↦ ∑ i : Fin n, edgeLength v i := by rfl

@[simp] theorem curveLength_apply {d n : ℕ} (v : CurveAmbient d n) :
    curveLength v = ∑ i : Fin n, edgeLength v i := by rfl

theorem curveLength_nonneg {d n : ℕ} (v : CurveAmbient d n) : 0 ≤ curveLength v :=
  Finset.sum_nonneg fun i _ ↦ edgeLength_nonneg v i

theorem curveLength_pos {d n : ℕ} (hn : 1 ≤ n) (v : DiscreteRegularCurves d n) :
    0 < curveLength (v : CurveAmbient d n) :=
  Finset.sum_pos (fun i _ ↦ edgeLength_pos v i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem curveLength_pos_of_fin {d n : ℕ} (i : Fin n) (v : DiscreteRegularCurves d n) :
    0 < curveLength (v : CurveAmbient d n) := curveLength_pos i.pos v

/-- Recursive discrete $m$-th order arc-length derivative $\mathrm{D}_s^m h$ along $v$. -/
@[nolint defsWithUnderscore]
def arcLengthDeriv {d n : ℕ} : ℕ → CurveAmbient d n → CurveAmbient d n → CurveAmbient d n
  | 0, _, h => h
  | m + 1, v, h =>
      WithLp.toLp 2 fun i : Fin n ↦
        if Odd (m + 1) then
          (edgeLength v i)⁻¹ • (arcLengthDeriv m v h (cyclicNext i) - arcLengthDeriv m v h i)
        else
          (((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹) •
            (arcLengthDeriv m v h i - arcLengthDeriv m v h (cyclicPrev i))

@[simp] theorem arcLengthDeriv_zero {d n : ℕ} (v h : CurveAmbient d n) :
    arcLengthDeriv 0 v h = h := by rfl

theorem arcLengthDeriv_succ_apply {d n : ℕ} (m : ℕ) (v h : CurveAmbient d n) (i : Fin n) :
    arcLengthDeriv (m + 1) v h i =
      if Odd (m + 1) then
        (edgeLength v i)⁻¹ • (arcLengthDeriv m v h (cyclicNext i) - arcLengthDeriv m v h i)
      else
        (((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹) •
          (arcLengthDeriv m v h i - arcLengthDeriv m v h (cyclicPrev i)) := by rfl

theorem arcLengthDeriv_succ_of_odd {d n : ℕ} {m : ℕ} (hm : Odd (m + 1))
    (v h : CurveAmbient d n) (i : Fin n) :
    arcLengthDeriv (m + 1) v h i =
      (edgeLength v i)⁻¹ • (arcLengthDeriv m v h (cyclicNext i) - arcLengthDeriv m v h i) := by
  rw [arcLengthDeriv_succ_apply, ite_eq_left_iff.mpr fun hno ↦ absurd hm hno]

theorem arcLengthDeriv_succ_of_even {d n : ℕ} {m : ℕ} (hm : Even (m + 1))
    (v h : CurveAmbient d n) (i : Fin n) :
    arcLengthDeriv (m + 1) v h i =
      (((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹) •
        (arcLengthDeriv m v h i - arcLengthDeriv m v h (cyclicPrev i)) := by
  rw [arcLengthDeriv_succ_apply,
    ite_eq_right_iff.mpr fun hodd ↦ absurd hm (Nat.not_even_iff_odd.mpr hodd)]

theorem arcLengthDeriv_of_odd {d n m : ℕ} (hm : Odd m) (v h : CurveAmbient d n) (i : Fin n) :
    arcLengthDeriv m v h i =
      (edgeLength v i)⁻¹ •
        (arcLengthDeriv (m - 1) v h (cyclicNext i) - arcLengthDeriv (m - 1) v h i) := by
  rcases m with _ | m
  · exact absurd hm (by decide)
  · exact arcLengthDeriv_succ_of_odd hm v h i

theorem arcLengthDeriv_of_even {d n m : ℕ} (hm0 : m ≠ 0) (hm : Even m)
    (v h : CurveAmbient d n) (i : Fin n) :
    arcLengthDeriv m v h i =
      (((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹) •
        (arcLengthDeriv (m - 1) v h i - arcLengthDeriv (m - 1) v h (cyclicPrev i)) := by
  rcases m with _ | m
  · exact absurd rfl hm0
  · exact arcLengthDeriv_succ_of_even hm v h i

@[simp] theorem arcLengthDeriv_zero_right {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    arcLengthDeriv m v 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => ext i k; simp [arcLengthDeriv_succ_apply, ih]

theorem arcLengthDeriv_add {d n : ℕ} (m : ℕ) (v h k : CurveAmbient d n) :
    arcLengthDeriv m v (h + k) = arcLengthDeriv m v h + arcLengthDeriv m v k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext i j
    rw [arcLengthDeriv_succ_apply, PiLp.add_apply, arcLengthDeriv_succ_apply,
      arcLengthDeriv_succ_apply, ih]
    split_ifs <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem arcLengthDeriv_smul {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) (c : ℝ)
    (h : CurveAmbient d n) :
    arcLengthDeriv m v (c • h) = c • arcLengthDeriv m v h := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext i j
    rw [arcLengthDeriv_succ_apply, PiLp.smul_apply, arcLengthDeriv_succ_apply, ih]
    split_ifs <;> simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring

theorem arcLengthDeriv_sub {d n : ℕ} (m : ℕ) (v h k : CurveAmbient d n) :
    arcLengthDeriv m v (h - k) = arcLengthDeriv m v h - arcLengthDeriv m v k := by
  rw [sub_eq_add_neg, arcLengthDeriv_add, show -k = (-1 : ℝ) • k by simp,
    arcLengthDeriv_smul, neg_one_smul, ← sub_eq_add_neg]

private def vertexSingleCLM (d n : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] CurveAmbient d n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (PiLp.single 2 i u : CurveAmbient d n)
      map_add' := fun x y ↦ by ext j k; by_cases h : j = i <;> [subst h; skip] <;> simp [*]
      map_smul' := fun c x ↦ by ext j k; by_cases h : j = i <;> [subst h; skip] <;> simp [*] }

/-- Discrete $m$-th order arc-length derivative along $v$ bundled as a continuous linear map. -/
@[nolint defsWithUnderscore]
def arcLengthDerivCLM {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    CurveAmbient d n →L[ℝ] CurveAmbient d n :=
  LinearMap.toContinuousLinearMap
    { toFun := arcLengthDeriv m v, map_add' := arcLengthDeriv_add m v,
      map_smul' := arcLengthDeriv_smul m v }

theorem arcLengthDerivCLM_def {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    arcLengthDerivCLM m v =
      LinearMap.toContinuousLinearMap
        { toFun := arcLengthDeriv m v, map_add' := arcLengthDeriv_add m v,
          map_smul' := arcLengthDeriv_smul m v } := by rfl

@[simp] theorem arcLengthDerivCLM_apply {d n : ℕ} (m : ℕ) (v h : CurveAmbient d n) :
    arcLengthDerivCLM m v h = arcLengthDeriv m v h := by rfl

private def diffEvenCLM (d n : ℕ) (i : Fin n) :
    CurveAmbient d n →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) i -
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) (cyclicPrev i)

private theorem arcLengthDerivCLM_succ_eq {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    arcLengthDerivCLM (m + 1) v =
      if Odd (m + 1) then
        ∑ i : Fin n, (edgeLength v i)⁻¹ •
          ((vertexSingleCLM d n i).comp ((curveEdgeCLM d n i).comp (arcLengthDerivCLM m v)))
      else
        ∑ i : Fin n, (((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹) •
          ((vertexSingleCLM d n i).comp ((diffEvenCLM d n i).comp (arcLengthDerivCLM m v))) := by
  ext h j k
  have hsum : ∀ F : Fin n → CurveAmbient d n, (∑ i : Fin n, F i) j k = ∑ i : Fin n, F i j k :=
    fun F ↦ by simp [WithLp.ofLp_sum]
  split_ifs with hm
  · rw [arcLengthDerivCLM_apply, arcLengthDeriv_succ_of_odd hm, FunLike.coe_sum,
      Finset.sum_apply, hsum, Finset.sum_eq_single j]
    · simp [vertexSingleCLM]
    · intro i _ hij
      change ((edgeLength v i)⁻¹ • (PiLp.single 2 i _ : CurveAmbient d n)) j k = 0
      simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [arcLengthDerivCLM_apply, arcLengthDeriv_succ_of_even (Nat.not_odd_iff_even.mp hm),
      FunLike.coe_sum, Finset.sum_apply, hsum, Finset.sum_eq_single j]
    · simp [vertexSingleCLM, diffEvenCLM]
    · intro i _ hij
      change ((((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹) •
        (PiLp.single 2 i _ : CurveAmbient d n)) j k = 0
      simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

theorem contDiffAt_arcLengthDerivCLM {d n : ℕ} {k : ℕ∞ω} (m : ℕ) {v : CurveAmbient d n}
    (hv : ∀ i : Fin n, v i ≠ v (cyclicNext i)) :
    ContDiffAt ℝ k (arcLengthDerivCLM (d := d) (n := n) m) v := by
  induction m with
  | zero =>
    rw [show arcLengthDerivCLM (d := d) (n := n) 0 =
        fun _ ↦ ContinuousLinearMap.id ℝ (CurveAmbient d n) by ext; rfl]
    exact contDiffAt_const
  | succ m ih =>
    rw [funext (arcLengthDerivCLM_succ_eq (d := d) (n := n) m)]
    by_cases hm : Odd (m + 1)
    · simp only [hm, ↓reduceIte]; refine ContDiffAt.sum fun i _ ↦ ?_
      have he : 0 < edgeLength v i := edgeLength_pos (DiscreteRegularCurves.mk v hv) i
      exact ((contDiffAt_edgeLength (hv i)).inv he.ne').smul
        (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp ih))
    · simp only [hm, ↓reduceIte]; refine ContDiffAt.sum fun i _ ↦ ?_
      have he1 : 0 < edgeLength v i := edgeLength_pos (DiscreteRegularCurves.mk v hv) i
      have he2 : 0 < edgeLength v (cyclicPrev i) :=
        edgeLength_pos (DiscreteRegularCurves.mk v hv) (cyclicPrev i)
      exact ((((contDiffAt_edgeLength (hv i)).add
        (contDiffAt_edgeLength (hv (cyclicPrev i)))).div_const 2).inv (by linarith)).smul
        (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp ih))

/-- Quadrature weight $\mu_i(v)$ in the $m$-th order discrete Sobolev metric. -/
@[nolint defsWithUnderscore]
def sobolevWeight {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) (i : Fin n) : ℝ :=
  if Odd m then edgeLength v i else (edgeLength v i + edgeLength v (cyclicPrev i)) / 2

theorem sobolevWeight_def {d n : ℕ} (m : ℕ) :
    @sobolevWeight d n m = fun v i ↦
      if Odd m then edgeLength v i else (edgeLength v i + edgeLength v (cyclicPrev i)) / 2 := by
  rfl

theorem sobolevWeight_apply {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) (i : Fin n) :
    sobolevWeight m v i =
      if Odd m then edgeLength v i else (edgeLength v i + edgeLength v (cyclicPrev i)) / 2 := by
  rfl

theorem sobolevWeight_of_odd {d n : ℕ} {m : ℕ} (hm : Odd m) (v : CurveAmbient d n) (i : Fin n) :
    sobolevWeight m v i = edgeLength v i := by
  dsimp only [sobolevWeight]; exact ite_eq_left_iff.mpr fun hno ↦ absurd hm hno

theorem sobolevWeight_of_even {d n : ℕ} {m : ℕ} (hm : Even m) (v : CurveAmbient d n)
    (i : Fin n) :
    sobolevWeight m v i = (edgeLength v i + edgeLength v (cyclicPrev i)) / 2 := by
  dsimp only [sobolevWeight]
  exact ite_eq_right_iff.mpr fun hodd ↦ absurd hm (Nat.not_even_iff_odd.mpr hodd)

theorem sobolevWeight_nonneg {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) (i : Fin n) :
    0 ≤ sobolevWeight m v i := by
  dsimp only [sobolevWeight]
  split_ifs
  · exact edgeLength_nonneg v i
  · linarith [edgeLength_nonneg v i, edgeLength_nonneg v (cyclicPrev i)]

theorem sobolevWeight_pos {d n : ℕ} (m : ℕ) (v : DiscreteRegularCurves d n) (i : Fin n) :
    0 < sobolevWeight m (v : CurveAmbient d n) i := by
  dsimp only [sobolevWeight]
  split_ifs
  · exact edgeLength_pos v i
  · linarith [edgeLength_pos v i, edgeLength_pos v (cyclicPrev i)]

@[simp] theorem sum_sobolevWeight {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    (∑ i : Fin n, sobolevWeight m v i) = curveLength v := by
  by_cases hm : Odd m
  · simp [sobolevWeight_of_odd hm]
  · simp only [sobolevWeight_of_even (Nat.not_odd_iff_even.mp hm), curveLength_apply, add_div,
      Finset.sum_add_distrib, ← Finset.sum_div, sum_comp_cyclicPrev]; ring

/-- Discrete Sobolev bilinear form $g_v^m(h, k)$ of order $m$ at $v$. -/
@[nolint defsWithUnderscore]
def sobolevForm {d n : ℕ} (m : ℕ) (v h k : CurveAmbient d n) : ℝ :=
  ∑ i : Fin n,
    (⟪h i, k i⟫_ℝ / curveLength v ^ 3 * ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2) +
      ⟪arcLengthDeriv m v h i, arcLengthDeriv m v k i⟫_ℝ /
        curveLength v ^ ((3 : ℤ) - 2 * (m : ℤ)) * sobolevWeight m v i)

theorem sobolevForm_def {d n : ℕ} (m : ℕ) :
    @sobolevForm d n m = fun v h k ↦
      ∑ i : Fin n,
        (⟪h i, k i⟫_ℝ / curveLength v ^ 3 *
            ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2) +
          ⟪arcLengthDeriv m v h i, arcLengthDeriv m v k i⟫_ℝ /
            curveLength v ^ ((3 : ℤ) - 2 * (m : ℤ)) * sobolevWeight m v i) := by rfl

@[simp] theorem sobolevForm_apply {d n : ℕ} (m : ℕ) (v h k : CurveAmbient d n) :
    sobolevForm m v h k =
      ∑ i : Fin n,
        (⟪h i, k i⟫_ℝ / curveLength v ^ 3 *
            ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2) +
          ⟪arcLengthDeriv m v h i, arcLengthDeriv m v k i⟫_ℝ /
            curveLength v ^ ((3 : ℤ) - 2 * (m : ℤ)) * sobolevWeight m v i) := by rfl

theorem sobolevForm_symm {d n : ℕ} (m : ℕ) (v h k : CurveAmbient d n) :
    sobolevForm m v h k = sobolevForm m v k h := by
  simp only [sobolevForm_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (h i) (k i),
    real_inner_comm (arcLengthDeriv m v h i) (arcLengthDeriv m v k i)]

theorem sobolevForm_self_ge_l2Term {d n : ℕ} (m : ℕ) (v h : CurveAmbient d n) :
    (∑ i : Fin n,
        ‖h i‖ ^ 2 / curveLength v ^ 3 * ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)) ≤
      sobolevForm m v h h := by
  rw [sobolevForm_apply]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hterm : 0 ≤ ‖arcLengthDeriv m v h i‖ ^ 2 /
      curveLength v ^ ((3 : ℤ) - 2 * (m : ℤ)) * sobolevWeight m v i :=
    mul_nonneg (div_nonneg (sq_nonneg _) (zpow_nonneg (curveLength_nonneg v) _))
      (sobolevWeight_nonneg m v i)
  linarith

theorem sobolevForm_self_nonneg {d n : ℕ} (m : ℕ) (v h : CurveAmbient d n) :
    0 ≤ sobolevForm m v h h := by
  refine le_trans (Finset.sum_nonneg fun i _ ↦ ?_) (sobolevForm_self_ge_l2Term m v h)
  exact mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (curveLength_nonneg v) 3))
    (by linarith [edgeLength_nonneg v i, edgeLength_nonneg v (cyclicPrev i)])

theorem sobolevForm_self_pos {d n : ℕ} (m : ℕ) (v : DiscreteRegularCurves d n)
    {h : CurveAmbient d n} (hh : h ≠ 0) :
    0 < sobolevForm m (v : CurveAmbient d n) h h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (by ext i; exact i.elim0) hh
  · have hex : ∃ i : Fin n, h i ≠ 0 := by by_contra! hall; exact hh (by ext i k; simp [hall i])
    obtain ⟨i₀, hi₀⟩ := hex
    refine lt_of_lt_of_le ?_ (sobolevForm_self_ge_l2Term m (v : CurveAmbient d n) h)
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (div_nonneg (sq_nonneg _)
        (pow_nonneg (curveLength_nonneg (v : CurveAmbient d n)) 3))
        (by linarith [edgeLength_nonneg (v : CurveAmbient d n) i,
          edgeLength_nonneg (v : CurveAmbient d n) (cyclicPrev i)])
    · exact mul_pos (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
        (pow_pos (curveLength_pos hn v) 3))
        (by linarith [edgeLength_pos v i₀, edgeLength_pos v (cyclicPrev i₀)])

private def vertexInnerCLM (d n : ℕ) (i : Fin n) :
    CurveAmbient d n →L[ℝ] CurveAmbient d n →L[ℝ] ℝ :=
  (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).bilinearComp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) i)
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) i)

/-- Discrete Sobolev form $g_v^m$ bundled as a continuous bilinear map on `CurveAmbient d n`. -/
@[nolint defsWithUnderscore]
def sobolevFormCLM {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    CurveAmbient d n →L[ℝ] CurveAmbient d n →L[ℝ] ℝ :=
  ∑ i : Fin n,
    ((((curveLength v ^ 3)⁻¹ * ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)) •
        vertexInnerCLM d n i) +
      (((curveLength v ^ ((3 : ℤ) - 2 * (m : ℤ)))⁻¹ * sobolevWeight m v i) •
        (vertexInnerCLM d n i).bilinearComp (arcLengthDerivCLM m v) (arcLengthDerivCLM m v)))

@[simp] theorem sobolevFormCLM_apply {d n : ℕ} (m : ℕ) (v h k : CurveAmbient d n) :
    sobolevFormCLM m v h k = sobolevForm m v h k := by
  simp only [sobolevFormCLM, sobolevForm_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (curveLength v ^ 3)⁻¹ * ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2) *
      ⟪h i, k i⟫_ℝ +
    (curveLength v ^ ((3 : ℤ) - 2 * (m : ℤ)))⁻¹ * sobolevWeight m v i *
      ⟪arcLengthDeriv m v h i, arcLengthDeriv m v k i⟫_ℝ = _
  ring

theorem contDiffAt_sobolevFormCLM {d n : ℕ} {k : ℕ∞ω} (m : ℕ) {v : CurveAmbient d n}
    (hv : ∀ i : Fin n, v i ≠ v (cyclicNext i)) :
    ContDiffAt ℝ k (sobolevFormCLM (d := d) (n := n) m) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show sobolevFormCLM (d := d) (n := 0) m = fun _ ↦ 0 by ext; simp [sobolevFormCLM]]
    exact contDiffAt_const
  · have hlen_pos : 0 < curveLength v := curveLength_pos hn (DiscreteRegularCurves.mk v hv)
    have hlen_cd : ContDiffAt ℝ k (curveLength (d := d) (n := n)) v :=
      ContDiffAt.sum fun i _ ↦ contDiffAt_edgeLength (hv i)
    have hD := contDiffAt_arcLengthDerivCLM (k := k) m hv
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hc1 := ((hlen_cd.pow 3).inv (pow_ne_zero 3 hlen_pos.ne')).mul
      (((contDiffAt_edgeLength (hv i)).add
        (contDiffAt_edgeLength (hv (cyclicPrev i)))).div_const 2)
    have hw_cd : ContDiffAt ℝ k (fun w : CurveAmbient d n ↦ sobolevWeight m w i) v := by
      by_cases hm : Odd m
      · simp_rw [sobolevWeight_of_odd hm]; exact contDiffAt_edgeLength (hv i)
      · simp_rw [sobolevWeight_of_even (Nat.not_odd_iff_even.mp hm)]
        exact ((contDiffAt_edgeLength (hv i)).add
          (contDiffAt_edgeLength (hv (cyclicPrev i)))).div_const 2
    have hc2 : ContDiffAt ℝ k (fun w : CurveAmbient d n ↦
        (curveLength w ^ ((3 : ℤ) - 2 * (m : ℤ)))⁻¹ * sobolevWeight m w i) v :=
      ((hlen_cd.zpow (m := (3 : ℤ) - 2 * (m : ℤ)) (Or.inl hlen_pos.ne')).inv
        (zpow_ne_zero _ hlen_pos.ne')).mul hw_cd
    have hbilin : ContDiffAt ℝ k (fun w : CurveAmbient d n ↦
        (vertexInnerCLM d n i).bilinearComp (arcLengthDerivCLM m w) (arcLengthDerivCLM m w)) v := by
      refine ((((ContinuousLinearMap.compL ℝ (CurveAmbient d n) (CurveAmbient d n) ℝ).flip.contDiff
          (n := k)).contDiffAt.comp v hD).clm_comp
        ((contDiffAt_const (c := vertexInnerCLM d n i)).clm_comp hD)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ ?_)
      ext p q; rfl
    exact (hc1.smul contDiffAt_const).add (hc2.smul hbilin)

theorem contMDiff_sobolevFormCLM (d n m : ℕ) :
    ContMDiff 𝓘(ℝ, CurveAmbient d n)
      𝓘(ℝ, CurveAmbient d n →L[ℝ] CurveAmbient d n →L[ℝ] ℝ) ∞
      (fun v : DiscreteRegularCurves d n ↦ sobolevFormCLM m (v : CurveAmbient d n)) :=
  fun v ↦ (contDiffAt_sobolevFormCLM (k := ∞) m v.vertex_ne_next).contMDiffAt.comp v
    (DiscreteRegularCurves.contMDiff_coe v)

/-! ### 5. Smooth Riemannian Metric `g^m` & Connected Manifold Carrier -/

private theorem trivializationAt_symm_vectorSpace {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x y v : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : F → Type _) x).symm y v =
      (tangentSpaceCastModel 𝓘(ℝ, F) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, F)) (by simp)

private def sobolevAmbientBilin (d n m : ℕ) (v : CurveAmbient d n) :
    TangentSpace 𝓘(ℝ, CurveAmbient d n) v →L[ℝ]
      TangentSpace 𝓘(ℝ, CurveAmbient d n) v →L[ℝ] ℝ :=
  let e := tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) v
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (sobolevFormCLM m v)

private def sobolevBilinearSection (d n m : ℕ) :
    TauCeti.Manifold.BilinearSection 𝓘(ℝ, CurveAmbient d n) (CurveAmbient d n)
      (fun v : DiscreteRegularCurves d n ↦ TangentSpace 𝓘(ℝ, CurveAmbient d n) v) ℝ ∞ where
  toFun := TauCeti.Manifold.restrictOpenTangentSpaceBilinear (sobolevAmbientBilin d n m)
    (discreteRegularCurvesOpens d n)
  contMDiff_toFun x := by
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
      (U := discreteRegularCurvesOpens d n) (x := x) ?_
    rw [contMDiffAt_section_iff]
    convert (contDiffAt_sobolevFormCLM (k := ∞) m x.2).contMDiffAt using 1
    ext y v w; simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      trivializationAt_symm_vectorSpace, sobolevAmbientBilin,
      ContinuousLinearEquiv.arrowCongr_apply]

private theorem sobolevBilinearSection_apply (d n m : ℕ) (v : DiscreteRegularCurves d n)
    (h k : TangentSpace 𝓘(ℝ, CurveAmbient d n) v) :
    sobolevBilinearSection d n m v h k =
      sobolevForm m (v : CurveAmbient d n)
        (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) v h)
        (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) v k) := by
  let y : discreteRegularCurvesOpens d n := v
  have hr := TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply
    (I := 𝓘(ℝ, CurveAmbient d n)) (sobolevAmbientBilin d n m)
    (discreteRegularCurvesOpens d n) y h k
  have eh := TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, CurveAmbient d n)) y h
  have ek := TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, CurveAmbient d n)) y k
  rw [eh, ek] at hr
  exact hr.trans (sobolevFormCLM_apply m (v : CurveAmbient d n) _ _)

/-- Smooth $m$-th order discrete Sobolev Riemannian metric $g^m$ on `DiscreteRegularCurves d n`. -/
@[nolint defsWithUnderscore]
def sobolevMetric (d n m : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, CurveAmbient d n) ∞ (CurveAmbient d n)
      (fun v : DiscreteRegularCurves d n ↦ TangentSpace 𝓘(ℝ, CurveAmbient d n) v) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection (sobolevBilinearSection d n m)
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).mpr
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).mpr fun v h k ↦ by
          rw [sobolevBilinearSection_apply, sobolevBilinearSection_apply, sobolevForm_symm],
        fun v h hh ↦ by
          rw [sobolevBilinearSection_apply]
          exact sobolevForm_self_pos m v (by simpa using hh)⟩)

@[simp] theorem sobolevMetric_inner (d n m : ℕ) (v : DiscreteRegularCurves d n)
    (h k : TangentSpace 𝓘(ℝ, CurveAmbient d n) v) :
    (sobolevMetric d n m).inner v h k =
      sobolevForm m (v : CurveAmbient d n)
        (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) v h)
        (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) v k) := by
  rw [sobolevMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    sobolevBilinearSection_apply]

/-- Manifold of discrete regular curves equipped with the $m$-th order Sobolev metric $g^m$. -/
@[nolint defsWithUnderscore]
abbrev SobolevCurveSpace (d n m : ℕ) : Type := TauCeti.WithMetric (sobolevMetric d n m)

instance instT3SpaceSobolevCurveSpace (d n m : ℕ) : T3Space (SobolevCurveSpace d n m) :=
  (TauCeti.WithMetric.homeomorph (sobolevMetric d n m)).symm.t3Space

instance instSecondCountableTopologySobolevCurveSpace (d n m : ℕ) :
    SecondCountableTopology (SobolevCurveSpace d n m) :=
  (TauCeti.WithMetric.homeomorph (sobolevMetric d n m)).secondCountableTopology

@[reducible, nolint defsWithUnderscore]
instance instEMetricSpaceSobolevCurveSpace (d n m : ℕ) :
    EMetricSpace (SobolevCurveSpace d n m) :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, CurveAmbient d n) (SobolevCurveSpace d n m)

instance instIsRiemannianManifoldSobolevCurveSpace (d n m : ℕ) :
    IsRiemannianManifold 𝓘(ℝ, CurveAmbient d n) (SobolevCurveSpace d n m) := ⟨fun _ _ ↦ rfl⟩

@[simp] theorem sobolevCurveSpace_inner (d n m : ℕ) (x : SobolevCurveSpace d n m)
    (h k : TangentSpace 𝓘(ℝ, CurveAmbient d n) x) :
    ⟪h, k⟫_ℝ =
      sobolevForm m (x.ofWithMetric : CurveAmbient d n)
        (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) x h)
        (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) x k) := by
  rw [TauCeti.WithMetric.inner_def, sobolevMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

/-- Open Riemannian geodesic ball of radius $r$ centered at $v_0$ in
$(\mathbb{R}_*^{d \times n}, g^m)$. -/
@[nolint defsWithUnderscore]
def geodesicBall {d n : ℕ} (m : ℕ) (v₀ : DiscreteRegularCurves d n) (r : ℝ) :
    Set (DiscreteRegularCurves d n) :=
  {v | riemannianEDist 𝓘(ℝ, CurveAmbient d n)
      (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v₀)
      (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v) < ENNReal.ofReal r}

theorem geodesicBall_def {d n : ℕ} (m : ℕ) (v₀ : DiscreteRegularCurves d n) (r : ℝ) :
    geodesicBall m v₀ r =
      {v | riemannianEDist 𝓘(ℝ, CurveAmbient d n)
          (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v₀)
          (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v) < ENNReal.ofReal r} := by rfl

@[simp] theorem mem_geodesicBall_iff {d n : ℕ} {m : ℕ} {v₀ v : DiscreteRegularCurves d n}
    {r : ℝ} :
    v ∈ geodesicBall m v₀ r ↔
      riemannianEDist 𝓘(ℝ, CurveAmbient d n)
        (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v₀)
        (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v) < ENNReal.ofReal r := Iff.rfl

/-! ### 6. Regular Polygon Witness, Path-Connectedness & `RegularCurveManifold` -/

/-- Ambient vertex tuple of the unit-radius regular $n$-gon in the first two coordinates. -/
@[nolint defsWithUnderscore]
def regularPolygonAmbient {d n : ℕ} (hd : 2 ≤ d) (_hn : 3 ≤ n) : CurveAmbient d n :=
  WithLp.toLp 2 fun i : Fin n ↦
    Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
      Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

theorem regularPolygonAmbient_def {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    regularPolygonAmbient hd hn =
      WithLp.toLp 2 fun i : Fin n ↦
        Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) •
            EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) •
            EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by rfl

@[simp] theorem regularPolygonAmbient_apply {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (i : Fin n) :
    regularPolygonAmbient hd hn i =
      Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) •
          EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by rfl

theorem regularPolygonAmbient_vertex_ne_next {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    (i : Fin n) :
    regularPolygonAmbient hd hn i ≠ regularPolygonAmbient hd hn (cyclicNext i) := by
  intro heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hangle_pos : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hangle_le : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos (2 * Real.pi / (n : ℝ)) < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hangle_pos.le, hangle_le⟩ hangle_pos
  have hc0 : Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * ((cyclicNext i).val : ℝ) / (n : ℝ)) := by
    simpa [regularPolygonAmbient] using
      congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u ⟨0, by omega⟩) heq
  have hc1 : Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) =
      Real.sin (2 * Real.pi * ((cyclicNext i).val : ℝ) / (n : ℝ)) := by
    simpa [regularPolygonAmbient] using
      congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u ⟨1, by omega⟩) heq
  by_cases hlt : i.val + 1 < n
  · have hnext : ((cyclicNext i).val : ℝ) = (i.val : ℝ) + 1 := by
      rw [val_cyclicNext, Nat.mod_eq_of_lt hlt]; push_cast; rfl
    rw [hnext] at hc0 hc1
    set θ₁ : ℝ := 2 * Real.pi * (i.val : ℝ) / (n : ℝ)
    have hθ₂ : 2 * Real.pi * ((i.val : ℝ) + 1) / (n : ℝ) = θ₁ + 2 * Real.pi / (n : ℝ) := by ring
    rw [hθ₂] at hc0 hc1
    refine hcos_lt.ne ?_
    calc Real.cos (2 * Real.pi / (n : ℝ))
        = Real.cos ((θ₁ + 2 * Real.pi / (n : ℝ)) - θ₁) := by ring_nf
      _ = Real.cos (θ₁ + 2 * Real.pi / (n : ℝ)) * Real.cos θ₁ +
            Real.sin (θ₁ + 2 * Real.pi / (n : ℝ)) * Real.sin θ₁ := Real.cos_sub _ _
      _ = Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 := by rw [← hc0, ← hc1]; ring
      _ = 1 := Real.cos_sq_add_sin_sq θ₁
  · have hi : i.val + 1 = n := by omega
    rw [val_cyclicNext, hi, Nat.mod_self] at hc0
    have hir : (i.val : ℝ) = (n : ℝ) - 1 := by
      have : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hi
      linarith
    have hθ₁ : 2 * Real.pi * (i.val : ℝ) / (n : ℝ) = 2 * Real.pi - 2 * Real.pi / (n : ℝ) := by
      rw [hir]; field_simp [hn_pos.ne']
    rw [hθ₁, Real.cos_two_pi_sub] at hc0
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at hc0
    exact hcos_lt.ne hc0

/-- Explicit unit-radius regular $n$-gon in `DiscreteRegularCurves d n` for $d \ge 2$, $n \ge 3$. -/
@[nolint defsWithUnderscore]
def regularPolygon {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) : DiscreteRegularCurves d n :=
  DiscreteRegularCurves.mk (regularPolygonAmbient hd hn)
    (regularPolygonAmbient_vertex_ne_next hd hn)

theorem regularPolygon_def {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    regularPolygon hd hn =
      DiscreteRegularCurves.mk (regularPolygonAmbient hd hn)
        (regularPolygonAmbient_vertex_ne_next hd hn) := by rfl

@[simp] theorem coe_regularPolygon {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    (regularPolygon hd hn : CurveAmbient d n) = regularPolygonAmbient hd hn := by rfl

theorem nonempty_discreteRegularCurves {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    Nonempty (DiscreteRegularCurves d n) := ⟨regularPolygon hd hn⟩

private theorem edgeSubspace_ne_top {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (i : Fin n)
    (u : EuclideanSpace ℝ (Fin d)) :
    (Submodule.span ℝ {u}).comap (curveEdgeCLM d n i).toLinearMap ≠ ⊤ := by
  have hspan_ne : Submodule.span ℝ {u} ≠ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    intro htop
    have hle := finrank_span_le_card ({u} : Set (EuclideanSpace ℝ (Fin d))) (R := ℝ)
    rw [htop, finrank_top, finrank_euclideanSpace] at hle
    simp at hle; omega
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin d), w ∉ Submodule.span ℝ {u} := by
    by_contra! hall; exact hspan_ne (eq_top_iff.mpr fun x _ ↦ hall x)
  intro hcomap
  let z : CurveAmbient d n := PiLp.single 2 (cyclicNext i) w
  have hz_mem : z ∈ (Submodule.span ℝ {u}).comap (curveEdgeCLM d n i).toLinearMap :=
    hcomap ▸ trivial
  have hne : i ≠ cyclicNext i := (cyclicNext_ne_self (by omega) i).symm
  have hz_edge : curveEdgeCLM d n i z = w := by simp [z, curveEdgeCLM_apply, hne]
  rw [Submodule.mem_comap] at hz_mem
  exact hw (hz_edge ▸ hz_mem)

private theorem segment_mem_discreteRegularCurvesOpens {d n : ℕ}
    {x z : CurveAmbient d n} (hx : ∀ i : Fin n, x i ≠ x (cyclicNext i))
    (hz : ∀ i : Fin n, curveEdge z i ∉ Submodule.span ℝ {curveEdge x i}) (t : ℝ) :
    (1 - t) • x + t • z ∈ discreteRegularCurvesOpens d n := by
  intro i heq
  have hedge : (1 - t) • curveEdge x i + t • curveEdge z i = 0 := by
    have h0 : curveEdgeCLM d n i ((1 - t) • x + t • z) = 0 := sub_eq_zero.mpr heq.symm
    rwa [map_add, map_smul, map_smul, curveEdgeCLM_apply, curveEdgeCLM_apply] at h0
  by_cases ht : t = 0
  · subst ht; simp only [sub_zero, one_smul, zero_smul, add_zero] at hedge
    exact hx i (sub_eq_zero.mp hedge).symm
  · have hmem : curveEdge z i = (-(t⁻¹ * (1 - t))) • curveEdge x i := by
      calc curveEdge z i = t⁻¹ • (t • curveEdge z i) := by rw [inv_smul_smul₀ ht]
        _ = t⁻¹ • (-((1 - t) • curveEdge x i)) := by rw [eq_neg_of_add_eq_zero_right hedge]
        _ = (-(t⁻¹ * (1 - t))) • curveEdge x i := by rw [smul_neg, smul_smul, neg_smul]
    exact hz i (hmem ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- Global path-connectedness of `DiscreteRegularCurves d n` for $d \ge 2$ and $n \ge 3$. -/
theorem isPathConnected_univ_discreteRegularCurves {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    IsPathConnected (Set.univ : Set (DiscreteRegularCurves d n)) := by
  refine ⟨regularPolygon hd hn, trivial, fun y _ ↦ ?_⟩
  let x := regularPolygon hd hn
  let fam : Fin n ⊕ Fin n → Submodule ℝ (CurveAmbient d n) :=
    Sum.elim
      (fun i ↦ (Submodule.span ℝ {curveEdge (x : CurveAmbient d n) i}).comap
        (curveEdgeCLM d n i).toLinearMap)
      (fun i ↦ (Submodule.span ℝ {curveEdge (y : CurveAmbient d n) i}).comap
        (curveEdgeCLM d n i).toLinearMap)
  obtain ⟨z, hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top fam
    (by rintro (i | i) <;> exact edgeSubspace_ne_top hd hn i _)
  have hzx : ∀ i : Fin n, curveEdge z i ∉ Submodule.span ℝ {curveEdge (x : CurveAmbient d n) i} :=
    fun i hmem ↦ hz (Sum.inl i) (by simpa [fam] using hmem)
  have hzy : ∀ i : Fin n, curveEdge z i ∉ Submodule.span ℝ {curveEdge (y : CurveAmbient d n) i} :=
    fun i hmem ↦ hz (Sum.inr i) (by simpa [fam] using hmem)
  let zCurve : DiscreteRegularCurves d n := DiscreteRegularCurves.mk z
    (by simpa [one_smul] using segment_mem_discreteRegularCurvesOpens x.vertex_ne_next hzx 1)
  have mkJoin : ∀ (w : DiscreteRegularCurves d n)
      (hzw : ∀ i : Fin n, curveEdge z i ∉ Submodule.span ℝ {curveEdge (w : CurveAmbient d n) i}),
      JoinedIn Set.univ w zCurve := fun w hzw ↦
    ⟨{ toFun := fun t : unitInterval ↦ DiscreteRegularCurves.mk
         ((1 - (t : ℝ)) • (w : CurveAmbient d n) + (t : ℝ) • z)
         (segment_mem_discreteRegularCurvesOpens w.vertex_ne_next hzw (t : ℝ))
       continuous_toFun := DiscreteRegularCurves.isOpenEmbedding_coe.toIsInducing.continuous_iff.mpr
         (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
           (continuous_subtype_val.smul continuous_const))
       source' := by ext; simp
       target' := by ext; simp [zCurve] }, fun _ ↦ trivial⟩
  exact (mkJoin x hzx).trans (mkJoin y hzy).symm

theorem pathConnectedSpace_discreteRegularCurves {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    PathConnectedSpace (DiscreteRegularCurves d n) :=
  pathConnectedSpace_iff_univ.mpr (isPathConnected_univ_discreteRegularCurves hd hn)

theorem connectedSpace_sobolevCurveSpace {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ) :
    ConnectedSpace (SobolevCurveSpace d n m) :=
  let _ := pathConnectedSpace_discreteRegularCurves hd hn
  (TauCeti.WithMetric.homeomorph (sobolevMetric d n m)).connectedSpace_iff.mpr inferInstance

/-- Connected Riemannian manifold $(\mathbb{R}_*^{d \times n}, g^m)$ for $d \ge 2$ and $n \ge 3$,
carrying unconditional Riemannian `MetricSpace`, manifold, Borel, and bundle instances. -/
@[expose, nolint defsWithUnderscore]
def RegularCurveManifold {d n : ℕ} (_hd : 2 ≤ d) (_hn : 3 ≤ n) (m : ℕ) : Type :=
  SobolevCurveSpace d n m

namespace RegularCurveManifold

section Instances

variable {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)

@[reducible, nolint defsWithUnderscore]
instance instMetricSpace : MetricSpace (RegularCurveManifold hd hn m) :=
  @TauCeti.MetricSpace.ofRiemannianMetric (CurveAmbient d n) _ _ (CurveAmbient d n) _
    𝓘(ℝ, CurveAmbient d n) (SobolevCurveSpace d n m) _ _ _ _ _ _
    (connectedSpace_sobolevCurveSpace hd hn m).toPreconnectedSpace

@[nolint defsWithUnderscore]
instance instChartedSpace : ChartedSpace (CurveAmbient d n) (RegularCurveManifold hd hn m) :=
  inferInstanceAs (ChartedSpace (CurveAmbient d n) (SobolevCurveSpace d n m))

instance instIsManifold {k : ℕ∞ω} :
    IsManifold 𝓘(ℝ, CurveAmbient d n) k (RegularCurveManifold hd hn m) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, CurveAmbient d n) k (SobolevCurveSpace d n m))

@[nolint defsWithUnderscore]
instance instMeasurableSpace : MeasurableSpace (RegularCurveManifold hd hn m) :=
  inferInstanceAs (MeasurableSpace (SobolevCurveSpace d n m))

instance instBorelSpace : BorelSpace (RegularCurveManifold hd hn m) :=
  inferInstanceAs (BorelSpace (SobolevCurveSpace d n m))

@[nolint defsWithUnderscore]
instance instRiemannianBundle :
    RiemannianBundle (fun x : RegularCurveManifold hd hn m ↦
      TangentSpace 𝓘(ℝ, CurveAmbient d n) x) :=
  inferInstanceAs (RiemannianBundle (fun x : SobolevCurveSpace d n m ↦
    TangentSpace 𝓘(ℝ, CurveAmbient d n) x))

instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CurveAmbient d n) ∞ (CurveAmbient d n)
      (fun x : RegularCurveManifold hd hn m ↦ TangentSpace 𝓘(ℝ, CurveAmbient d n) x) :=
  inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, CurveAmbient d n) ∞ (CurveAmbient d n)
    (fun x : SobolevCurveSpace d n m ↦ TangentSpace 𝓘(ℝ, CurveAmbient d n) x))

instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (CurveAmbient d n)
      (fun x : RegularCurveManifold hd hn m ↦ TangentSpace 𝓘(ℝ, CurveAmbient d n) x) :=
  inferInstanceAs (IsContinuousRiemannianBundle (CurveAmbient d n)
    (fun x : SobolevCurveSpace d n m ↦ TangentSpace 𝓘(ℝ, CurveAmbient d n) x))

instance instIsRiemannianManifold :
    IsRiemannianManifold 𝓘(ℝ, CurveAmbient d n) (RegularCurveManifold hd hn m) := ⟨fun _ _ ↦ rfl⟩

instance instPathConnectedSpace : PathConnectedSpace (RegularCurveManifold hd hn m) :=
  let _ := pathConnectedSpace_discreteRegularCurves hd hn
  (TauCeti.WithMetric.homeomorph (sobolevMetric d n m)).symm.surjective.pathConnectedSpace
    (TauCeti.WithMetric.homeomorph (sobolevMetric d n m)).symm.continuous

instance instConnectedSpace : ConnectedSpace (RegularCurveManifold hd hn m) := inferInstance
instance instNonempty : Nonempty (RegularCurveManifold hd hn m) := inferInstance
instance instT3Space : T3Space (RegularCurveManifold hd hn m) := inferInstance
instance instSecondCountableTopology : SecondCountableTopology (RegularCurveManifold hd hn m) :=
  inferInstanceAs (SecondCountableTopology (SobolevCurveSpace d n m))
instance instLindelofSpace : LindelofSpace (RegularCurveManifold hd hn m) := inferInstance

end Instances

/-- Underlying discrete regular curve of a point in `RegularCurveManifold hd hn m`. -/
@[nolint defsWithUnderscore]
def toCurve {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (x : RegularCurveManifold hd hn m) : DiscreteRegularCurves d n := x.ofWithMetric

theorem toCurve_def {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (x : RegularCurveManifold hd hn m) : x.toCurve = x.ofWithMetric := by rfl

/-- View a discrete regular curve as a point in `RegularCurveManifold hd hn m`. -/
@[nolint defsWithUnderscore]
def ofCurve {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (v : DiscreteRegularCurves d n) : RegularCurveManifold hd hn m :=
  TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v

theorem ofCurve_def {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (v : DiscreteRegularCurves d n) :
    ofCurve hd hn m v = TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v := by rfl

/-- Underlying point in `SobolevCurveSpace d n m`. -/
@[nolint defsWithUnderscore]
def toSobolev {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (x : RegularCurveManifold hd hn m) : SobolevCurveSpace d n m := x

/-- Lift a point of `SobolevCurveSpace d n m` into `RegularCurveManifold hd hn m`. -/
@[nolint defsWithUnderscore]
def ofSobolev {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (x : SobolevCurveSpace d n m) : RegularCurveManifold hd hn m := x

@[simp] theorem toCurve_ofCurve {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (v : DiscreteRegularCurves d n) : (ofCurve hd hn m v).toCurve = v := by rfl

@[simp] theorem ofCurve_toCurve {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (x : RegularCurveManifold hd hn m) : ofCurve hd hn m x.toCurve = x := by rfl

@[simp] theorem toSobolev_ofCurve {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (v : DiscreteRegularCurves d n) :
    (ofCurve hd hn m v).toSobolev = TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v := by
  rfl

@[simp] theorem ofWithMetric_toSobolev {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (x : RegularCurveManifold hd hn m) : x.toSobolev.ofWithMetric = x.toCurve := by rfl

@[simp] theorem ofSobolev_toSobolev {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (x : RegularCurveManifold hd hn m) : ofSobolev hd hn m x.toSobolev = x := by rfl

@[simp] theorem toSobolev_ofSobolev {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (x : SobolevCurveSpace d n m) : (ofSobolev hd hn m x).toSobolev = x := by rfl

theorem toCurve_injective {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ} :
    Function.Injective (toCurve (hd := hd) (hn := hn) (m := m)) :=
  TauCeti.WithMetric.ofWithMetric_injective

theorem ofCurve_injective {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ) :
    Function.Injective (ofCurve hd hn m) :=
  TauCeti.WithMetric.toWithMetric_injective (sobolevMetric d n m)

@[simp] theorem toCurve_inj {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    {x y : RegularCurveManifold hd hn m} : x.toCurve = y.toCurve ↔ x = y :=
  toCurve_injective.eq_iff

@[simp] theorem ofCurve_inj {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    {u v : DiscreteRegularCurves d n} : ofCurve hd hn m u = ofCurve hd hn m v ↔ u = v :=
  (ofCurve_injective hd hn m).eq_iff

@[ext] theorem ext {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    {x y : RegularCurveManifold hd hn m} (h : x.toCurve = y.toCurve) : x = y :=
  toCurve_injective h

/-- Equivalence between `RegularCurveManifold hd hn m` and `DiscreteRegularCurves d n`. -/
@[nolint defsWithUnderscore]
def equiv {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ) :
    RegularCurveManifold hd hn m ≃ DiscreteRegularCurves d n :=
  ⟨toCurve, ofCurve hd hn m, ofCurve_toCurve, toCurve_ofCurve hd hn m⟩

@[simp] theorem equiv_apply {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (x : RegularCurveManifold hd hn m) : equiv hd hn m x = x.toCurve := by rfl

@[simp] theorem equiv_symm_apply {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (v : DiscreteRegularCurves d n) : (equiv hd hn m).symm v = ofCurve hd hn m v := by rfl

theorem contMDiff_toCurve {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ} {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) k
      (toCurve : RegularCurveManifold hd hn m → DiscreteRegularCurves d n) :=
  TauCeti.WithMetric.contMDiff_ofWithMetric (g := sobolevMetric d n m)

theorem contMDiff_ofCurve {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) k (ofCurve hd hn m) :=
  TauCeti.WithMetric.contMDiff_toWithMetric (g := sobolevMetric d n m)

/-- Smooth diffeomorphism of every order between `RegularCurveManifold hd hn m` and
`DiscreteRegularCurves d n`. -/
@[nolint defsWithUnderscore]
def diffeomorph {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ) (k : ℕ∞ω) :
    RegularCurveManifold hd hn m ≃ₘ^k⟮𝓘(ℝ, CurveAmbient d n), 𝓘(ℝ, CurveAmbient d n)⟯
      DiscreteRegularCurves d n where
  toEquiv := equiv hd hn m
  contMDiff_toFun := contMDiff_toCurve
  contMDiff_invFun := contMDiff_ofCurve hd hn m

@[simp] theorem coe_diffeomorph {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ) (k : ℕ∞ω) :
    ⇑(diffeomorph hd hn m k) = toCurve := by rfl

@[simp] theorem coe_diffeomorph_symm {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ) (k : ℕ∞ω) :
    ⇑(diffeomorph hd hn m k).symm = ofCurve hd hn m := by rfl

@[simp] theorem inner_def {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (x : RegularCurveManifold hd hn m) (v w : TangentSpace 𝓘(ℝ, CurveAmbient d n) x) :
    ⟪v, w⟫_ℝ =
      sobolevForm m (x.toCurve : CurveAmbient d n)
        (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) x v)
        (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) x w) :=
  sobolevCurveSpace_inner d n m x v w

@[simp] theorem chartAt_source {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (α : RegularCurveManifold hd hn m) :
    (chartAt (CurveAmbient d n) α).source = Set.univ := by
  ext x
  exact (TauCeti.WithMetric.mem_chartAt_source_iff (α : SobolevCurveSpace d n m)
    (x : SobolevCurveSpace d n m)).trans (by simp)

theorem extChartAt_apply {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (α x : RegularCurveManifold hd hn m) :
    extChartAt 𝓘(ℝ, CurveAmbient d n) α x = (x.toCurve : CurveAmbient d n) :=
  (TauCeti.WithMetric.extChartAt_apply (I := 𝓘(ℝ, CurveAmbient d n))
    (α : SobolevCurveSpace d n m) (x : SobolevCurveSpace d n m)).trans
    (DiscreteRegularCurves.chartAt_apply α.toCurve x.toCurve)

@[simp] theorem chartAt_apply {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (α x : RegularCurveManifold hd hn m) :
    chartAt (CurveAmbient d n) α x = (x.toCurve : CurveAmbient d n) := by
  simpa using extChartAt_apply α x

theorem tangentSpaceCastModel_chartLocalFrame {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n}
    {m : ℕ} (α x : RegularCurveManifold hd hn m)
    (i : Fin (Module.finrank ℝ (CurveAmbient d n))) :
    tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) x
      (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, CurveAmbient d n)) α i x) =
        Module.finBasis ℝ (CurveAmbient d n) i := by
  let α' : TauCeti.WithMetric (sobolevMetric d n m) := α
  let x' : TauCeti.WithMetric (sobolevMetric d n m) := x
  have h1 := TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame
    (I := 𝓘(ℝ, CurveAmbient d n)) α' x' i
  have h2 := TauCeti.WithMetric.mfderiv_ofWithMetric_apply (I := 𝓘(ℝ, CurveAmbient d n)) x'
    (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, CurveAmbient d n)) α' i x')
  rw [h2] at h1
  change tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) x'
    (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, CurveAmbient d n)) α' i x') = _
  rw [h1, Riemannian.Tensor.chartLocalFrame_eq_symmL]
  let αc : discreteRegularCurvesOpens d n := α.toCurve
  let xc : discreteRegularCurvesOpens d n := x.toCurve
  change tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) xc
    ((trivializationAt (CurveAmbient d n) (TangentSpace 𝓘(ℝ, CurveAmbient d n)) αc).symmL ℝ xc
      (Module.finBasis ℝ (CurveAmbient d n) i)) = _
  rw [TangentBundle.symmL_trivializationAt_eq_core (by simp [Opens.chartAt_eq])]
  change (tangentBundleCore 𝓘(ℝ, CurveAmbient d n) (discreteRegularCurvesOpens d n)).coordChange
      (achart (CurveAmbient d n) αc) (achart (CurveAmbient d n) xc) xc
      (Module.finBasis ℝ (CurveAmbient d n) i) = _
  simp only [tangentBundleCore, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph, PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, coe_achart]
  have hev :
      (↑(chartAt (CurveAmbient d n) xc) ∘ ↑(chartAt (CurveAmbient d n) αc).symm) =ᶠ[
        𝓝 (chartAt (CurveAmbient d n) αc xc)] (id : CurveAmbient d n → CurveAmbient d n) := by
    have hpt : chartAt (CurveAmbient d n) αc xc = (xc : CurveAmbient d n) := rfl
    rw [hpt]
    refine Filter.eventuallyEq_of_mem
      ((discreteRegularCurvesOpens d n).2.mem_nhds xc.2) fun z hz ↦ ?_
    change chartAt (CurveAmbient d n) αc ((chartAt (CurveAmbient d n) αc).symm z) = z
    exact (chartAt (CurveAmbient d n) αc).right_inv
      (by simpa [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr] using hz)
  rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]

@[simp] theorem tangentSpaceCastModel_basisAt {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n}
    {m : ℕ} (α x : RegularCurveManifold hd hn m)
    (hx : x ∈ (trivializationAt (CurveAmbient d n)
      (TangentSpace 𝓘(ℝ, CurveAmbient d n)) α).baseSet)
    (i : Fin (Module.finrank ℝ (CurveAmbient d n))) :
    tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) x
      (((trivializationAt (CurveAmbient d n)
          (TangentSpace 𝓘(ℝ, CurveAmbient d n)) α).basisAt
        (Module.finBasis ℝ (CurveAmbient d n)) hx) i) =
        Module.finBasis ℝ (CurveAmbient d n) i := by
  simpa only [chartAt_source, Set.mem_univ,
    Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source] using
    tangentSpaceCastModel_chartLocalFrame α x i

theorem edist_eq_riemannianEDist {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    (x y : RegularCurveManifold hd hn m) :
    edist x y = riemannianEDist 𝓘(ℝ, CurveAmbient d n) x.toSobolev y.toSobolev := by rfl

theorem edist_ofCurve {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (u v : DiscreteRegularCurves d n) :
    edist (ofCurve hd hn m u) (ofCurve hd hn m v) =
      riemannianEDist 𝓘(ℝ, CurveAmbient d n)
        (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) u)
        (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v) := by rfl

theorem dist_ofCurve_lt_iff {d n : ℕ} {hd : 2 ≤ d} {hn : 3 ≤ n} {m : ℕ}
    {v₀ v : DiscreteRegularCurves d n} {r : ℝ} :
    dist (ofCurve hd hn m v) (ofCurve hd hn m v₀) < r ↔ v ∈ geodesicBall m v₀ r := by
  by_cases hr : 0 < r
  · rw [← ENNReal.ofReal_lt_ofReal_iff hr, ← edist_dist, edist_comm, edist_ofCurve,
      mem_geodesicBall_iff]
  · have hnp : r ≤ 0 := le_of_not_gt hr
    rw [mem_geodesicBall_iff, ENNReal.ofReal_of_nonpos hnp]
    exact ⟨fun hlt ↦ absurd (lt_of_le_of_lt dist_nonneg hlt) (not_lt_of_ge hnp),
      fun hlt ↦ absurd hlt not_lt_zero⟩

@[simp] theorem preimage_ofCurve_ball {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (v₀ : DiscreteRegularCurves d n) (r : ℝ) :
    ofCurve hd hn m ⁻¹' Metric.ball (ofCurve hd hn m v₀) r = geodesicBall m v₀ r := by
  ext v; simp [Metric.mem_ball, dist_ofCurve_lt_iff]

@[simp] theorem image_toCurve_ball {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (v₀ : DiscreteRegularCurves d n) (r : ℝ) :
    toCurve '' Metric.ball (ofCurve hd hn m v₀) r = geodesicBall m v₀ r := by
  rw [← equiv_apply hd hn m |> funext, Equiv.image_eq_preimage_symm]
  exact preimage_ofCurve_ball hd hn m v₀ r

@[simp] theorem image_ofCurve_geodesicBall {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (v₀ : DiscreteRegularCurves d n) (r : ℝ) :
    ofCurve hd hn m '' geodesicBall m v₀ r = Metric.ball (ofCurve hd hn m v₀) r := by
  ext x; constructor
  · rintro ⟨v, hv, rfl⟩; simpa [Metric.mem_ball, dist_ofCurve_lt_iff] using hv
  · intro hx; refine ⟨x.toCurve, ?_, ofCurve_toCurve x⟩
    have hx' : dist (ofCurve hd hn m x.toCurve) (ofCurve hd hn m v₀) < r := by
      simpa [Metric.mem_ball] using hx
    exact dist_ofCurve_lt_iff.mp hx'

theorem bijOn_toCurve_ball {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (v₀ : DiscreteRegularCurves d n) (r : ℝ) :
    Set.BijOn (toCurve (hd := hd) (hn := hn) (m := m))
      (Metric.ball (ofCurve hd hn m v₀) r) (geodesicBall m v₀ r) :=
  ⟨fun _ hx ↦ image_toCurve_ball hd hn m v₀ r ▸ Set.mem_image_of_mem _ hx,
    toCurve_injective.injOn, by rw [Set.SurjOn, image_toCurve_ball hd hn m v₀ r]⟩

end RegularCurveManifold

end

end Papers.arxiv_2510_24593
