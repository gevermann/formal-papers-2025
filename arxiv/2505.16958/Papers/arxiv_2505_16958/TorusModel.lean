module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Continuous.TraceMetric
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Smooth Lie Group Structure and Unitary Dual of the $r$-Torus $\mathbb{T}^r$

This module constructs the canonical smooth compact real Lie group structure on the $r$-torus
$\mathbb{T}^r = (\mathbb{S}^1)^r$ (`Torus r`) modeled on `EuclideanSpace ℝ (Fin r)`, establishes
its character skeleton and canonical unitary dual equivalence
$\mathbb{Z}^r \simeq \widehat{\mathbb{T}^r}$ (`torusDualEquiv`), and develops the Euclidean
lattice Japanese bracket `torusBracket` together with the angular one-parameter subgroups
`torusAngleCurve` and tangent-space basis `torusTangentBasis` at the identity.

## Main declarations

* `Papers.«arxiv-2505.16958».Torus`, `Papers.«arxiv-2505.16958».evalHom`,
  `Papers.«arxiv-2505.16958».singleHom`, `Papers.«arxiv-2505.16958».prod_singleHom_apply`,
  `Papers.«arxiv-2505.16958».contMDiff_torus_iff`,
  `Papers.«arxiv-2505.16958».contMDiff_eval_torus`,
  `Papers.«arxiv-2505.16958».contMDiff_singleHom_circleExp`: the $r$-torus $\mathbb{T}^r$ equipped
  with its compact Hausdorff Borel group structure, coordinate projections and embeddings, and
  smooth real `LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ (Torus r)` structure.
* `Papers.«arxiv-2505.16958».torusChar`, `Papers.«arxiv-2505.16958».integral_torusChar_mul_conj`,
  `Papers.«arxiv-2505.16958».torusCharModel`,
  `Papers.«arxiv-2505.16958».isIrrepSkeleton_torusCharModel`,
  `Papers.«arxiv-2505.16958».torusDualEquiv`, `Papers.«arxiv-2505.16958».dim_torusDualEquiv`,
  `Papers.«arxiv-2505.16958».rep_torusDualEquiv_eq_smul_id`: torus characters
  $\chi_\xi(z) = \prod_{a=1}^r z_a^{\xi_a}$, normalized Haar Schur orthonormality, $1$-dimensional
  irreducible unitary character models, Peter–Weyl skeleton proof, and canonical equivalence
  `(Fin r → ℤ) ≃ TauCeti.IrrepClass ℂ (Torus r)`.
* `Papers.«arxiv-2505.16958».torusBracket`, `Papers.«arxiv-2505.16958».finite_torusBracket_le`,
  `Papers.«arxiv-2505.16958».torusAngleCurve`,
  `Papers.«arxiv-2505.16958».hasDerivAt_torusChar_mul_torusAngleCurve`,
  `Papers.«arxiv-2505.16958».torusTangentVec`, `Papers.«arxiv-2505.16958».torusTangentBasis`,
  `Papers.«arxiv-2505.16958».mfderiv_torusChar_leftMul_apply`: the lattice Japanese bracket
  $(1 + \|\xi\|_2^2)^{1/2}$, sublevel finiteness, angular curves, directional character
  derivatives, and the identity tangent-space basis of $T_1 \mathbb{T}^r$.

## Source correspondence

* `main.tex`, Section 3 (`\label{sec3}`):
  underpins the specialization of compact Lie group Fourier multiplier systems to the $r$-torus
  $\mathbb{T}^r$ with dual $\widehat{\mathbb{T}^r} \simeq \mathbb{Z}^r$, $d_\xi = 1$, and symbol
  weight $(1 + \|\xi\|_2^2)^{1/2}$ in Corollary 3.4, Corollary 3.7, Corollary 3.9
  (`\label{coro_toro_diag}`), Example 3.2, and the overdetermined ($n = 1$) torus characterization.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold

attribute [local instance] finrank_real_complex_fact'

namespace Papers.arxiv_2505_16958

/-! ### 1. Topological, Measurable, and Smooth Lie Group Structure on $\mathbb{T}^r$ -/

/-- The $r$-dimensional real torus $\mathbb{T}^r = (\mathbb{S}^1)^r$, defined as a dedicated type
rather than an `abbrev` so its manifold and Lie group instances remain scoped to `Torus r`. -/
@[expose]
def Torus (r : ℕ) : Type := Fin r → Circle

@[ext]
theorem Torus.ext {r : ℕ} {z w : Torus r} (h : ∀ a : Fin r, z a = w a) : z = w := funext h

instance instCommGroupTorus (r : ℕ) : CommGroup (Torus r) :=
  inferInstanceAs (CommGroup (Fin r → Circle))
instance instTopologicalSpaceTorus (r : ℕ) : TopologicalSpace (Torus r) :=
  inferInstanceAs (TopologicalSpace (Fin r → Circle))
instance instIsTopologicalGroupTorus (r : ℕ) : IsTopologicalGroup (Torus r) :=
  inferInstanceAs (IsTopologicalGroup (Fin r → Circle))
instance instCompactSpaceTorus (r : ℕ) : CompactSpace (Torus r) :=
  inferInstanceAs (CompactSpace (Fin r → Circle))
instance instT2SpaceTorus (r : ℕ) : T2Space (Torus r) :=
  inferInstanceAs (T2Space (Fin r → Circle))
instance instSecondCountableTopologyTorus (r : ℕ) : SecondCountableTopology (Torus r) :=
  inferInstanceAs (SecondCountableTopology (Fin r → Circle))
instance instMeasurableSpaceTorus (r : ℕ) : MeasurableSpace (Torus r) :=
  inferInstanceAs (MeasurableSpace (Fin r → Circle))
instance instBorelSpaceTorus (r : ℕ) : BorelSpace (Torus r) :=
  inferInstanceAs (BorelSpace (Fin r → Circle))

@[simp, grind =] theorem Torus.one_apply {r : ℕ} (a : Fin r) : (1 : Torus r) a = 1 := by rfl
@[simp, grind =] theorem Torus.mul_apply {r : ℕ} (z w : Torus r) (a : Fin r) :
    (z * w) a = z a * w a := by rfl
@[simp, grind =] theorem Torus.inv_apply {r : ℕ} (z : Torus r) (a : Fin r) :
    z⁻¹ a = (z a)⁻¹ := by rfl
@[simp, grind =] theorem Torus.div_apply {r : ℕ} (z w : Torus r) (a : Fin r) :
    (z / w) a = z a / w a := by rfl
@[simp, grind =] theorem Torus.pow_apply {r : ℕ} (z : Torus r) (n : ℕ) (a : Fin r) :
    (z ^ n) a = z a ^ n := by rfl
@[simp, grind =] theorem Torus.zpow_apply {r : ℕ} (z : Torus r) (n : ℤ) (a : Fin r) :
    (z ^ n) a = z a ^ n := by rfl
@[simp] theorem Torus.finset_prod_apply {r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Torus r)
    (a : Fin r) : (∏ i ∈ s, f i) a = ∏ i ∈ s, f i a := Finset.prod_apply a s f

/-- The $a$-th coordinate projection homomorphism $\mathbb{T}^r \to \mathbb{S}^1$. -/
def evalHom {r : ℕ} (a : Fin r) : Torus r →* Circle where
  toFun z := z a
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evalHom_def {r : ℕ} (a : Fin r) : (evalHom a : Torus r → Circle) = fun z ↦ z a := by rfl
@[simp, grind =] theorem evalHom_apply {r : ℕ} (a : Fin r) (z : Torus r) :
    evalHom a z = z a := by rfl
theorem continuous_evalHom {r : ℕ} (a : Fin r) : Continuous (evalHom a) := continuous_apply a

/-- The $a$-th coordinate inclusion homomorphism $\mathbb{S}^1 \to \mathbb{T}^r$, placing `w` in
slot `a` and `1` elsewhere. -/
def singleHom {r : ℕ} (a : Fin r) : Circle →* Torus r :=
  MonoidHom.mulSingle (fun _ : Fin r ↦ Circle) a

theorem singleHom_apply {r : ℕ} (a b : Fin r) (w : Circle) :
    singleHom a w b = if b = a then w else 1 := Pi.mulSingle_apply a w b

@[simp, grind =]
theorem singleHom_apply_same {r : ℕ} (a : Fin r) (w : Circle) : singleHom a w a = w := by
  rw [singleHom_apply, ite_eq_left_iff]; exact fun h ↦ (h rfl).elim

theorem singleHom_apply_of_ne {r : ℕ} {a b : Fin r} (hba : b ≠ a) (w : Circle) :
    singleHom a w b = 1 := by
  rw [singleHom_apply]; split_ifs with h
  · exact (hba h).elim
  · rfl

theorem continuous_singleHom {r : ℕ} (a : Fin r) : Continuous (singleHom a) := by
  refine continuous_pi fun b ↦ ?_
  by_cases hba : b = a
  · subst hba; simpa only [singleHom_apply_same] using continuous_id'
  · simpa only [singleHom_apply_of_ne hba] using continuous_const

/-- Coordinate factorization $z = \prod_{a=1}^r \mathrm{singleHom}_a(z_a)$ in $\mathbb{T}^r$. -/
@[simp]
theorem prod_singleHom_apply {r : ℕ} (z : Torus r) : (∏ a : Fin r, singleHom a (z a)) = z := by
  refine Torus.ext fun b ↦ ?_
  rw [Torus.finset_prod_apply, Finset.prod_eq_single b]
  · exact singleHom_apply_same b (z b)
  · intro a _ hab; exact singleHom_apply_of_ne hab.symm (z a)
  · exact fun hb ↦ (hb (Finset.mem_univ b)).elim

/-- Continuous linear equivalence identifying `(Fin r → EuclideanSpace ℝ (Fin 1))` with
`EuclideanSpace ℝ (Fin r)`. -/
def torusModelCLE (r : ℕ) :
    (Fin r → EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun u := WithLp.toLp 2 fun a : Fin r ↦ (u a).ofLp 0
      invFun v a := WithLp.toLp 2 fun _ : Fin 1 ↦ v.ofLp a
      map_add' _ _ := by ext a; rfl
      map_smul' _ _ := by ext a; rfl
      left_inv u := by ext a i; have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
      right_inv _ := by ext a; rfl }

private def torusCoordCLM (r : ℕ) (a : Fin r) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearMap.proj a).comp (torusModelCLE r).symm.toContinuousLinearMap

/-- Product chart on `Torus r` assembled from a coordinatewise family of `Circle` charts. -/
def torusChartOf (r : ℕ)
    (e : Fin r → OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1))) :
    OpenPartialHomeomorph (Torus r) (EuclideanSpace ℝ (Fin r)) :=
  (OpenPartialHomeomorph.pi e).transHomeomorph (torusModelCLE r).toHomeomorph

/-- Canonical `ChartedSpace` structure on `Torus r` modeled on `EuclideanSpace ℝ (Fin r)`. -/
instance instChartedSpaceTorus (r : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin r)) (Torus r) where
  atlas := {f | ∃ e : Fin r → OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)),
    (∀ a, e a ∈ atlas (EuclideanSpace ℝ (Fin 1)) Circle) ∧ f = torusChartOf r e}
  chartAt z := torusChartOf r fun a ↦ chartAt (EuclideanSpace ℝ (Fin 1)) (z a)
  mem_chart_source z := by exact fun a _ ↦ mem_chart_source (EuclideanSpace ℝ (Fin 1)) (z a)
  chart_mem_atlas z := by
    exact ⟨fun a ↦ chartAt (EuclideanSpace ℝ (Fin 1)) (z a),
      fun a ↦ chart_mem_atlas (EuclideanSpace ℝ (Fin 1)) (z a), rfl⟩

/-- Analytic manifold instance on `Torus r` modeled on `EuclideanSpace ℝ (Fin r)`. -/
instance instIsManifoldOmegaTorus (r : ℕ) :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ω (Torus r) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ω (Torus r) ?_
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have hcompat : ∀ a : Fin r,
      ContDiffOn ℝ ω ((e a).symm ≫ₕ e' a) ((e a).symm ≫ₕ e' a).source := fun a ↦ by
    have hmem := (contDiffGroupoid ω (𝓡 1)).compatible (he a) (he' a)
    simpa [contDiffPregroupoid] using (mem_groupoid_of_pregroupoid.mp hmem).1
  let S := ((torusChartOf r e).symm ≫ₕ torusChartOf r e').source
  have hmaps : ∀ a : Fin r, MapsTo (torusCoordCLM r a) S ((e a).symm ≫ₕ e' a).source :=
    fun a _ ⟨hv₁, hv₂⟩ ↦ ⟨hv₁ a trivial, hv₂ a trivial⟩
  have hpi : ContDiffOn ℝ ω
      (fun v : EuclideanSpace ℝ (Fin r) ↦ fun a : Fin r ↦
        ((e a).symm ≫ₕ e' a) (torusCoordCLM r a v)) S :=
    contDiffOn_pi.mpr fun a ↦ (hcompat a).comp (torusCoordCLM r a).contDiff.contDiffOn (hmaps a)
  have hcomp : ContDiffOn ℝ ω (((torusChartOf r e).symm ≫ₕ torusChartOf r e')) S :=
    ((torusModelCLE r).contDiff.comp_contDiffOn hpi).congr fun _ _ ↦ rfl
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, Set.inter_univ,
    preimage_id_eq, id_eq, id_comp, comp_id] using hcomp

/-- Smooth `C^∞` manifold instance on `Torus r` modeled on `EuclideanSpace ℝ (Fin r)`. -/
instance instIsManifoldTorus (r : ℕ) : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ (Torus r) :=
  inferInstance

/-- Coordinate projection `z ↦ z a` from `Torus r` to `Circle` is `C^m` for every `m : ℕ∞ω`. -/
theorem contMDiff_eval_torus {r : ℕ} {m : ℕ∞ω} (a : Fin r) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) m
      (fun z : Torus r ↦ z a) := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨(continuous_apply a).continuousAt, ?_⟩
  have hopen : IsOpen (chartAt (EuclideanSpace ℝ (Fin r)) z).target :=
    (chartAt (EuclideanSpace ℝ (Fin r)) z).open_target
  have hmem : chartAt (EuclideanSpace ℝ (Fin r)) z z ∈
      (chartAt (EuclideanSpace ℝ (Fin r)) z).target :=
    (chartAt (EuclideanSpace ℝ (Fin r)) z).map_source (mem_chart_source _ z)
  have hlin : ContDiffWithinAt ℝ m (torusCoordCLM r a)
      (Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin r)))
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) z z) :=
    (torusCoordCLM r a).contDiff.contDiffAt.contDiffWithinAt
  refine hlin.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with v hv
    have hva : (torusModelCLE r).symm v a ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) (z a)).target :=
      hv a trivial
    change chartAt (EuclideanSpace ℝ (Fin 1)) (z a)
        ((chartAt (EuclideanSpace ℝ (Fin 1)) (z a)).symm ((torusModelCLE r).symm v a)) =
      torusCoordCLM r a v
    exact (chartAt (EuclideanSpace ℝ (Fin 1)) (z a)).right_inv hva
  · have hza : (torusModelCLE r).symm (chartAt (EuclideanSpace ℝ (Fin r)) z z) a ∈
        (chartAt (EuclideanSpace ℝ (Fin 1)) (z a)).target := hmem a trivial
    change chartAt (EuclideanSpace ℝ (Fin 1)) (z a)
        ((chartAt (EuclideanSpace ℝ (Fin 1)) (z a)).symm
          ((torusModelCLE r).symm (chartAt (EuclideanSpace ℝ (Fin r)) z z) a)) =
      torusCoordCLM r a (chartAt (EuclideanSpace ℝ (Fin r)) z z)
    exact (chartAt (EuclideanSpace ℝ (Fin 1)) (z a)).right_inv hza

/-- Universal smoothness characterization for maps into `Torus r`: `f : M → Torus r` is `C^m` iff
each coordinate `x ↦ f x a` into `Circle` is `C^m`. -/
theorem contMDiff_torus_iff {r : ℕ} {m : ℕ∞ω} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → Torus r} :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) m f ↔
      ∀ a : Fin r, ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) m (fun x ↦ f x a) := by
  refine ⟨fun hf a ↦ (contMDiff_eval_torus a).comp hf, fun hf x ↦ ?_⟩
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_pi.mpr fun a ↦ (hf a x).continuousAt, ?_⟩
  have hpi := contDiffWithinAt_pi.mpr fun a : Fin r ↦ (contMDiffAt_iff.mp (hf a x)).2
  exact ((torusModelCLE r).contDiff.contDiffAt.comp_contDiffWithinAt _ hpi).congr
    (fun _ _ ↦ rfl) rfl

/-- Analytic real Lie group instance on `Torus r`. -/
instance instLieGroupOmegaTorus (r : ℕ) :
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ω (Torus r) where
  contMDiff_mul := contMDiff_torus_iff.mpr fun a ↦
    (contMDiff_mul (𝓡 1) ω).comp ((contMDiff_eval_torus a).prodMap (contMDiff_eval_torus a))
  contMDiff_inv := contMDiff_torus_iff.mpr fun a ↦
    (contMDiff_inv (𝓡 1) ω).comp (contMDiff_eval_torus a)

/-- Smooth `C^∞` real Lie group instance on `Torus r` modeled on `EuclideanSpace ℝ (Fin r)`. -/
instance instLieGroupTorus (r : ℕ) : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ (Torus r) :=
  inferInstance

/-- The $a$-th coordinate embedding `singleHom a : Circle → Torus r` is `C^m` for every `m`. -/
theorem contMDiff_singleHom {r : ℕ} {m : ℕ∞ω} (a : Fin r) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) m (singleHom a) := by
  rw [contMDiff_torus_iff]; intro b
  by_cases hba : b = a
  · subst hba
    have hid : (fun w : Circle ↦ singleHom b w b) = id := by ext w; simp
    rw [hid]; exact contMDiff_id
  · simpa only [singleHom_apply_of_ne hba] using contMDiff_const

/-- The angular curve `t ↦ singleHom a (Circle.exp t)` is smooth (`C^m` for every `m : ℕ∞ω`). -/
theorem contMDiff_singleHom_circleExp {r : ℕ} {m : ℕ∞ω} (a : Fin r) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) m
      (fun t : ℝ ↦ singleHom a (Circle.exp t)) :=
  (contMDiff_singleHom a).comp contMDiff_circleExp

/-! ### 2. Unitary Dual $\widehat{\mathbb{T}^r} \simeq \mathbb{Z}^r$ and Character Skeleton -/

/-- The complex character $\chi_\xi(z) = \prod_{a=1}^r z_a^{\xi_a}$ of `Torus r` indexed by a
lattice frequency $\xi \in \mathbb{Z}^r$. -/
def torusChar (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r) : ℂ := ∏ a : Fin r, (z a : ℂ) ^ (ξ a)

theorem torusChar_def (r : ℕ) (ξ : Fin r → ℤ) :
    torusChar r ξ = fun z : Torus r ↦ ∏ a : Fin r, (z a : ℂ) ^ (ξ a) := by rfl
@[grind =] theorem torusChar_apply (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r) :
    torusChar r ξ z = ∏ a : Fin r, (z a : ℂ) ^ (ξ a) := by rfl
@[simp, grind =] theorem torusChar_one (r : ℕ) (ξ : Fin r → ℤ) : torusChar r ξ 1 = 1 := by
  simp [torusChar]
@[simp, grind =] theorem torusChar_zero (r : ℕ) (z : Torus r) : torusChar r 0 z = 1 := by
  simp [torusChar]

@[simp, grind =]
theorem torusChar_mul (r : ℕ) (ξ : Fin r → ℤ) (z w : Torus r) :
    torusChar r ξ (z * w) = torusChar r ξ z * torusChar r ξ w := by
  simp only [torusChar, Torus.mul_apply, Circle.coe_mul, mul_zpow]; exact Finset.prod_mul_distrib

theorem torusChar_add (r : ℕ) (ξ η : Fin r → ℤ) (z : Torus r) :
    torusChar r (ξ + η) z = torusChar r ξ z * torusChar r η z := by
  rw [torusChar, torusChar, torusChar, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ zpow_add₀ (Circle.coe_ne_zero (z a)) (ξ a) (η a)

@[simp, grind =]
theorem torusChar_inv (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r) :
    torusChar r ξ z⁻¹ = starRingEnd ℂ (torusChar r ξ z) := by
  rw [torusChar, torusChar, map_prod]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [Torus.inv_apply, Circle.coe_inv_eq_conj, map_zpow₀]

theorem torusChar_neg (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r) :
    torusChar r (-ξ) z = starRingEnd ℂ (torusChar r ξ z) := by
  rw [← torusChar_inv, torusChar, torusChar]
  exact Finset.prod_congr rfl fun a _ ↦ by
    rw [Pi.neg_apply, zpow_neg, Torus.inv_apply, Circle.coe_inv, inv_zpow]

theorem torusChar_sub (r : ℕ) (ξ η : Fin r → ℤ) (z : Torus r) :
    torusChar r (ξ - η) z = torusChar r ξ z * starRingEnd ℂ (torusChar r η z) := by
  rw [sub_eq_add_neg, torusChar_add, torusChar_neg]

@[simp]
theorem torusChar_singleHom (r : ℕ) (ξ : Fin r → ℤ) (a : Fin r) (w : Circle) :
    torusChar r ξ (singleHom a w) = (w : ℂ) ^ (ξ a) := by
  rw [torusChar, Finset.prod_eq_single a]
  · rw [singleHom_apply_same]
  · intro b _ hba; rw [singleHom_apply_of_ne hba, Circle.coe_one, one_zpow]
  · exact fun ha ↦ (ha (Finset.mem_univ a)).elim

@[simp, grind =]
theorem norm_torusChar (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r) : ‖torusChar r ξ z‖ = 1 := by
  rw [torusChar, norm_prod]; simp [Circle.norm_coe]

theorem torusChar_ne_zero (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r) : torusChar r ξ z ≠ 0 :=
  fun h0 ↦ one_ne_zero ((norm_torusChar r ξ z).symm.trans (by rw [h0, norm_zero]))

private theorem contMDiff_coe_circle {m : ℕ∞ω} :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) m (fun w : Circle ↦ (w : ℂ)) := contMDiff_coe_sphere

private theorem circle_coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, Circle.coe_mul, ih]

/-- Each torus character `torusChar r ξ` is smooth (`C^m` for every `m : ℕ∞ω`). -/
theorem contMDiff_torusChar (r : ℕ) (ξ : Fin r → ℤ) {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, ℂ) m (torusChar r ξ) := by
  have hzpow : ∀ (a : Fin r) (n : ℤ),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (𝓡 1) m (fun z : Torus r ↦ z a ^ n) := by
    intro a n
    have hpow : ∀ k : ℕ,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (𝓡 1) m (fun z : Torus r ↦ z a ^ k) := fun k ↦ by
      induction k with
      | zero => simpa only [pow_zero] using contMDiff_const
      | succ k ih => simpa only [pow_succ, Pi.mul_def] using ih.mul (contMDiff_eval_torus a)
    rcases n with k | k
    · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow k
    · simpa only [zpow_negSucc] using (hpow (k + 1)).inv
  have hprod : ∀ s : Finset (Fin r),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (𝓡 1) m
        (fun z : Torus r ↦ ∏ a ∈ s, z a ^ (ξ a)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using contMDiff_const
    | cons a s _ ih => simpa only [Finset.prod_cons, Pi.mul_def] using (hzpow a (ξ a)).mul ih
  have heq : torusChar r ξ =
      (fun w : Circle ↦ (w : ℂ)) ∘ (fun z : Torus r ↦ ∏ a : Fin r, z a ^ (ξ a)) := by
    ext z; rw [torusChar, Function.comp_apply, circle_coe_prod]
    exact Finset.prod_congr rfl fun a _ ↦ (Circle.coe_zpow (z a) (ξ a)).symm
  rw [heq]; exact contMDiff_coe_circle.comp (hprod Finset.univ)

@[fun_prop]
theorem continuous_torusChar (r : ℕ) (ξ : Fin r → ℤ) : Continuous (torusChar r ξ) :=
  (contMDiff_torusChar r ξ (m := ∞)).continuous

private theorem cexp_zpow (w : ℂ) (k : ℤ) : Complex.exp w ^ k = Complex.exp ((k : ℂ) * w) := by
  rcases k with n | n
  · simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast] using
      (Complex.exp_nat_mul w n).symm
  · rw [zpow_negSucc, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring

private theorem exists_singleHom_torusChar_eq_neg_one {r : ℕ} {η : Fin r → ℤ} (hη : η ≠ 0) :
    ∃ g₀ : Torus r, torusChar r η g₀ = -1 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin r, η a ≠ 0 := by by_contra! hall; exact hη (funext hall)
  let k : ℤ := η a
  have hk_c : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  refine ⟨singleHom a (Circle.exp (Real.pi / (k : ℝ))), ?_⟩
  rw [torusChar_singleHom, Circle.coe_exp, cexp_zpow]
  have harg :
      (k : ℂ) * (((Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
    push_cast; field_simp
  rw [harg, Complex.exp_pi_mul_I]

/-- Distinct lattice frequencies determine distinct functions on `Torus r`. -/
theorem torusChar_injective (r : ℕ) : Function.Injective (torusChar r) := by
  intro ξ η hξη; by_contra hne
  obtain ⟨g₀, hg₀⟩ := exists_singleHom_torusChar_eq_neg_one (sub_ne_zero.mpr hne)
  have h1 : torusChar r (ξ - η) g₀ = 1 := by
    rw [torusChar_sub, congrFun hξη g₀, ← torusChar_sub, sub_self, torusChar_zero]
  rw [hg₀] at h1; norm_num at h1

/-- Schur orthonormality of torus characters with respect to the normalized Haar probability
measure `TauCeti.haarProb (Torus r)` (proved directly via left-translation invariance). -/
theorem integral_torusChar_mul_conj (r : ℕ) (ξ η : Fin r → ℤ) :
    ∫ z, torusChar r ξ z * starRingEnd ℂ (torusChar r η z) ∂TauCeti.haarProb (Torus r) =
      if ξ = η then 1 else 0 := by
  simp_rw [← torusChar_sub]
  by_cases h : ξ = η
  · subst h; simp [sub_self]
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    obtain ⟨g₀, hg₀⟩ := exists_singleHom_torusChar_eq_neg_one (sub_ne_zero.mpr h)
    set I : ℂ := ∫ z, torusChar r (ξ - η) z ∂TauCeti.haarProb (Torus r)
    have htrans : I = -I := calc
      I = ∫ z, torusChar r (ξ - η) (g₀ * z) ∂TauCeti.haarProb (Torus r) :=
          (MeasureTheory.integral_mul_left_eq_self
            (μ := TauCeti.haarProb (Torus r)) (torusChar r (ξ - η)) g₀).symm
      _ = ∫ z, torusChar r (ξ - η) g₀ * torusChar r (ξ - η) z ∂TauCeti.haarProb (Torus r) := by
          simp_rw [torusChar_mul]
      _ = torusChar r (ξ - η) g₀ * I := integral_const_mul _ _
      _ = -I := by rw [hg₀, neg_one_mul]
    have htwo : (2 : ℂ) * I = 0 := by
      calc (2 : ℂ) * I = I + I := two_mul I
        _ = -I + I := by nth_rw 1 [htrans]
        _ = 0 := neg_add_cancel I
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- The $1$-dimensional irreducible continuous unitary representation model of `Torus r` on
`EuclideanSpace ℂ (Fin 1)` acting by scalar multiplication by `torusChar r ξ`. -/
def torusCharModel (r : ℕ) (ξ : Fin r → ℤ) : TauCeti.IrrepModel ℂ (Torus r) where
  dim := 1
  rep := .ofMonoidHom
    { toFun z := torusChar r ξ z • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
      map_one' := by ext v; simp
      map_mul' z₁ z₂ := by
        ext v; simp only [torusChar_mul, mul_apply_eq_comp, smul_apply,
          ContinuousLinearMap.id_apply, smul_smul] }
  continuous_rep := by
    change Continuous fun z : Torus r ↦
      torusChar r ξ z • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
    exact (continuous_torusChar r ξ).smul continuous_const
  isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun z v ↦ by
    change ‖torusChar r ξ z • v‖ = ‖v‖; rw [norm_smul, norm_torusChar, one_mul]
  isIrreducible := Representation.isIrreducible_of_finrank_eq_one _ (by simp)

theorem torusCharModel_def (r : ℕ) (ξ : Fin r → ℤ) :
    (torusCharModel r ξ).dim = 1 ∧
      ∀ (z : Torus r) (v : EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim)),
        (torusCharModel r ξ).rep z v = torusChar r ξ z • v := ⟨by rfl, fun _ _ ↦ by rfl⟩

@[simp, grind =]
theorem torusCharModel_dim (r : ℕ) (ξ : Fin r → ℤ) : (torusCharModel r ξ).dim = 1 := by rfl

theorem torusCharModel_rep_eq_smul_id (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r) :
    (torusCharModel r ξ).rep z =
      torusChar r ξ z •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim)) := by rfl

@[simp, grind =]
theorem torusCharModel_rep_apply (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r)
    (v : EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim)) :
    (torusCharModel r ξ).rep z v = torusChar r ξ z • v := by rfl

/-- The character models `torusCharModel r` form a complete, irredundant Peter–Weyl skeleton of
the unitary dual of `Torus r`. -/
theorem isIrrepSkeleton_torusCharModel (r : ℕ) : TauCeti.IsIrrepSkeleton (torusCharModel r) where
  pairwise_isEmpty_equiv ξ η hne := ⟨fun φ ↦ hne <| torusChar_injective r <| funext fun z ↦ by
    let i₀ : Fin (torusCharModel r ξ).dim := ⟨0, (torusCharModel r ξ).dim_pos⟩
    let b₀ := (torusCharModel r ξ).basis i₀
    have hb₀ : b₀ ≠ 0 := (torusCharModel r ξ).basis.orthonormal.ne_zero i₀
    have hφb₀ : φ.toContIntertwiningMap b₀ ≠ 0 := by
      rw [← φ.toContinuousLinearEquiv_apply]
      exact (map_ne_zero_iff φ.toContinuousLinearEquiv φ.toContinuousLinearEquiv.injective).mpr hb₀
    have hint := φ.toContIntertwiningMap.isIntertwining z b₀
    have hmap : φ.toContIntertwiningMap ((torusCharModel r ξ).rep z b₀) =
        torusChar r ξ z • φ.toContIntertwiningMap b₀ := by
      rw [torusCharModel_rep_apply]
      exact φ.toContIntertwiningMap.toContinuousLinearMap.map_smul (torusChar r ξ z) b₀
    rw [hmap, torusCharModel_rep_apply] at hint
    have hsub : (torusChar r ξ z - torusChar r η z) • φ.toContIntertwiningMap b₀ = 0 := by
      rw [sub_smul, sub_eq_zero]; exact hint
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφb₀)⟩
  exists_congr_eq d π hπ hu hirr := by
    have := hirr
    have hd : d = 1 := by
      have hfin :=
        Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative π.toRepresentation
      simpa only [finrank_euclideanSpace_fin] using hfin
    subst hd
    let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hvec_eq : ∀ v : EuclideanSpace ℂ (Fin 1), v = (v 0) • e₀ := fun v ↦ by
      ext i; rw [Fin.eq_zero i]; simp [e₀]
    let χc : Torus r → ℂ := fun z ↦ (π z e₀) 0
    have hπ_e₀ : ∀ z : Torus r, π z e₀ = χc z • e₀ := fun z ↦ hvec_eq (π z e₀)
    have hπ_smul : ∀ (z : Torus r) (v : EuclideanSpace ℂ (Fin 1)), π z v = χc z • v := fun z v ↦ by
      rw [hvec_eq v, map_smul, hπ_e₀ z, smul_smul, mul_comm, ← smul_smul]
    have hχ_norm : ∀ z : Torus r, ‖χc z‖ = 1 := fun z ↦ by
      have hu_z := hu.norm_map z e₀; rwa [hπ_e₀ z, norm_smul, he₀_norm, mul_one] at hu_z
    have hχ_cont : Continuous χc :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp <|
        ((ContinuousLinearMap.apply ℂ _ e₀).continuous.comp hπ)
    let χfn : Torus r → Circle := fun z ↦ ⟨χc z, mem_sphere_zero_iff_norm.mpr (hχ_norm z)⟩
    have hχfn_coe : ∀ z : Torus r, (χfn z : ℂ) = χc z := fun _ ↦ rfl
    let χ : Torus r →ₜ* Circle :=
      { toFun := χfn
        map_one' := by apply Circle.ext; change (π 1 e₀) 0 = 1; simp [e₀]
        map_mul' z₁ z₂ := by
          apply Circle.ext; rw [Circle.coe_mul, hχfn_coe, hχfn_coe, hχfn_coe]
          have hm : π (z₁ * z₂) e₀ = (χc z₁ * χc z₂) • e₀ := by
            rw [map_mul, mul_apply_eq_comp, hπ_e₀ z₂, map_smul, hπ_e₀ z₁, smul_smul, mul_comm]
          simpa [χc, e₀] using congrArg (fun u : EuclideanSpace ℂ (Fin 1) ↦ u 0) hm
        continuous_toFun := hχ_cont.subtype_mk _ }
    have hχ_coe : ∀ z : Torus r, (χ z : ℂ) = χc z := fun _ ↦ rfl
    have hex : ∀ a : Fin r, ∃ k : ℤ, ∀ w : Circle, (χ (singleHom a w) : ℂ) = (w : ℂ) ^ k :=
      fun a ↦ by
        let χa : Circle →ₜ* Circle :=
          { toFun w := χ (singleHom a w)
            map_one' := by simp
            map_mul' _ _ := by rw [map_mul, map_mul]
            continuous_toFun := χ.continuous.comp (continuous_singleHom a) }
        obtain ⟨k, hk, -⟩ := ContinuousMonoidHom.existsUnique_circle_eq_zpow χa
        refine ⟨k, fun w ↦ ?_⟩
        have hval : ((χa w : Circle) : ℂ) = ((w ^ k : Circle) : ℂ) := congrArg Subtype.val (hk w)
        rwa [Circle.coe_zpow] at hval
    choose ξ hξ using hex
    have hχ_eq : ∀ z : Torus r, χc z = torusChar r ξ z := fun z ↦ by
      have hprod : χ z = ∏ a : Fin r, χ (singleHom a (z a)) := by
        conv_lhs => rw [← prod_singleHom_apply z]
        exact map_prod χ.toMonoidHom (fun a ↦ singleHom a (z a)) Finset.univ
      have hval := congrArg (fun w : Circle ↦ (w : ℂ)) hprod
      rw [hχ_coe, circle_coe_prod] at hval; simpa only [torusChar, hξ] using hval
    refine ⟨ξ, LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 1)),
      DFunLike.ext _ _ fun z ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
    change EuclideanSpace ℂ (Fin 1) at v
    change (ContinuousLinearEquiv.congr
      (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 1))).toContinuousLinearEquiv π) z v =
      torusChar r ξ z • v
    simp [hπ_smul z v, hχ_eq z]

private theorem exists_torusDualClass (r : ℕ) (ξ : Fin r → ℤ) :
    ∃ (c : TauCeti.IrrepClass ℂ (Torus r))
      (e : EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin c.model.dim)),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (torusCharModel r ξ).rep =
        c.model.rep :=
  (TauCeti.isIrrepSkeleton_model ℂ (Torus r)).exists_congr_eq
    (torusCharModel r ξ).dim (torusCharModel r ξ).rep
    (torusCharModel r ξ).continuous_rep (torusCharModel r ξ).isUnitary
    (torusCharModel r ξ).isIrreducible

private def torusDualToClass (r : ℕ) (ξ : Fin r → ℤ) : TauCeti.IrrepClass ℂ (Torus r) :=
  (exists_torusDualClass r ξ).choose

private theorem torusDualToClass_spec (r : ℕ) (ξ : Fin r → ℤ) :
    ∃ e : EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (torusDualToClass r ξ).model.dim),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (torusCharModel r ξ).rep =
        (torusDualToClass r ξ).model.rep := (exists_torusDualClass r ξ).choose_spec

/-- Canonical bijection between the integer frequency lattice `Fin r → ℤ` and the unitary dual
`TauCeti.IrrepClass ℂ (Torus r)`. -/
def torusDualEquiv (r : ℕ) : (Fin r → ℤ) ≃ TauCeti.IrrepClass ℂ (Torus r) :=
  Equiv.ofBijective (torusDualToClass r)
    ⟨fun ξ η hq ↦ by
      by_contra hne
      obtain ⟨eξ, heξ⟩ := torusDualToClass_spec r ξ
      obtain ⟨eη, heη⟩ := torusDualToClass_spec r η
      have φξ : ContRepresentation.Equiv (torusCharModel r ξ).rep
          (torusDualToClass r ξ).model.rep :=
        heξ ▸ (torusCharModel r ξ).rep.congrEquiv eξ.toContinuousLinearEquiv
      have φη : ContRepresentation.Equiv (torusCharModel r η).rep
          (torusDualToClass r η).model.rep :=
        heη ▸ (torusCharModel r η).rep.congrEquiv eη.toContinuousLinearEquiv
      exact ((isIrrepSkeleton_torusCharModel r).pairwise_isEmpty_equiv hne).false
        (φξ.trans (hq ▸ φη.symm)),
    fun c ↦ by
      obtain ⟨ξ, e₁, he₁⟩ := (isIrrepSkeleton_torusCharModel r).exists_congr_eq
        c.model.dim c.model.rep c.model.continuous_rep c.model.isUnitary c.model.isIrreducible
      refine ⟨ξ, ?_⟩; by_contra hne
      obtain ⟨e₂, he₂⟩ := torusDualToClass_spec r ξ
      have φ₁ : ContRepresentation.Equiv c.model.rep (torusCharModel r ξ).rep :=
        he₁ ▸ c.model.rep.congrEquiv e₁.toContinuousLinearEquiv
      have φ₂ : ContRepresentation.Equiv (torusCharModel r ξ).rep
          (torusDualToClass r ξ).model.rep :=
        he₂ ▸ (torusCharModel r ξ).rep.congrEquiv e₂.toContinuousLinearEquiv
      exact ((TauCeti.isIrrepSkeleton_model ℂ (Torus r)).pairwise_isEmpty_equiv (Ne.symm hne)).false
        (φ₁.trans φ₂)⟩

private theorem torusDualEquiv_spec (r : ℕ) (ξ : Fin r → ℤ) :
    ∃ e : EuclideanSpace ℂ (Fin (torusCharModel r ξ).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (torusDualEquiv r ξ).model.dim),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (torusCharModel r ξ).rep =
        (torusDualEquiv r ξ).model.rep := torusDualToClass_spec r ξ

/-- Every chosen unitary-dual representative `(torusDualEquiv r ξ).model` of `Torus r` has
dimension `1`. -/
@[simp, grind =]
theorem dim_torusDualEquiv (r : ℕ) (ξ : Fin r → ℤ) : (torusDualEquiv r ξ).model.dim = 1 := by
  obtain ⟨e, -⟩ := torusDualEquiv_spec r ξ
  simpa only [finrank_euclideanSpace_fin, torusCharModel_dim] using e.toLinearEquiv.finrank_eq.symm

/-- Every chosen unitary-dual representative `(torusDualEquiv r ξ).model` acts identically as
scalar multiplication by `torusChar r ξ z`. -/
theorem rep_torusDualEquiv_eq_smul_id (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r) :
    (torusDualEquiv r ξ).model.rep z =
      torusChar r ξ z •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (torusDualEquiv r ξ).model.dim)) := by
  obtain ⟨e, he⟩ := torusDualEquiv_spec r ξ; rw [← he]; ext v; simp [torusCharModel_rep_apply]

@[simp, grind =]
theorem rep_torusDualEquiv_apply (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r)
    (v : EuclideanSpace ℂ (Fin (torusDualEquiv r ξ).model.dim)) :
    (torusDualEquiv r ξ).model.rep z v = torusChar r ξ z • v := by
  rw [rep_torusDualEquiv_eq_smul_id, smul_apply, ContinuousLinearMap.id_apply]

@[simp]
theorem character_torusDualEquiv (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r) :
    (torusDualEquiv r ξ).model.rep.toRepresentation.character z = torusChar r ξ z := by
  rw [Representation.character]
  change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (torusDualEquiv r ξ).model.dim))
      (((torusDualEquiv r ξ).model.rep z).toLinearMap) = torusChar r ξ z
  rw [rep_torusDualEquiv_eq_smul_id]
  change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (torusDualEquiv r ξ).model.dim))
      (torusChar r ξ z • LinearMap.id) = torusChar r ξ z
  rw [LinearMap.map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, dim_torusDualEquiv]; simp

/-! ### 3. Euclidean Lattice Bracket and Angular Partial Derivations on $\mathbb{T}^r$ -/

/-- The Euclidean Japanese bracket $\langle \xi \rangle = \sqrt{1 + \sum_{a=1}^r \xi_a^2}$ on the
dual lattice $\mathbb{Z}^r$. -/
def torusBracket {r : ℕ} (ξ : Fin r → ℤ) : ℝ := Real.sqrt (1 + ∑ a : Fin r, ((ξ a : ℝ) ^ 2))

theorem torusBracket_def (r : ℕ) :
    (torusBracket : (Fin r → ℤ) → ℝ) = fun ξ ↦ Real.sqrt (1 + ∑ a : Fin r, ((ξ a : ℝ) ^ 2)) := by
  rfl

@[grind =] theorem torusBracket_apply {r : ℕ} (ξ : Fin r → ℤ) :
    torusBracket ξ = Real.sqrt (1 + ∑ a : Fin r, ((ξ a : ℝ) ^ 2)) := by rfl
@[simp, grind =] theorem torusBracket_zero (r : ℕ) : torusBracket (0 : Fin r → ℤ) = 1 := by
  simp [torusBracket]
@[simp, grind =] theorem torusBracket_neg {r : ℕ} (ξ : Fin r → ℤ) :
    torusBracket (-ξ) = torusBracket ξ := by simp [torusBracket]

/-- Lower bound `1 ≤ torusBracket ξ`. -/
theorem one_le_torusBracket {r : ℕ} (ξ : Fin r → ℤ) : 1 ≤ torusBracket ξ :=
  Real.sqrt_one.symm.trans_le <|
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem torusBracket_pos {r : ℕ} (ξ : Fin r → ℤ) : 0 < torusBracket ξ :=
  lt_of_lt_of_le zero_lt_one (one_le_torusBracket ξ)

theorem torusBracket_nonneg {r : ℕ} (ξ : Fin r → ℤ) : 0 ≤ torusBracket ξ :=
  (torusBracket_pos ξ).le

/-- Exact square identity `torusBracket ξ ^ 2 = 1 + ∑ a, (ξ a : ℝ) ^ 2`. -/
@[simp, grind =]
theorem sq_torusBracket {r : ℕ} (ξ : Fin r → ℤ) :
    torusBracket ξ ^ 2 = 1 + ∑ a : Fin r, ((ξ a : ℝ) ^ 2) := Real.sq_sqrt (by positivity)

/-- Coordinate magnitude bound `|(ξ a : ℝ)| ≤ torusBracket ξ`. -/
theorem abs_coord_le_torusBracket {r : ℕ} (ξ : Fin r → ℤ) (a : Fin r) :
    |(ξ a : ℝ)| ≤ torusBracket ξ := by
  rw [← Real.sqrt_sq_eq_abs, torusBracket]; refine Real.sqrt_le_sqrt ?_
  linarith [Finset.single_le_sum (fun b _ ↦ sq_nonneg (ξ b : ℝ)) (Finset.mem_univ a)]

/-- Sublevel sets `{ξ : Fin r → ℤ | torusBracket ξ ≤ Λ}` are finite for every `Λ : ℝ`. -/
theorem finite_torusBracket_le {r : ℕ} (Λ : ℝ) :
    {ξ : Fin r → ℤ | torusBracket ξ ≤ Λ}.Finite := by
  let B : ℤ := ⌈max Λ 0⌉₊
  refine (Set.Finite.pi fun _ : Fin r ↦ Set.finite_Icc (-B) B).subset fun ξ hξ a _ ↦ ?_
  have habs : |(ξ a : ℝ)| ≤ (B : ℝ) := calc
    |(ξ a : ℝ)| ≤ torusBracket ξ := abs_coord_le_torusBracket ξ a
    _ ≤ max Λ 0 := hξ.trans (le_max_left Λ 0)
    _ ≤ (B : ℝ) := by exact_mod_cast Nat.le_ceil (max Λ 0)
  exact ⟨by exact_mod_cast (abs_le.mp habs).1, by exact_mod_cast (abs_le.mp habs).2⟩

/-- The $a$-th angular one-parameter curve $t \mapsto \mathrm{singleHom}_a(e^{it})$ on `Torus r`. -/
def torusAngleCurve (r : ℕ) (a : Fin r) (t : ℝ) : Torus r := singleHom a (Circle.exp t)

theorem torusAngleCurve_def (r : ℕ) (a : Fin r) :
    torusAngleCurve r a = fun t : ℝ ↦ singleHom a (Circle.exp t) := by rfl
@[grind =] theorem torusAngleCurve_apply (r : ℕ) (a : Fin r) (t : ℝ) :
    torusAngleCurve r a t = singleHom a (Circle.exp t) := by rfl
@[simp, grind =] theorem torusAngleCurve_zero (r : ℕ) (a : Fin r) :
    torusAngleCurve r a 0 = 1 := by simp [torusAngleCurve]
@[simp, grind =] theorem torusAngleCurve_add (r : ℕ) (a : Fin r) (s t : ℝ) :
    torusAngleCurve r a (s + t) = torusAngleCurve r a s * torusAngleCurve r a t := by
  rw [torusAngleCurve, torusAngleCurve, torusAngleCurve, Circle.exp_add, map_mul]

/-- Smoothness of `torusAngleCurve r a`. -/
theorem contMDiff_torusAngleCurve (r : ℕ) (a : Fin r) {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) m (torusAngleCurve r a) :=
  contMDiff_singleHom_circleExp a

@[simp]
theorem torusChar_torusAngleCurve (r : ℕ) (ξ : Fin r → ℤ) (a : Fin r) (t : ℝ) :
    torusChar r ξ (torusAngleCurve r a t) = Complex.exp (Complex.I * (ξ a : ℂ) * (t : ℂ)) := by
  rw [torusAngleCurve, torusChar_singleHom, Circle.coe_exp, cexp_zpow]; congr 1; ring

/-- Angular derivative of `t ↦ torusChar r ξ (z * torusAngleCurve r a t)` at an arbitrary `t₀`. -/
theorem hasDerivAt_torusChar_mul_torusAngleCurve_at (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r)
    (a : Fin r) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ torusChar r ξ (z * torusAngleCurve r a t))
      (Complex.I * (ξ a : ℂ) * torusChar r ξ (z * torusAngleCurve r a t₀)) t₀ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (ξ a : ℂ) * (t : ℂ))
      (Complex.I * (ξ a : ℂ)) t₀ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := t₀)).const_mul (Complex.I * (ξ a : ℂ))
  refine (hlin.cexp.const_mul (torusChar r ξ z)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · rw [torusChar_mul, torusChar_torusAngleCurve]
  · rw [torusChar_mul, torusChar_torusAngleCurve]; ring

/-- Angular directional derivative of `torusChar r ξ` along `torusAngleCurve r a` at `t = 0`:
$\left.\frac{d}{dt}\right|_{t=0} \chi_\xi(z \cdot \gamma_a(t)) = i \xi_a \chi_\xi(z)$. -/
theorem hasDerivAt_torusChar_mul_torusAngleCurve (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r)
    (a : Fin r) :
    HasDerivAt (fun t : ℝ ↦ torusChar r ξ (z * torusAngleCurve r a t))
      (Complex.I * (ξ a : ℂ) * torusChar r ξ z) 0 := by
  simpa only [torusAngleCurve_zero, mul_one] using
    hasDerivAt_torusChar_mul_torusAngleCurve_at r ξ z a 0

/-- The $a$-th coordinate velocity vector in $T_1 \mathbb{T}^r$ generated by `torusAngleCurve r a`
at `t = 0`. -/
def torusTangentVec (r : ℕ) (a : Fin r) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r) :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (torusAngleCurve r a) 0
    ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)

theorem torusTangentVec_def (r : ℕ) (a : Fin r) :
    torusTangentVec r a =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (torusAngleCurve r a) 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) := by rfl

private theorem mvfderiv_comp_curve_zero {r : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → Torus r} {f : Torus r → F} {z₀ : Torus r} (hg0 : g 0 = z₀)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) g 0)
    (hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, F) f z₀) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) f z₀
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) g 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) = deriv (f ∘ g) 0 := by
  subst hg0
  have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin r)))
    (I'' := 𝓘(ℝ, F)) (0 : ℝ) hf hg
  have hdiff_real : DifferentiableAt ℝ (f ∘ g) 0 := (hf.comp 0 hg).differentiableAt
  have hreal_mf : NormedSpace.fromTangentSpace ((f ∘ g) 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (f ∘ g) 0 ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) =
      deriv (f ∘ g) 0 := by
    rw [(hdiff_real.mdifferentiableAt).mfderiv]
    simp only [NormedSpace.fromTangentSpace, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, mfld_simps,
      fderivWithin_univ, deriv]
  rw [← hreal_mf, mvfderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (NormedSpace.fromTangentSpace ((f ∘ g) 0))
    (congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) hchain).symm

/-- Left-invariant directional derivative along `torusTangentVec r a` at `z : Torus r` coincides
with the curve derivative `deriv (fun t ↦ f (z * torusAngleCurve r a t)) 0`. -/
theorem mfderiv_comp_leftMul_torusTangentVec {r : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Torus r → F} (z : Torus r) (a : Fin r)
    (hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, F) f z) :
    NormedSpace.fromTangentSpace (f z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, F) f z
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r))
          (z * ·) 1 (torusTangentVec r a))) =
      deriv (fun t : ℝ ↦ f (z * torusAngleCurve r a t)) 0 := by
  have hmul_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
      (fun w : Torus r ↦ z * w) :=
    (contMDiff_mul 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞).comp (contMDiff_const.prodMk contMDiff_id)
  have hmul : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r))
      (z * ·) (torusAngleCurve r a 0) :=
    (hmul_smooth (torusAngleCurve r a 0)).mdifferentiableAt (by simp)
  have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin r))
      (torusAngleCurve r a) 0 := (contMDiff_torusAngleCurve r a (m := ∞) 0).mdifferentiableAt
    (by simp)
  have h0 : torusAngleCurve r a 0 = 1 := torusAngleCurve_zero r a
  have hstep : ∀ (w₀ : Torus r) (_ : torusAngleCurve r a 0 = w₀),
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) f (z * w₀)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (z * ·) w₀
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (torusAngleCurve r a) 0
            ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1))) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) f (z * w₀)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ((z * ·) ∘ torusAngleCurve r a) 0
          ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) := by
    rintro _ rfl
    have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin r)))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) (0 : ℝ) hmul hcurve
    exact congrArg (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) f _)
      (congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)) hchain).symm
  have hz1 : z * (1 : Torus r) = z := mul_one z
  have hg0 : ((z * ·) ∘ torusAngleCurve r a) 0 = z * (1 : Torus r) := by
    simp [Function.comp_apply, h0]
  have hcurve_deriv := mvfderiv_comp_curve_zero hg0 (hmul.comp 0 hcurve) (hz1.symm ▸ hf)
  have hfinal : ∀ (z' : Torus r) (_ : z * (1 : Torus r) = z'),
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) f z'
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r))
          (z * ·) 1 (torusTangentVec r a)) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) f (z * 1)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r))
          (z * ·) 1 (torusTangentVec r a)) := by rintro _ rfl; rfl
  change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) f z
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r))
      (z * ·) 1 (torusTangentVec r a)) = _
  rw [hfinal z hz1, torusTangentVec, hstep 1 h0, hcurve_deriv]; rfl

/-- Left-invariant directional derivative of `torusChar r ξ` along `torusTangentVec r a`. -/
theorem mfderiv_torusChar_leftMul_torusTangentVec (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r)
    (a : Fin r) :
    NormedSpace.fromTangentSpace (torusChar r ξ z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, ℂ) (torusChar r ξ) z
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r))
          (z * ·) 1 (torusTangentVec r a))) =
      Complex.I * (ξ a : ℂ) * torusChar r ξ z := by
  rw [mfderiv_comp_leftMul_torusTangentVec z a
    ((contMDiff_torusChar r ξ (m := ∞) z).mdifferentiableAt (by simp))]
  exact (hasDerivAt_torusChar_mul_torusAngleCurve r ξ z a).deriv

private theorem mvfderiv_torusChar_one_torusTangentVec (r : ℕ) (ξ : Fin r → ℤ) (a : Fin r) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (torusChar r ξ) 1 (torusTangentVec r a) =
      Complex.I * (ξ a : ℂ) := by
  have hcurve := (contMDiff_torusAngleCurve r a (m := ∞) 0).mdifferentiableAt (by simp)
  have hf := (contMDiff_torusChar r ξ (m := ∞) 1).mdifferentiableAt (by simp)
  rw [torusTangentVec, mvfderiv_comp_curve_zero (torusAngleCurve_zero r a) hcurve hf]
  have heq : (torusChar r ξ ∘ torusAngleCurve r a) =
      fun t : ℝ ↦ torusChar r ξ (1 * torusAngleCurve r a t) := by ext t; simp
  rw [heq, (hasDerivAt_torusChar_mul_torusAngleCurve r ξ 1 a).deriv, torusChar_one, mul_one]

/-- Linear independence of the angular velocity vectors `torusTangentVec r` in
`TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r)`. -/
theorem linearIndependent_torusTangentVec (r : ℕ) :
    LinearIndependent ℝ (torusTangentVec r) := by
  rw [Fintype.linearIndependent_iff]; intro c hc b
  let L := mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (torusChar r (Pi.single b 1)) 1
  have h0 : L (∑ a : Fin r, c a • torusTangentVec r a) = 0 := by rw [hc, map_zero]
  rw [map_sum] at h0
  have hsum : (∑ a : Fin r, c a • L (torusTangentVec r a)) = (c b : ℂ) * Complex.I := by
    rw [Finset.sum_eq_single b]
    · simp only [L, mvfderiv_torusChar_one_torusTangentVec, Pi.single_eq_same, Int.cast_one,
        mul_one, Complex.real_smul, mul_comm]
    · intro a _ hab
      simp only [L, mvfderiv_torusChar_one_torusTangentVec, Pi.single_eq_of_ne hab, Int.cast_zero,
        mul_zero, smul_zero]
    · exact fun hb ↦ (hb (Finset.mem_univ b)).elim
  have hlin : (∑ a : Fin r, L (c a • torusTangentVec r a)) =
      ∑ a : Fin r, c a • L (torusTangentVec r a) :=
    Finset.sum_congr rfl fun a _ ↦ L.map_smul (c a) (torusTangentVec r a)
  rw [hlin, hsum] at h0
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right Complex.I_ne_zero)

/-- The velocities `torusTangentVec r a` span the identity tangent space $T_1 \mathbb{T}^r$. -/
theorem span_range_torusTangentVec (r : ℕ) :
    Submodule.span ℝ (Set.range (torusTangentVec r)) = ⊤ := by
  have hfin : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r)) :=
    Module.Finite.equiv
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r)).symm.toLinearEquiv
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card (linearIndependent_torusTangentVec r), Fintype.card_fin,
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r)).toLinearEquiv.finrank_eq,
    finrank_euclideanSpace_fin]

/-- Basis of `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r)` formed by the angular
coordinate velocities `torusTangentVec r a`. -/
def torusTangentBasis (r : ℕ) :
    Module.Basis (Fin r) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r)) :=
  Module.Basis.mk (linearIndependent_torusTangentVec r) (by rw [span_range_torusTangentVec])

@[simp, grind =]
theorem torusTangentBasis_apply (r : ℕ) (a : Fin r) :
    torusTangentBasis r a = torusTangentVec r a := by simp [torusTangentBasis]

/-- Left-invariant directional derivative of `torusChar r ξ` along an arbitrary identity tangent
vector `X : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r)`, expressed in the
coordinate basis `torusTangentBasis r`. -/
theorem mfderiv_torusChar_leftMul_apply (r : ℕ) (ξ : Fin r → ℤ) (z : Torus r)
    (X : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r)) :
    NormedSpace.fromTangentSpace (torusChar r ξ z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, ℂ) (torusChar r ξ) z
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (z * ·) 1 X)) =
      (Complex.I * ∑ a : Fin r, (((torusTangentBasis r).repr X a : ℝ) : ℂ) * (ξ a : ℂ)) *
        torusChar r ξ z := by
  let D : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (1 : Torus r) →L[ℝ] ℂ :=
    (NormedSpace.fromTangentSpace (torusChar r ξ z)).toContinuousLinearMap ∘L
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, ℂ) (torusChar r ξ) z ∘L
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (z * ·) 1
  change D X = _; conv_lhs => rw [← (torusTangentBasis r).sum_repr X]
  rw [map_sum]
  have hterm : ∀ a : Fin r,
      D (((torusTangentBasis r).repr X a) • torusTangentBasis r a) =
        (((torusTangentBasis r).repr X a : ℝ) : ℂ) *
          (Complex.I * (ξ a : ℂ) * torusChar r ξ z) := fun a ↦ by
    rw [D.map_smul, torusTangentBasis_apply, Complex.real_smul]
    exact congrArg ((((torusTangentBasis r).repr X a : ℝ) : ℂ) * ·)
      (mfderiv_torusChar_leftMul_torusTangentVec r ξ z a)
  simp_rw [hterm]; rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

end Papers.arxiv_2505_16958
