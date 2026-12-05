module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Intoccia, U. Chirico, G. Pepe, S. Cuomo,
   "Quantum-Enhanced Spectral Solution of the Poisson Equation", arXiv:2506.07743 (v1),
   https://arxiv.org/abs/2506.07743. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Base 2D Rectangular Domain, Laplacian, and Sine Eigenmode Calculus

This module formalizes under standard Lean axioms the base analytical infrastructure for the
continuous two-dimensional homogeneous Dirichlet Poisson boundary-value problem on rectangular
domains $\Omega = [0, L_x] \times [0, L_y] \subset \mathbb{R}^2$ from `arXiv:2506.07743v1`,
together with canonical bridges to `TauCeti.PDE.openBox`, `TauCeti.PDE.unitSquareDomain`, and
`TauCeti.PDE.boxSineMode`.

## Main declarations

* `Papers.«arxiv-2506.07743».point2D`, `Papers.«arxiv-2506.07743».rectDomain`:
  coordinate constructor $(x, y) \mapsto (x, y)$ on `EuclideanSpace ℝ (Fin 2)` and the closed
  rectangle $[0, L_x] \times [0, L_y]$, with compactness, convexity, topological `interior` and
  `frontier`, null-measure boundary `frontier_rectDomain_ae_zero`, Lebesgue measure $L_x L_y$,
  and the Fubini bridge to iterated `intervalIntegral`s.
* `Papers.«arxiv-2506.07743».rectL2NormSq`, `Papers.«arxiv-2506.07743».rectL2Norm`:
  continuous $L^2(\Omega)$ squared norm and norm, with scaling and vanishing characterization.
* `Papers.«arxiv-2506.07743».laplacian_eq_add_iteratedDeriv`,
  `Papers.«arxiv-2506.07743».IsDirichletPoissonSolution`,
  `Papers.«arxiv-2506.07743».IsNegDirichletPoissonSolution`:
  the second-partial formula $\Delta u = \partial_x^2 u + \partial_y^2 u$ for Mathlib's Fréchet
  `Laplacian.laplacian`, and strong $C^2(\Omega)$ solutions of $\Delta u = f$ and $-\Delta u = f$
  with homogeneous Dirichlet boundary values $u|_{\partial \Omega} = 0$.
* `Papers.«arxiv-2506.07743».sineMode1`, `Papers.«arxiv-2506.07743».sineMode`,
  `Papers.«arxiv-2506.07743».eigenvalueX`, `Papers.«arxiv-2506.07743».eigenvalueY`,
  `Papers.«arxiv-2506.07743».eigenvalue2D`:
  $1$-indexed and $0$-indexed Dirichlet sine modes and Laplacian eigenvalues, with boundary
  vanishing, $\Delta \phi_{i,j} = -\lambda_{i,j} \phi_{i,j}$, and $L^2(\Omega)$ orthogonality.
* `Papers.«arxiv-2506.07743».interior_rectDomain_eq_coe_openBox`,
  `Papers.«arxiv-2506.07743».rectDomain_eq_closure_openBox`,
  `Papers.«arxiv-2506.07743».interior_rectDomain_one_one_eq_unitSquareDomain`,
  `Papers.«arxiv-2506.07743».rectDomain_one_one_eq_closure_unitSquareDomain`,
  `Papers.«arxiv-2506.07743».sineMode_eq_boxSineMode`:
  canonical bridges identifying `rectDomain` and `sineMode` with `TauCeti.PDE.openBox`,
  `TauCeti.PDE.unitSquareDomain`, and `TauCeti.PDE.boxSineMode`.
-/

public section

namespace Papers.arxiv_2506_07743

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped Real Topology Interval ENNReal

/-! ### 1. 2D Rectangular Domain and Measure Bridge -/

/-- Canonical constructor mapping coordinates $(x, y) \in \mathbb{R} \times \mathbb{R}$ to the
corresponding point in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def point2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `point2D`. -/
theorem point2D_def (x y : ℝ) : point2D x y = WithLp.toLp 2 ![x, y] := by rfl

/-- First coordinate of `point2D x y`. -/
@[simp, grind =]
theorem point2D_zero (x y : ℝ) : point2D x y 0 = x := by rfl

/-- Second coordinate of `point2D x y`. -/
@[simp, grind =]
theorem point2D_one (x y : ℝ) : point2D x y 1 = y := by rfl

/-- Coordinate $\eta$-expansion of a point in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem point2D_eta (p : EuclideanSpace ℝ (Fin 2)) : point2D (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

/-- Smoothness of `point2D` jointly in $(x, y) \in \mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_point2D {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ point2D q.1 q.2) := by
  let L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hL : (fun q : ℝ × ℝ ↦ point2D q.1 q.2) = L := by
    ext q i
    fin_cases i <;> simp [L, point2D]
  rw [hL]
  exact L.contDiff

/-- Smoothness of `x ↦ point2D x y` in the first coordinate. -/
theorem contDiff_point2D_left {n : WithTop ℕ∞} (y : ℝ) :
    ContDiff ℝ n (fun x : ℝ ↦ point2D x y) :=
  contDiff_point2D.comp (contDiff_id.prodMk contDiff_const)

/-- Smoothness of `y ↦ point2D x y` in the second coordinate. -/
theorem contDiff_point2D_right {n : WithTop ℕ∞} (x : ℝ) :
    ContDiff ℝ n (fun y : ℝ ↦ point2D x y) :=
  contDiff_point2D.comp (contDiff_const.prodMk contDiff_id)

private noncomputable def homeomorphProd2D : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun q := point2D q.1 q.2
  left_inv := point2D_eta
  right_inv q := by cases q; rfl
  continuous_toFun :=
    (PiLp.continuous_apply 2 _ (0 : Fin 2)).prodMk (PiLp.continuous_apply 2 _ (1 : Fin 2))
  continuous_invFun := contDiff_point2D (n := 0) |>.continuous

private noncomputable def measurableEquivProd2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem measurePreserving_equivProd2D :
    MeasurePreserving measurableEquivProd2D volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- The closed two-dimensional rectangular domain
$\Omega = [0, L_x] \times [0, L_y] \subset \mathbb{R}^2$. -/
def rectDomain (Lx Ly : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 Lx ∧ p 1 ∈ Set.Icc 0 Ly}

/-- Definitional unfolding of `rectDomain`. -/
theorem rectDomain_def (Lx Ly : ℝ) :
    rectDomain Lx Ly = {p | p 0 ∈ Set.Icc 0 Lx ∧ p 1 ∈ Set.Icc 0 Ly} := by rfl

/-- Membership characterization for `rectDomain`. -/
@[simp, grind =]
theorem mem_rectDomain_iff {Lx Ly : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectDomain Lx Ly ↔ p 0 ∈ Set.Icc 0 Lx ∧ p 1 ∈ Set.Icc 0 Ly := by rfl

private theorem rectDomain_eq_preimage_prod (Lx Ly : ℝ) :
    rectDomain Lx Ly = homeomorphProd2D ⁻¹' (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := rfl

/-- Every rectangular domain $[0, L_x] \times [0, L_y]$ is closed. -/
theorem isClosed_rectDomain (Lx Ly : ℝ) : IsClosed (rectDomain Lx Ly) :=
  (isClosed_Icc.prod isClosed_Icc).preimage homeomorphProd2D.continuous

/-- Every rectangular domain $[0, L_x] \times [0, L_y]$ is compact. -/
theorem isCompact_rectDomain (Lx Ly : ℝ) : IsCompact (rectDomain Lx Ly) := by
  have h_img : rectDomain Lx Ly = homeomorphProd2D.symm '' (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
    rw [Homeomorph.image_symm, rectDomain_eq_preimage_prod]
  rw [h_img]
  exact (isCompact_Icc.prod isCompact_Icc).image homeomorphProd2D.symm.continuous

/-- Every rectangular domain $[0, L_x] \times [0, L_y]$ is convex. -/
theorem convex_rectDomain (Lx Ly : ℝ) : Convex ℝ (rectDomain Lx Ly) :=
  fun _ hp _ hq _ _ ha hb hab ↦
    ⟨convex_Icc 0 Lx hp.1 hq.1 ha hb hab, convex_Icc 0 Ly hp.2 hq.2 ha hb hab⟩

/-- Every rectangular domain $[0, L_x] \times [0, L_y]$ is Borel measurable. -/
theorem measurableSet_rectDomain (Lx Ly : ℝ) : MeasurableSet (rectDomain Lx Ly) :=
  (isClosed_rectDomain Lx Ly).measurableSet

/-- Exact topological interior of $[0, L_x] \times [0, L_y]$: the open rectangle
$(0, L_x) \times (0, L_y)$. -/
theorem interior_rectDomain (Lx Ly : ℝ) :
    interior (rectDomain Lx Ly) = {p | p 0 ∈ Set.Ioo 0 Lx ∧ p 1 ∈ Set.Ioo 0 Ly} := by
  rw [rectDomain_eq_preimage_prod, ← homeomorphProd2D.preimage_interior, interior_prod_eq,
    interior_Icc, interior_Icc]
  rfl

/-- Exact topological frontier of $[0, L_x] \times [0, L_y]$: points of the closed rectangle lying
on at least one of the four edges $x = 0$, $x = L_x$, $y = 0$, $y = L_y$. -/
theorem frontier_rectDomain (Lx Ly : ℝ) :
    frontier (rectDomain Lx Ly) =
      {p ∈ rectDomain Lx Ly | p 0 = 0 ∨ p 0 = Lx ∨ p 1 = 0 ∨ p 1 = Ly} := by
  rw [frontier, (isClosed_rectDomain Lx Ly).closure_eq, interior_rectDomain Lx Ly]
  ext p
  simp only [Set.mem_sdiff, mem_rectDomain_iff, mem_Icc, Set.mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨hx0, hxL⟩, ⟨hy0, hyL⟩⟩, hnot⟩
    refine ⟨⟨⟨hx0, hxL⟩, ⟨hy0, hyL⟩⟩, ?_⟩
    by_contra h_all
    push Not at h_all
    exact hnot ⟨⟨lt_of_le_of_ne hx0 h_all.1.symm, lt_of_le_of_ne hxL h_all.2.1⟩,
      ⟨lt_of_le_of_ne hy0 h_all.2.2.1.symm, lt_of_le_of_ne hyL h_all.2.2.2⟩⟩
  · rintro ⟨hmem, hbd⟩
    refine ⟨hmem, fun ⟨⟨hx0, hxL⟩, ⟨hy0, hyL⟩⟩ ↦ ?_⟩
    rcases hbd with h | h | h | h <;> linarith

/-- Closure of the interior of $[0, L_x] \times [0, L_y]$ equals $[0, L_x] \times [0, L_y]$ when
$L_x > 0$ and $L_y > 0$. -/
theorem closure_interior_rectDomain {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) :
    closure (interior (rectDomain Lx Ly)) = rectDomain Lx Ly := by
  rw [rectDomain_eq_preimage_prod, ← homeomorphProd2D.preimage_interior,
    ← homeomorphProd2D.preimage_closure, interior_prod_eq, closure_prod_eq,
    closure_interior_Icc hLx.ne, closure_interior_Icc hLy.ne]

/-- Exact Lebesgue volume of $[0, L_x] \times [0, L_y]$ for $L_x \ge 0$. -/
theorem volume_rectDomain {Lx : ℝ} (hLx : 0 ≤ Lx) (Ly : ℝ) :
    volume (rectDomain Lx Ly) = ENNReal.ofReal (Lx * Ly) := by
  have hpre : rectDomain Lx Ly = measurableEquivProd2D ⁻¹' (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := rfl
  rw [hpre, measurePreserving_equivProd2D.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
    sub_zero, ← ENNReal.ofReal_mul hLx]

/-- Exact real Lebesgue volume `volume.real (rectDomain Lx Ly) = Lx * Ly` for $L_x, L_y \ge 0$. -/
theorem volume_real_rectDomain {Lx Ly : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    volume.real (rectDomain Lx Ly) = Lx * Ly := by
  rw [Measure.real, volume_rectDomain hLx Ly, ENNReal.toReal_ofReal (mul_nonneg hLx hLy)]

/-- The topological frontier of $[0, L_x] \times [0, L_y]$ has Lebesgue measure zero. -/
theorem frontier_rectDomain_ae_zero (Lx Ly : ℝ) :
    volume (frontier (rectDomain Lx Ly)) = 0 := by
  have hvol_le : ∀ a b : ℝ, volume (measurableEquivProd2D ⁻¹' (Set.Icc 0 a ×ˢ Set.Icc 0 b)) =
      ENNReal.ofReal a * ENNReal.ofReal b := fun a b ↦ by
    rw [measurePreserving_equivProd2D.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      sub_zero]
  by_cases h : 0 < Lx ∧ 0 < Ly
  · rcases h with ⟨hLx, _⟩
    have hint_vol : volume (interior (rectDomain Lx Ly)) = ENNReal.ofReal (Lx * Ly) := by
      have hpre : interior (rectDomain Lx Ly) =
          measurableEquivProd2D ⁻¹' (Set.Ioo 0 Lx ×ˢ Set.Ioo 0 Ly) := by
        rw [interior_rectDomain Lx Ly]; rfl
      rw [hpre, measurePreserving_equivProd2D.measure_preimage
          (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
        sub_zero, ENNReal.ofReal_mul hLx.le]
    rw [frontier, (isClosed_rectDomain Lx Ly).closure_eq,
      measure_sdiff interior_subset isOpen_interior.measurableSet.nullMeasurableSet
        (by rw [hint_vol]; exact ENNReal.ofReal_ne_top),
      volume_rectDomain hLx.le Ly, hint_vol, tsub_self]
  · refine measure_mono_null (frontier_subset_iff_isClosed.mpr (isClosed_rectDomain Lx Ly)) ?_
    change volume (measurableEquivProd2D ⁻¹' (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) = 0
    rw [hvol_le]; push Not at h
    by_cases hLx : 0 < Lx
    · simp [ENNReal.ofReal_of_nonpos (h hLx)]
    · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hLx)]

/-- Fubini identity expressing a set integral over $[0, L_x] \times [0, L_y]$ as an iterated
one-dimensional `intervalIntegral`. -/
theorem setIntegral_rectDomain_eq_intervalIntegral {Lx Ly : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IntegrableOn g (rectDomain Lx Ly) volume) :
    ∫ p in rectDomain Lx Ly, g p = ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, g (point2D x y) := by
  let e := measurableEquivProd2D
  let G : ℝ × ℝ → ℝ := fun q ↦ g (point2D q.1 q.2)
  have hmp_rest : MeasurePreserving e (volume.restrict (rectDomain Lx Ly))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) := by
    have hpre : rectDomain Lx Ly = e ⁻¹' (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := rfl
    rw [hpre]
    exact measurePreserving_equivProd2D.restrict_preimage
      (measurableSet_Icc.prod measurableSet_Icc)
  have hlinv : ∀ p : EuclideanSpace ℝ (Fin 2), point2D (e p).1 (e p).2 = p := point2D_eta
  have hg_eq : g = G ∘ e := funext fun p ↦ (congrArg g (hlinv p)).symm
  have hint_prod : Integrable G
      ((volume.restrict (Set.Icc 0 Lx)).prod (volume.restrict (Set.Icc 0 Ly))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hmp_rest.integrable_comp_emb e.measurableEmbedding).mp (by rwa [← hg_eq])
  calc
    ∫ p in rectDomain Lx Ly, g p
      = ∫ p in rectDomain Lx Ly, G (e p) := by simp_rw [G, hlinv]
    _ = ∫ q in Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly, G q :=
          hmp_rest.integral_comp e.measurableEmbedding G
    _ = ∫ q, G q ∂((volume.restrict (Set.Icc 0 Lx)).prod (volume.restrict (Set.Icc 0 Ly))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    _ = ∫ x in Set.Icc 0 Lx, ∫ y in Set.Icc 0 Ly, G (x, y) := integral_prod G hint_prod
    _ = ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, g (point2D x y) := by
          rw [intervalIntegral.integral_of_le hLx, setIntegral_congr_set Ioc_ae_eq_Icc]
          refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
          rw [intervalIntegral.integral_of_le hLy, setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Continuous $L^2(\Omega)$ squared norm $\int_\Omega f(p)^2\,dp$ on
$\Omega = [0, L_x] \times [0, L_y]$. -/
noncomputable def rectL2NormSq (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ p in rectDomain Lx Ly, (f p) ^ 2

/-- Definitional unfolding of `rectL2NormSq`. -/
theorem rectL2NormSq_def (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    rectL2NormSq Lx Ly f = ∫ p in rectDomain Lx Ly, (f p) ^ 2 := by rfl

/-- Continuous $L^2(\Omega)$ norm $\sqrt{\int_\Omega f(p)^2\,dp}$ on
$\Omega = [0, L_x] \times [0, L_y]$. -/
noncomputable def rectL2Norm (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Real.sqrt (rectL2NormSq Lx Ly f)

/-- Definitional unfolding of `rectL2Norm`. -/
theorem rectL2Norm_def (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    rectL2Norm Lx Ly f = Real.sqrt (rectL2NormSq Lx Ly f) := by rfl

/-- Nonnegativity of `rectL2NormSq`. -/
theorem rectL2NormSq_nonneg (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ rectL2NormSq Lx Ly f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `rectL2Norm`. -/
theorem rectL2Norm_nonneg (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ rectL2Norm Lx Ly f :=
  Real.sqrt_nonneg _

/-- Squaring `rectL2Norm` recovers `rectL2NormSq`. -/
@[simp]
theorem sq_rectL2Norm (Lx Ly : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (rectL2Norm Lx Ly f) ^ 2 = rectL2NormSq Lx Ly f :=
  Real.sq_sqrt (rectL2NormSq_nonneg Lx Ly f)

/-- Scalar homogeneity of `rectL2NormSq`. -/
theorem rectL2NormSq_smul (Lx Ly c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    rectL2NormSq Lx Ly (fun p ↦ c * f p) = c ^ 2 * rectL2NormSq Lx Ly f := by
  simp_rw [rectL2NormSq, mul_pow, MeasureTheory.integral_const_mul]

/-- Scalar homogeneity of `rectL2Norm`. -/
theorem rectL2Norm_smul (Lx Ly c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    rectL2Norm Lx Ly (fun p ↦ c * f p) = |c| * rectL2Norm Lx Ly f := by
  rw [rectL2Norm, rectL2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, rectL2Norm]

/-- A function continuous on $\Omega = [0, L_x] \times [0, L_y]$ ($L_x, L_y > 0$) has zero
$L^2(\Omega)$ norm if and only if it vanishes identically on $\Omega$. -/
theorem rectL2Norm_eq_zero_iff_of_continuousOn {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousOn f (rectDomain Lx Ly)) :
    rectL2Norm Lx Ly f = 0 ↔ ∀ p ∈ rectDomain Lx Ly, f p = 0 := by
  rw [rectL2Norm, Real.sqrt_eq_zero (rectL2NormSq_nonneg Lx Ly f), rectL2NormSq]
  have hint : IntegrableOn (fun p ↦ (f p) ^ 2) (rectDomain Lx Ly) volume :=
    (hf.pow 2).integrableOn_compact (isCompact_rectDomain Lx Ly)
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  constructor
  · intro hae
    have hae_f : f =ᵐ[volume.restrict (rectDomain Lx Ly)] 0 := by
      filter_upwards [hae] with p hp
      exact sq_eq_zero_iff.mp hp
    have heq : EqOn f 0 (rectDomain Lx Ly) :=
      Measure.eqOn_of_ae_eq hae_f hf continuousOn_const
        (closure_interior_rectDomain hLx hLy).symm.subset
    exact fun p hp ↦ heq hp
  · intro hzero
    filter_upwards [ae_restrict_mem (measurableSet_rectDomain Lx Ly)] with p hp
    simp [hzero p hp]

/-! ### 2. Strong Dirichlet Poisson Problem and Laplacian Coordinate Formula -/

private lemma iteratedDeriv_two_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {p v : E} (hu : ContDiffAt ℝ 2 u p) (t₀ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ u (p + (t - t₀) • v)) t₀ =
      iteratedFDeriv ℝ 2 u p ![v, v] := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu.contDiffOn le_rfl (by simp)
  rcases Metric.mem_nhds_iff.mp hU_nhds with ⟨ε, hε, hball⟩
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : ℝ → E := fun t ↦ (p - t₀ • v) + L t
  have hg_eq : (fun t : ℝ ↦ u (p + (t - t₀) • v)) = u ∘ g := by
    ext t
    simp only [g, L, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
    congr 1
    rw [sub_smul]
    abel
  let V : Set E := (fun z ↦ (p - t₀ • v) + z) ⁻¹' Metric.ball p ε
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage (continuous_const.add continuous_id)
  have hpt : (p - t₀ • v) + L t₀ = p := by simp [L]
  have hLt₀_V : L t₀ ∈ V := by
    change (p - t₀ • v) + L t₀ ∈ Metric.ball p ε
    rw [hpt]
    exact Metric.mem_ball_self hε
  have hLV_open : IsOpen (L ⁻¹' V) := hV_open.preimage L.continuous
  let w : E → ℝ := fun z ↦ u ((p - t₀ • v) + z)
  have hw_cd : ContDiffOn ℝ 2 w V :=
    (hU_cd.mono hball).comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz ↦ hz
  have hit_eq : iteratedFDeriv ℝ 2 (w ∘ L) t₀ =
      iteratedFDerivWithin ℝ 2 (w ∘ L) (L ⁻¹' V) t₀ :=
    (iteratedFDerivWithin_of_isOpen 2 hLV_open hLt₀_V).symm
  have hit_w : iteratedFDerivWithin ℝ 2 w V (L t₀) = iteratedFDeriv ℝ 2 w (L t₀) :=
    iteratedFDerivWithin_of_isOpen 2 hV_open hLt₀_V
  change iteratedDeriv 2 (fun t : ℝ ↦ u (p + (t - t₀) • v)) t₀ = _
  rw [hg_eq, show u ∘ g = w ∘ L from rfl, iteratedDeriv_eq_iteratedFDeriv, hit_eq,
    L.iteratedFDerivWithin_comp_right hw_cd hV_open.uniqueDiffOn hLV_open.uniqueDiffOn hLt₀_V
      le_rfl,
    hit_w, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hw_shift : iteratedFDeriv ℝ 2 w (L t₀) = iteratedFDeriv ℝ 2 u p := by
    have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := u) 2 (p - t₀ • v) (L t₀)
    simpa [w, L] using h
  rw [hw_shift]
  congr 1
  ext j
  fin_cases j <;> simp [L]

/-- Coordinate formula for Mathlib's Fréchet `Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)`:
for any function $u$ that is $C^2$ at $p$, $(\Delta u)(p) = \partial_x^2 u(p) + \partial_y^2 u(p)$.
-/
theorem laplacian_eq_add_iteratedDeriv {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u p) :
    (Δ u) p =
      iteratedDeriv 2 (fun x ↦ u (point2D x (p 1))) (p 0) +
        iteratedDeriv 2 (fun y ↦ u (point2D (p 0) y)) (p 1) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp only [Fin.sum_univ_two]
  have hx_eq : (fun x : ℝ ↦ u (point2D x (p 1))) = fun x ↦ u (p + (x - p 0) • b 0) := by
    ext x; congr 1; ext i
    fin_cases i <;> simp [point2D, b, EuclideanSpace.basisFun_apply]
  have hy_eq : (fun y : ℝ ↦ u (point2D (p 0) y)) = fun y ↦ u (p + (y - p 1) • b 1) := by
    ext y; congr 1; ext i
    fin_cases i <;> simp [point2D, b, EuclideanSpace.basisFun_apply]
  rw [hx_eq, hy_eq, iteratedDeriv_two_line hu (p 0), iteratedDeriv_two_line hu (p 1)]

/-- Strong $C^2(\Omega)$ solution of the homogeneous Dirichlet Poisson boundary-value problem
$\Delta u = f$ in $\mathrm{int}(\Omega)$, $u = 0$ on $\partial \Omega$, where
$\Omega = [0, L_x] \times [0, L_y]$. -/
def IsDirichletPoissonSolution (Lx Ly : ℝ) (f u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (rectDomain Lx Ly) ∧
    (∀ p ∈ interior (rectDomain Lx Ly), (Δ u) p = f p) ∧
    (∀ p ∈ frontier (rectDomain Lx Ly), u p = 0)

/-- Definitional unfolding of `IsDirichletPoissonSolution`. -/
theorem isDirichletPoissonSolution_def (Lx Ly : ℝ) (f u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsDirichletPoissonSolution Lx Ly f u ↔
      ContDiffOn ℝ 2 u (rectDomain Lx Ly) ∧
        (∀ p ∈ interior (rectDomain Lx Ly), (Δ u) p = f p) ∧
        (∀ p ∈ frontier (rectDomain Lx Ly), u p = 0) := by rfl

/-- Strong $C^2(\Omega)$ solution of the positive-definite homogeneous Dirichlet Poisson problem
$-\Delta u = f$ in $\mathrm{int}(\Omega)$, $u = 0$ on $\partial \Omega$, where
$\Omega = [0, L_x] \times [0, L_y]$. -/
def IsNegDirichletPoissonSolution (Lx Ly : ℝ) (f u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (rectDomain Lx Ly) ∧
    (∀ p ∈ interior (rectDomain Lx Ly), -(Δ u) p = f p) ∧
    (∀ p ∈ frontier (rectDomain Lx Ly), u p = 0)

/-- Definitional unfolding of `IsNegDirichletPoissonSolution`. -/
theorem isNegDirichletPoissonSolution_def (Lx Ly : ℝ) (f u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsNegDirichletPoissonSolution Lx Ly f u ↔
      ContDiffOn ℝ 2 u (rectDomain Lx Ly) ∧
        (∀ p ∈ interior (rectDomain Lx Ly), -(Δ u) p = f p) ∧
        (∀ p ∈ frontier (rectDomain Lx Ly), u p = 0) := by rfl

/-- Negating $u$ interchanges $\Delta(-u) = f$ and $-\Delta u = f$ under homogeneous Dirichlet
boundary conditions. -/
theorem isDirichletPoissonSolution_neg_iff {Lx Ly : ℝ} {f u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsDirichletPoissonSolution Lx Ly f (-u) ↔ IsNegDirichletPoissonSolution Lx Ly f u := by
  have hcd : ContDiffOn ℝ 2 (-u) (rectDomain Lx Ly) ↔ ContDiffOn ℝ 2 u (rectDomain Lx Ly) :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  simp only [IsDirichletPoissonSolution, IsNegDirichletPoissonSolution, hcd, laplacian_neg,
    Pi.neg_apply, neg_eq_zero]

/-! ### 3. Dirichlet Sine Eigenfunctions, Eigenvalues, and Orthogonality -/

/-- Unshifted ($1$-indexed) product sine mode
$\phi_{k_x, k_y}(x, y) = \sin(k_x \pi x / L_x) \sin(k_y \pi y / L_y)$ on $\mathbb{R}^2$. -/
noncomputable def sineMode1 (Lx Ly : ℝ) (kx ky : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin ((kx : ℝ) * Real.pi * p 0 / Lx) * Real.sin ((ky : ℝ) * Real.pi * p 1 / Ly)

/-- Definitional unfolding of `sineMode1`. -/
theorem sineMode1_def (Lx Ly : ℝ) (kx ky : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    sineMode1 Lx Ly kx ky p =
      Real.sin ((kx : ℝ) * Real.pi * p 0 / Lx) * Real.sin ((ky : ℝ) * Real.pi * p 1 / Ly) := by
  rfl

/-- Zero-indexed Dirichlet product sine eigenmode
$\phi_{i, j}(x, y) = \sin(\pi (i + 1) x / L_x) \sin(\pi (j + 1) y / L_y)$. -/
noncomputable def sineMode (Lx Ly : ℝ) (i j : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * ((i : ℝ) + 1) * p 0 / Lx) * Real.sin (Real.pi * ((j : ℝ) + 1) * p 1 / Ly)

/-- Definitional unfolding of `sineMode`. -/
theorem sineMode_def (Lx Ly : ℝ) (i j : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    sineMode Lx Ly i j p =
      Real.sin (Real.pi * ((i : ℝ) + 1) * p 0 / Lx) *
        Real.sin (Real.pi * ((j : ℝ) + 1) * p 1 / Ly) := by
  rfl

/-- Exact index bridge between $0$-indexed `sineMode` and $1$-indexed `sineMode1`. -/
@[simp]
theorem sineMode_eq_sineMode1 (Lx Ly : ℝ) (i j : ℕ) :
    sineMode Lx Ly i j = sineMode1 Lx Ly (i + 1) (j + 1) := by
  ext p
  simp only [sineMode, sineMode1, Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring

/-- Horizontal Dirichlet eigenvalue $\lambda_x(i) = (\pi (i + 1) / L_x)^2$. -/
noncomputable def eigenvalueX (Lx : ℝ) (i : ℕ) : ℝ :=
  (Real.pi * ((i : ℝ) + 1) / Lx) ^ 2

/-- Definitional unfolding of `eigenvalueX`. -/
theorem eigenvalueX_def (Lx : ℝ) (i : ℕ) :
    eigenvalueX Lx i = (Real.pi * ((i : ℝ) + 1) / Lx) ^ 2 := by rfl

/-- Vertical Dirichlet eigenvalue $\lambda_y(j) = (\pi (j + 1) / L_y)^2$. -/
noncomputable def eigenvalueY (Ly : ℝ) (j : ℕ) : ℝ :=
  (Real.pi * ((j : ℝ) + 1) / Ly) ^ 2

/-- Definitional unfolding of `eigenvalueY`. -/
theorem eigenvalueY_def (Ly : ℝ) (j : ℕ) :
    eigenvalueY Ly j = (Real.pi * ((j : ℝ) + 1) / Ly) ^ 2 := by rfl

/-- Total 2D Dirichlet Laplacian eigenvalue $\lambda_{i, j} = \lambda_x(i) + \lambda_y(j)$. -/
noncomputable def eigenvalue2D (Lx Ly : ℝ) (i j : ℕ) : ℝ :=
  eigenvalueX Lx i + eigenvalueY Ly j

/-- Definitional unfolding of `eigenvalue2D`. -/
theorem eigenvalue2D_def (Lx Ly : ℝ) (i j : ℕ) :
    eigenvalue2D Lx Ly i j = eigenvalueX Lx i + eigenvalueY Ly j := by rfl

/-- Strict positivity of `eigenvalueX` whenever $L_x \ne 0$. -/
theorem eigenvalueX_pos {Lx : ℝ} (hLx : Lx ≠ 0) (i : ℕ) : 0 < eigenvalueX Lx i :=
  sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero (by positivity)) hLx)

/-- Strict positivity of `eigenvalueY` whenever $L_y \ne 0$. -/
theorem eigenvalueY_pos {Ly : ℝ} (hLy : Ly ≠ 0) (j : ℕ) : 0 < eigenvalueY Ly j :=
  sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero (by positivity)) hLy)

/-- Strict positivity of `eigenvalue2D` for $L_x > 0$ and $L_y > 0$. -/
theorem eigenvalue2D_pos {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (i j : ℕ) :
    0 < eigenvalue2D Lx Ly i j :=
  add_pos (eigenvalueX_pos hLx.ne' i) (eigenvalueY_pos hLy.ne' j)

/-- Nonvanishing of `eigenvalue2D` whenever $L_x \ne 0$ and $L_y \ne 0$. -/
theorem eigenvalue2D_ne_zero {Lx Ly : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0) (i j : ℕ) :
    eigenvalue2D Lx Ly i j ≠ 0 :=
  (add_pos (eigenvalueX_pos hLx i) (eigenvalueY_pos hLy j)).ne'

/-- Global $C^\infty$ smoothness of `sineMode1`. -/
theorem contDiff_sineMode1 {n : WithTop ℕ∞} (Lx Ly : ℝ) (kx ky : ℕ) :
    ContDiff ℝ n (sineMode1 Lx Ly kx ky) := by
  have hc0 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  unfold sineMode1
  fun_prop

/-- Continuity of `sineMode1`. -/
theorem continuous_sineMode1 (Lx Ly : ℝ) (kx ky : ℕ) :
    Continuous (sineMode1 Lx Ly kx ky) :=
  (contDiff_sineMode1 (n := 0) Lx Ly kx ky).continuous

/-- Global $C^\infty$ smoothness of `sineMode`. -/
theorem contDiff_sineMode {n : WithTop ℕ∞} (Lx Ly : ℝ) (i j : ℕ) :
    ContDiff ℝ n (sineMode Lx Ly i j) := by
  rw [sineMode_eq_sineMode1]
  exact contDiff_sineMode1 Lx Ly (i + 1) (j + 1)

/-- Continuity of `sineMode`. -/
theorem continuous_sineMode (Lx Ly : ℝ) (i j : ℕ) :
    Continuous (sineMode Lx Ly i j) :=
  (contDiff_sineMode (n := 0) Lx Ly i j).continuous

/-- Every `sineMode1` vanishes on `frontier (rectDomain Lx Ly)` for $L_x > 0$ and $L_y > 0$. -/
theorem sineMode1_eq_zero_of_mem_frontier {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (kx ky : ℕ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier (rectDomain Lx Ly)) :
    sineMode1 Lx Ly kx ky p = 0 := by
  rw [frontier_rectDomain Lx Ly] at hp
  rcases hp.2 with hx0 | hxL | hy0 | hyL
  · simp [sineMode1, hx0]
  · simp only [sineMode1, hxL, mul_div_cancel_right₀ _ hLx.ne', Real.sin_nat_mul_pi, zero_mul]
  · simp [sineMode1, hy0]
  · simp only [sineMode1, hyL, mul_div_cancel_right₀ _ hLy.ne', Real.sin_nat_mul_pi, mul_zero]

/-- Every Dirichlet eigenmode `sineMode` vanishes on `frontier (rectDomain Lx Ly)` for
$L_x > 0$ and $L_y > 0$. -/
theorem sineMode_eq_zero_of_mem_frontier {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (i j : ℕ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier (rectDomain Lx Ly)) :
    sineMode Lx Ly i j p = 0 := by
  rw [sineMode_eq_sineMode1]
  exact sineMode1_eq_zero_of_mem_frontier hLx hLy (i + 1) (j + 1) hp

private lemma hasDerivAt_sin_linear (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul ω).sin

private lemma hasDerivAt_cos_linear (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ω * Real.cos (ω * s)) (-ω ^ 2 * Real.sin (ω * t)) t := by
  convert (((hasDerivAt_id' t).const_mul ω).cos).const_mul ω using 1
  ring

private lemma iteratedDeriv_two_sin_linear (ω c t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.sin (ω * s) * c) t = -ω ^ 2 * Real.sin (ω * t) * c := by
  have hd1 : deriv (fun s : ℝ ↦ Real.sin (ω * s) * c) = fun s ↦ (ω * Real.cos (ω * s)) * c :=
    funext fun s ↦ ((hasDerivAt_sin_linear ω s).mul_const c).deriv
  have hd2 : deriv (fun s : ℝ ↦ (ω * Real.cos (ω * s)) * c) t =
      (-ω ^ 2 * Real.sin (ω * t)) * c :=
    ((hasDerivAt_cos_linear ω t).mul_const c).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]

/-- Exact global Laplacian eigenfunction equation for `sineMode`:
$(\Delta \phi_{i,j})(p) = -\lambda_{i,j} \phi_{i,j}(p)$ for all $p \in \mathbb{R}^2$. -/
theorem laplacian_sineMode (Lx Ly : ℝ) (i j : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (Δ (sineMode Lx Ly i j)) p = -eigenvalue2D Lx Ly i j * sineMode Lx Ly i j p := by
  rw [laplacian_eq_add_iteratedDeriv (contDiff_sineMode Lx Ly i j).contDiffAt]
  let ωx : ℝ := Real.pi * ((i : ℝ) + 1) / Lx
  let ωy : ℝ := Real.pi * ((j : ℝ) + 1) / Ly
  have hx_fn : (fun x : ℝ ↦ sineMode Lx Ly i j (point2D x (p 1))) =
      fun x ↦ Real.sin (ωx * x) * Real.sin (ωy * p 1) := by
    ext x
    simp only [sineMode, point2D_zero, point2D_one, ωx, ωy]
    congr 2 <;> ring
  have hy_fn : (fun y : ℝ ↦ sineMode Lx Ly i j (point2D (p 0) y)) =
      fun y ↦ Real.sin (ωy * y) * Real.sin (ωx * p 0) := by
    ext y
    simp only [sineMode, point2D_zero, point2D_one, ωx, ωy]
    rw [mul_comm]
    congr 2 <;> ring
  rw [hx_fn, hy_fn, iteratedDeriv_two_sin_linear, iteratedDeriv_two_sin_linear]
  simp only [eigenvalue2D, eigenvalueX, eigenvalueY, sineMode, ωx, ωy]
  have h1 : Real.pi * ((i : ℝ) + 1) / Lx * p 0 = Real.pi * ((i : ℝ) + 1) * p 0 / Lx := by ring
  have h2 : Real.pi * ((j : ℝ) + 1) / Ly * p 1 = Real.pi * ((j : ℝ) + 1) * p 1 / Ly := by ring
  rw [h1, h2]
  ring

private lemma intervalIntegral_sin_mode_mul {L : ℝ} (hL : 0 < L) (k k' : ℕ) :
    ∫ t in (0 : ℝ)..L,
        Real.sin ((k : ℝ) * Real.pi * t / L) * Real.sin ((k' : ℝ) * Real.pi * t / L) =
      if k ≠ 0 ∧ k = k' then L / 2 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos k' with rfl | hk'
  · simp [hk.ne']
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
  have hrew : (fun t : ℝ ↦
      Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * t / L) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * t / L)) =
      fun t ↦ g ((Real.pi / L) * t) := by
    ext t
    simp only [g, Nat.cast_add, Nat.cast_one]
    congr 2 <;> ring
  have hg_int : ∫ θ in (0 : ℝ)..Real.pi, g θ = if m = n then Real.pi / 2 else 0 :=
    TauCeti.integral_sin_succ_mul_sin_succ m n
  rw [hrew, intervalIntegral.integral_comp_mul_left g (div_ne_zero Real.pi_ne_zero hL.ne'),
    mul_zero, div_mul_cancel₀ _ hL.ne', smul_eq_mul, hg_int]
  by_cases hmn : m = n
  · subst hmn
    simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, and_self, ↓reduceIte]
    field_simp [Real.pi_ne_zero, hL.ne']
  · have hne : ¬(m + 1 ≠ 0 ∧ m + 1 = n + 1) := by omega
    rw [ite_eq_right hmn, ite_eq_right hne, mul_zero]

/-- Exact $L^2(\Omega)$ inner product of $1$-indexed sine modes `sineMode1` on
$\Omega = [0, L_x] \times [0, L_y]$. -/
theorem setIntegral_sineMode1_mul_sineMode1 {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (kx ky kx' ky' : ℕ) :
    ∫ p in rectDomain Lx Ly, sineMode1 Lx Ly kx ky p * sineMode1 Lx Ly kx' ky' p =
      if kx ≠ 0 ∧ ky ≠ 0 ∧ kx = kx' ∧ ky = ky' then Lx * Ly / 4 else 0 := by
  have hint : IntegrableOn (fun p ↦ sineMode1 Lx Ly kx ky p * sineMode1 Lx Ly kx' ky' p)
      (rectDomain Lx Ly) volume :=
    ((continuous_sineMode1 Lx Ly kx ky).mul
      (continuous_sineMode1 Lx Ly kx' ky')).continuousOn.integrableOn_compact
        (isCompact_rectDomain Lx Ly)
  rw [setIntegral_rectDomain_eq_intervalIntegral hLx.le hLy.le hint]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..Ly,
        sineMode1 Lx Ly kx ky (point2D x y) * sineMode1 Lx Ly kx' ky' (point2D x y)) =
        (Real.sin ((kx : ℝ) * Real.pi * x / Lx) * Real.sin ((kx' : ℝ) * Real.pi * x / Lx)) *
          ∫ y in (0 : ℝ)..Ly,
            Real.sin ((ky : ℝ) * Real.pi * y / Ly) * Real.sin ((ky' : ℝ) * Real.pi * y / Ly) := by
    intro x
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [sineMode1, point2D_zero, point2D_one]
    ring
  simp_rw [hinner, intervalIntegral.integral_mul_const, intervalIntegral_sin_mode_mul hLx,
    intervalIntegral_sin_mode_mul hLy]
  by_cases hkx : kx ≠ 0 ∧ kx = kx'
  · by_cases hky : ky ≠ 0 ∧ ky = ky'
    · have hall : kx ≠ 0 ∧ ky ≠ 0 ∧ kx = kx' ∧ ky = ky' := ⟨hkx.1, hky.1, hkx.2, hky.2⟩
      rw [ite_eq_left hkx, ite_eq_left hky, ite_eq_left hall]
      ring
    · have hall : ¬(kx ≠ 0 ∧ ky ≠ 0 ∧ kx = kx' ∧ ky = ky') := fun h ↦ hky ⟨h.2.1, h.2.2.2⟩
      rw [ite_eq_left hkx, ite_eq_right hky, ite_eq_right hall, mul_zero]
  · have hall : ¬(kx ≠ 0 ∧ ky ≠ 0 ∧ kx = kx' ∧ ky = ky') := fun h ↦ hkx ⟨h.1, h.2.2.1⟩
    rw [ite_eq_right hkx, ite_eq_right hall, zero_mul]

/-- Exact $L^2(\Omega)$ orthogonality of Dirichlet eigenmodes `sineMode` on
$\Omega = [0, L_x] \times [0, L_y]$ ($L_x, L_y > 0$). -/
theorem setIntegral_sineMode_mul_sineMode {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (i j i' j' : ℕ) :
    ∫ p in rectDomain Lx Ly, sineMode Lx Ly i j p * sineMode Lx Ly i' j' p =
      if i = i' ∧ j = j' then Lx * Ly / 4 else 0 := by
  simp only [sineMode_eq_sineMode1, setIntegral_sineMode1_mul_sineMode1 hLx hLy]
  exact if_congr (by omega) rfl rfl

/-- Exact squared $L^2(\Omega)$ norm of each Dirichlet eigenmode `sineMode`:
$\|\phi_{i, j}\|_{L^2(\Omega)}^2 = L_x L_y / 4$. -/
theorem rectL2NormSq_sineMode {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (i j : ℕ) :
    rectL2NormSq Lx Ly (sineMode Lx Ly i j) = Lx * Ly / 4 := by
  simpa [rectL2NormSq, sq] using setIntegral_sineMode_mul_sineMode hLx hLy i j i j

/-- Exact $L^2(\Omega)$ norm of each Dirichlet eigenmode `sineMode`:
$\|\phi_{i, j}\|_{L^2(\Omega)} = \sqrt{L_x L_y} / 2$. -/
theorem rectL2Norm_sineMode {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (i j : ℕ) :
    rectL2Norm Lx Ly (sineMode Lx Ly i j) = Real.sqrt (Lx * Ly) / 2 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [rectL2Norm, rectL2NormSq_sineMode hLx hLy, Real.sqrt_div (mul_pos hLx hLy).le, hsqrt4]

/-! ### 4. Canonical Bridges to PaperLib PDE Carriers -/

/-- The topological interior of `rectDomain Lx Ly` coincides with the open coordinate box
`TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) ![Lx, Ly]`. -/
theorem interior_rectDomain_eq_coe_openBox (Lx Ly : ℝ) :
    interior (rectDomain Lx Ly) =
      (TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) ![Lx, Ly] :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [interior_rectDomain, TauCeti.PDE.coe_openBox]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- For $L_x, L_y > 0$, `rectDomain Lx Ly` equals the topological closure of
`TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) ![Lx, Ly]`. -/
theorem rectDomain_eq_closure_openBox {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) :
    rectDomain Lx Ly =
      closure (TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) ![Lx, Ly] :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← interior_rectDomain_eq_coe_openBox, closure_interior_rectDomain hLx hLy]

/-- The topological interior of `rectDomain 1 1` coincides with `TauCeti.PDE.unitSquareDomain`. -/
theorem interior_rectDomain_one_one_eq_unitSquareDomain :
    interior (rectDomain 1 1) =
      (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) = ![1, 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [interior_rectDomain_eq_coe_openBox 1 1, TauCeti.PDE.unitSquareDomain_def, h1]

/-- `rectDomain 1 1` equals the topological closure of `TauCeti.PDE.unitSquareDomain`. -/
theorem rectDomain_one_one_eq_closure_unitSquareDomain :
    rectDomain 1 1 =
      closure (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← interior_rectDomain_one_one_eq_unitSquareDomain,
    closure_interior_rectDomain zero_lt_one zero_lt_one]

/-- Each $0$-indexed 2D Dirichlet sine mode `sineMode Lx Ly i j` coincides with the product
coordinate box sine mode
`TauCeti.PDE.boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) ![Lx, Ly] ![i + 1, j + 1]`. -/
theorem sineMode_eq_boxSineMode {Lx Ly : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0) (i j : ℕ) :
    sineMode Lx Ly i j =
      TauCeti.PDE.boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) ![Lx, Ly] ![i + 1, j + 1] := by
  ext p
  simp only [sineMode, TauCeti.PDE.boxSineMode_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, Nat.cast_add, Nat.cast_one]
  congr 2 <;> field_simp [hLx, hLy]

end Papers.arxiv_2506_07743
