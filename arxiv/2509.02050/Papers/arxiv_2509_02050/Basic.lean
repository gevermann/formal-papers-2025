/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugur G. Abdulla, Jose H. Rodrigues, "Cancer
   Detection via Electrical Impedance Tomography and Optimal Control of Elliptic PDEs",
   arXiv:2509.02050, https://arxiv.org/abs/2509.02050. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.MeasureTheory.Function.Lp.BilinearMap

import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# Complete Electrode Model Domain, Variational Form, and Uniform Coercivity

Formalizes the complete electrode model (CEM) domain geometry, boundary trace and surface
integral functionals, elliptic Robin variational bilinear form, and uniform Lax–Milgram
coercivity from Section 1 and Section 2.1 of `arXiv:2509.02050`
(`main.tex`).

## Main declarations

* `Papers.arxiv_2509_02050.ElectrodeDomain`: bounded preconnected Lipschitz domain `Q ⊂ ℝⁿ` with
  `m ≥ 1` measurable pairwise-disjoint boundary electrodes `E_l ⊆ ∂Q` of positive surface measure
  and positive contact impedances `Z_l > 0`.
* `Papers.arxiv_2509_02050.elecTraceL`, `Papers.arxiv_2509_02050.elecIntegralL`: boundary
  trace and electrode surface integral functionals on `W^{1,2}(Q)`.
* `Papers.arxiv_2509_02050.cemGradFormCLM`, `Papers.arxiv_2509_02050.elecRobinFormL`,
  `Papers.arxiv_2509_02050.cemBilinForm`: continuous trilinear conductivity-gradient form,
  electrode Robin boundary form, and combined symmetric CEM bilinear form `B_σ` on `W^{1,2}(Q)`.
* `Papers.arxiv_2509_02050.cemCoercivityConst`,
  `Papers.arxiv_2509_02050.isCoercive_cemBilinForm`: uniform coercivity constant and
  Lax–Milgram coercivity of `cemBilinForm` via Peetre's compact-error estimate for all
  `σ ∈ L^∞(Q)` satisfying `σ ≥ μ > 0` a.e.

## Source correspondence

* `main.tex` lines 77–88, 95, 110–115, 128; line 87 (`\eqref{bc_3}`)
  omits `σ(x)` inside the boundary flux integral (documented in `README.md` Formalization Notes
  and `Errata.lean`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2509_02050

/-! ### 1. Complete Electrode Model Domain and Surface Integrals -/

/-- A Complete Electrode Model (CEM) domain in `ℝⁿ` (`n > 0`): a bounded, preconnected Lipschitz
open set `Q ⊆ ℝⁿ` equipped with `m > 0` measurable, pairwise-disjoint boundary electrodes
`E_l ⊆ ∂Q` of strictly positive `(n - 1)`-dimensional Euclidean surface measure and positive
contact impedances `Z_l > 0`. -/
@[ext]
structure ElectrodeDomain (n m : ℕ) where
  /-- Ambient open domain `Q ⊂ ℝⁿ`. -/
  domain : Opens (EuclideanSpace ℝ (Fin n))
  /-- Ambient Euclidean dimension positivity `0 < n`. -/
  dim_pos : 0 < n
  /-- Positive number of electrodes `0 < m`. -/
  elec_pos : 0 < m
  /-- Bounded Lipschitz regularity of `Q`. -/
  isBoundedLipschitz : IsBoundedLipschitzDomain (domain : Set (EuclideanSpace ℝ (Fin n)))
  /-- Connectedness (preconnectedness) of `Q`. -/
  isPreconnected : IsPreconnected (domain : Set (EuclideanSpace ℝ (Fin n)))
  /-- Electrode boundary subsets `E_l ⊆ ∂Q`. -/
  electrodes : Fin m → Set (EuclideanSpace ℝ (Fin n))
  /-- Measurability of each electrode subset. -/
  measurableSet_electrodes : ∀ l : Fin m, MeasurableSet (electrodes l)
  /-- Each electrode lies on the boundary `∂Q`. -/
  electrodes_subset_frontier :
    ∀ l : Fin m, electrodes l ⊆ frontier (domain : Set (EuclideanSpace ℝ (Fin n)))
  /-- Physical electrodes are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (electrodes i) (electrodes j)
  /-- Each electrode carries strictly positive surface measure. -/
  surfaceMeasure_pos :
    ∀ l : Fin m, 0 < euclideanSurfaceMeasure (domain : Set (EuclideanSpace ℝ (Fin n)))
      (electrodes l)
  /-- Electrode contact impedances `Z_l`. -/
  impedances : Fin m → ℝ
  /-- Strict positivity of every contact impedance `Z_l > 0`. -/
  impedances_pos : ∀ l : Fin m, 0 < impedances l

/-- `Fin m` is nonempty for any `ElectrodeDomain n m`. -/
theorem ElectrodeDomain.nonempty_fin {n m : ℕ} (D : ElectrodeDomain n m) : Nonempty (Fin m) :=
  ⟨⟨0, D.elec_pos⟩⟩

section DomainAPI

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- The domain `D.domain` is metrically bounded in `ℝⁿ`. -/
theorem ElectrodeDomain.isBounded :
    Bornology.IsBounded (D.domain : Set (EuclideanSpace ℝ (Fin n))) :=
  PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain D.isBoundedLipschitz

/-- The ambient domain `D.domain` has finite Lebesgue volume. -/
theorem ElectrodeDomain.measure_lt_top :
    volume (D.domain : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
  D.isBounded.measure_lt_top

/-- Restricted Lebesgue volume on `D.domain` is a finite measure. -/
theorem ElectrodeDomain.isFiniteMeasure_volume :
    IsFiniteMeasure (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
  PaperLib.Analysis.Sobolev.isFiniteMeasure_restrict_of_isBounded D.isBounded

/-- The frontier Euclidean surface measure of `D.domain` is a finite measure. -/
theorem ElectrodeDomain.isFiniteMeasure_surface :
    IsFiniteMeasure (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
  isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain D.isBoundedLipschitz

/-- Every electrode `D.electrodes l` has finite positive surface measure. -/
theorem ElectrodeDomain.surfaceMeasure_electrodes_lt_top (l : Fin m) :
    euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n))) (D.electrodes l) < ⊤ := by
  have := D.isFiniteMeasure_surface
  exact MeasureTheory.measure_lt_top _ _

/-- The real surface measure `|E_l|` of each electrode is strictly positive. -/
theorem ElectrodeDomain.surfaceMeasure_electrodes_toReal_pos (l : Fin m) :
    0 < (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
      (D.electrodes l)).toReal :=
  ENNReal.toReal_pos (D.surfaceMeasure_pos l).ne' (D.surfaceMeasure_electrodes_lt_top l).ne

/-- Since `0 < m` and the first electrode has positive surface measure inside `∂Q`, `D.domain`
is nonempty. -/
theorem ElectrodeDomain.nonempty :
    (D.domain : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hfr : frontier (D.domain : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
    rw [hempty, frontier_empty]
  let l0 : Fin m := ⟨0, D.elec_pos⟩
  have hsub : D.electrodes l0 = ∅ :=
    Set.subset_empty_iff.mp (hfr ▸ D.electrodes_subset_frontier l0)
  have hpos := D.surfaceMeasure_pos l0
  rw [hsub, measure_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Positive Lebesgue volume of `D.domain`. -/
theorem ElectrodeDomain.measure_pos :
    0 < volume (D.domain : Set (EuclideanSpace ℝ (Fin n))) :=
  D.domain.isOpen.measure_pos volume D.nonempty

/-- Canonical constant function `c` in `W^{1,2}(D.domain)`. -/
def ElectrodeDomain.constW1p (c : ℝ) : W1p volume D.domain 2 :=
  TauCeti.PDE.constW1p D.measure_lt_top c

/-- Definitional unfolding of `ElectrodeDomain.constW1p`. -/
theorem ElectrodeDomain.constW1p_def (c : ℝ) :
    D.constW1p c = TauCeti.PDE.constW1p D.measure_lt_top c := by rfl

/-- Boundary trace operator on electrode `l` (`W^{1,2}(Q) →L[ℝ] L²(E_l, σ_∂)`). -/
def elecTraceL (l : Fin m) :
    W1p volume D.domain 2 →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
        (D.electrodes l)) :=
  partialBoundaryTraceL D.dim_pos D.isBoundedLipschitz (D.electrodes l)

/-- Definitional unfolding of `elecTraceL`. -/
theorem elecTraceL_def (l : Fin m) :
    elecTraceL D l = partialBoundaryTraceL D.dim_pos D.isBoundedLipschitz (D.electrodes l) := by
  rfl

/-- Boundary integral functional `u ↦ ∫_{E_l} (γ u) ds` on `W^{1,2}(Q)`. -/
def elecIntegralL (l : Fin m) : W1p volume D.domain 2 →L[ℝ] ℝ :=
  boundaryIntegralL D.dim_pos D.isBoundedLipschitz (D.electrodes l)

/-- Definitional unfolding of `elecIntegralL`. -/
theorem elecIntegralL_def (l : Fin m) :
    elecIntegralL D l = boundaryIntegralL D.dim_pos D.isBoundedLipschitz (D.electrodes l) := by
  rfl

/-- Integral evaluation of `elecIntegralL D l`. -/
@[simp, grind =]
theorem elecIntegralL_apply (l : Fin m) (u : W1p volume D.domain 2) :
    elecIntegralL D l u =
      ∫ s, (elecTraceL D l u : EuclideanSpace ℝ (Fin n) → ℝ) s
        ∂((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
          (D.electrodes l)) :=
  boundaryIntegralL_apply D.dim_pos D.isBoundedLipschitz (D.electrodes l) u

/-- Evaluating `elecIntegralL D l` on a constant Sobolev function `D.constW1p c` yields
`|E_l| * c`. -/
@[grind =]
theorem elecIntegralL_constW1p (l : Fin m) (c : ℝ) :
    elecIntegralL D l (D.constW1p c) =
      (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))
        (D.electrodes l)).toReal * c :=
  boundaryIntegralL_constW1p D.dim_pos D.isBoundedLipschitz (D.electrodes l) D.measure_lt_top c

/-- Almost everywhere with respect to `σ_∂ ⌞ E_l`, `elecTraceL D l (D.constW1p c)` equals `c`. -/
theorem elecTraceL_constW1p_ae (l : Fin m) (c : ℝ) :
    (elecTraceL D l (D.constW1p c) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
        (D.electrodes l)] fun _ ↦ c :=
  (partialBoundaryTraceL_ae_eq D.dim_pos D.isBoundedLipschitz (D.electrodes l)
    (D.constW1p c)).trans
    (ae_restrict_of_ae (frontierTraceEuclidL_constW1p_ae D.dim_pos D.isBoundedLipschitz
      D.measure_lt_top c))

end DomainAPI

/-! ### 2. Conductivity-Weighted Gradient Form, Robin Boundary Form, and Coercivity -/

section BilinearForms

variable {n m : ℕ} (D : ElectrodeDomain n m)

private def smulLpGradL
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u : W1p volume D.domain 2) :
    Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).holderL
    (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ⊤ 2 2 σ (W1p.gradient u)

private lemma smulLpGradL_ae
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u : W1p volume D.domain 2) :
    (smulLpGradL D σ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ σ x • W1p.gradient u x := by
  simpa only [smulLpGradL, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.lsmul_apply] using
    (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).coeFn_holder (r := 2) σ
      (W1p.gradient u)

private lemma norm_smulLpGradL_le
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u : W1p volume D.domain 2) :
    ‖smulLpGradL D σ u‖ ≤ ‖σ‖ * ‖W1p.gradient u‖ := by
  have h1 : ‖smulLpGradL D σ u‖ ≤
      ‖(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
        ‖σ‖ * ‖W1p.gradient u‖ := by
    simpa only [smulLpGradL, ContinuousLinearMap.holderL_apply_apply] using
      ContinuousLinearMap.norm_holder_apply_apply_le
        (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))) (r := 2) σ
        (W1p.gradient u)
  refine h1.trans ?_
  have h2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg σ)) (norm_nonneg (W1p.gradient u))
  simpa only [one_mul] using h3

/-- Cached seminormed additive group instance for `W^{1,2}(D.domain)`. -/
noncomputable local instance instSeminormedAddCommGroupW1pCEM :
    SeminormedAddCommGroup (W1p volume D.domain 2) := inferInstance

/-- Cached normed space instance for `W^{1,2}(D.domain)`. -/
noncomputable local instance instNormedSpaceW1pCEM :
    NormedSpace ℝ (W1p volume D.domain 2) := inferInstance

/-- Cached seminormed additive group instance for the dual of `W^{1,2}(D.domain)`. -/
noncomputable local instance instSeminormedAddCommGroupW1pDualCEM :
    SeminormedAddCommGroup (W1p volume D.domain 2 →L[ℝ] ℝ) := inferInstance

/-- Cached normed space instance for the dual of `W^{1,2}(D.domain)`. -/
noncomputable local instance instNormedSpaceW1pDualCEM :
    NormedSpace ℝ (W1p volume D.domain 2 →L[ℝ] ℝ) := inferInstance

/-- Cached seminormed additive group instance for gradient maps `W^{1,2} →L L²`. -/
noncomputable local instance instSeminormedAddCommGroupW1pGradCEM :
    SeminormedAddCommGroup
      (W1p volume D.domain 2 →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :=
  inferInstance

/-- Cached normed space instance for gradient maps `W^{1,2} →L L²`. -/
noncomputable local instance instNormedSpaceW1pGradCEM :
    NormedSpace ℝ
      (W1p volume D.domain 2 →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :=
  inferInstance

/-- Cached seminormed additive group instance for bilinear forms on `W^{1,2}(D.domain)`. -/
noncomputable local instance instSeminormedAddCommGroupW1pBilinCEM :
    SeminormedAddCommGroup
      (W1p volume D.domain 2 →L[ℝ] W1p volume D.domain 2 →L[ℝ] ℝ) :=
  inferInstance

/-- Cached normed space instance for bilinear forms on `W^{1,2}(D.domain)`. -/
noncomputable local instance instNormedSpaceW1pBilinCEM :
    NormedSpace ℝ (W1p volume D.domain 2 →L[ℝ] W1p volume D.domain 2 →L[ℝ] ℝ) :=
  inferInstance

/-- Cached seminormed additive group instance for `L² →L (W^{1,2})*`. -/
noncomputable local instance instSeminormedAddCommGroupGradDualCEM :
    SeminormedAddCommGroup
      (Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
        W1p volume D.domain 2 →L[ℝ] ℝ) :=
  inferInstance

/-- Cached normed space instance for `L² →L (W^{1,2})*`. -/
noncomputable local instance instNormedSpaceGradDualCEM :
    NormedSpace ℝ
      (Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
        W1p volume D.domain 2 →L[ℝ] ℝ) :=
  inferInstance

/-- Continuous trilinear conductivity-gradient form
`σ, u, v ↦ ∫_Q σ(x) ⟪∇u(x), ∇v(x)⟫ dx` on `L^∞(Q) × W^{1,2}(Q) × W^{1,2}(Q)`. -/
def cemGradFormCLM :
    Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      W1p volume D.domain 2 →L[ℝ] W1p volume D.domain 2 →L[ℝ] ℝ :=
  let μ := volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))
  let B := Lp (EuclideanSpace ℝ (Fin n)) 2 μ
  let W := W1p volume D.domain 2
  let gL : W →L[ℝ] B := W1p.gradientL (mu := volume) (Omega := D.domain) (p := 2)
  let innerG : B →L[ℝ] W →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ W B ℝ).flip gL).comp (innerSL ℝ)
  let liftS : (B →L[ℝ] B) →L[ℝ] (W →L[ℝ] W →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ W B (W →L[ℝ] ℝ)).flip gL).comp
      ((ContinuousLinearMap.compL ℝ B B (W →L[ℝ] ℝ)) innerG)
  liftS.comp
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).holderL μ ⊤ 2 2)

/-- Definitional unfolding of `cemGradFormCLM`. -/
theorem cemGradFormCLM_def :
    cemGradFormCLM D =
      let μ := volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))
      let B := Lp (EuclideanSpace ℝ (Fin n)) 2 μ
      let W := W1p volume D.domain 2
      let gL : W →L[ℝ] B := W1p.gradientL (mu := volume) (Omega := D.domain) (p := 2)
      let innerG : B →L[ℝ] W →L[ℝ] ℝ :=
        ((ContinuousLinearMap.compL ℝ W B ℝ).flip gL).comp (innerSL ℝ)
      let liftS : (B →L[ℝ] B) →L[ℝ] (W →L[ℝ] W →L[ℝ] ℝ) :=
        ((ContinuousLinearMap.compL ℝ W B (W →L[ℝ] ℝ)).flip gL).comp
          ((ContinuousLinearMap.compL ℝ B B (W →L[ℝ] ℝ)) innerG)
      liftS.comp
        ((ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).holderL μ ⊤ 2 2) := by
  rfl

private theorem cemGradFormCLM_apply_inner
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    cemGradFormCLM D σ u v = ⟪smulLpGradL D σ u, W1p.gradient v⟫_ℝ := by
  simp only [cemGradFormCLM_def, smulLpGradL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
    W1p.gradientL_apply]

attribute [irreducible] cemGradFormCLM

/-- Integral evaluation of `cemGradFormCLM`. -/
@[simp, grind =]
theorem cemGradFormCLM_apply
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    cemGradFormCLM D σ u v =
      ∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
        σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [cemGradFormCLM_apply_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [smulLpGradL_ae D σ u] with x hx
  rw [hx, real_inner_comm, real_inner_smul_right, real_inner_comm]

/-- Symmetry of `cemGradFormCLM` in `(u, v)`. -/
theorem cemGradFormCLM_symm
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    cemGradFormCLM D σ u v = cemGradFormCLM D σ v u := by
  rw [cemGradFormCLM_apply, cemGradFormCLM_apply]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_comm]

/-- Explicit `L^∞`–`L²` Hölder continuity bound for `cemGradFormCLM`. -/
theorem abs_cemGradFormCLM_le
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    |cemGradFormCLM D σ u v| ≤ ‖σ‖ * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
  rw [cemGradFormCLM_apply_inner]
  calc |⟪smulLpGradL D σ u, W1p.gradient v⟫_ℝ|
      ≤ ‖smulLpGradL D σ u‖ * ‖W1p.gradient v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖σ‖ * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ :=
        mul_le_mul_of_nonneg_right (norm_smulLpGradL_le D σ u) (norm_nonneg _)

/-- Operator-norm bound `‖cemGradFormCLM D σ‖ ≤ ‖σ‖`. -/
theorem norm_cemGradFormCLM_le
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖cemGradFormCLM D σ‖ ≤ ‖σ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg σ) fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg σ) (norm_nonneg u)) fun v ↦ ?_
  rw [Real.norm_eq_abs]
  exact (abs_cemGradFormCLM_le D σ u v).trans (by
    gcongr
    · exact W1p.norm_gradient_le u
    · exact W1p.norm_gradient_le v)

/-- Vanishing of `cemGradFormCLM` against a constant Sobolev function on the right. -/
@[grind =]
theorem cemGradFormCLM_constW1p_right
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u : W1p volume D.domain 2) (c : ℝ) :
    cemGradFormCLM D σ u (D.constW1p c) = 0 := by
  have hc : W1p.gradient (D.constW1p c) = 0 := by
    rw [ElectrodeDomain.constW1p_def, gradient_constW1p]
  rw [cemGradFormCLM_apply_inner, hc, inner_zero_right]

/-- Vanishing of `cemGradFormCLM` against a constant Sobolev function on the left. -/
@[grind =]
theorem cemGradFormCLM_constW1p_left
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (c : ℝ) (v : W1p volume D.domain 2) :
    cemGradFormCLM D σ (D.constW1p c) v = 0 := by
  rw [cemGradFormCLM_symm, cemGradFormCLM_constW1p_right]

/-- Electrode Robin boundary bilinear form `u, v ↦ ∑ l, Z_l⁻¹ * ∫_{E_l} (γ u)(γ v) ds`. -/
def elecRobinFormL : W1p volume D.domain 2 →L[ℝ] W1p volume D.domain 2 →L[ℝ] ℝ :=
  ∑ l : Fin m, (D.impedances l)⁻¹ • ((innerSL ℝ).bilinearComp (elecTraceL D l) (elecTraceL D l))

/-- Definitional unfolding of `elecRobinFormL`. -/
theorem elecRobinFormL_def :
    elecRobinFormL D =
      ∑ l : Fin m, (D.impedances l)⁻¹ •
        ((innerSL ℝ).bilinearComp (elecTraceL D l) (elecTraceL D l)) := by rfl

/-- Integral evaluation of `elecRobinFormL`. -/
@[simp, grind =]
theorem elecRobinFormL_apply (u v : W1p volume D.domain 2) :
    elecRobinFormL D u v =
      ∑ l : Fin m, (D.impedances l)⁻¹ *
        ∫ s, (elecTraceL D l u : EuclideanSpace ℝ (Fin n) → ℝ) s *
            (elecTraceL D l v : EuclideanSpace ℝ (Fin n) → ℝ) s
          ∂((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
            (D.electrodes l)) := by
  rw [elecRobinFormL_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
  rw [L2.inner_def]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring

/-- Diagonal evaluation of `elecRobinFormL`. -/
theorem elecRobinFormL_self (u : W1p volume D.domain 2) :
    elecRobinFormL D u u = ∑ l : Fin m, (D.impedances l)⁻¹ * ‖elecTraceL D l u‖ ^ 2 := by
  rw [elecRobinFormL_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    smul_eq_mul]

attribute [irreducible] elecRobinFormL

/-- Symmetry of `elecRobinFormL`. -/
theorem elecRobinFormL_symm (u v : W1p volume D.domain 2) :
    elecRobinFormL D u v = elecRobinFormL D v u := by
  rw [elecRobinFormL_apply, elecRobinFormL_apply]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ <| integral_congr_ae <|
    Eventually.of_forall fun _ ↦ mul_comm _ _

/-- Nonnegativity of `elecRobinFormL` on the diagonal. -/
theorem elecRobinFormL_self_nonneg (u : W1p volume D.domain 2) : 0 ≤ elecRobinFormL D u u := by
  rw [elecRobinFormL_self]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (inv_nonneg.mpr (D.impedances_pos l).le)
    (sq_nonneg _)

/-- Pairing `elecRobinFormL` with constant `1` yields `∑ l, Z_l⁻¹ * ∫_{E_l} (γ u) ds`. -/
theorem elecRobinFormL_constW1p_one_right (u : W1p volume D.domain 2) :
    elecRobinFormL D u (D.constW1p 1) = ∑ l : Fin m, (D.impedances l)⁻¹ * elecIntegralL D l u := by
  rw [elecRobinFormL_apply]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
  rw [elecIntegralL_apply]
  refine integral_congr_ae ?_
  filter_upwards [elecTraceL_constW1p_ae D l 1] with s hs
  rw [hs, mul_one]

private theorem cemGradFormCLM_sub_apply
    (σ₁ σ₂ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    cemGradFormCLM D (σ₁ - σ₂) u v = cemGradFormCLM D σ₁ u v - cemGradFormCLM D σ₂ u v :=
  congrArg (fun f : W1p volume D.domain 2 →L[ℝ] W1p volume D.domain 2 →L[ℝ] ℝ ↦ f u v)
    ((cemGradFormCLM D).map_sub σ₁ σ₂)

/-- Combined CEM elliptic Robin bilinear form
`B_σ[u, v] = ∫_Q σ ⟨∇u, ∇v⟩ dx + ∑ l, Z_l⁻¹ ∫_{E_l} (γ u)(γ v) ds`. -/
def cemBilinForm (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    W1p volume D.domain 2 →L[ℝ] W1p volume D.domain 2 →L[ℝ] ℝ :=
  cemGradFormCLM D σ + elecRobinFormL D

/-- Definitional unfolding of `cemBilinForm`. -/
theorem cemBilinForm_def
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    cemBilinForm D σ = cemGradFormCLM D σ + elecRobinFormL D := by rfl

attribute [irreducible] cemBilinForm

/-- Additive splitting `cemBilinForm D σ u v = cemGradFormCLM D σ u v + elecRobinFormL D u v`. -/
theorem cemBilinForm_apply_split
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    cemBilinForm D σ u v = cemGradFormCLM D σ u v + elecRobinFormL D u v :=
  congrArg (fun f : W1p volume D.domain 2 →L[ℝ] W1p volume D.domain 2 →L[ℝ] ℝ ↦ f u v)
    (cemBilinForm_def D σ)

/-- Integral evaluation of `cemBilinForm`. -/
@[simp, grind =]
theorem cemBilinForm_apply
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    cemBilinForm D σ u v =
      (∫ x in (D.domain : Set (EuclideanSpace ℝ (Fin n))),
          σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) +
        ∑ l : Fin m, (D.impedances l)⁻¹ *
          ∫ s, (elecTraceL D l u : EuclideanSpace ℝ (Fin n) → ℝ) s *
              (elecTraceL D l v : EuclideanSpace ℝ (Fin n) → ℝ) s
            ∂((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
              (D.electrodes l)) :=
  (cemBilinForm_apply_split D σ u v).trans
    (congrArg₂ (· + ·) (cemGradFormCLM_apply D σ u v) (elecRobinFormL_apply D u v))

/-- Symmetry of `cemBilinForm`. -/
theorem cemBilinForm_symm
    (σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    cemBilinForm D σ u v = cemBilinForm D σ v u :=
  calc cemBilinForm D σ u v
      = cemGradFormCLM D σ u v + elecRobinFormL D u v := cemBilinForm_apply_split D σ u v
    _ = cemGradFormCLM D σ v u + elecRobinFormL D v u :=
        congrArg₂ (· + ·) (cemGradFormCLM_symm D σ u v) (elecRobinFormL_symm D u v)
    _ = cemBilinForm D σ v u := (cemBilinForm_apply_split D σ v u).symm

/-- Pointwise conductivity difference identity for `cemBilinForm`:
`B_{σ₁}[u, v] - B_{σ₂}[u, v] = cemGradFormCLM D (σ₁ - σ₂) u v`. -/
theorem cemBilinForm_sub_apply
    (σ₁ σ₂ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    cemBilinForm D σ₁ u v - cemBilinForm D σ₂ u v = cemGradFormCLM D (σ₁ - σ₂) u v := by
  have h1 := cemBilinForm_apply_split D σ₁ u v
  have h2 := cemBilinForm_apply_split D σ₂ u v
  have h3 := cemGradFormCLM_sub_apply D σ₁ σ₂ u v
  linarith

/-- Difference of `cemBilinForm` under conductivity perturbations cancels the Robin boundary
term. -/
theorem cemBilinForm_sub_left
    (σ₁ σ₂ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    cemBilinForm D σ₁ - cemBilinForm D σ₂ = cemGradFormCLM D (σ₁ - σ₂) := by
  ext u v
  exact cemBilinForm_sub_apply D σ₁ σ₂ u v

/-- Conductivity Lipschitz estimate `|B_{σ₁}[u, v] - B_{σ₂}[u, v]| ≤ ‖σ₁ - σ₂‖_∞ ‖∇u‖ ‖∇v‖`. -/
theorem abs_cemBilinForm_sub_le
    (σ₁ σ₂ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D.domain 2) :
    |cemBilinForm D σ₁ u v - cemBilinForm D σ₂ u v| ≤
      ‖σ₁ - σ₂‖ * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
  rw [cemBilinForm_sub_apply]
  exact abs_cemGradFormCLM_le D (σ₁ - σ₂) u v

private lemma cemGradFormCLM_self_ge_mul
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (u : W1p volume D.domain 2) :
    μ * ‖W1p.gradient u‖ ^ 2 ≤ cemGradFormCLM D σ u u := by
  rw [cemGradFormCLM_apply, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u,
    ← integral_const_mul]
  have hint_l : Integrable
      (fun x ↦ μ * ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((L2.integrable_inner (W1p.gradient u) (W1p.gradient u)).congr
      (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)).const_mul μ
  have hint_r : Integrable
      (fun x ↦ σ x * ⟪W1p.gradient u x, W1p.gradient u x⟫_ℝ)
      (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine (L2.integrable_inner (smulLpGradL D σ u) (W1p.gradient u)).congr ?_
    filter_upwards [smulLpGradL_ae D σ u] with x hx
    rw [hx, real_inner_smul_left]
  refine integral_mono_ae hint_l hint_r ?_
  filter_upwards [hσ] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

private lemma disjoint_ker_gradientL_elecTraceL :
    Disjoint (W1p.gradientL (mu := volume) (Omega := D.domain) (p := 2)).ker
      (elecTraceL D ⟨0, D.elec_pos⟩).ker := by
  rw [Submodule.disjoint_def]
  intro u hu_grad hu_tr
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, W1p.gradientL_apply] at hu_grad
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero D.isPreconnected hu_grad
  let l0 : Fin m := ⟨0, D.elec_pos⟩
  have htr : frontierTraceEuclidL D.dim_pos D.isBoundedLipschitz u =ᵐ[
      euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ c :=
    frontierTraceEuclidL_ae_eq_of_continuousOn D.dim_pos D.isBoundedLipschitz continuousOn_const hc
  have hpart : partialBoundaryTraceL D.dim_pos D.isBoundedLipschitz (D.electrodes l0) u = 0 := by
    simpa only [elecTraceL_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hu_tr
  have hzero : (partialBoundaryTraceL D.dim_pos D.isBoundedLipschitz (D.electrodes l0) u :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
        (D.electrodes l0)] 0 := by
    rw [hpart]
    exact Lp.coeFn_zero ℝ 2 _
  have hne : (ae ((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
      (D.electrodes l0))).NeBot :=
    ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact (D.surfaceMeasure_pos l0).ne')
  have hc_ae : ∀ᵐ _s ∂(euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
      (D.electrodes l0), c = 0 := by
    filter_upwards [partialBoundaryTraceL_ae_eq D.dim_pos D.isBoundedLipschitz (D.electrodes l0) u,
      ae_restrict_of_ae htr, hzero] with s hs1 hs2 hs3
    rw [← hs2, ← hs1, hs3, Pi.zero_apply]
  have hc0 : c = 0 := hc_ae.exists.choose_spec
  refine W1p.ext_value ?_
  rw [← W1p.valueL_apply, ← W1p.valueL_apply, map_zero, W1p.valueL_apply]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hc] with x hx
  rw [hx, hc0]
  rfl

private theorem exists_unit_cem_coercivity :
    ∃ c : ℝ, 0 < c ∧ ∀ u : W1p volume D.domain 2,
      c * ‖u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 + ‖elecTraceL D ⟨0, D.elec_pos⟩ u‖ ^ 2 := by
  let l0 : Fin m := ⟨0, D.elec_pos⟩
  let T : W1p volume D.domain 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))) ×
      Lp ℝ 2 ((euclideanSurfaceMeasure (D.domain : Set (EuclideanSpace ℝ (Fin n)))).restrict
        (D.electrodes l0)) :=
    (W1p.gradientL (mu := volume) (Omega := D.domain) (p := 2)).prod (elecTraceL D l0)
  have hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := D.domain) (p := 2)) :=
    isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain D.dim_pos D.isBoundedLipschitz
  have hbound : ∀ u : W1p volume D.domain 2,
      ‖u‖ ≤ 1 * ‖T u‖ + ‖W1p.valueL (mu := volume) (Omega := D.domain) (p := 2) u‖ := fun u ↦ by
    have hle : ‖W1p.gradient u‖ ≤ ‖T u‖ := by
      simpa only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply, Prod.norm_def] using
        le_max_left ‖W1p.gradient u‖ ‖elecTraceL D l0 u‖
    rw [one_mul, add_comm, W1p.valueL_apply]
    exact (W1p.norm_le_norm_value_add_norm_gradient u).trans (by gcongr)
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (W1p volume D.domain 2)) := by
    rw [Submodule.disjoint_def]
    intro u hu _
    have hker := LinearMap.mem_ker.mp hu
    have hgrad : u ∈ (W1p.gradientL (mu := volume) (Omega := D.domain) (p := 2)).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact congrArg Prod.fst hker
    have htr : u ∈ (elecTraceL D l0).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact congrArg Prod.snd hker
    exact (Submodule.disjoint_def.mp (disjoint_ker_gradientL_elecTraceL D)) u hgrad htr
  obtain ⟨c, hc, hlin⟩ := T.exists_pos_mul_norm_le_of_compact_estimate hK hbound isClosed_univ hdisj
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun u ↦ ?_⟩
  have h1 : c * ‖u‖ ≤ ‖T u‖ := hlin u Submodule.mem_top
  have h2 : (c * ‖u‖) ^ 2 ≤ ‖T u‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg u)) h1 2
  have hmax : ‖T u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 + ‖elecTraceL D l0 u‖ ^ 2 := by
    rw [Prod.norm_def]
    simp only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply]
    rcases le_total ‖W1p.gradient u‖ ‖elecTraceL D l0 u‖ with hle | hle
    · rw [max_eq_right hle]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hfinal := h2.trans hmax
  rwa [mul_pow] at hfinal

/-- Uniform coercivity constant for `cemBilinForm D σ` over all conductivities satisfying
`σ ≥ μ > 0` almost everywhere on `D.domain`. -/
def cemCoercivityConst (μ : ℝ) : ℝ :=
  min μ (D.impedances ⟨0, D.elec_pos⟩)⁻¹ * (exists_unit_cem_coercivity D).choose

/-- Positivity of `cemCoercivityConst D μ` for any `μ > 0`. -/
theorem cemCoercivityConst_pos {μ : ℝ} (hμ : 0 < μ) : 0 < cemCoercivityConst D μ :=
  mul_pos (lt_min hμ (inv_pos.mpr (D.impedances_pos ⟨0, D.elec_pos⟩)))
    (exists_unit_cem_coercivity D).choose_spec.1

/-- Quantitative uniform coercivity inequality
`cemCoercivityConst D μ * ‖u‖ ^ 2 ≤ cemBilinForm D σ u u` whenever `σ ≥ μ > 0` a.e. -/
theorem cemCoercivityConst_mul_norm_sq_le
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x)
    (u : W1p volume D.domain 2) :
    cemCoercivityConst D μ * ‖u‖ ^ 2 ≤ cemBilinForm D σ u u := by
  let l0 : Fin m := ⟨0, D.elec_pos⟩
  have hc_spec := (exists_unit_cem_coercivity D).choose_spec
  have hmin_nn : 0 ≤ min μ (D.impedances l0)⁻¹ :=
    (lt_min hμ (inv_pos.mpr (D.impedances_pos l0))).le
  have hstep1 : cemCoercivityConst D μ * ‖u‖ ^ 2 ≤
      min μ (D.impedances l0)⁻¹ * (‖W1p.gradient u‖ ^ 2 + ‖elecTraceL D l0 u‖ ^ 2) := by
    rw [cemCoercivityConst, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc_spec.2 u) hmin_nn
  have hrob : (D.impedances l0)⁻¹ * ‖elecTraceL D l0 u‖ ^ 2 ≤ elecRobinFormL D u u := by
    rw [elecRobinFormL_self]
    exact Finset.single_le_sum
      (fun l _ ↦ mul_nonneg (inv_nonneg.mpr (D.impedances_pos l).le)
        (sq_nonneg ‖elecTraceL D l u‖))
      (Finset.mem_univ l0)
  have hgrad := cemGradFormCLM_self_ge_mul D hσ u
  have hstep2 : min μ (D.impedances l0)⁻¹ * (‖W1p.gradient u‖ ^ 2 + ‖elecTraceL D l0 u‖ ^ 2) ≤
      cemBilinForm D σ u u := by
    have hadd := add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left μ (D.impedances l0)⁻¹) (sq_nonneg _)).trans hgrad)
      ((mul_le_mul_of_nonneg_right (min_le_right μ (D.impedances l0)⁻¹) (sq_nonneg _)).trans hrob)
    have hsplit := cemBilinForm_apply_split D σ u u
    linarith
  exact hstep1.trans hstep2

/-- **Lax–Milgram Coercivity of the CEM Bilinear Form**: for any conductivity `σ ∈ L^∞(Q)` with
`σ ≥ μ > 0` a.e., `cemBilinForm D σ` is coercive on `W^{1,2}(Q)`. -/
theorem isCoercive_cemBilinForm
    {σ : Lp ℝ ⊤ (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {μ : ℝ} (hμ : 0 < μ)
    (hσ : ∀ᵐ x ∂volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))), μ ≤ σ x) :
    IsCoercive (cemBilinForm D σ) :=
  ⟨cemCoercivityConst D μ, cemCoercivityConst_pos D hμ, fun u ↦ by
    rw [mul_assoc, ← sq]
    exact cemCoercivityConst_mul_norm_sq_le D hμ hσ u⟩

end BilinearForms

end Papers.arxiv_2509_02050
