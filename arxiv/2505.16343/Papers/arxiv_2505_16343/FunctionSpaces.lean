/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CubicTaylor
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Function Spaces and Measurability Tools for Neural Field Equations

Develops the Banach spaces and measurability lemmas from Section 2 of *Neural Field Equations
with random data* (`arXiv:2505.16343`):

1. **Continuously differentiable trajectories `ContDiffOneIcc`**: `C¹([0, T], Y)` for `0 < T` and
   a real Banach space `Y`, endowed with the exact norm `‖f‖ = ‖f.toFun‖ + ‖f.derivFun‖`,
   completeness (`CompleteSpace`), second-countability/separability (`SecondCountableTopology`)
   when `Y` is second-countable, continuous linear maps into `C([0, T], Y)`, constant and
   integral embeddings, and `ContDiffOn ℝ 1` characterization.
2. **Bounded `C¹` firing-rate functions `BoundedContDiffOne`**: `BC¹(ℝ)` built on Mathlib's
   `BoundedContinuousFunction ℝ ℝ` with norm `‖f‖ = ‖f.toBCF‖ + ‖f.derivBCF‖`, completeness,
   Lipschitz estimates via `‖f.derivBCF‖`, and compatibility with `ContDiff.IsContDiffBoundedVal`.
3. **Random variables and Bochner helpers**: `IsRandomVariable`, `IsStrongRandomVariable`, their
   equivalence on separable spaces, lifting Borel sub-$\sigma$-algebra measurability to strong
   measurability even on non-separable codomains, product-trim commutativity, and product-measure
   `MemLp` multiplication.

## Main declarations

* `Papers.arxiv_2505_16343.ContDiffOneIcc`, `Papers.arxiv_2505_16343.ContDiffOneIcc.toC0CLM`,
  `Papers.arxiv_2505_16343.ContDiffOneIcc.derivC0CLM`,
  `Papers.arxiv_2505_16343.ContDiffOneIcc.const`,
  `Papers.arxiv_2505_16343.ContDiffOneIcc.integral`,
  `Papers.arxiv_2505_16343.ContDiffOneIcc.contDiffOn`.
* `Papers.arxiv_2505_16343.BoundedContDiffOne`,
  `Papers.arxiv_2505_16343.BoundedContDiffOne.toBCFCLM`,
  `Papers.arxiv_2505_16343.BoundedContDiffOne.derivBCFCLM`,
  `Papers.arxiv_2505_16343.BoundedContDiffOne.lipschitzWith_toBCF`,
  `Papers.arxiv_2505_16343.BoundedContDiffOne.to_isContDiffBoundedVal`.
* `Papers.arxiv_2505_16343.IsRandomVariable`, `Papers.arxiv_2505_16343.IsStrongRandomVariable`,
  `Papers.arxiv_2505_16343.isStrongRandomVariable_iff_ae_isRandomVariable`,
  `Papers.arxiv_2505_16343.aestronglyMeasurable_trim_of_aestronglyMeasurable_of_aemeasurable`,
  `Papers.arxiv_2505_16343.prod_trim_eq_trim_prod`,
  `Papers.arxiv_2505_16343.memLp_mul_prod_of_memLp`.

## Source correspondence

* `def:randomVar` (`manuscript.tex:557-562`): `IsRandomVariable`.
* `def:strongRandomVar` (`manuscript.tex:564-575`): `IsStrongRandomVariable`.
* `rem:strongVsWeak` (`manuscript.tex:582-592`):
  `isStrongRandomVariable_of_isRandomVariable`, `isStrongRandomVariable_iff_ae_isRandomVariable`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2505_16343

/-! ### Section 1: `C¹([0, T], Y)` trajectories -/

section ContDiffOneIcc

/-- Continuously differentiable maps on the compact interval `[0, T]` (`0 < T`) with values in a
real normed space `Y`, endowed with the `C¹([0, T], Y)` norm `‖f‖_∞ + ‖f'‖_∞`. -/
structure ContDiffOneIcc (T : ℝ) (hT : 0 < T) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- Underlying continuous trajectory on `[0, T]`. -/
  toFun : C(Set.Icc (0 : ℝ) T, Y)
  /-- Continuous derivative trajectory on `[0, T]`. -/
  derivFun : C(Set.Icc (0 : ℝ) T, Y)
  /-- Within-interval derivative relation at every `t ∈ [0, T]`. -/
  hasDerivWithinAt : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
    HasDerivWithinAt (fun s ↦ toFun (Set.projIcc 0 T hT.le s))
      (derivFun ⟨t, ht⟩) (Set.Icc 0 T) t

namespace ContDiffOneIcc

variable {T : ℝ} {hT : 0 < T} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

instance instFunLike :
    FunLike (ContDiffOneIcc T hT Y) (Set.Icc (0 : ℝ) T) Y where
  coe f := f.toFun
  coe_injective := by
    rintro ⟨f₀, f₁, hf⟩ ⟨g₀, g₁, hg⟩ h
    have hto : f₀ = g₀ := DFunLike.coe_injective h
    subst hto
    suffices hderiv : f₁ = g₁ by subst hderiv; rfl
    ext t
    have h1 := (hf t.1 t.2).derivWithin (uniqueDiffOn_Icc hT t.1 t.2)
    have h2 := (hg t.1 t.2).derivWithin (uniqueDiffOn_Icc hT t.1 t.2)
    exact h1.symm.trans h2

theorem toFun_apply (f : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) :
    f.toFun t = f t := rfl

@[ext]
theorem ext {f g : ContDiffOneIcc T hT Y} (h : ∀ t, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `ContDiffOneIcc` is continuous. -/
theorem continuous (f : ContDiffOneIcc T hT Y) : Continuous f :=
  f.toFun.continuous

/-- The extension `s ↦ f (Set.projIcc 0 T hT.le s)` is `ContDiffOn ℝ 1` on `[0, T]`. -/
theorem contDiffOn (f : ContDiffOneIcc T hT Y) :
    ContDiffOn ℝ 1 (fun s ↦ f (Set.projIcc 0 T hT.le s)) (Set.Icc 0 T) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)]
  refine ⟨fun t ht ↦ (f.hasDerivWithinAt t ht).differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ f.derivFun (Set.projIcc 0 T hT.le t)) (Set.Icc 0 T) :=
    (f.derivFun.continuous.comp continuous_projIcc).continuousOn
  refine hcont.congr fun t ht ↦ ?_
  have hproj : Set.projIcc 0 T hT.le t = ⟨t, ht⟩ := Set.projIcc_of_mem hT.le ht
  dsimp only
  rw [hproj]
  exact (f.hasDerivWithinAt t ht).derivWithin (uniqueDiffOn_Icc hT t ht)

/-- Interior differentiability `HasDerivAt` for `s ↦ f (Set.projIcc 0 T hT.le s)` on `(0, T)`. -/
theorem hasDerivAt_of_mem_Ioo (f : ContDiffOneIcc T hT Y) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s ↦ f (Set.projIcc 0 T hT.le s))
      (f.derivFun ⟨t, Set.Ioo_subset_Icc_self ht⟩) t :=
  (f.hasDerivWithinAt t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

instance instZero : Zero (ContDiffOneIcc T hT Y) where
  zero :=
    { toFun := 0
      derivFun := 0
      hasDerivWithinAt := fun _ _ ↦ hasDerivWithinAt_const _ _ _ }

@[simp]
theorem zero_apply (t : Set.Icc (0 : ℝ) T) : (0 : ContDiffOneIcc T hT Y) t = 0 := rfl

@[simp]
theorem toFun_zero : (0 : ContDiffOneIcc T hT Y).toFun = 0 := rfl

@[simp]
theorem derivFun_zero : (0 : ContDiffOneIcc T hT Y).derivFun = 0 := rfl

instance instAdd : Add (ContDiffOneIcc T hT Y) where
  add f g :=
    { toFun := f.toFun + g.toFun
      derivFun := f.derivFun + g.derivFun
      hasDerivWithinAt := fun t ht ↦ by
        convert (f.hasDerivWithinAt t ht).add (g.hasDerivWithinAt t ht) using 1 }

@[simp]
theorem add_apply (f g : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) :
    (f + g) t = f t + g t := rfl

@[simp]
theorem toFun_add (f g : ContDiffOneIcc T hT Y) : (f + g).toFun = f.toFun + g.toFun := rfl

@[simp]
theorem derivFun_add (f g : ContDiffOneIcc T hT Y) :
    (f + g).derivFun = f.derivFun + g.derivFun := rfl

instance instNeg : Neg (ContDiffOneIcc T hT Y) where
  neg f :=
    { toFun := -f.toFun
      derivFun := -f.derivFun
      hasDerivWithinAt := fun t ht ↦ by
        convert (f.hasDerivWithinAt t ht).neg using 1 }

@[simp]
theorem neg_apply (f : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) : (-f) t = -f t := rfl

@[simp]
theorem toFun_neg (f : ContDiffOneIcc T hT Y) : (-f).toFun = -f.toFun := rfl

@[simp]
theorem derivFun_neg (f : ContDiffOneIcc T hT Y) : (-f).derivFun = -f.derivFun := rfl

instance instSub : Sub (ContDiffOneIcc T hT Y) where
  sub f g :=
    { toFun := f.toFun - g.toFun
      derivFun := f.derivFun - g.derivFun
      hasDerivWithinAt := fun t ht ↦ by
        convert (f.hasDerivWithinAt t ht).sub (g.hasDerivWithinAt t ht) using 1 }

@[simp]
theorem sub_apply (f g : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) :
    (f - g) t = f t - g t := rfl

@[simp]
theorem toFun_sub (f g : ContDiffOneIcc T hT Y) : (f - g).toFun = f.toFun - g.toFun := rfl

@[simp]
theorem derivFun_sub (f g : ContDiffOneIcc T hT Y) :
    (f - g).derivFun = f.derivFun - g.derivFun := rfl

instance instSMul : SMul ℝ (ContDiffOneIcc T hT Y) where
  smul c f :=
    { toFun := c • f.toFun
      derivFun := c • f.derivFun
      hasDerivWithinAt := fun t ht ↦ by
        convert (f.hasDerivWithinAt t ht).const_smul c using 1 }

@[simp]
theorem smul_apply (c : ℝ) (f : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) :
    (c • f) t = c • f t := rfl

@[simp]
theorem toFun_smul (c : ℝ) (f : ContDiffOneIcc T hT Y) : (c • f).toFun = c • f.toFun := rfl

@[simp]
theorem derivFun_smul (c : ℝ) (f : ContDiffOneIcc T hT Y) :
    (c • f).derivFun = c • f.derivFun := rfl

instance instAddCommGroup : AddCommGroup (ContDiffOneIcc T hT Y) where
  add_assoc _ _ _ := by ext t; simp [add_assoc]
  zero_add _ := by ext t; simp
  add_zero _ := by ext t; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext t; simp
  add_comm _ _ := by ext t; simp [add_comm]
  sub_eq_add_neg _ _ := by ext t; simp [sub_eq_add_neg]

instance instModule : Module ℝ (ContDiffOneIcc T hT Y) where
  one_smul _ := by ext t; simp
  mul_smul _ _ _ := by ext t; simp [mul_smul]
  smul_zero _ := by ext t; simp
  smul_add _ _ _ := by ext t; simp [smul_add]
  add_smul _ _ _ := by ext t; simp [add_smul]
  zero_smul _ := by ext t; simp

instance instNorm : Norm (ContDiffOneIcc T hT Y) where
  norm f := ‖f.toFun‖ + ‖f.derivFun‖

/-- Definitional formula for the norm on `ContDiffOneIcc`. -/
theorem norm_def (f : ContDiffOneIcc T hT Y) : ‖f‖ = ‖f.toFun‖ + ‖f.derivFun‖ := rfl

/-- `NormedSpace.Core` witness for `ContDiffOneIcc T hT Y`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (ContDiffOneIcc T hT Y) where
  norm_nonneg f := add_nonneg (norm_nonneg f.toFun) (norm_nonneg f.derivFun)
  norm_smul c f := by
    change ‖(c • f).toFun‖ + ‖(c • f).derivFun‖ = ‖c‖ * (‖f.toFun‖ + ‖f.derivFun‖)
    simp only [toFun_smul, derivFun_smul, norm_smul, mul_add]
  norm_triangle f g := by
    change ‖(f + g).toFun‖ + ‖(f + g).derivFun‖ ≤
      (‖f.toFun‖ + ‖f.derivFun‖) + (‖g.toFun‖ + ‖g.derivFun‖)
    simp only [toFun_add, derivFun_add]
    linarith [norm_add_le f.toFun g.toFun, norm_add_le f.derivFun g.derivFun]
  norm_eq_zero_iff f := by
    change ‖f.toFun‖ + ‖f.derivFun‖ = 0 ↔ f = 0
    have hnonneg₁ : 0 ≤ ‖f.toFun‖ := norm_nonneg _
    have hnonneg₂ : 0 ≤ ‖f.derivFun‖ := norm_nonneg _
    constructor
    · intro h
      have h0 : ‖f.toFun‖ = 0 := by linarith
      rw [norm_eq_zero] at h0
      ext t
      exact DFunLike.congr_fun h0 t
    · rintro rfl
      simp

instance instNormedAddCommGroup : NormedAddCommGroup (ContDiffOneIcc T hT Y) :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance instNormedSpace : NormedSpace ℝ (ContDiffOneIcc T hT Y) :=
  NormedSpace.ofCore normedSpaceCore

theorem norm_eq (f : ContDiffOneIcc T hT Y) : ‖f‖ = ‖f.toFun‖ + ‖f.derivFun‖ := rfl

theorem norm_toFun_le (f : ContDiffOneIcc T hT Y) : ‖f.toFun‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right (norm_nonneg f.derivFun)

theorem norm_derivFun_le (f : ContDiffOneIcc T hT Y) : ‖f.derivFun‖ ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg f.toFun)

theorem norm_apply_le (f : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) : ‖f t‖ ≤ ‖f‖ :=
  (f.toFun.norm_coe_le_norm t).trans f.norm_toFun_le

/-- Embedding of `ContDiffOneIcc T hT Y` into `C([0, T], Y) × C([0, T], Y)`. -/
def toPair (f : ContDiffOneIcc T hT Y) :
    C(Set.Icc (0 : ℝ) T, Y) × C(Set.Icc (0 : ℝ) T, Y) :=
  (f.toFun, f.derivFun)

theorem isEmbedding_toPair : Topology.IsEmbedding (toPair (T := T) (hT := hT) (Y := Y)) := by
  have hlip : LipschitzWith 1 (toPair (T := T) (hT := hT) (Y := Y)) := by
    refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_eq,
      toFun_sub, derivFun_sub]
    exact max_le
      (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hanti : AntilipschitzWith 2 (toPair (T := T) (hT := hT) (Y := Y)) := by
    refine AntilipschitzWith.of_le_mul_dist fun f g ↦ ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, Prod.dist_eq, norm_eq, toFun_sub, derivFun_sub]
    change ‖f.toFun - g.toFun‖ + ‖f.derivFun - g.derivFun‖ ≤
      2 * max (dist f.toFun g.toFun) (dist f.derivFun g.derivFun)
    simp only [dist_eq_norm]
    linarith [le_max_left ‖f.toFun - g.toFun‖ ‖f.derivFun - g.derivFun‖,
      le_max_right ‖f.toFun - g.toFun‖ ‖f.derivFun - g.derivFun‖]
  exact (hanti.isUniformEmbedding hlip.uniformContinuous).isEmbedding

instance instSecondCountableTopology [SecondCountableTopology Y] :
    SecondCountableTopology (ContDiffOneIcc T hT Y) :=
  isEmbedding_toPair.secondCountableTopology

instance instMeasurableSpace : MeasurableSpace (ContDiffOneIcc T hT Y) := borel _

instance instBorelSpace : BorelSpace (ContDiffOneIcc T hT Y) := ⟨rfl⟩

/-- Canonical continuous linear inclusion `C¹([0, T], Y) →L[ℝ] C⁰([0, T], Y)`. -/
def toC0CLM : ContDiffOneIcc T hT Y →L[ℝ] C(Set.Icc (0 : ℝ) T, Y) :=
  LinearMap.mkContinuous
    { toFun := ContDiffOneIcc.toFun
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using f.norm_toFun_le)

@[simp]
theorem toC0CLM_apply (f : ContDiffOneIcc T hT Y) : toC0CLM f = f.toFun := rfl

theorem norm_toC0CLM_le : ‖(toC0CLM (T := T) (hT := hT) (Y := Y))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Canonical continuous linear differentiation map `C¹([0, T], Y) →L[ℝ] C⁰([0, T], Y)`. -/
def derivC0CLM : ContDiffOneIcc T hT Y →L[ℝ] C(Set.Icc (0 : ℝ) T, Y) :=
  LinearMap.mkContinuous
    { toFun := ContDiffOneIcc.derivFun
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using f.norm_derivFun_le)

@[simp]
theorem derivC0CLM_apply (f : ContDiffOneIcc T hT Y) : derivC0CLM f = f.derivFun := rfl

theorem norm_derivC0CLM_le : ‖(derivC0CLM (T := T) (hT := hT) (Y := Y))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Constant trajectory `t ↦ y` in `C¹([0, T], Y)`. -/
def const (y : Y) : ContDiffOneIcc T hT Y where
  toFun := ContinuousMap.const _ y
  derivFun := 0
  hasDerivWithinAt := fun _ _ ↦ hasDerivWithinAt_const _ _ _

@[simp]
theorem const_apply (y : Y) (t : Set.Icc (0 : ℝ) T) : const (T := T) (hT := hT) y t = y := rfl

@[simp]
theorem derivFun_const (y : Y) : (const (T := T) (hT := hT) y).derivFun = 0 := rfl

theorem norm_const (y : Y) : ‖const (T := T) (hT := hT) y‖ = ‖y‖ := by
  rw [norm_eq, derivFun_const, norm_zero, add_zero]
  refine le_antisymm ?_ ?_
  · exact (ContinuousMap.norm_le _ (norm_nonneg y)).mpr fun _ ↦ le_rfl
  · exact ContinuousMap.norm_coe_le_norm (ContinuousMap.const _ y) ⟨0, left_mem_Icc.mpr hT.le⟩

/-- Continuous linear embedding `Y →L[ℝ] C¹([0, T], Y)` sending `y` to the constant path. -/
def constCLM : Y →L[ℝ] ContDiffOneIcc T hT Y :=
  LinearMap.mkContinuous
    { toFun := const
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 (fun y ↦ by simp [norm_const])

@[simp]
theorem constCLM_apply (y : Y) : constCLM (T := T) (hT := hT) y = const y := rfl

section Complete

variable [CompleteSpace Y]

/-- Antiderivative trajectory `t ↦ v + ∫ s in 0..t, g s` in `C¹([0, T], Y)`. -/
def integral (v : Y) (g : C(Set.Icc (0 : ℝ) T, Y)) : ContDiffOneIcc T hT Y where
  toFun := ContinuousMap.const _ v + ContinuousMap.intervalIntegralOperator 0 T hT.le g
  derivFun := g
  hasDerivWithinAt := fun t ht ↦ by
    let G : ℝ → Y := fun s ↦ v + ∫ r in (0 : ℝ)..s, g (Set.projIcc 0 T hT.le r)
    have hcont : Continuous fun r : ℝ ↦ g (Set.projIcc 0 T hT.le r) :=
      g.continuous.comp continuous_projIcc
    have hderiv_all : ∀ s : ℝ, HasDerivAt G (g (Set.projIcc 0 T hT.le s)) s := fun s ↦ by
      have hi : IntervalIntegrable (fun r ↦ g (Set.projIcc 0 T hT.le r)) volume 0 s :=
        hcont.intervalIntegrable 0 s
      simpa [G] using
        (intervalIntegral.integral_hasDerivAt_right hi
          hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add v
    have hproj : Set.projIcc 0 T hT.le t = ⟨t, ht⟩ := Set.projIcc_of_mem hT.le ht
    have hG_eq : EqOn (fun s ↦ (ContinuousMap.const (Set.Icc (0 : ℝ) T) v +
        ContinuousMap.intervalIntegralOperator 0 T hT.le g) (Set.projIcc 0 T hT.le s))
        G (Set.Icc 0 T) := fun s hs ↦ by
      have hps : Set.projIcc 0 T hT.le s = ⟨s, hs⟩ := Set.projIcc_of_mem hT.le hs
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply,
        ContinuousMap.intervalIntegralOperator_apply, hps, G]
    have hwithin : HasDerivWithinAt G (g ⟨t, ht⟩) (Set.Icc 0 T) t := by
      rw [← hproj]
      exact (hderiv_all t).hasDerivWithinAt
    exact hwithin.congr hG_eq (hG_eq ht)

@[simp]
theorem integral_apply (v : Y) (g : C(Set.Icc (0 : ℝ) T, Y)) (t : Set.Icc (0 : ℝ) T) :
    integral (T := T) (hT := hT) v g t =
      v + ∫ s in (0 : ℝ)..t.1, g (Set.projIcc 0 T hT.le s) := by
  change (ContinuousMap.const (Set.Icc (0 : ℝ) T) v +
    ContinuousMap.intervalIntegralOperator 0 T hT.le g) t = _
  simp [ContinuousMap.intervalIntegralOperator_apply]

@[simp]
theorem derivFun_integral (v : Y) (g : C(Set.Icc (0 : ℝ) T, Y)) :
    (integral (T := T) (hT := hT) v g).derivFun = g := rfl

theorem eq_integral_self (f : ContDiffOneIcc T hT Y) :
    f = integral (f ⟨0, left_mem_Icc.mpr hT.le⟩) f.derivFun := by
  ext t
  rw [integral_apply]
  let F : ℝ → Y := fun s ↦ f (Set.projIcc 0 T hT.le s)
  have hcontF : ContinuousOn F (Set.Icc 0 t.1) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  have hderivF : ∀ s ∈ Set.Ioo (0 : ℝ) t.1,
      HasDerivAt F (f.derivFun (Set.projIcc 0 T hT.le s)) s := fun s hs ↦ by
    have hs_Icc : s ∈ Set.Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans_le t.2.2⟩
    have hproj : Set.projIcc 0 T hT.le s = ⟨s, Set.Ioo_subset_Icc_self hs_Icc⟩ :=
      Set.projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hs_Icc)
    rw [hproj]
    exact f.hasDerivAt_of_mem_Ioo hs_Icc
  have hint : IntervalIntegrable (fun s ↦ f.derivFun (Set.projIcc 0 T hT.le s)) volume 0 t.1 :=
    (f.derivFun.continuous.comp continuous_projIcc).intervalIntegrable 0 t.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1 hcontF hderivF hint
  have hF0 : F 0 = f ⟨0, left_mem_Icc.mpr hT.le⟩ := by
    dsimp only [F]
    rw [Set.projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]
  have hFt : F t.1 = f t := by
    dsimp only [F]
    rw [Set.projIcc_of_mem hT.le t.2]
  rw [hftc, hFt, hF0, add_sub_cancel]

instance instCompleteSpace : CompleteSpace (ContDiffOneIcc T hT Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu₀ : CauchySeq (fun n ↦ (u n).toFun) := by
    change CauchySeq (toC0CLM ∘ u)
    exact toC0CLM.uniformContinuous.comp_cauchySeq hu
  have hu₁ : CauchySeq (fun n ↦ (u n).derivFun) := by
    change CauchySeq (derivC0CLM ∘ u)
    exact derivC0CLM.uniformContinuous.comp_cauchySeq hu
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hu₀
  obtain ⟨f₁, hf₁⟩ := cauchySeq_tendsto_of_complete hu₁
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, left_mem_Icc.mpr hT.le⟩
  have hlim_int : ∀ t : Set.Icc (0 : ℝ) T,
      f₀ t = f₀ t₀ + ∫ s in (0 : ℝ)..t.1, f₁ (Set.projIcc 0 T hT.le s) := fun t ↦ by
    have eval_tendsto : ∀ {gseq : ℕ → C(Set.Icc (0 : ℝ) T, Y)} {g : C(Set.Icc (0 : ℝ) T, Y)},
        Tendsto gseq atTop (𝓝 g) → ∀ s, Tendsto (fun n ↦ gseq n s) atTop (𝓝 (g s)) := by
      intro gseq g hg s
      rw [Metric.tendsto_atTop] at hg ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hg ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      exact ((gseq n - g).norm_coe_le_norm s).trans_lt (by simpa [dist_eq_norm] using hN n hn)
    have hlhs : Tendsto (fun n ↦ (u n) t) atTop (𝓝 (f₀ t)) := eval_tendsto hf₀ t
    have hv : Tendsto (fun n ↦ (u n) t₀) atTop (𝓝 (f₀ t₀)) := eval_tendsto hf₀ t₀
    have hrhs : Tendsto
        (fun n ↦ ∫ s in (0 : ℝ)..t.1, (u n).derivFun (Set.projIcc 0 T hT.le s))
        atTop (𝓝 (∫ s in (0 : ℝ)..t.1, f₁ (Set.projIcc 0 T hT.le s))) := by
      rw [Metric.tendsto_atTop] at hf₁ ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hf₁ (ε / (T + 1)) (div_pos hε (by linarith))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub :
          (∫ s in (0 : ℝ)..t.1, (u n).derivFun (Set.projIcc 0 T hT.le s)) -
            (∫ s in (0 : ℝ)..t.1, f₁ (Set.projIcc 0 T hT.le s)) =
          ∫ s in (0 : ℝ)..t.1,
            ((u n).derivFun (Set.projIcc 0 T hT.le s) - f₁ (Set.projIcc 0 T hT.le s)) := by
        rw [← intervalIntegral.integral_sub]
        · exact ((u n).derivFun.continuous.comp continuous_projIcc).intervalIntegrable 0 t.1
        · exact (f₁.continuous.comp continuous_projIcc).intervalIntegrable 0 t.1
      rw [dist_eq_norm, hsub]
      have hnorm : ‖(u n).derivFun - f₁‖ < ε / (T + 1) := by simpa [dist_eq_norm] using hN n hn
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t.1,
          ‖(u n).derivFun (Set.projIcc 0 T hT.le s) - f₁ (Set.projIcc 0 T hT.le s)‖ ≤
            ‖(u n).derivFun - f₁‖ := fun s _ ↦
        ((u n).derivFun - f₁).norm_coe_le_norm (Set.projIcc 0 T hT.le s)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      have ht_le : |t.1 - 0| ≤ T := by
        rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
      calc ‖∫ s in (0 : ℝ)..t.1,
              ((u n).derivFun (Set.projIcc 0 T hT.le s) - f₁ (Set.projIcc 0 T hT.le s))‖
          ≤ ‖(u n).derivFun - f₁‖ * |t.1 - 0| := hint
        _ ≤ ‖(u n).derivFun - f₁‖ * T :=
            mul_le_mul_of_nonneg_left ht_le (norm_nonneg _)
        _ ≤ (ε / (T + 1)) * T := mul_le_mul_of_nonneg_right hnorm.le hT.le
        _ < (ε / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_left (lt_add_one T)
            (div_pos hε (by linarith))
        _ = ε := div_mul_cancel₀ ε (by linarith)
    have hseq : ∀ n, (u n) t = (u n) t₀ +
        ∫ s in (0 : ℝ)..t.1, (u n).derivFun (Set.projIcc 0 T hT.le s) := fun n ↦ by
      have heq := DFunLike.congr_fun (u n).eq_integral_self t
      rw [integral_apply] at heq
      exact heq
    have hlhs' : Tendsto (fun n ↦ (u n) t) atTop
        (𝓝 (f₀ t₀ + ∫ s in (0 : ℝ)..t.1, f₁ (Set.projIcc 0 T hT.le s))) :=
      (hv.add hrhs).congr (fun n ↦ (hseq n).symm)
    exact tendsto_nhds_unique hlhs hlhs'
  let lim : ContDiffOneIcc T hT Y := integral (f₀ t₀) f₁
  have hlim_toFun : lim.toFun = f₀ := by
    ext t
    change (integral (f₀ t₀) f₁) t = f₀ t
    rw [integral_apply]
    exact (hlim_int t).symm
  refine ⟨lim, ?_⟩
  rw [Metric.tendsto_atTop] at hf₀ hf₁ ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hf₀ (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := hf₁ (ε / 2) (half_pos hε)
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_eq, toFun_sub, derivFun_sub, hlim_toFun]
  have h1 : ‖(u n).toFun - f₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₀ n ((le_max_left N₀ N₁).trans hn)
  have h2 : ‖(u n).derivFun - f₁‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n ((le_max_right N₀ N₁).trans hn)
  have hlim_deriv : lim.derivFun = f₁ := rfl
  rw [hlim_deriv]
  linarith

end Complete

end ContDiffOneIcc

end ContDiffOneIcc

/-! ### Section 2: `BC¹(ℝ)` firing-rate functions -/

/-- Bounded continuously differentiable real functions `f : ℝ → ℝ` with bounded derivative
`f' : ℝ → ℝ`, endowed with the `BC¹(ℝ)` norm `‖f‖_∞ + ‖f'‖_∞`. -/
structure BoundedContDiffOne where
  /-- Underlying bounded continuous function `ℝ →ᵇ ℝ`. -/
  toBCF : ℝ →ᵇ ℝ
  /-- Bounded continuous derivative `ℝ →ᵇ ℝ`. -/
  derivBCF : ℝ →ᵇ ℝ
  /-- Pointwise derivative identity `HasDerivAt toBCF (derivBCF x) x`. -/
  hasDerivAt : ∀ x : ℝ, HasDerivAt toBCF (derivBCF x) x

namespace BoundedContDiffOne

instance instFunLike : FunLike BoundedContDiffOne ℝ ℝ where
  coe f := f.toBCF
  coe_injective := by
    rintro ⟨f₀, f₁, hf⟩ ⟨g₀, g₁, hg⟩ h
    have hto : f₀ = g₀ := DFunLike.coe_injective h
    subst hto
    suffices hderiv : f₁ = g₁ by subst hderiv; rfl
    ext x
    exact (hf x).unique (hg x)

theorem toBCF_apply (f : BoundedContDiffOne) (x : ℝ) : f.toBCF x = f x := rfl

@[ext]
theorem ext {f g : BoundedContDiffOne} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem abs_apply_le (f : BoundedContDiffOne) (x : ℝ) : |f x| ≤ ‖f.toBCF‖ := by
  change |f.toBCF x| ≤ ‖f.toBCF‖
  simpa [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm x

theorem abs_deriv_le (f : BoundedContDiffOne) (x : ℝ) : |f.derivBCF x| ≤ ‖f.derivBCF‖ := by
  simpa [Real.norm_eq_abs] using f.derivBCF.norm_coe_le_norm x

theorem lipschitzWith_toBCF (f : BoundedContDiffOne) :
    LipschitzWith ‖f.derivBCF‖₊ f.toBCF := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (f.hasDerivAt x).differentiableAt) fun x ↦ ?_
  rw [(f.hasDerivAt x).deriv]
  exact f.derivBCF.norm_coe_le_norm x

theorem abs_sub_le (f : BoundedContDiffOne) (x y : ℝ) :
    |f x - f y| ≤ ‖f.derivBCF‖ * |x - y| := by
  change |f.toBCF x - f.toBCF y| ≤ ‖f.derivBCF‖ * |x - y|
  simpa [Real.dist_eq] using f.lipschitzWith_toBCF.dist_le_mul x y

/-- Bridge to `ContDiff.IsContDiffBoundedVal 1` from `PaperLib.Analysis.Calculus.CubicTaylor`. -/
theorem to_isContDiffBoundedVal (f : BoundedContDiffOne) :
    ContDiff.IsContDiffBoundedVal 1 (f.toBCF : ℝ → ℝ) := by
  rw [ContDiff.isContDiffBoundedVal_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · change ContDiff ℝ 1 (f.toBCF : ℝ → ℝ)
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (f.hasDerivAt x).differentiableAt, ?_⟩
    have hderiv_eq : deriv (f.toBCF : ℝ → ℝ) = f.derivBCF :=
      funext fun x ↦ (f.hasDerivAt x).deriv
    rw [hderiv_eq]
    exact f.derivBCF.continuous
  · interval_cases j
    · refine ⟨‖f.toBCF‖, fun x ↦ ?_⟩
      simpa [iteratedFDeriv_zero_eq_comp] using f.toBCF.norm_coe_le_norm x
    · refine ⟨‖f.derivBCF‖, fun x ↦ ?_⟩
      rw [← ContDiff.norm_fderiv_one_eq_norm_iteratedFDeriv, (f.hasDerivAt x).hasFDerivAt.fderiv,
        ContinuousLinearMap.norm_toSpanSingleton]
      exact f.derivBCF.norm_coe_le_norm x

instance instZero : Zero BoundedContDiffOne where
  zero :=
    { toBCF := 0
      derivBCF := 0
      hasDerivAt := fun _ ↦ hasDerivAt_const _ _ }

@[simp]
theorem zero_apply (x : ℝ) : (0 : BoundedContDiffOne) x = 0 := rfl

@[simp]
theorem toBCF_zero : (0 : BoundedContDiffOne).toBCF = 0 := rfl

@[simp]
theorem derivBCF_zero : (0 : BoundedContDiffOne).derivBCF = 0 := rfl

instance instAdd : Add BoundedContDiffOne where
  add f g :=
    { toBCF := f.toBCF + g.toBCF
      derivBCF := f.derivBCF + g.derivBCF
      hasDerivAt := fun x ↦ (f.hasDerivAt x).add (g.hasDerivAt x) }

@[simp]
theorem add_apply (f g : BoundedContDiffOne) (x : ℝ) : (f + g) x = f x + g x := rfl

@[simp]
theorem toBCF_add (f g : BoundedContDiffOne) : (f + g).toBCF = f.toBCF + g.toBCF := rfl

@[simp]
theorem derivBCF_add (f g : BoundedContDiffOne) :
    (f + g).derivBCF = f.derivBCF + g.derivBCF := rfl

instance instNeg : Neg BoundedContDiffOne where
  neg f :=
    { toBCF := -f.toBCF
      derivBCF := -f.derivBCF
      hasDerivAt := fun x ↦ (f.hasDerivAt x).neg }

@[simp]
theorem neg_apply (f : BoundedContDiffOne) (x : ℝ) : (-f) x = -f x := rfl

@[simp]
theorem toBCF_neg (f : BoundedContDiffOne) : (-f).toBCF = -f.toBCF := rfl

@[simp]
theorem derivBCF_neg (f : BoundedContDiffOne) : (-f).derivBCF = -f.derivBCF := rfl

instance instSub : Sub BoundedContDiffOne where
  sub f g :=
    { toBCF := f.toBCF - g.toBCF
      derivBCF := f.derivBCF - g.derivBCF
      hasDerivAt := fun x ↦ (f.hasDerivAt x).sub (g.hasDerivAt x) }

@[simp]
theorem sub_apply (f g : BoundedContDiffOne) (x : ℝ) : (f - g) x = f x - g x := rfl

@[simp]
theorem toBCF_sub (f g : BoundedContDiffOne) : (f - g).toBCF = f.toBCF - g.toBCF := rfl

@[simp]
theorem derivBCF_sub (f g : BoundedContDiffOne) :
    (f - g).derivBCF = f.derivBCF - g.derivBCF := rfl

instance instSMul : SMul ℝ BoundedContDiffOne where
  smul c f :=
    { toBCF := c • f.toBCF
      derivBCF := c • f.derivBCF
      hasDerivAt := fun x ↦ (f.hasDerivAt x).const_smul c }

@[simp]
theorem smul_apply (c : ℝ) (f : BoundedContDiffOne) (x : ℝ) : (c • f) x = c • f x := rfl

@[simp]
theorem toBCF_smul (c : ℝ) (f : BoundedContDiffOne) : (c • f).toBCF = c • f.toBCF := rfl

@[simp]
theorem derivBCF_smul (c : ℝ) (f : BoundedContDiffOne) :
    (c • f).derivBCF = c • f.derivBCF := rfl

instance instAddCommGroup : AddCommGroup BoundedContDiffOne where
  add_assoc _ _ _ := by ext x; simp [add_assoc]
  zero_add _ := by ext x; simp
  add_zero _ := by ext x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext x; simp
  add_comm _ _ := by ext x; simp [add_comm]
  sub_eq_add_neg _ _ := by ext x; simp [sub_eq_add_neg]

instance instModule : Module ℝ BoundedContDiffOne where
  one_smul _ := by ext x; simp
  mul_smul _ _ _ := by ext x; simp [smul_eq_mul, mul_assoc]
  smul_zero _ := by ext x; simp
  smul_add _ _ _ := by ext x; simp [smul_eq_mul, mul_add]
  add_smul _ _ _ := by ext x; simp [smul_eq_mul, add_mul]
  zero_smul _ := by ext x; simp

instance instNorm : Norm BoundedContDiffOne where
  norm f := ‖f.toBCF‖ + ‖f.derivBCF‖

/-- `NormedSpace.Core` witness for `BoundedContDiffOne`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ BoundedContDiffOne where
  norm_nonneg f := add_nonneg (norm_nonneg f.toBCF) (norm_nonneg f.derivBCF)
  norm_smul c f := by
    change ‖(c • f).toBCF‖ + ‖(c • f).derivBCF‖ = ‖c‖ * (‖f.toBCF‖ + ‖f.derivBCF‖)
    simp only [toBCF_smul, derivBCF_smul, norm_smul, mul_add]
  norm_triangle f g := by
    change ‖(f + g).toBCF‖ + ‖(f + g).derivBCF‖ ≤
      (‖f.toBCF‖ + ‖f.derivBCF‖) + (‖g.toBCF‖ + ‖g.derivBCF‖)
    simp only [toBCF_add, derivBCF_add]
    linarith [norm_add_le f.toBCF g.toBCF, norm_add_le f.derivBCF g.derivBCF]
  norm_eq_zero_iff f := by
    change ‖f.toBCF‖ + ‖f.derivBCF‖ = 0 ↔ f = 0
    have h1 : 0 ≤ ‖f.toBCF‖ := norm_nonneg _
    have h2 : 0 ≤ ‖f.derivBCF‖ := norm_nonneg _
    constructor
    · intro h
      have h0 : ‖f.toBCF‖ = 0 := by linarith
      rw [norm_eq_zero] at h0
      ext x
      exact DFunLike.congr_fun h0 x
    · rintro rfl
      simp

instance instNormedAddCommGroup : NormedAddCommGroup BoundedContDiffOne :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance instNormedSpace : NormedSpace ℝ BoundedContDiffOne :=
  NormedSpace.ofCore normedSpaceCore

theorem norm_eq (f : BoundedContDiffOne) : ‖f‖ = ‖f.toBCF‖ + ‖f.derivBCF‖ := rfl

theorem norm_toBCF_le (f : BoundedContDiffOne) : ‖f.toBCF‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right (norm_nonneg f.derivBCF)

theorem norm_derivBCF_le (f : BoundedContDiffOne) : ‖f.derivBCF‖ ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg f.toBCF)

/-- Continuous linear forgetful map `BC¹(ℝ) →L[ℝ] BC(ℝ)`. -/
def toBCFCLM : BoundedContDiffOne →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := BoundedContDiffOne.toBCF
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using f.norm_toBCF_le)

@[simp]
theorem toBCFCLM_apply (f : BoundedContDiffOne) : toBCFCLM f = f.toBCF := rfl

theorem norm_toBCFCLM_le : ‖toBCFCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear differentiation map `BC¹(ℝ) →L[ℝ] BC(ℝ)`. -/
def derivBCFCLM : BoundedContDiffOne →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := BoundedContDiffOne.derivBCF
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using f.norm_derivBCF_le)

@[simp]
theorem derivBCFCLM_apply (f : BoundedContDiffOne) : derivBCFCLM f = f.derivBCF := rfl

theorem norm_derivBCFCLM_le : ‖derivBCFCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

instance instCompleteSpace : CompleteSpace BoundedContDiffOne := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu₀ : CauchySeq (fun n ↦ (u n).toBCF) := by
    change CauchySeq (toBCFCLM ∘ u)
    exact toBCFCLM.uniformContinuous.comp_cauchySeq hu
  have hu₁ : CauchySeq (fun n ↦ (u n).derivBCF) := by
    change CauchySeq (derivBCFCLM ∘ u)
    exact derivBCFCLM.uniformContinuous.comp_cauchySeq hu
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hu₀
  obtain ⟨f₁, hf₁⟩ := cauchySeq_tendsto_of_complete hu₁
  have hftc_lim : ∀ x : ℝ, f₀ x = f₀ 0 + ∫ s in (0 : ℝ)..x, f₁ s := fun x ↦ by
    have eval_tendsto : ∀ {gseq : ℕ → (ℝ →ᵇ ℝ)} {g : ℝ →ᵇ ℝ},
        Tendsto gseq atTop (𝓝 g) → ∀ y, Tendsto (fun n ↦ gseq n y) atTop (𝓝 (g y)) := by
      intro gseq g hg y
      rw [Metric.tendsto_atTop] at hg ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hg ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      exact ((gseq n - g).norm_coe_le_norm y).trans_lt (by simpa [dist_eq_norm] using hN n hn)
    have hlhs : Tendsto (fun n ↦ (u n) x) atTop (𝓝 (f₀ x)) := eval_tendsto hf₀ x
    have hv : Tendsto (fun n ↦ (u n) 0) atTop (𝓝 (f₀ 0)) := eval_tendsto hf₀ 0
    have hrhs : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..x, (u n).derivBCF s) atTop
        (𝓝 (∫ s in (0 : ℝ)..x, f₁ s)) := by
      rw [Metric.tendsto_atTop] at hf₁ ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hf₁ (ε / (|x| + 1)) (div_pos hε (by positivity))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub : (∫ s in (0 : ℝ)..x, (u n).derivBCF s) - (∫ s in (0 : ℝ)..x, f₁ s) =
          ∫ s in (0 : ℝ)..x, ((u n).derivBCF s - f₁ s) := by
        rw [← intervalIntegral.integral_sub]
        · exact (u n).derivBCF.continuous.intervalIntegrable 0 x
        · exact f₁.continuous.intervalIntegrable 0 x
      rw [dist_eq_norm, hsub]
      have hnorm : ‖(u n).derivBCF - f₁‖ < ε / (|x| + 1) := by simpa [dist_eq_norm] using hN n hn
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) x, ‖(u n).derivBCF s - f₁ s‖ ≤ ‖(u n).derivBCF - f₁‖ :=
        fun s _ ↦ ((u n).derivBCF - f₁).norm_coe_le_norm s
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      calc ‖∫ s in (0 : ℝ)..x, ((u n).derivBCF s - f₁ s)‖
          ≤ ‖(u n).derivBCF - f₁‖ * |x - 0| := hint
        _ = ‖(u n).derivBCF - f₁‖ * |x| := by rw [sub_zero]
        _ ≤ (ε / (|x| + 1)) * |x| := mul_le_mul_of_nonneg_right hnorm.le (abs_nonneg x)
        _ < (ε / (|x| + 1)) * (|x| + 1) := mul_lt_mul_of_pos_left (lt_add_one |x|)
            (div_pos hε (by positivity))
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hseq : ∀ n, (u n) x = (u n) 0 + ∫ s in (0 : ℝ)..x, (u n).derivBCF s := fun n ↦ by
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (u n).hasDerivAt s) ((u n).derivBCF.continuous.intervalIntegrable 0 x)
      change (u n).toBCF x = (u n).toBCF 0 + ∫ s in (0 : ℝ)..x, (u n).derivBCF s
      linarith
    have hlhs' : Tendsto (fun n ↦ (u n) x) atTop (𝓝 (f₀ 0 + ∫ s in (0 : ℝ)..x, f₁ s)) :=
      (hv.add hrhs).congr (fun n ↦ (hseq n).symm)
    exact tendsto_nhds_unique hlhs hlhs'
  have hderiv : ∀ x : ℝ, HasDerivAt f₀ (f₁ x) x := fun x ↦ by
    have hfun : (f₀ : ℝ → ℝ) = fun t ↦ f₀ 0 + ∫ s in (0 : ℝ)..t, f₁ s := funext hftc_lim
    rw [hfun]
    exact (intervalIntegral.integral_hasDerivAt_right (f₁.continuous.intervalIntegrable 0 x)
      f₁.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      f₁.continuous.continuousAt).const_add (f₀ 0)
  let lim : BoundedContDiffOne := ⟨f₀, f₁, hderiv⟩
  refine ⟨lim, ?_⟩
  rw [Metric.tendsto_atTop] at hf₀ hf₁ ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hf₀ (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := hf₁ (ε / 2) (half_pos hε)
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_eq, toBCF_sub, derivBCF_sub]
  have h1 : ‖(u n).toBCF - f₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₀ n ((le_max_left N₀ N₁).trans hn)
  have h2 : ‖(u n).derivBCF - f₁‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n ((le_max_right N₀ N₁).trans hn)
  have hlim0 : lim.toBCF = f₀ := rfl
  have hlim1 : lim.derivBCF = f₁ := rfl
  rw [hlim0, hlim1]
  linarith

instance instMeasurableSpace : MeasurableSpace BoundedContDiffOne := borel _

instance instBorelSpace : BorelSpace BoundedContDiffOne := ⟨rfl⟩

end BoundedContDiffOne

/-! ### Section 3: Random variables, sub-`σ`-algebras, and Bochner product lemmas -/

section RandomVariables

/-- A `Y`-valued random variable (`def:randomVar`): a measurable map `Ω → Y`. -/
def IsRandomVariable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (u : Ω → Y) : Prop :=
  Measurable u

theorem isRandomVariable_def {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (u : Ω → Y) : IsRandomVariable u = Measurable u := rfl

@[simp, grind =]
theorem isRandomVariable_iff {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (u : Ω → Y) : IsRandomVariable u ↔ Measurable u := Iff.rfl

/-- A strongly `Y`-valued `μ`-measurable random variable (`def:strongRandomVar`): an a.e.-limit
of `μ`-simple functions, i.e. `MeasureTheory.AEStronglyMeasurable u μ`. -/
def IsStrongRandomVariable {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    (μ : Measure Ω) (u : Ω → Y) : Prop :=
  AEStronglyMeasurable u μ

theorem isStrongRandomVariable_def {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    (μ : Measure Ω) (u : Ω → Y) : IsStrongRandomVariable μ u = AEStronglyMeasurable u μ := rfl

@[simp, grind =]
theorem isStrongRandomVariable_iff {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    (μ : Measure Ω) (u : Ω → Y) : IsStrongRandomVariable μ u ↔ AEStronglyMeasurable u μ :=
  Iff.rfl

/-- When `Y` is second-countable (separable metrizable), every `Y`-valued random variable is a
strong random variable (`rem:strongVsWeak`). -/
theorem isStrongRandomVariable_of_isRandomVariable {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Ω) {u : Ω → Y}
    (hu : IsRandomVariable u) : IsStrongRandomVariable μ u :=
  hu.aestronglyMeasurable

/-- When `Y` is separable metrizable with Borel `σ`-algebra, strong `μ`-measurability is
equivalent to admitting an a.e.-equal `Y`-valued random variable (`rem:strongVsWeak`). -/
theorem isStrongRandomVariable_iff_ae_isRandomVariable {Ω Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Ω) (u : Ω → Y) :
    IsStrongRandomVariable μ u ↔ ∃ u₀ : Ω → Y, IsRandomVariable u₀ ∧ u =ᵐ[μ] u₀ := by
  constructor
  · intro hu
    exact ⟨hu.mk u, hu.stronglyMeasurable_mk.measurable, hu.ae_eq_mk⟩
  · rintro ⟨u₀, hu₀, hae⟩
    exact hu₀.aestronglyMeasurable.congr hae.symm

private theorem aestronglyMeasurable_trim_aux
    {Ω Y : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : Ω → Y} (hf_strong : AEStronglyMeasurable[m₀] f μ)
    (hf_meas : AEMeasurable f (μ.trim hm)) :
    AEStronglyMeasurable f (μ.trim hm) := by
  obtain ⟨t, ht_sep, ht_ae⟩ := hf_strong.isSeparable_ae_range
  let μ' : Measure Ω := μ.trim hm
  have ht_closure_meas : MeasurableSet (closure t) := isClosed_closure.measurableSet
  let g := hf_meas.mk f
  have hg_meas : Measurable g := hf_meas.measurable_mk
  have hfg_trim : f =ᵐ[μ'] g := hf_meas.ae_eq_mk
  have hfg_amb : f =ᵐ[μ] g := ae_of_ae_trim hm hfg_trim
  have hg_mem_amb : Filter.Eventually (fun ω ↦ g ω ∈ closure t) (ae μ) := by
    filter_upwards [ht_ae, hfg_amb] with ω hωt hωeq
    rw [← hωeq]
    exact subset_closure hωt
  have hnull_set : μ {ω | g ω ∉ closure t} = 0 := (ae_iff (μ := μ)).mp hg_mem_amb
  have hg_mem_set : MeasurableSet {ω | g ω ∉ closure t} :=
    (hg_meas ht_closure_meas).compl
  have hnull_trim : μ' {ω | g ω ∉ closure t} = 0 := by
    dsimp only [μ']
    rw [trim_measurableSet_eq hm hg_mem_set]
    exact hnull_set
  have hg_mem_trim : ∀ᵐ ω ∂μ', g ω ∈ closure t := ae_iff.mpr hnull_trim
  have h_ae_mem : ∀ᵐ ω ∂μ', f ω ∈ closure t := by
    filter_upwards [hg_mem_trim, hfg_trim] with ω hωg hωeq
    rw [hωeq]
    exact hωg
  exact aestronglyMeasurable_iff_aemeasurable_separable.mpr ⟨hf_meas, closure t, ht_sep.closure,
    h_ae_mem⟩

/-- On any metric Borel codomain `Y` (even non-separable, such as `BC¹(ℝ)`), if `f` is strongly
`μ`-measurable with respect to `m₀` and a.e.-measurable with respect to a sub-`σ`-algebra
`m ≤ m₀`, then `f` is strongly measurable with respect to `m` for `μ.trim hm`. -/
theorem aestronglyMeasurable_trim_of_aestronglyMeasurable_of_aemeasurable
    {Ω Y : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} (hm : m ≤ m₀)
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : Ω → Y} (hf_strong : AEStronglyMeasurable f μ)
    (hf_meas : AEMeasurable[m] f (μ.trim hm)) :
    AEStronglyMeasurable[m] f (μ.trim hm) :=
  @aestronglyMeasurable_trim_aux Ω Y m₀ m μ hm _ _ _ _ f hf_strong hf_meas

private theorem prod_trim_eq_trim_prod_aux {Ω₁ Ω₂ : Type*}
    {m₁₀ : MeasurableSpace Ω₁} {m₂₀ : MeasurableSpace Ω₂}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure[m₁₀] Ω₁} {μ₂ : Measure[m₂₀] Ω₂}
    [@IsFiniteMeasure Ω₁ m₁₀ μ₁] [@IsFiniteMeasure Ω₂ m₂₀ μ₂]
    (hm₁ : m₁ ≤ m₁₀) (hm₂ : m₂ ≤ m₂₀) :
    (μ₁.trim hm₁).prod (μ₂.trim hm₂) =
      @Measure.trim (Ω₁ × Ω₂) (m₁.prod m₂) (m₁₀.prod m₂₀)
        (@Measure.prod Ω₁ Ω₂ m₁₀ m₂₀ μ₁ μ₂) (MeasurableSpace.prod_mono hm₁ hm₂) := by
  have hfin₁ : IsFiniteMeasure (μ₁.trim hm₁) := by
    refine ⟨?_⟩
    rw [trim_measurableSet_eq hm₁ MeasurableSet.univ]
    exact @measure_lt_top Ω₁ m₁₀ μ₁ _ Set.univ
  have hfin₂ : IsFiniteMeasure (μ₂.trim hm₂) := by
    refine ⟨?_⟩
    rw [trim_measurableSet_eq hm₂ MeasurableSet.univ]
    exact @measure_lt_top Ω₂ m₂₀ μ₂ _ Set.univ
  have hfin_prod : IsFiniteMeasure ((μ₁.trim hm₁).prod (μ₂.trim hm₂)) :=
    @Measure.prod.instIsFiniteMeasure Ω₁ Ω₂ m₁ m₂ (μ₁.trim hm₁) (μ₂.trim hm₂) hfin₁ hfin₂
  refine @Measure.ext_prod Ω₁ Ω₂ m₁ m₂ _ _ hfin_prod fun {s t} hs ht ↦ ?_
  have hst_m : @MeasurableSet (Ω₁ × Ω₂) (m₁.prod m₂) (s ×ˢ t) := hs.prod ht
  have hsf₂ : SFinite (μ₂.trim hm₂) := inferInstance
  rw [Measure.prod_prod,
    @trim_measurableSet_eq (Ω₁ × Ω₂) (m₁.prod m₂) (m₁₀.prod m₂₀)
      (@Measure.prod Ω₁ Ω₂ m₁₀ m₂₀ μ₁ μ₂) (s ×ˢ t) (MeasurableSpace.prod_mono hm₁ hm₂) hst_m,
    @Measure.prod_prod Ω₁ Ω₂ m₁₀ m₂₀ μ₁ μ₂ _,
    @trim_measurableSet_eq Ω₁ m₁ m₁₀ μ₁ s hm₁ hs,
    @trim_measurableSet_eq Ω₂ m₂ m₂₀ μ₂ t hm₂ ht]

/-- Product of trimmed measures equals the trim of the product measure on finite measure spaces. -/
theorem prod_trim_eq_trim_prod {Ω₁ Ω₂ : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    [m₁₀ : MeasurableSpace Ω₁] [m₂₀ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hm₁ : m₁ ≤ m₁₀) (hm₂ : m₂ ≤ m₂₀) :
    @Measure.prod Ω₁ Ω₂ m₁ m₂ (μ₁.trim hm₁) (μ₂.trim hm₂) =
      (μ₁.prod μ₂).trim (MeasurableSpace.prod_mono hm₁ hm₂) :=
  @prod_trim_eq_trim_prod_aux Ω₁ Ω₂ m₁₀ m₂₀ m₁ m₂ μ₁ μ₂ _ _ hm₁ hm₂

/-- Product of independent `L^p` functions on a product probability space belongs to `L^p`. -/
theorem memLp_mul_prod_of_memLp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₂]
    {p : ℝ≥0∞} {f : Ω₁ → ℝ} {g : Ω₂ → ℝ}
    (hf : MemLp f p μ₁) (hg : MemLp g p μ₂) :
    MemLp (fun z : Ω₁ × Ω₂ ↦ f z.1 * g z.2) p (μ₁.prod μ₂) := by
  rw [memLp_iff]
  have hmeas : AEStronglyMeasurable (fun z : Ω₁ × Ω₂ ↦ f z.1 * g z.2) (μ₁.prod μ₂) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hmeas]
    exact ENNReal.zero_lt_top
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top hmeas]
    have hfa : ∀ᵐ x ∂μ₁, ‖f x‖ₑ ≤ eLpNorm f (∞ : ℝ≥0∞) μ₁ := by
      rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    have hga : ∀ᵐ y ∂μ₂, ‖g y‖ₑ ≤ eLpNorm g (∞ : ℝ≥0∞) μ₂ := by
      rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    have hprod : ∀ᵐ z ∂(μ₁.prod μ₂),
        ‖f z.1 * g z.2‖ₑ ≤ eLpNorm f (∞ : ℝ≥0∞) μ₁ * eLpNorm g (∞ : ℝ≥0∞) μ₂ := by
      have hf' := Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂) |>.ae hfa
      have hg' := Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂) |>.ae hga
      filter_upwards [hf', hg'] with z hzx hzy
      simpa only [eNorm_mul] using mul_le_mul' hzx hzy
    exact (eLpNormEssSup_le_of_ae_eNorm_bound hprod).trans_lt
      (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hlp_eq : eLpNorm (fun z : Ω₁ × Ω₂ ↦ f z.1 * g z.2) p (μ₁.prod μ₂) ^ p.toReal =
        ∫⁻ z, ‖f z.1 * g z.2‖ₑ ^ p.toReal ∂(μ₁.prod μ₂) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, one_div,
        ENNReal.rpow_inv_rpow hp_pos.ne']
    have hl_mul : ∫⁻ z, ‖f z.1 * g z.2‖ₑ ^ p.toReal ∂(μ₁.prod μ₂) =
        (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ₁) * (∫⁻ y, ‖g y‖ₑ ^ p.toReal ∂μ₂) := by
      have heq : (fun z : Ω₁ × Ω₂ ↦ ‖f z.1 * g z.2‖ₑ ^ p.toReal) =
          fun z ↦ ‖f z.1‖ₑ ^ p.toReal * ‖g z.2‖ₑ ^ p.toReal := by
        ext z; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [heq]
      exact lintegral_prod_mul (hf.aemeasurable.eNorm.pow_const p.toReal)
        (hg.aemeasurable.eNorm.pow_const p.toReal)
    have hfin₁ : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ₁ < (∞ : ℝ≥0∞) := by
      have h := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable] at h
      calc ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ₁
          = ((∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ₁) ^ (1 / p.toReal)) ^ p.toReal := by
            rw [one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
        _ < (∞ : ℝ≥0∞) := ENNReal.rpow_lt_top_of_nonneg hp_pos.le h.ne
    have hfin₂ : ∫⁻ y, ‖g y‖ₑ ^ p.toReal ∂μ₂ < (∞ : ℝ≥0∞) := by
      have h := hg.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg.aestronglyMeasurable] at h
      calc ∫⁻ y, ‖g y‖ₑ ^ p.toReal ∂μ₂
          = ((∫⁻ y, ‖g y‖ₑ ^ p.toReal ∂μ₂) ^ (1 / p.toReal)) ^ p.toReal := by
            rw [one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
        _ < (∞ : ℝ≥0∞) := ENNReal.rpow_lt_top_of_nonneg hp_pos.le h.ne
    rw [lt_top_iff_ne_top]
    intro htop
    have htop' :
        eLpNorm (fun z : Ω₁ × Ω₂ ↦ f z.1 * g z.2) p (μ₁.prod μ₂) ^ p.toReal = (∞ : ℝ≥0∞) := by
      rw [htop, ENNReal.top_rpow_of_pos hp_pos]
    rw [hlp_eq, hl_mul] at htop'
    exact (ENNReal.mul_lt_top hfin₁ hfin₂).ne htop'

end RandomVariables

end Papers.arxiv_2505_16343
