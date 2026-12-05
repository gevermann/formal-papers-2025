module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, Fei Lu, "Automatic reproducing
   kernel and regularization for learning convolution kernels", arXiv:2507.11944 (v1),
   https://arxiv.org/abs/2507.11944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-!
# Definitions: Exploration Measure, Automatic Reproducing Kernel, and Integral Operator

Foundational definitions for the data-adaptive reproducing kernel framework of Li and Lu
(`arXiv:2507.11944`, Sections 1.1 and 2.1–2.2): the linear deconvolution forward operator
`forwardOp`, empirical quadratic loss `empiricalLoss`, regularity assumption
`IsUniformlyBounded` (Assumption 1), exploration measure `explorationMeasure` (Definition 1),
automatic reproducing kernel `autoKernel` (Definition 2), normalized features `normalizedFeature`,
synthesis operator `featureSynthesisOp`, and integral operator `integralOp`.

## Main declarations

* `Papers.arxiv_2507_11944.IsUniformlyBounded` — Assumption 1 (`assumption`).
* `Papers.arxiv_2507_11944.forwardOp`, `Papers.arxiv_2507_11944.empiricalLoss` — Eqs. (1), (2).
* `Papers.arxiv_2507_11944.normalizationConst`, `Papers.arxiv_2507_11944.explorationDensity`,
  `Papers.arxiv_2507_11944.explorationMeasure` — Definition 1 (`def:rho`).
* `Papers.arxiv_2507_11944.rawKernel`, `Papers.arxiv_2507_11944.autoKernel` — Definition 2
  (`def:Gbar`).
* `Papers.arxiv_2507_11944.normalizedFeature`, `Papers.arxiv_2507_11944.normalizedFeatureLp`
* `Papers.arxiv_2507_11944.featureSynthesisOp`, `Papers.arxiv_2507_11944.integralOp`
-/

public section

namespace Papers.arxiv_2507_11944

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

variable {n₀ J : ℕ}

/-! ### 1. Regularity assumption, forward operator, and empirical loss -/

/-- Uniform boundedness and measurability of the semi-continuum feature functions
`{g[u_k](x_j, ·)}` on `S = [0, 1]` (Assumption 1, `auto_kernel_Operator.tex:316-318`). -/
def IsUniformlyBounded (g : Fin n₀ → Fin J → ℝ → ℝ) : Prop :=
  (∀ k j, Measurable (g k j)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k j, ∀ s ∈ Set.Icc (0 : ℝ) 1, |g k j s| ≤ C

/-- Definitional expansion of `IsUniformlyBounded`. -/
theorem isUniformlyBounded_def (g : Fin n₀ → Fin J → ℝ → ℝ) :
    IsUniformlyBounded g ↔
      (∀ k j, Measurable (g k j)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ k j, ∀ s ∈ Set.Icc (0 : ℝ) 1, |g k j s| ≤ C := by
  rfl

@[simp] theorem isUniformlyBounded_iff {g : Fin n₀ → Fin J → ℝ → ℝ} :
    IsUniformlyBounded g ↔
      (∀ k j, Measurable (g k j)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ k j, ∀ s ∈ Set.Icc (0 : ℝ) 1, |g k j s| ≤ C := by
  rfl

/-- Measurability of each component `g k j` under `IsUniformlyBounded`. -/
theorem IsUniformlyBounded.measurable {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (k : Fin n₀) (j : Fin J) : Measurable (g k j) :=
  hg.1 k j

/-- Existence of a uniform bound `C ≥ 0` on `[0, 1]` under `IsUniformlyBounded`. -/
theorem IsUniformlyBounded.exists_bound {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k j, ∀ s ∈ Set.Icc (0 : ℝ) 1, |g k j s| ≤ C :=
  hg.2

/-- Each `g k j` is integrable on `[0, 1]` under `IsUniformlyBounded`. -/
theorem IsUniformlyBounded.integrableOn_Icc {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (k : Fin n₀) (j : Fin J) :
    IntegrableOn (g k j) (Set.Icc (0 : ℝ) 1) volume := by
  obtain ⟨C, _, hC⟩ := hg.exists_bound
  have hmeas : AEStronglyMeasurable (g k j) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (hg.measurable k j).aestronglyMeasurable
  have hfin : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
  refine Integrable.mono' (integrableOn_const hfin.ne) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa [Real.norm_eq_abs] using hC k j s hs

/-- Each `|g k j|` is integrable on `[0, 1]` under `IsUniformlyBounded`. -/
theorem IsUniformlyBounded.integrableOn_abs_Icc {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (k : Fin n₀) (j : Fin J) :
    IntegrableOn (fun s ↦ |g k j s|) (Set.Icc (0 : ℝ) 1) volume :=
  (hg.integrableOn_Icc k j).norm

/-- Linear forward operator `R_φ[u_k](x_j) = ∫_{[0,1]} φ(s) g[u_k](x_j, s) ds`
(eq. (1), `auto_kernel_Operator.tex:224`). -/
noncomputable def forwardOp (g : Fin n₀ → Fin J → ℝ → ℝ) (φ : ℝ → ℝ)
    (k : Fin n₀) (j : Fin J) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) 1, φ s * g k j s

/-- Definitional expansion of `forwardOp`. -/
theorem forwardOp_def (g : Fin n₀ → Fin J → ℝ → ℝ) (φ : ℝ → ℝ)
    (k : Fin n₀) (j : Fin J) :
    forwardOp g φ k j = ∫ s in Set.Icc (0 : ℝ) 1, φ s * g k j s := by
  rfl

/-- Empirical quadratic loss `E_D(φ) = (1 / (n₀ J)) ∑_{k,j} |R_φ[u_k](x_j) - f_k(x_j)|^2`
on the uniform observation mesh with `Δx = 1/J` (eq. (2), `auto_kernel_Operator.tex:327`). -/
noncomputable def empiricalLoss (g : Fin n₀ → Fin J → ℝ → ℝ)
    (f : Fin n₀ → Fin J → ℝ) (φ : ℝ → ℝ) : ℝ :=
  (1 / ((n₀ : ℝ) * (J : ℝ))) * ∑ k : Fin n₀, ∑ j : Fin J, (forwardOp g φ k j - f k j) ^ 2

/-- Definitional expansion of `empiricalLoss`. -/
theorem empiricalLoss_def (g : Fin n₀ → Fin J → ℝ → ℝ)
    (f : Fin n₀ → Fin J → ℝ) (φ : ℝ → ℝ) :
    empiricalLoss g f φ =
      (1 / ((n₀ : ℝ) * (J : ℝ))) *
        ∑ k : Fin n₀, ∑ j : Fin J, (forwardOp g φ k j - f k j) ^ 2 := by
  rfl

/-! ### 2. Exploration measure (Definition 1) -/

/-- Normalization constant `Z = (1 / (n₀ J)) ∑_{k,j} ∫_{[0,1]} |g[u_k](x_j, s)| ds`
(Definition 1, `auto_kernel_Operator.tex:351`). -/
noncomputable def normalizationConst (g : Fin n₀ → Fin J → ℝ → ℝ) : ℝ :=
  (1 / ((n₀ : ℝ) * (J : ℝ))) * ∑ k : Fin n₀, ∑ j : Fin J, ∫ s in Set.Icc (0 : ℝ) 1, |g k j s|

/-- Definitional expansion of `normalizationConst`. -/
theorem normalizationConst_def (g : Fin n₀ → Fin J → ℝ → ℝ) :
    normalizationConst g =
      (1 / ((n₀ : ℝ) * (J : ℝ))) *
        ∑ k : Fin n₀, ∑ j : Fin J, ∫ s in Set.Icc (0 : ℝ) 1, |g k j s| := by
  rfl

/-- The normalization constant `Z` is always nonnegative. -/
theorem normalizationConst_nonneg (g : Fin n₀ → Fin J → ℝ → ℝ) :
    0 ≤ normalizationConst g := by
  rw [normalizationConst_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact integral_nonneg fun s ↦ abs_nonneg _

/-- Exploration density `ρ̇(s) = (1 / (n₀ J Z)) ∑_{k,j} |g[u_k](x_j, s)|`
(Definition 1, eq. (3), `auto_kernel_Operator.tex:349`). -/
noncomputable def explorationDensity (g : Fin n₀ → Fin J → ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / ((n₀ : ℝ) * (J : ℝ) * normalizationConst g)) *
    ∑ k : Fin n₀, ∑ j : Fin J, |g k j s|

/-- Definitional expansion of `explorationDensity`. -/
theorem explorationDensity_def (g : Fin n₀ → Fin J → ℝ → ℝ) (s : ℝ) :
    explorationDensity g s =
      (1 / ((n₀ : ℝ) * (J : ℝ) * normalizationConst g)) *
        ∑ k : Fin n₀, ∑ j : Fin J, |g k j s| := by
  rfl

/-- The exploration density `ρ̇(s)` is nonnegative everywhere. -/
theorem explorationDensity_nonneg (g : Fin n₀ → Fin J → ℝ → ℝ) (s : ℝ) :
    0 ≤ explorationDensity g s := by
  rw [explorationDensity_def]
  have hZ : 0 ≤ normalizationConst g := normalizationConst_nonneg g
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact abs_nonneg _

/-- Measurability of the exploration density under `IsUniformlyBounded`. -/
theorem measurable_explorationDensity {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) : Measurable (explorationDensity g) := by
  unfold explorationDensity
  refine measurable_const.mul
    (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_)
  exact continuous_abs.measurable.comp (hg.measurable k j)

/-- Integrability of `explorationDensity g` on `[0, 1]`. -/
theorem integrableOn_explorationDensity_Icc {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) :
    IntegrableOn (explorationDensity g) (Set.Icc (0 : ℝ) 1) volume := by
  unfold explorationDensity
  refine (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
  exact hg.integrableOn_abs_Icc k j

/-- The exploration density integrates to `1` on `[0, 1]` whenever `Z > 0`. -/
theorem integral_explorationDensity_Icc [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) :
    ∫ s in Set.Icc (0 : ℝ) 1, explorationDensity g s = 1 := by
  have hn₀ : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n₀)
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  have hZne : normalizationConst g ≠ 0 := hZ.ne'
  calc
    ∫ s in Set.Icc (0 : ℝ) 1, explorationDensity g s
        = (1 / ((n₀ : ℝ) * (J : ℝ) * normalizationConst g)) *
            ∫ s in Set.Icc (0 : ℝ) 1, ∑ k : Fin n₀, ∑ j : Fin J, |g k j s| := by
          simp only [explorationDensity_def, integral_const_mul]
    _ = (1 / ((n₀ : ℝ) * (J : ℝ) * normalizationConst g)) *
          ∑ k : Fin n₀, ∑ j : Fin J, ∫ s in Set.Icc (0 : ℝ) 1, |g k j s| := by
          congr 1
          rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
            hg.integrableOn_abs_Icc k j]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ hg.integrableOn_abs_Icc k j]
    _ = 1 := by
          have hsum : ∑ k : Fin n₀, ∑ j : Fin J, ∫ s in Set.Icc (0 : ℝ) 1, |g k j s| =
              (n₀ : ℝ) * (J : ℝ) * normalizationConst g := by
            rw [normalizationConst_def]
            field_simp [hn₀, hJ]
          rw [hsum]
          field_simp [hn₀, hJ, hZne]

/-- Pointwise dominance: `|g k j s| ≤ n₀ J Z · ρ̇(s)`. -/
theorem abs_le_mul_explorationDensity [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hZ : 0 < normalizationConst g) (k : Fin n₀) (j : Fin J) (s : ℝ) :
    |g k j s| ≤ (n₀ : ℝ) * (J : ℝ) * normalizationConst g * explorationDensity g s := by
  have hn₀ : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n₀))
  have hJ : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne J))
  have hpos : 0 < (n₀ : ℝ) * (J : ℝ) * normalizationConst g := by positivity
  rw [explorationDensity_def, ← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]
  have h1 : |g k j s| ≤ ∑ j' : Fin J, |g k j' s| :=
    Finset.single_le_sum (f := fun j' ↦ |g k j' s|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin J, |g k j' s| ≤ ∑ k' : Fin n₀, ∑ j' : Fin J, |g k' j' s| :=
    Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin J, |g k' j' s|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
  exact h1.trans h2

/-- Wherever `ρ̇(s) = 0`, every `g k j s` vanishes (for `Z > 0`). -/
theorem eq_zero_of_explorationDensity_eq_zero [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hZ : 0 < normalizationConst g) {s : ℝ} (hs : explorationDensity g s = 0)
    (k : Fin n₀) (j : Fin J) : g k j s = 0 := by
  have h := abs_le_mul_explorationDensity hZ k j s
  rw [hs, mul_zero] at h
  exact abs_nonpos_iff.mp h

/-- Exploration measure `ρ` on `[0, 1]` with density `ρ̇` with respect to Lebesgue measure
(Definition 1, `auto_kernel_Operator.tex:345-352`). -/
noncomputable def explorationMeasure (g : Fin n₀ → Fin J → ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
    (fun s ↦ ENNReal.ofReal (explorationDensity g s))

/-- Definitional expansion of `explorationMeasure`. -/
theorem explorationMeasure_def (g : Fin n₀ → Fin J → ℝ → ℝ) :
    explorationMeasure g =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun s ↦ ENNReal.ofReal (explorationDensity g s)) := by
  rfl

/-- Total mass of the exploration measure is `1` whenever `Z > 0`. -/
theorem explorationMeasure_univ [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) :
    explorationMeasure g Set.univ = 1 := by
  rw [explorationMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrableOn_explorationDensity_Icc hg
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun s ↦ explorationDensity_nonneg g s),
    integral_explorationDensity_Icc hg hZ, ENNReal.ofReal_one]

/-- The exploration measure `ρ` is a probability measure whenever `Z > 0`. -/
theorem isProbabilityMeasure_explorationMeasure [NeZero n₀] [NeZero J]
    {g : Fin n₀ → Fin J → ℝ → ℝ} (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) :
    IsProbabilityMeasure (explorationMeasure g) :=
  ⟨explorationMeasure_univ hg hZ⟩

/-- Integrating against `explorationMeasure g` equals integrating against `ρ̇(s) ds` on `[0, 1]`. -/
theorem integral_explorationMeasure_eq {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (h : ℝ → ℝ) :
    ∫ s, h s ∂explorationMeasure g =
      ∫ s in Set.Icc (0 : ℝ) 1, explorationDensity g s * h s := by
  rw [explorationMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_explorationDensity hg).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (explorationDensity_nonneg g s), smul_eq_mul]

/-! ### 3. Automatic reproducing kernel (Definition 2) and normalized features -/

/-- Unnormalized covariance kernel `G(s, s') = (1 / (n₀ J)) ∑_{k,j} g[u_k](x_j, s) g[u_k](x_j, s')`
(eq. (4), `auto_kernel_Operator.tex:364`). -/
noncomputable def rawKernel (g : Fin n₀ → Fin J → ℝ → ℝ) (s s' : ℝ) : ℝ :=
  (1 / ((n₀ : ℝ) * (J : ℝ))) * ∑ k : Fin n₀, ∑ j : Fin J, g k j s * g k j s'

/-- Definitional expansion of `rawKernel`. -/
theorem rawKernel_def (g : Fin n₀ → Fin J → ℝ → ℝ) (s s' : ℝ) :
    rawKernel g s s' =
      (1 / ((n₀ : ℝ) * (J : ℝ))) * ∑ k : Fin n₀, ∑ j : Fin J, g k j s * g k j s' := by
  rfl

/-- Automatic reproducing kernel `Ḡ(s, s') = (G(s, s') / (ρ̇(s) ρ̇(s'))) 1_{ρ̇(s)ρ̇(s') > 0}`
(Definition 2, eq. (4), `auto_kernel_Operator.tex:358-368`). -/
noncomputable def autoKernel (g : Fin n₀ → Fin J → ℝ → ℝ) (s s' : ℝ) : ℝ :=
  if 0 < explorationDensity g s * explorationDensity g s' then
    rawKernel g s s' / (explorationDensity g s * explorationDensity g s')
  else 0

/-- Definitional expansion of `autoKernel`. -/
theorem autoKernel_def (g : Fin n₀ → Fin J → ℝ → ℝ) (s s' : ℝ) :
    autoKernel g s s' =
      if 0 < explorationDensity g s * explorationDensity g s' then
        rawKernel g s s' / (explorationDensity g s * explorationDensity g s')
      else 0 := by
  rfl

/-- Normalized feature function `g̃_{kj}(s) = (g[u_k](x_j, s) / ρ̇(s)) 1_{ρ̇(s) > 0}`
(`auto_kernel_Operator.tex:438`). -/
noncomputable def normalizedFeature (g : Fin n₀ → Fin J → ℝ → ℝ)
    (k : Fin n₀) (j : Fin J) (s : ℝ) : ℝ :=
  if 0 < explorationDensity g s then g k j s / explorationDensity g s else 0

/-- Definitional expansion of `normalizedFeature`. -/
theorem normalizedFeature_def (g : Fin n₀ → Fin J → ℝ → ℝ)
    (k : Fin n₀) (j : Fin J) (s : ℝ) :
    normalizedFeature g k j s =
      if 0 < explorationDensity g s then g k j s / explorationDensity g s else 0 := by
  rfl

/-- Multiplication identity `g̃_{kj}(s) · ρ̇(s) = g_{kj}(s)` everywhere when `Z > 0`. -/
theorem normalizedFeature_mul_explorationDensity [NeZero n₀] [NeZero J]
    {g : Fin n₀ → Fin J → ℝ → ℝ} (hZ : 0 < normalizationConst g)
    (k : Fin n₀) (j : Fin J) (s : ℝ) :
    normalizedFeature g k j s * explorationDensity g s = g k j s := by
  rw [normalizedFeature_def]
  split_ifs with h
  · exact div_mul_cancel₀ _ h.ne'
  · have h0 : explorationDensity g s = 0 :=
      le_antisymm (not_lt.mp h) (explorationDensity_nonneg g s)
    rw [zero_mul, eq_zero_of_explorationDensity_eq_zero hZ h0 k j]

/-- Uniform pointwise bound `|g̃_{kj}(s)| ≤ n₀ J Z`. -/
theorem abs_normalizedFeature_le [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hZ : 0 < normalizationConst g) (k : Fin n₀) (j : Fin J) (s : ℝ) :
    |normalizedFeature g k j s| ≤ (n₀ : ℝ) * (J : ℝ) * normalizationConst g := by
  rw [normalizedFeature_def]
  split_ifs with h
  · rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    exact abs_le_mul_explorationDensity hZ k j s
  · rw [abs_zero]
    positivity

/-- Measurability of each normalized feature `g̃_{kj}` under `IsUniformlyBounded`. -/
theorem measurable_normalizedFeature {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (k : Fin n₀) (j : Fin J) :
    Measurable (normalizedFeature g k j) := by
  unfold normalizedFeature
  refine Measurable.ite ?_ ((hg.measurable k j).div (measurable_explorationDensity hg))
    measurable_const
  exact measurableSet_lt measurable_const (measurable_explorationDensity hg)

/-- Exact finite-rank factorization `Ḡ(s, s') = (1 / (n₀ J)) ∑_{k,j} g̃_{kj}(s) g̃_{kj}(s')`. -/
theorem autoKernel_eq_sum_normalizedFeature (g : Fin n₀ → Fin J → ℝ → ℝ) (s s' : ℝ) :
    autoKernel g s s' =
      (1 / ((n₀ : ℝ) * (J : ℝ))) *
        ∑ k : Fin n₀, ∑ j : Fin J, normalizedFeature g k j s * normalizedFeature g k j s' := by
  have hs : 0 ≤ explorationDensity g s := explorationDensity_nonneg g s
  have hs' : 0 ≤ explorationDensity g s' := explorationDensity_nonneg g s'
  rw [autoKernel_def]
  by_cases h1 : 0 < explorationDensity g s
  · by_cases h2 : 0 < explorationDensity g s'
    · have hprod : 0 < explorationDensity g s * explorationDensity g s' := mul_pos h1 h2
      rw [ite_eq_left hprod, rawKernel_def, mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [normalizedFeature_def, normalizedFeature_def, ite_eq_left h1, ite_eq_left h2,
        div_mul_div_comm]
    · have h20 : explorationDensity g s' = 0 := le_antisymm (not_lt.mp h2) hs'
      have hprod : ¬ 0 < explorationDensity g s * explorationDensity g s' := by simp [h20]
      rw [ite_eq_right hprod]
      simp [normalizedFeature_def, h2]
  · have h10 : explorationDensity g s = 0 := le_antisymm (not_lt.mp h1) hs
    have hprod : ¬ 0 < explorationDensity g s * explorationDensity g s' := by simp [h10]
    rw [ite_eq_right hprod]
    simp [normalizedFeature_def, h1]

/-- Symmetry of the automatic reproducing kernel `Ḡ(s, s') = Ḡ(s', s)` (Lemma 1(a)). -/
theorem autoKernel_symm (g : Fin n₀ → Fin J → ℝ → ℝ) (s s' : ℝ) :
    autoKernel g s s' = autoKernel g s' s := by
  rw [autoKernel_eq_sum_normalizedFeature, autoKernel_eq_sum_normalizedFeature]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Positive semidefiniteness of `Ḡ` on `[0, 1] × [0, 1]` as a `Matrix.PosSemidef` kernel. -/
theorem autoKernel_posSemidef (g : Fin n₀ → Fin J → ℝ → ℝ) :
    Matrix.PosSemidef (Matrix.of fun s s' : Set.Icc (0 : ℝ) 1 ↦ autoKernel g s.1 s'.1) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext s s'
    simp [Matrix.conjTranspose_apply, autoKernel_symm]
  · have hdot :
        (x.sum fun s cs ↦ x.sum fun s' cs' ↦
          star cs * (Matrix.of fun s s' : Set.Icc (0 : ℝ) 1 ↦ autoKernel g s.1 s'.1) s s' * cs') =
        (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ∑ k : Fin n₀, ∑ j : Fin J,
            (∑ s ∈ x.support, x s * normalizedFeature g k j s.1) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, Matrix.of_apply, autoKernel_eq_sum_normalizedFeature]
      calc
        ∑ s ∈ x.support, ∑ s' ∈ x.support,
            x s * ((1 / ((n₀ : ℝ) * (J : ℝ))) *
              ∑ k : Fin n₀, ∑ j : Fin J,
                normalizedFeature g k j s.1 * normalizedFeature g k j s'.1) * x s'
            = ∑ s ∈ x.support, ∑ s' ∈ x.support, ∑ k : Fin n₀, ∑ j : Fin J,
                (1 / ((n₀ : ℝ) * (J : ℝ))) *
                  (x s * normalizedFeature g k j s.1 * (x s' * normalizedFeature g k j s'.1)) := by
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = ∑ k : Fin n₀, ∑ j : Fin J, ∑ s ∈ x.support, ∑ s' ∈ x.support,
                (1 / ((n₀ : ℝ) * (J : ℝ))) *
                  (x s * normalizedFeature g k j s.1 * (x s' * normalizedFeature g k j s'.1)) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext s'; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
        _ = (1 / ((n₀ : ℝ) * (J : ℝ))) *
              ∑ k : Fin n₀, ∑ j : Fin J,
                (∑ s ∈ x.support, x s * normalizedFeature g k j s.1) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [hdot]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### 4. `L^2_ρ` embedding of normalized features, synthesis operator, and `L_{Ḡ}` -/

/-- Each normalized feature `g̃_{kj}` lies in `L^2_ρ` (in fact `L^∞_ρ`). -/
theorem memLp_normalizedFeature [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) (k : Fin n₀) (j : Fin J) :
    MemLp (normalizedFeature g k j) 2 (explorationMeasure g) := by
  have : IsProbabilityMeasure (explorationMeasure g) :=
    isProbabilityMeasure_explorationMeasure hg hZ
  refine MemLp.of_bound (measurable_normalizedFeature hg k j).aestronglyMeasurable
    ((n₀ : ℝ) * (J : ℝ) * normalizationConst g) (ae_of_all _ fun s ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_normalizedFeature_le hZ k j s

/-- The `L^2_ρ` class of the normalized feature `g̃_{kj}`. -/
noncomputable def normalizedFeatureLp [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) (k : Fin n₀) (j : Fin J) :
    Lp ℝ 2 (explorationMeasure g) :=
  (memLp_normalizedFeature hg hZ k j).toLp (normalizedFeature g k j)

/-- A.e. evaluation of `normalizedFeatureLp`. -/
theorem normalizedFeatureLp_coeFn_ae [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) (k : Fin n₀) (j : Fin J) :
    (normalizedFeatureLp hg hZ k j : ℝ → ℝ) =ᵐ[explorationMeasure g]
      normalizedFeature g k j :=
  MemLp.coeFn_toLp (memLp_normalizedFeature hg hZ k j)

/-- Forward operator identity `R_φ[u_k](x_j) = ⟨φ, g̃_{kj}⟩_{L^2_ρ}` for every `φ ∈ L^2_ρ`. -/
theorem forwardOp_eq_inner_normalizedFeatureLp [NeZero n₀] [NeZero J]
    {g : Fin n₀ → Fin J → ℝ → ℝ} (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)
    (φ : Lp ℝ 2 (explorationMeasure g)) (k : Fin n₀) (j : Fin J) :
    forwardOp g (φ : ℝ → ℝ) k j = ⟪φ, normalizedFeatureLp hg hZ k j⟫_ℝ := by
  rw [L2.inner_def]
  have hae : (fun s ↦ ⟪(φ : ℝ → ℝ) s, (normalizedFeatureLp hg hZ k j : ℝ → ℝ) s⟫_ℝ) =ᵐ[
      explorationMeasure g]
      fun s ↦ (φ : ℝ → ℝ) s * normalizedFeature g k j s := by
    filter_upwards [normalizedFeatureLp_coeFn_ae hg hZ k j] with s hs
    simp [hs, mul_comm]
  rw [integral_congr_ae hae, integral_explorationMeasure_eq hg, forwardOp_def]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  have hmul := normalizedFeature_mul_explorationDensity hZ k j s
  calc
    (φ : ℝ → ℝ) s * g k j s
        = (φ : ℝ → ℝ) s * (normalizedFeature g k j s * explorationDensity g s) := by rw [hmul]
    _ = explorationDensity g s * ((φ : ℝ → ℝ) s * normalizedFeature g k j s) := by ring

/-- Synthesis operator `E : ℝ^{n₀ J} →L[ℝ] L^2_ρ` sending
`c ↦ (n₀ J)^{-1/2} ∑_{k,j} c_{kj} g̃_{kj}`. Its outer product `E ∘L E*` is `L_{Ḡ}`. -/
noncomputable def featureSynthesisOp [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) :
    EuclideanSpace ℝ (Fin n₀ × Fin J) →L[ℝ] Lp ℝ 2 (explorationMeasure g) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦
        (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) •
          ∑ p : Fin n₀ × Fin J, c p • normalizedFeatureLp hg hZ p.1 p.2
      map_add' := fun c₁ c₂ ↦ by
        simp [add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun r c ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
        rw [← Finset.smul_sum, smul_comm] }

/-- Evaluation of `featureSynthesisOp`. -/
@[simp] theorem featureSynthesisOp_apply [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)
    (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    featureSynthesisOp hg hZ c =
      (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) •
        ∑ p : Fin n₀ × Fin J, c p • normalizedFeatureLp hg hZ p.1 p.2 := by
  rfl

/-- Evaluation of the adjoint `E* : L^2_ρ →L[ℝ] ℝ^{n₀ J}` at `(k, j)`. -/
@[simp] theorem featureSynthesisOp_adjoint_apply [NeZero n₀] [NeZero J]
    {g : Fin n₀ → Fin J → ℝ → ℝ} (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)
    (φ : Lp ℝ 2 (explorationMeasure g)) (p : Fin n₀ × Fin J) :
    (featureSynthesisOp hg hZ).adjoint φ p =
      (1 / Real.sqrt ((n₀ : ℝ) * (J : ℝ))) * ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ := by
  have hinner : ⟪(featureSynthesisOp hg hZ).adjoint φ,
      EuclideanSpace.single p (1 : ℝ)⟫_ℝ = (featureSynthesisOp hg hZ).adjoint φ p := by
    simp [EuclideanSpace.inner_single_right]
  rw [← hinner, ContinuousLinearMap.adjoint_inner_left, featureSynthesisOp_apply]
  have hsum :
      ∑ q : Fin n₀ × Fin J,
        (EuclideanSpace.single p (1 : ℝ) q) • normalizedFeatureLp hg hZ q.1 q.2 =
      normalizedFeatureLp hg hZ p.1 p.2 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [EuclideanSpace.single, hqp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [hsum, real_inner_smul_right]

/-- The integral operator `L_{Ḡ} : L^2_ρ →L[ℝ] L^2_ρ` defined by `L_{Ḡ} = E ∘L E*`
(eq. (5), `auto_kernel_Operator.tex:378`). -/
noncomputable def integralOp [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) :
    Lp ℝ 2 (explorationMeasure g) →L[ℝ] Lp ℝ 2 (explorationMeasure g) :=
  (featureSynthesisOp hg hZ).comp (featureSynthesisOp hg hZ).adjoint

/-- Definitional expansion of `integralOp` as `E ∘L E*`. -/
theorem integralOp_def [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g) :
    integralOp hg hZ = (featureSynthesisOp hg hZ).comp (featureSynthesisOp hg hZ).adjoint := by
  rfl

/-- Explicit finite-rank expansion of `L_{Ḡ} φ`. -/
theorem integralOp_apply [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)
    (φ : Lp ℝ 2 (explorationMeasure g)) :
    integralOp hg hZ φ =
      (1 / ((n₀ : ℝ) * (J : ℝ))) •
        ∑ p : Fin n₀ × Fin J,
          ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ • normalizedFeatureLp hg hZ p.1 p.2 := by
  have hpos : (0 : ℝ) ≤ (n₀ : ℝ) * (J : ℝ) := by positivity
  rw [integralOp_def, ContinuousLinearMap.comp_apply, featureSynthesisOp_apply]
  simp_rw [featureSynthesisOp_adjoint_apply, mul_smul, ← Finset.smul_sum, smul_smul]
  congr 1
  rw [one_div_mul_one_div, Real.mul_self_sqrt hpos]

/-- Integral representation `(L_{Ḡ} φ)(s) = ∫ φ(s') Ḡ(s, s') ρ(ds')` for `ρ`-a.e. `s`
(eq. (5), `auto_kernel_Operator.tex:378`). -/
theorem integralOp_ae_eq_integral [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
    (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)
    (φ : Lp ℝ 2 (explorationMeasure g)) :
    ∀ᵐ s ∂explorationMeasure g,
      (integralOp hg hZ φ : ℝ → ℝ) s =
        ∫ s', (φ : ℝ → ℝ) s' * autoKernel g s s' ∂explorationMeasure g := by
  have hsum_ae :
      (integralOp hg hZ φ : ℝ → ℝ) =ᵐ[explorationMeasure g]
        fun s ↦ (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ∑ p : Fin n₀ × Fin J,
            ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ * normalizedFeature g p.1 p.2 s := by
    rw [integralOp_apply]
    have h1 := Lp.coeFn_smul (1 / ((n₀ : ℝ) * (J : ℝ)))
      (∑ p : Fin n₀ × Fin J,
        ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ • normalizedFeatureLp hg hZ p.1 p.2)
    have h2 :
        ((∑ p : Fin n₀ × Fin J,
            ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ • normalizedFeatureLp hg hZ p.1 p.2 :
            Lp ℝ 2 (explorationMeasure g)) : ℝ → ℝ) =ᵐ[explorationMeasure g]
          fun s ↦ ∑ p : Fin n₀ × Fin J,
            ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ * normalizedFeature g p.1 p.2 s := by
      have hfin : ∀ (t : Finset (Fin n₀ × Fin J)),
          ((∑ p ∈ t, ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ •
              normalizedFeatureLp hg hZ p.1 p.2 :
              Lp ℝ 2 (explorationMeasure g)) : ℝ → ℝ) =ᵐ[explorationMeasure g]
            fun s ↦ ∑ p ∈ t, ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ *
              normalizedFeature g p.1 p.2 s := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 (explorationMeasure g)] with x hx
          simpa using hx
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hadd := Lp.coeFn_add
            (⟪φ, normalizedFeatureLp hg hZ a.1 a.2⟫_ℝ • normalizedFeatureLp hg hZ a.1 a.2)
            (∑ p ∈ s, ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ •
              normalizedFeatureLp hg hZ p.1 p.2)
          have hsmul := Lp.coeFn_smul ⟪φ, normalizedFeatureLp hg hZ a.1 a.2⟫_ℝ
            (normalizedFeatureLp hg hZ a.1 a.2)
          filter_upwards [hadd, hsmul, normalizedFeatureLp_coeFn_ae hg hZ a.1 a.2, ih]
            with x hxadd hxsmul hxfeat hxih
          rw [hxadd, Pi.add_apply, hxsmul, Pi.smul_apply, smul_eq_mul, hxfeat, hxih,
            Finset.sum_insert ha]
      exact hfin Finset.univ
    filter_upwards [h1, h2] with s hs1 hs2
    rw [hs1, Pi.smul_apply, smul_eq_mul, hs2]
  filter_upwards [hsum_ae] with s hs
  rw [hs]
  have hint : ∀ p : Fin n₀ × Fin J,
      Integrable (fun s' ↦ (φ : ℝ → ℝ) s' *
        (normalizedFeature g p.1 p.2 s * normalizedFeature g p.1 p.2 s'))
        (explorationMeasure g) := by
    intro p
    have hL2 : Integrable (fun s' ↦ (φ : ℝ → ℝ) s' *
        (normalizedFeatureLp hg hZ p.1 p.2 : ℝ → ℝ) s') (explorationMeasure g) :=
      (Lp.memLp φ).integrable_mul (Lp.memLp (normalizedFeatureLp hg hZ p.1 p.2))
    have hL2' : Integrable (fun s' ↦ (φ : ℝ → ℝ) s' * normalizedFeature g p.1 p.2 s')
        (explorationMeasure g) := by
      refine hL2.congr ?_
      filter_upwards [normalizedFeatureLp_coeFn_ae hg hZ p.1 p.2] with s' hs'
      simp [hs']
    simpa [mul_left_comm] using hL2'.const_mul (normalizedFeature g p.1 p.2 s)
  have hrhs :
      ∫ s', (φ : ℝ → ℝ) s' * autoKernel g s s' ∂explorationMeasure g =
        (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ∑ p : Fin n₀ × Fin J,
            ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ * normalizedFeature g p.1 p.2 s := by
    have heq : (fun s' ↦ (φ : ℝ → ℝ) s' * autoKernel g s s') =
        fun s' ↦ (1 / ((n₀ : ℝ) * (J : ℝ))) *
          ∑ p : Fin n₀ × Fin J,
            (φ : ℝ → ℝ) s' * (normalizedFeature g p.1 p.2 s * normalizedFeature g p.1 p.2 s') := by
      ext s'
      rw [autoKernel_eq_sum_normalizedFeature, ← Fintype.sum_prod_type', mul_left_comm,
        Finset.mul_sum]
    rw [heq, integral_const_mul, integral_finsetSum _ fun p _ ↦ hint p]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinner : ⟪φ, normalizedFeatureLp hg hZ p.1 p.2⟫_ℝ =
        ∫ s', (φ : ℝ → ℝ) s' * normalizedFeature g p.1 p.2 s' ∂explorationMeasure g := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [normalizedFeatureLp_coeFn_ae hg hZ p.1 p.2] with s' hs'
      simp [hs', mul_comm]
    rw [hinner, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun s' ↦ ?_)
    ring
  exact hrhs.symm

end Papers.arxiv_2507_11944
