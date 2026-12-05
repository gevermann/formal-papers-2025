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

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.IntegralEquation.HammersteinCollocation.Operators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Papers.arxiv_2505_16343.FunctionSpaces

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Spatial Domain, Phase Spaces, Kernel Spaces, and Neural-Field Operators

Formalizes the spatial domain, phase/kernel Banach spaces, integral operator `H`
(`prop:HMapping`), Nemytskii firing-rate operator `F` (`eq:Nemytskii`), and vector field `N`
(`eq:NDef`) from Section 3 of *Neural Field Equations with random data* (`arXiv:2505.16343`):

1. **Spatial domain and Lebesgue measure (`hyp:domain`)**: compact nonempty subset
   `D : Set (EuclideanSpace ℝ (Fin d))` with induced finite separable measure
   `domainMeasure D := volume.comap Subtype.val` and geometric constant
   `κD D := max 1 √((domainMeasure D).real Set.univ)`.
2. **Phase and kernel Banach spaces (`hyp:phaseSpace`, `WSet`)**: `PhaseChoice` (`.cont` / `.l2`),
   `PhaseSpace D c` (`C(D, ℝ)` or `Lp ℝ 2 (domainMeasure D)`), `KernelSpace D c`
   (`C(D, Lp ℝ 1 (domainMeasure D))` or
   `Lp ℝ 2 ((domainMeasure D).prod (domainMeasure D))`),
   and continuity modulus `kernelModulus` (`ν(h; k)`) with `tendsto_kernelModulus_zero`.
3. **Kernel integral operator (`prop:HMapping`, `eq:HDef`, `eq:TBound`)**: `kernelOp D c`,
   its norm bound `‖kernelOp D c k‖ ≤ ‖k‖`, compactness `IsCompactOperator (kernelOp D c k)`
   (via Arzelà–Ascoli for `C(D)` and `isCompactOperator_hilbertSchmidtIntegralCLM` for `L²(D)`),
   and `TopologicalSpace.SeparableSpace (Set.range (kernelOp D c))`.
4. **Nemytskii operator and vector field (`eq:Nemytskii`, `eq:NDef`)**: `ModelMode` (`.linear`
   for `L = 1`, `.nonlinear` for `L = 0`), `nemytskiiOp`, `vectorField`, and their deterministic
   Lipschitz and norm estimates.

## Main declarations

* `Papers.arxiv_2505_16343.domainMeasure`, `Papers.arxiv_2505_16343.κD`.
* `Papers.arxiv_2505_16343.PhaseChoice`, `Papers.arxiv_2505_16343.PhaseSpace`,
  `Papers.arxiv_2505_16343.KernelSpace`.
* `Papers.arxiv_2505_16343.kernelModulus`,
  `Papers.arxiv_2505_16343.tendsto_kernelModulus_zero`.
* `Papers.arxiv_2505_16343.kernelOp`, `Papers.arxiv_2505_16343.norm_kernelOp_apply_le`,
  `Papers.arxiv_2505_16343.isCompactOperator_kernelOp`,
  `Papers.arxiv_2505_16343.separableSpace_range_kernelOp`.
* `Papers.arxiv_2505_16343.ModelMode`, `Papers.arxiv_2505_16343.nemytskiiOp`,
  `Papers.arxiv_2505_16343.vectorField`.

## Source correspondence

* `hyp:domain` (`manuscript.tex:630-633`): `D : Set (EuclideanSpace ℝ (Fin d))` with
  `[CompactSpace D] [Nonempty D]`.
* `hyp:phaseSpace` (`manuscript.tex:734-739`): `PhaseChoice`, `PhaseSpace`.
* `eq:Nemytskii`, `eq:NDef` (`manuscript.tex:764-775`): `ModelMode`, `nemytskiiOp`, `vectorField`.
* `WSet`, `prop:HMapping`, `eq:HDef`, `eq:TBound` (`manuscript.tex:831-885`): `kernelModulus`,
  `KernelSpace`, `kernelOp`, `norm_kernelOp_apply_le`, `isCompactOperator_kernelOp`,
  `separableSpace_range_kernelOp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2505_16343

/-! ### Section 1: Spatial domain and induced Lebesgue measure (`hyp:domain`) -/

section Domain

/-- Induced Lebesgue measure on a compact domain `D ⊆ ℝ^d` (`hyp:domain`). -/
def domainMeasure {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) : Measure D :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val

theorem isCompact_of_compactSpace {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace D] : IsCompact D :=
  isCompact_iff_compactSpace.mpr ‹_›

theorem domainMeasure_univ_eq_volume {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace D] :
    domainMeasure D Set.univ = volume D := by
  have hclosed : IsClosed D := (isCompact_of_compactSpace D).isClosed
  have hmeas : MeasurableSet D := hclosed.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : D → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEmbedding.subtype_coe hmeas
  rw [domainMeasure, hemb.comap_apply, Subtype.coe_image_univ]

instance instIsFiniteMeasureDomainMeasure {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace D] : IsFiniteMeasure (domainMeasure D) := by
  refine ⟨?_⟩
  rw [domainMeasure_univ_eq_volume]
  exact (isCompact_of_compactSpace D).measure_lt_top

instance instIsSeparableDomainMeasure {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace D] : MeasureTheory.IsSeparable (domainMeasure D) :=
  inferInstance

/-- Geometric embedding constant `κ_D = max 1 (√|D|)` (`prop:kappaEst`). -/
def κD {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  max 1 (Real.sqrt ((domainMeasure D).real Set.univ))

theorem one_le_κD {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) : 1 ≤ κD D :=
  le_max_left _ _

theorem pos_κD {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) : 0 < κD D :=
  lt_of_lt_of_le zero_lt_one (one_le_κD D)

theorem sqrt_domainMeasure_le_κD {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    Real.sqrt ((domainMeasure D).real Set.univ) ≤ κD D :=
  le_max_right _ _

end Domain

/-! ### Section 2: Phase spaces and kernel spaces (`hyp:phaseSpace`, `WSet`) -/

section Spaces

/-- Binary choice of phase space `X ∈ {C(D), L²(D)}` (`hyp:phaseSpace`). -/
inductive PhaseChoice : Type
  | cont : PhaseChoice
  | l2 : PhaseChoice
  deriving DecidableEq

/-- Phase space `X(D)` (`hyp:phaseSpace`): either `C(D, ℝ)` or `L²(D, ℝ)`. -/
abbrev PhaseSpace {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) : PhaseChoice → Type
  | .cont => C(D, ℝ)
  | .l2 => Lp ℝ 2 (domainMeasure D)

namespace PhaseSpace

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

instance instNormedAddCommGroup [CompactSpace D] (c : PhaseChoice) :
    NormedAddCommGroup (PhaseSpace D c) :=
  PhaseChoice.casesOn (motive := fun c ↦ NormedAddCommGroup (PhaseSpace D c)) c
    (inferInstanceAs (NormedAddCommGroup C(D, ℝ)))
    (inferInstanceAs (NormedAddCommGroup (Lp ℝ 2 (domainMeasure D))))

instance instNormedSpace [CompactSpace D] (c : PhaseChoice) :
    NormedSpace ℝ (PhaseSpace D c) :=
  PhaseChoice.casesOn (motive := fun c ↦ NormedSpace ℝ (PhaseSpace D c)) c
    (inferInstanceAs (NormedSpace ℝ C(D, ℝ)))
    (inferInstanceAs (NormedSpace ℝ (Lp ℝ 2 (domainMeasure D))))

instance instCompleteSpace [CompactSpace D] (c : PhaseChoice) :
    CompleteSpace (PhaseSpace D c) :=
  PhaseChoice.casesOn (motive := fun c ↦ CompleteSpace (PhaseSpace D c)) c
    (inferInstanceAs (CompleteSpace C(D, ℝ)))
    (inferInstanceAs (CompleteSpace (Lp ℝ 2 (domainMeasure D))))

instance instSecondCountableTopology [CompactSpace D] (c : PhaseChoice) :
    SecondCountableTopology (PhaseSpace D c) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact PhaseChoice.casesOn (motive := fun c ↦ SecondCountableTopology (PhaseSpace D c)) c
    (inferInstanceAs (SecondCountableTopology C(D, ℝ)))
    (inferInstanceAs (SecondCountableTopology (Lp ℝ 2 (domainMeasure D))))

instance instNonempty [CompactSpace D] (c : PhaseChoice) : Nonempty (PhaseSpace D c) :=
  ⟨0⟩

end PhaseSpace

/-- Kernel Banach space `W(X)`: `C(D, L¹(D))` for `X = C(D)`, and `L²(D × D)` for `X = L²(D)`. -/
abbrev KernelSpace {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) : PhaseChoice → Type
  | .cont => C(D, Lp ℝ 1 (domainMeasure D))
  | .l2 => Lp ℝ 2 ((domainMeasure D).prod (domainMeasure D))

namespace KernelSpace

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

instance instNormedAddCommGroup [CompactSpace D] (c : PhaseChoice) :
    NormedAddCommGroup (KernelSpace D c) :=
  PhaseChoice.casesOn (motive := fun c ↦ NormedAddCommGroup (KernelSpace D c)) c
    (inferInstanceAs (NormedAddCommGroup C(D, Lp ℝ 1 (domainMeasure D))))
    (inferInstanceAs (NormedAddCommGroup (Lp ℝ 2 ((domainMeasure D).prod (domainMeasure D)))))

instance instNormedSpace [CompactSpace D] (c : PhaseChoice) :
    NormedSpace ℝ (KernelSpace D c) :=
  PhaseChoice.casesOn (motive := fun c ↦ NormedSpace ℝ (KernelSpace D c)) c
    (inferInstanceAs (NormedSpace ℝ C(D, Lp ℝ 1 (domainMeasure D))))
    (inferInstanceAs (NormedSpace ℝ (Lp ℝ 2 ((domainMeasure D).prod (domainMeasure D)))))

instance instCompleteSpace [CompactSpace D] (c : PhaseChoice) :
    CompleteSpace (KernelSpace D c) :=
  PhaseChoice.casesOn (motive := fun c ↦ CompleteSpace (KernelSpace D c)) c
    (inferInstanceAs (CompleteSpace C(D, Lp ℝ 1 (domainMeasure D))))
    (inferInstanceAs (CompleteSpace (Lp ℝ 2 ((domainMeasure D).prod (domainMeasure D)))))

instance instSecondCountableTopology [CompactSpace D] (c : PhaseChoice) :
    SecondCountableTopology (KernelSpace D c) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact PhaseChoice.casesOn (motive := fun c ↦ SecondCountableTopology (KernelSpace D c)) c
    (inferInstanceAs (SecondCountableTopology C(D, Lp ℝ 1 (domainMeasure D))))
    (inferInstanceAs
      (SecondCountableTopology (Lp ℝ 2 ((domainMeasure D).prod (domainMeasure D)))))

instance instNonempty [CompactSpace D] (c : PhaseChoice) : Nonempty (KernelSpace D c) :=
  ⟨0⟩

end KernelSpace

end Spaces

/-! ### Section 3: Kernel continuity modulus `ν(h; k)` and `L¹` integral norm -/

section KernelModulus

/-- For any `L¹` function `φ : Lp ℝ 1 μ`, `‖φ‖ = ∫ y, |φ y| ∂μ`. -/
theorem lpOne_norm_eq_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : Lp ℝ 1 μ) :
    ‖φ‖ = ∫ y, |φ y| ∂μ := by
  have hnorm : ‖φ‖ = (eLpNorm (φ : α → ℝ) 1 μ).toReal := Lp.norm_def φ
  rw [hnorm, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable φ),
    ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable φ)]
  rfl

/-- Kernel `L¹`-continuity modulus `ν(h; k) = sup_{dist x z ≤ h} ∫_D |k(x, x') - k(z, x')| dx'`.
On compact `D`, every `k ∈ C(D, L¹(D))` is uniformly continuous, so `ν(h; k) → 0` as `h → 0⁺`. -/
def kernelModulus {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (h : ℝ) (k : C(D, Lp ℝ 1 (domainMeasure D))) : ℝ :=
  sSup { r : ℝ | ∃ x z : D, dist x z ≤ h ∧ r = ∫ y, |(k x) y - (k z) y| ∂(domainMeasure D) }

theorem kernelModulus_eq_sSup_norm {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (h : ℝ) (k : C(D, Lp ℝ 1 (domainMeasure D))) :
    kernelModulus h k = sSup { r : ℝ | ∃ x z : D, dist x z ≤ h ∧ r = ‖k x - k z‖ } := by
  refine congrArg sSup ?_
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨x, z, hxz, rfl⟩ <;> refine ⟨x, z, hxz, ?_⟩
  · rw [lpOne_norm_eq_integral_abs (k x - k z)]
    refine integral_congr_ae ((Lp.coeFn_sub (k x) (k z)).mono fun y hy ↦ ?_)
    dsimp only
    rw [hy, Pi.sub_apply]
  · rw [lpOne_norm_eq_integral_abs (k x - k z)]
    refine integral_congr_ae ((Lp.coeFn_sub (k x) (k z)).mono fun y hy ↦ ?_)
    dsimp only
    rw [hy, Pi.sub_apply]

/-- Every kernel `k ∈ C(D, L¹(D))` on compact `D` satisfies `lim_{h → 0⁺} ν(h; k) = 0`. -/
theorem tendsto_kernelModulus_zero {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] [Nonempty D] (k : C(D, Lp ℝ 1 (domainMeasure D))) :
    Tendsto (fun h : ℝ ↦ kernelModulus h k) (𝓝[≥] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have huc : UniformContinuous k := CompactSpace.uniformContinuous_of_continuous k.continuous
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun {h} hh_nonneg hh_dist ↦ ?_⟩
  have hh0 : 0 ≤ h := hh_nonneg
  have hh_lt : h < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hh0] at hh_dist
    exact hh_dist
  rw [kernelModulus_eq_sSup_norm]
  let S : Set ℝ := { r : ℝ | ∃ x z : D, dist x z ≤ h ∧ r = ‖k x - k z‖ }
  obtain ⟨x₀⟩ := ‹Nonempty D›
  have hS_ne : S.Nonempty := ⟨0, x₀, x₀, by simpa using hh0, by simp⟩
  have hS_upper : ∀ r ∈ S, r ≤ ε / 2 := by
    rintro r ⟨x, z, hxz, rfl⟩
    have hxz_lt : dist x z < δ := hxz.trans_lt hh_lt
    simpa [dist_eq_norm] using (hδ hxz_lt).le
  have hS_nonneg : 0 ≤ sSup S := le_csSup ⟨ε / 2, hS_upper⟩ ⟨x₀, x₀, by simpa using hh0, by simp⟩
  have hS_le : sSup S ≤ ε / 2 := csSup_le hS_ne hS_upper
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hS_nonneg]
  exact hS_le.trans_lt (half_lt_self hε)

end KernelModulus

/-! ### Section 4: Integral operator `H : W(X) → K(X) ⊂ BL(X)` (`prop:HMapping`) -/

section KernelOp

private theorem integrable_kernelCont_mul {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (φ : Lp ℝ 1 (domainMeasure D)) (u : C(D, ℝ)) :
    Integrable (fun y ↦ φ y * u y) (domainMeasure D) := by
  have hφ : Integrable (φ : D → ℝ) (domainMeasure D) :=
    memLp_one_iff_integrable.mp (Lp.memLp φ)
  have hu_meas : AEStronglyMeasurable (fun y : D ↦ u y) (domainMeasure D) :=
    u.continuous.aestronglyMeasurable
  have hu_bdd : ∀ᵐ y ∂(domainMeasure D), ‖u y‖ ≤ ‖u‖ :=
    .of_forall fun y ↦ u.norm_coe_le_norm y
  simpa [mul_comm] using hφ.bdd_mul hu_meas hu_bdd

private theorem abs_integral_kernelCont_mul_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (φ : Lp ℝ 1 (domainMeasure D)) (u : C(D, ℝ)) :
    |∫ y, φ y * u y ∂(domainMeasure D)| ≤ ‖φ‖ * ‖u‖ := by
  have hint : Integrable (fun y ↦ |φ y| * ‖u‖) (domainMeasure D) :=
    (memLp_one_iff_integrable.mp (Lp.memLp φ)).abs.mul_const ‖u‖
  calc |∫ y, φ y * u y ∂(domainMeasure D)|
      ≤ ∫ y, |φ y * u y| ∂(domainMeasure D) := abs_integral_le_integral_abs
    _ ≤ ∫ y, |φ y| * ‖u‖ ∂(domainMeasure D) := by
        refine integral_mono (integrable_kernelCont_mul φ u).abs hint fun y ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using u.norm_coe_le_norm y)
          (abs_nonneg _)
    _ = (∫ y, |φ y| ∂(domainMeasure D)) * ‖u‖ := integral_mul_const _ _
    _ = ‖φ‖ * ‖u‖ := by rw [lpOne_norm_eq_integral_abs]

private theorem kernelCont_integral_sub_abs_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (φ₁ φ₂ : Lp ℝ 1 (domainMeasure D)) (u : C(D, ℝ)) :
    |(∫ y, φ₁ y * u y ∂(domainMeasure D)) - (∫ y, φ₂ y * u y ∂(domainMeasure D))| ≤
      ‖φ₁ - φ₂‖ * ‖u‖ := by
  rw [← integral_sub (integrable_kernelCont_mul φ₁ u) (integrable_kernelCont_mul φ₂ u)]
  have hcongr :
      (fun y ↦ φ₁ y * u y - φ₂ y * u y) =ᵐ[domainMeasure D] fun y ↦ (φ₁ - φ₂) y * u y := by
    filter_upwards [Lp.coeFn_sub φ₁ φ₂] with y hy
    rw [hy, Pi.sub_apply, sub_mul]
  rw [integral_congr_ae hcongr]
  exact abs_integral_kernelCont_mul_le (φ₁ - φ₂) u

/-- Integral action `v ↦ (x ↦ ∫_D k(x, x') v(x') dx')` in `C(D, ℝ)` for `k ∈ C(D, L¹(D))`. -/
def kernelOpContApply {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D, Lp ℝ 1 (domainMeasure D))) (v : C(D, ℝ)) : C(D, ℝ) where
  toFun x := ∫ y, (k x) y * v y ∂(domainMeasure D)
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hk_cont := Metric.continuous_iff.mp k.continuous x
    obtain ⟨δ, hδ_pos, hδ⟩ := hk_cont (ε / (‖v‖ + 1)) (div_pos hε (by positivity))
    refine ⟨δ, hδ_pos, fun z hzx ↦ ?_⟩
    rw [Real.dist_eq]
    have hstep := kernelCont_integral_sub_abs_le (k z) (k x) v
    have hnorm : ‖k z - k x‖ < ε / (‖v‖ + 1) := by simpa [dist_eq_norm] using hδ z hzx
    calc |(∫ y, (k z) y * v y ∂(domainMeasure D)) - (∫ y, (k x) y * v y ∂(domainMeasure D))|
        ≤ ‖k z - k x‖ * ‖v‖ := hstep
      _ ≤ (ε / (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _)
      _ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)

@[simp]
theorem kernelOpContApply_apply {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D, Lp ℝ 1 (domainMeasure D))) (v : C(D, ℝ)) (x : D) :
    kernelOpContApply k v x = ∫ y, (k x) y * v y ∂(domainMeasure D) := rfl

/-- Bounded linear operator `H(k) ∈ BL(C(D))` for `k ∈ C(D, L¹(D))`. -/
def kernelOpContLinear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D, Lp ℝ 1 (domainMeasure D))) : C(D, ℝ) →L[ℝ] C(D, ℝ) :=
  LinearMap.mkContinuous
    { toFun := kernelOpContApply k
      map_add' := fun u v ↦ by
        ext x
        simp only [kernelOpContApply_apply, ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_kernelCont_mul (k x) u) (integrable_kernelCont_mul (k x) v)
      map_smul' := fun c u ↦ by
        ext x
        simp only [kernelOpContApply_apply, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have heq : (fun y ↦ (k x) y * (c * u y)) = fun y ↦ c * ((k x) y * u y) := by
          ext y; ring
        rw [heq, integral_const_mul] }
    ‖k‖
    fun v ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg k) (norm_nonneg v))).mpr fun x ↦ by
      change ‖kernelOpContApply k v x‖ ≤ ‖k‖ * ‖v‖
      rw [kernelOpContApply_apply, Real.norm_eq_abs]
      exact (abs_integral_kernelCont_mul_le (k x) v).trans
        (mul_le_mul_of_nonneg_right (k.norm_coe_le_norm x) (norm_nonneg v))

@[simp]
theorem kernelOpContLinear_apply {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D, Lp ℝ 1 (domainMeasure D))) (v : C(D, ℝ)) (x : D) :
    kernelOpContLinear k v x = ∫ y, (k x) y * v y ∂(domainMeasure D) := rfl

theorem norm_kernelOpContLinear_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D, Lp ℝ 1 (domainMeasure D))) :
    ‖kernelOpContLinear k‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg k) fun v ↦
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg k) (norm_nonneg v))).mpr fun x ↦ by
      rw [kernelOpContLinear_apply, Real.norm_eq_abs]
      exact (abs_integral_kernelCont_mul_le (k x) v).trans
        (mul_le_mul_of_nonneg_right (k.norm_coe_le_norm x) (norm_nonneg v))

/-- Continuous linear kernel-to-operator map `H : C(D, L¹(D)) →L[ℝ] BL(C(D))`. -/
def kernelOpContCLM {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] :
    C(D, Lp ℝ 1 (domainMeasure D)) →L[ℝ] (C(D, ℝ) →L[ℝ] C(D, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := kernelOpContLinear
      map_add' := fun k₁ k₂ ↦ by
        ext v x
        change kernelOpContLinear (k₁ + k₂) v x =
          kernelOpContLinear k₁ v x + kernelOpContLinear k₂ v x
        simp only [kernelOpContLinear_apply]
        have hcongr : (fun y ↦ ((k₁ + k₂) x) y * v y) =ᵐ[domainMeasure D]
            fun y ↦ (k₁ x) y * v y + (k₂ x) y * v y := by
          filter_upwards [Lp.coeFn_add (k₁ x) (k₂ x)] with y hy
          change (k₁ x + k₂ x) y * v y = _
          rw [hy, Pi.add_apply, add_mul]
        rw [integral_congr_ae hcongr,
          integral_add (integrable_kernelCont_mul (k₁ x) v) (integrable_kernelCont_mul (k₂ x) v)]
      map_smul' := fun c k ↦ by
        ext v x
        change kernelOpContLinear (c • k) v x = c * kernelOpContLinear k v x
        simp only [kernelOpContLinear_apply]
        have hcongr : (fun y ↦ ((c • k) x) y * v y) =ᵐ[domainMeasure D]
            fun y ↦ c * ((k x) y * v y) := by
          filter_upwards [Lp.coeFn_smul c (k x)] with y hy
          change (c • k x) y * v y = _
          rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hcongr, integral_const_mul] }
    1 (fun k ↦ by simpa using norm_kernelOpContLinear_le k)

@[simp]
theorem kernelOpContCLM_apply {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D, Lp ℝ 1 (domainMeasure D))) :
    kernelOpContCLM k = kernelOpContLinear k := rfl

theorem isCompactOperator_kernelOpContLinear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D, Lp ℝ 1 (domainMeasure D))) :
    IsCompactOperator (kernelOpContLinear k) := by
  change IsCompactOperator (kernelOpContLinear k : C(D, ℝ) →ₗ[ℝ] C(D, ℝ))
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one]
  refine ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded dense_univ ?_ ?_
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hk_cont := Metric.continuous_iff.mp k.continuous x ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hk_cont
    refine ⟨δ, hδ_pos, fun z hzx i ↦ ?_⟩
    rcases i with ⟨f, v, hv, rfl⟩
    rw [Real.dist_eq]
    have hstep := kernelCont_integral_sub_abs_le (k x) (k z) v
    have hv_le : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have hkx_lt : ‖k x - k z‖ < ε := by
      simpa [dist_eq_norm, norm_sub_rev] using hδ z hzx
    calc |kernelOpContLinear k v x - kernelOpContLinear k v z|
        ≤ ‖k x - k z‖ * ‖v‖ := hstep
      _ ≤ ‖k x - k z‖ * 1 := mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
      _ = ‖k x - k z‖ := mul_one _
      _ < ε := hkx_lt
  · intro x _
    refine (isCompact_closedBall (0 : ℝ) ‖k‖).totallyBounded.subset ?_
    rintro _ ⟨f, ⟨v, hv, rfl⟩, rfl⟩
    have hv_le : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      ContinuousLinearMap.coe_coe]
    dsimp only
    rw [kernelOpContLinear_apply]
    calc |∫ y, (k x) y * v y ∂(domainMeasure D)|
        ≤ ‖k x‖ * ‖v‖ := abs_integral_kernelCont_mul_le (k x) v
      _ ≤ ‖k‖ * 1 := mul_le_mul (k.norm_coe_le_norm x) hv_le (norm_nonneg _) (norm_nonneg k)
      _ = ‖k‖ := mul_one _

/-- Linear kernel-to-operator mapping `H : KernelSpace D c →L[ℝ] BL(PhaseSpace D c)`
(`eq:HDef`, `prop:HMapping`). -/
def kernelOp {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) :
    KernelSpace D c →L[ℝ] (PhaseSpace D c →L[ℝ] PhaseSpace D c) :=
  PhaseChoice.casesOn
    (motive := fun c ↦ KernelSpace D c →L[ℝ] (PhaseSpace D c →L[ℝ] PhaseSpace D c)) c
    kernelOpContCLM
    (hilbertSchmidtIntegralCLM (𝕜 := ℝ) (μ := domainMeasure D) (ν := domainMeasure D))

theorem kernelOp_cont {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (k : KernelSpace D .cont) :
    kernelOp D .cont k = kernelOpContCLM k := rfl

theorem kernelOp_l2 {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (k : KernelSpace D .l2) :
    kernelOp D .l2 k =
      hilbertSchmidtIntegralCLM (𝕜 := ℝ) (μ := domainMeasure D) (ν := domainMeasure D) k := rfl

theorem kernelOp_apply_cont {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (k : KernelSpace D .cont) (v : PhaseSpace D .cont) (x : D) :
    kernelOp D .cont k v x = ∫ y, (k x) y * v y ∂(domainMeasure D) := rfl

theorem kernelOp_apply_l2_ae {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (k : KernelSpace D .l2) (v : PhaseSpace D .l2) :
    (kernelOp D .l2 k v : D → ℝ) =ᵐ[domainMeasure D]
      fun x ↦ ∫ y, k (x, y) * v y ∂(domainMeasure D) :=
  coeFn_hilbertSchmidtIntegralCLM k v

/-- Norm bound `‖H(k)‖_{BL(X)} ≤ ‖k‖_W` (`eq:TBound`, `prop:HMapping`). -/
theorem norm_kernelOp_apply_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) (k : KernelSpace D c) :
    ‖kernelOp D c k‖ ≤ ‖k‖ := by
  cases c with
  | cont => exact norm_kernelOpContLinear_le k
  | l2 => exact norm_hilbertSchmidtIntegralCLM_apply_le k

/-- Compactness of `H(k) ∈ K(X)` for all `k ∈ W(X)` (`prop:HMapping`). -/
theorem isCompactOperator_kernelOp {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) (k : KernelSpace D c) :
    IsCompactOperator (kernelOp D c k) := by
  cases c with
  | cont => exact isCompactOperator_kernelOpContLinear k
  | l2 => exact isCompactOperator_hilbertSchmidtIntegralCLM k

/-- Separability of the range `H(W(X)) ⊂ BL(X)` (`prop:HMapping`). -/
theorem separableSpace_range_kernelOp {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace D] (c : PhaseChoice) :
    TopologicalSpace.SeparableSpace (Set.range (kernelOp D c)) :=
  (TopologicalSpace.isSeparable_range (kernelOp D c).continuous).separableSpace

end KernelOp

/-! ### Section 5: Nemytskii operator `F` (`eq:Nemytskii`) and vector field `N` (`eq:NDef`) -/

section NemytskiiAndVectorField

/-- Binary model selector matching `L ∈ {1, 0}`: `.linear` (`L = 1`) and `.nonlinear` (`L = 0`). -/
inductive ModelMode : Type
  | linear : ModelMode
  | nonlinear : ModelMode
  deriving DecidableEq

/-- Nemytskii operator `F(u, f)` (`eq:Nemytskii`): identity `u` when `L = 1`, and pointwise
composition `x ↦ f(u(x))` when `L = 0`. -/
def nemytskiiOp {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) (u : PhaseSpace D c) (f : BoundedContDiffOne) :
    PhaseSpace D c :=
  match mode, c with
  | .linear, _ => u
  | .nonlinear, .cont => IntegralEquation.nemytskiiMap f.toBCF.continuous u
  | .nonlinear, .l2 =>
      (MemLp.of_bound
        (f.toBCF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
        ‖f.toBCF‖ (.of_forall fun x ↦ by
          change ‖f.toBCF (u x)‖ ≤ ‖f.toBCF‖
          exact f.toBCF.norm_coe_le_norm (u x))).toLp
        (fun x ↦ f (u x))

@[simp]
theorem nemytskiiOp_linear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) (u : PhaseSpace D c) (f : BoundedContDiffOne) :
    nemytskiiOp .linear c u f = u := by
  cases c <;> rfl

theorem nemytskiiOp_nonlinear_cont_apply {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (u : PhaseSpace D .cont) (f : BoundedContDiffOne) (x : D) :
    nemytskiiOp .nonlinear .cont u f x = f (u x) := rfl

theorem nemytskiiOp_nonlinear_l2_ae {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (u : PhaseSpace D .l2) (f : BoundedContDiffOne) :
    (nemytskiiOp .nonlinear .l2 u f : D → ℝ) =ᵐ[domainMeasure D] fun x ↦ f (u x) := by
  dsimp only [nemytskiiOp]
  exact MemLp.coeFn_toLp _

theorem norm_nemytskiiOp_linear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) (u : PhaseSpace D c) (f : BoundedContDiffOne) :
    ‖nemytskiiOp .linear c u f‖ = ‖u‖ := by
  rw [nemytskiiOp_linear]

theorem norm_nemytskiiOp_nonlinear_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) (u : PhaseSpace D c) (f : BoundedContDiffOne) :
    ‖nemytskiiOp .nonlinear c u f‖ ≤ κD D * ‖f.toBCF‖ := by
  cases c with
  | cont =>
      have h1 : ‖nemytskiiOp .nonlinear .cont u f‖ ≤ ‖f.toBCF‖ :=
        IntegralEquation.norm_nemytskiiMap_le f.toBCF.continuous f.abs_apply_le u
      calc ‖nemytskiiOp .nonlinear .cont u f‖
          ≤ 1 * ‖f.toBCF‖ := by simpa using h1
        _ ≤ κD D * ‖f.toBCF‖ := mul_le_mul_of_nonneg_right (one_le_κD D) (norm_nonneg _)
  | l2 =>
      dsimp only [nemytskiiOp]
      rw [Lp.norm_toLp]
      have hel : eLpNorm (fun x : D ↦ f (u x)) 2 (domainMeasure D) ≤
          domainMeasure D Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ‖f.toBCF‖ :=
        eLpNorm_le_of_ae_bound
          (f.toBCF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
          (.of_forall fun x ↦ by
            change ‖f.toBCF (u x)‖ ≤ ‖f.toBCF‖
            exact f.toBCF.norm_coe_le_norm (u x))
      have hne_top :
          domainMeasure D Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ‖f.toBCF‖ ≠ ∞ :=
        ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
          ENNReal.ofReal_ne_top
      have htoReal := ENNReal.toReal_mono hne_top hel
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg _),
        show (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow] at htoReal
      change _ ≤ Real.sqrt ((domainMeasure D).real Set.univ) * ‖f.toBCF‖ at htoReal
      exact htoReal.trans (mul_le_mul_of_nonneg_right (sqrt_domainMeasure_le_κD D) (norm_nonneg _))

theorem norm_nemytskiiOp_nonlinear_sub_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (c : PhaseChoice) (u v : PhaseSpace D c) (f : BoundedContDiffOne) :
    ‖nemytskiiOp .nonlinear c u f - nemytskiiOp .nonlinear c v f‖ ≤ ‖f.derivBCF‖ * ‖u - v‖ := by
  cases c with
  | cont =>
      exact IntegralEquation.norm_nemytskiiMap_sub_le f.toBCF.continuous f.lipschitzWith_toBCF u v
  | l2 =>
      change ‖(nemytskiiOp .nonlinear .l2 u f - nemytskiiOp .nonlinear .l2 v f :
          Lp ℝ 2 (domainMeasure D))‖ ≤
        ‖f.derivBCF‖ * ‖(u - v : Lp ℝ 2 (domainMeasure D))‖
      rw [Lp.norm_def, Lp.norm_def]
      have hle_ae : ∀ᵐ x ∂(domainMeasure D),
          ‖(nemytskiiOp .nonlinear .l2 u f - nemytskiiOp .nonlinear .l2 v f :
            Lp ℝ 2 (domainMeasure D)) x‖ ≤
            ‖‖f.derivBCF‖ * ‖(u - v : Lp ℝ 2 (domainMeasure D)) x‖‖ := by
        filter_upwards [Lp.coeFn_sub (nemytskiiOp .nonlinear .l2 u f)
          (nemytskiiOp .nonlinear .l2 v f), nemytskiiOp_nonlinear_l2_ae u f,
          nemytskiiOp_nonlinear_l2_ae v f, Lp.coeFn_sub u v] with x hsub hu hv huv
        rw [hsub, Pi.sub_apply, hu, hv, huv, Pi.sub_apply, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
        exact f.abs_sub_le (u x) (v x)
      have hel : eLpNorm ((nemytskiiOp .nonlinear .l2 u f - nemytskiiOp .nonlinear .l2 v f :
            Lp ℝ 2 (domainMeasure D)) : D → ℝ) 2 (domainMeasure D) ≤
          eLpNorm (fun x ↦ ‖f.derivBCF‖ * ‖(u - v : Lp ℝ 2 (domainMeasure D)) x‖) 2
            (domainMeasure D) :=
        eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hle_ae
      have hrhs : eLpNorm (fun x ↦ ‖f.derivBCF‖ * ‖(u - v : Lp ℝ 2 (domainMeasure D)) x‖) 2
            (domainMeasure D) =
          ‖‖f.derivBCF‖‖ₑ * eLpNorm ((u - v : Lp ℝ 2 (domainMeasure D)) : D → ℝ) 2
            (domainMeasure D) := by
        change eLpNorm (‖f.derivBCF‖ • fun x ↦ ‖(u - v : Lp ℝ 2 (domainMeasure D)) x‖) 2
            (domainMeasure D) = _
        rw [eLpNorm_const_smul, eLpNorm_norm]
        exact Lp.aestronglyMeasurable (u - v)
      rw [hrhs] at hel
      have hne_top : ‖‖f.derivBCF‖‖ₑ * eLpNorm ((u - v : Lp ℝ 2 (domainMeasure D)) : D → ℝ) 2
          (domainMeasure D) ≠ ∞ :=
        ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top (u - v))
      have htoReal := ENNReal.toReal_mono hne_top hel
      rwa [ENNReal.toReal_mul, toReal_eNorm, norm_norm] at htoReal

theorem norm_nemytskiiOp_nonlinear_sub_bcf_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (c : PhaseChoice) (u : PhaseSpace D c) (f₁ f₂ : BoundedContDiffOne) :
    ‖nemytskiiOp .nonlinear c u f₁ - nemytskiiOp .nonlinear c u f₂‖ ≤
      κD D * ‖f₁.toBCF - f₂.toBCF‖ := by
  cases c with
  | cont =>
      have hle : ‖nemytskiiOp .nonlinear .cont u f₁ - nemytskiiOp .nonlinear .cont u f₂‖ ≤
          ‖f₁.toBCF - f₂.toBCF‖ := by
        refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
        change ‖f₁.toBCF (u x) - f₂.toBCF (u x)‖ ≤ ‖f₁.toBCF - f₂.toBCF‖
        exact (f₁.toBCF - f₂.toBCF).norm_coe_le_norm (u x)
      calc ‖nemytskiiOp .nonlinear .cont u f₁ - nemytskiiOp .nonlinear .cont u f₂‖
          ≤ 1 * ‖f₁.toBCF - f₂.toBCF‖ := by simpa using hle
        _ ≤ κD D * ‖f₁.toBCF - f₂.toBCF‖ :=
            mul_le_mul_of_nonneg_right (one_le_κD D) (norm_nonneg _)
  | l2 =>
      change ‖(nemytskiiOp .nonlinear .l2 u f₁ - nemytskiiOp .nonlinear .l2 u f₂ :
          Lp ℝ 2 (domainMeasure D))‖ ≤ κD D * ‖f₁.toBCF - f₂.toBCF‖
      rw [Lp.norm_def]
      have hle_ae : ∀ᵐ x ∂(domainMeasure D),
          ‖(nemytskiiOp .nonlinear .l2 u f₁ - nemytskiiOp .nonlinear .l2 u f₂ :
            Lp ℝ 2 (domainMeasure D)) x‖ ≤ ‖f₁.toBCF - f₂.toBCF‖ := by
        filter_upwards [Lp.coeFn_sub (nemytskiiOp .nonlinear .l2 u f₁)
          (nemytskiiOp .nonlinear .l2 u f₂), nemytskiiOp_nonlinear_l2_ae u f₁,
          nemytskiiOp_nonlinear_l2_ae u f₂] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
        change ‖f₁.toBCF (u x) - f₂.toBCF (u x)‖ ≤ ‖f₁.toBCF - f₂.toBCF‖
        exact (f₁.toBCF - f₂.toBCF).norm_coe_le_norm (u x)
      have hel : eLpNorm ((nemytskiiOp .nonlinear .l2 u f₁ - nemytskiiOp .nonlinear .l2 u f₂ :
            Lp ℝ 2 (domainMeasure D)) : D → ℝ) 2 (domainMeasure D) ≤
          domainMeasure D Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ‖f₁.toBCF - f₂.toBCF‖ :=
        eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hle_ae
      have hne_top : domainMeasure D Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
          ENNReal.ofReal ‖f₁.toBCF - f₂.toBCF‖ ≠ ∞ :=
        ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
          ENNReal.ofReal_ne_top
      have htoReal := ENNReal.toReal_mono hne_top hel
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg _),
        show (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow] at htoReal
      change _ ≤ Real.sqrt ((domainMeasure D).real Set.univ) * ‖f₁.toBCF - f₂.toBCF‖ at htoReal
      exact htoReal.trans (mul_le_mul_of_nonneg_right (sqrt_domainMeasure_le_κD D) (norm_nonneg _))

theorem norm_nemytskiiOp_nonlinear_sub_f_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (c : PhaseChoice) (u : PhaseSpace D c) (f₁ f₂ : BoundedContDiffOne) :
    ‖nemytskiiOp .nonlinear c u f₁ - nemytskiiOp .nonlinear c u f₂‖ ≤ κD D * ‖f₁ - f₂‖ :=
  (norm_nemytskiiOp_nonlinear_sub_bcf_le c u f₁ f₂).trans
    (mul_le_mul_of_nonneg_left (by simpa using (f₁ - f₂).norm_toBCF_le) (pos_κD D).le)

/-- Neural-field vector field `N(u, k, f, g_t) = -u + H(k)(F(u, f)) + g_t` (`eq:NDef`). -/
def vectorField {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice)
    (u : PhaseSpace D c) (k : KernelSpace D c) (f : BoundedContDiffOne)
    (gval : PhaseSpace D c) : PhaseSpace D c :=
  -u + kernelOp D c k (nemytskiiOp mode c u f) + gval

theorem vectorField_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice)
    (u : PhaseSpace D c) (k : KernelSpace D c) (f : BoundedContDiffOne)
    (gval : PhaseSpace D c) :
    vectorField mode c u k f gval = -u + kernelOp D c k (nemytskiiOp mode c u f) + gval := rfl

/-- Deterministic Lipschitz constant `1 + ‖k‖` (`L = 1`) or `1 + κD * ‖k‖ * ‖f'‖` (`L = 0`). -/
def detLip {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) (k : KernelSpace D c) (f : BoundedContDiffOne) : ℝ :=
  match mode with
  | .linear => 1 + ‖k‖
  | .nonlinear => 1 + κD D * ‖k‖ * ‖f.derivBCF‖

/-- Deterministic vector-field bound `B_N(ν, k, f, g_0)` matching `eq:BoundN`. -/
def detBound {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice) (ν : ℝ)
    (k : KernelSpace D c) (f : BoundedContDiffOne) (gNorm : ℝ) : ℝ :=
  match mode with
  | .linear => (1 + ‖k‖) * ν + gNorm
  | .nonlinear => ν + ‖k‖ * κD D * ‖f.toBCF‖ + gNorm

theorem norm_vectorField_sub_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice)
    (u v : PhaseSpace D c) (k : KernelSpace D c) (f : BoundedContDiffOne)
    (gval : PhaseSpace D c) :
    ‖vectorField mode c u k f gval - vectorField mode c v k f gval‖ ≤
      detLip D mode c k f * ‖u - v‖ := by
  have hdiff : vectorField mode c u k f gval - vectorField mode c v k f gval =
      -(u - v) + kernelOp D c k (nemytskiiOp mode c u f - nemytskiiOp mode c v f) := by
    simp only [vectorField_def, map_sub]
    abel
  rw [hdiff]
  have h1 : ‖-(u - v) + kernelOp D c k (nemytskiiOp mode c u f - nemytskiiOp mode c v f)‖ ≤
      ‖u - v‖ + ‖kernelOp D c k‖ * ‖nemytskiiOp mode c u f - nemytskiiOp mode c v f‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    gcongr
    exact (kernelOp D c k).le_opNorm _
  have hHk : ‖kernelOp D c k‖ ≤ ‖k‖ := norm_kernelOp_apply_le c k
  cases mode with
  | linear =>
      simp only [detLip]
      have h1' : ‖-(u - v) + kernelOp D c k (u - v)‖ ≤ ‖u - v‖ + ‖kernelOp D c k‖ * ‖u - v‖ := by
        simpa only [nemytskiiOp_linear] using h1
      calc ‖-(u - v) + kernelOp D c k (nemytskiiOp .linear c u f -
              nemytskiiOp .linear c v f)‖
          = ‖-(u - v) + kernelOp D c k (u - v)‖ := by simp only [nemytskiiOp_linear]
        _ ≤ ‖u - v‖ + ‖kernelOp D c k‖ * ‖u - v‖ := h1'
        _ ≤ ‖u - v‖ + ‖k‖ * ‖u - v‖ := by gcongr
        _ = (1 + ‖k‖) * ‖u - v‖ := by ring
  | nonlinear =>
      simp only [detLip]
      have hF := norm_nemytskiiOp_nonlinear_sub_le c u v f
      have hF' : ‖nemytskiiOp .nonlinear c u f - nemytskiiOp .nonlinear c v f‖ ≤
          κD D * (‖f.derivBCF‖ * ‖u - v‖) :=
        hF.trans (le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (one_le_κD D))
      calc ‖-(u - v) + kernelOp D c k (nemytskiiOp .nonlinear c u f -
              nemytskiiOp .nonlinear c v f)‖
          ≤ ‖u - v‖ + ‖kernelOp D c k‖ *
              ‖nemytskiiOp .nonlinear c u f - nemytskiiOp .nonlinear c v f‖ := h1
        _ ≤ ‖u - v‖ + ‖k‖ * (κD D * (‖f.derivBCF‖ * ‖u - v‖)) := by gcongr
        _ = (1 + κD D * ‖k‖ * ‖f.derivBCF‖) * ‖u - v‖ := by ring

theorem norm_vectorField_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (mode : ModelMode) (c : PhaseChoice)
    (u : PhaseSpace D c) (k : KernelSpace D c) (f : BoundedContDiffOne)
    (gval : PhaseSpace D c) {gNorm : ℝ} (hg : ‖gval‖ ≤ gNorm) :
    ‖vectorField mode c u k f gval‖ ≤ detBound D mode c ‖u‖ k f gNorm := by
  have h1 : ‖vectorField mode c u k f gval‖ ≤
      ‖u‖ + ‖kernelOp D c k‖ * ‖nemytskiiOp mode c u f‖ + ‖gval‖ := by
    rw [vectorField_def]
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    gcongr
    exact (kernelOp D c k).le_opNorm _
  have hHk : ‖kernelOp D c k‖ ≤ ‖k‖ := norm_kernelOp_apply_le c k
  cases mode with
  | linear =>
      simp only [detBound]
      have h1' : ‖vectorField .linear c u k f gval‖ ≤
          ‖u‖ + ‖kernelOp D c k‖ * ‖u‖ + ‖gval‖ := by
        simpa only [nemytskiiOp_linear] using h1
      calc ‖vectorField .linear c u k f gval‖
          ≤ ‖u‖ + ‖kernelOp D c k‖ * ‖u‖ + ‖gval‖ := h1'
        _ ≤ ‖u‖ + ‖k‖ * ‖u‖ + gNorm := by gcongr
        _ = (1 + ‖k‖) * ‖u‖ + gNorm := by ring
  | nonlinear =>
      simp only [detBound]
      have hF := norm_nemytskiiOp_nonlinear_le c u f
      calc ‖vectorField .nonlinear c u k f gval‖
          ≤ ‖u‖ + ‖kernelOp D c k‖ * ‖nemytskiiOp .nonlinear c u f‖ + ‖gval‖ := h1
        _ ≤ ‖u‖ + ‖k‖ * (κD D * ‖f.toBCF‖) + gNorm := by gcongr
        _ = ‖u‖ + ‖k‖ * κD D * ‖f.toBCF‖ + gNorm := by ring

theorem continuous_vectorField_at {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (mode : ModelMode) (c : PhaseChoice)
    (k : KernelSpace D c) (f : BoundedContDiffOne) (g : C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    Continuous (fun p : Set.Icc (0 : ℝ) T × PhaseSpace D c ↦
      vectorField mode c p.2 k f (g p.1)) := by
  refine Continuous.add ?_ (g.continuous.comp continuous_fst)
  refine Continuous.add continuous_snd.neg ?_
  refine (kernelOp D c k).continuous.comp ?_
  cases mode with
  | linear =>
      simpa only [nemytskiiOp_linear] using (continuous_snd :
        Continuous (fun p : Set.Icc (0 : ℝ) T × PhaseSpace D c ↦ p.2))
  | nonlinear =>
      have hlip : LipschitzWith ‖f.derivBCF‖₊
          (fun u : PhaseSpace D c ↦ nemytskiiOp .nonlinear c u f) := by
        refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
        rw [dist_eq_norm, dist_eq_norm]
        exact norm_nemytskiiOp_nonlinear_sub_le c u v f
      exact hlip.continuous.comp continuous_snd

end NemytskiiAndVectorField

end Papers.arxiv_2505_16343
