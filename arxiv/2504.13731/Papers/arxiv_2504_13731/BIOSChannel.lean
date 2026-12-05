module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Fanhui Meng, Xiao Ma,
   "Systematic Bernoulli Generator Matrix Codes", arXiv:2504.13731 (v1),
   https://arxiv.org/abs/2504.13731. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Binary-Input Output-Symmetric Channels and Partial Mutual Information

Measure-theoretic formalization of binary-input output-symmetric (BIOS) memoryless channels,
partial mutual informations $I_0(p), I_1(p)$, full mutual information $I(p)$, channel capacity $C$,
and Lemma 1 (`lemma_for_I`) for `arXiv:2504.13731v1`.

## Main declarations

- Channels & bridges: `BIOSChannel`, `BIOSChannel.IsNondegenerate`, `zmod2EquivBool`,
  `bernoulliZMod2PMF`, `biosChannelOfDiscrete`, `noiselessBIOSChannel`, `bscZMod2DiscreteChannel`,
  `bscBIOSChannel`.
- Information & Lemma 1: `BIOSChannel.outputDensity`, `BIOSChannel.partialMutualInfo0`,
  `BIOSChannel.partialMutualInfo1`, `BIOSChannel.biosMutualInfo`, `BIOSChannel.biosCapacity`,
  `BIOSChannel.partialMutualInfo1_eq_partialMutualInfo0_one_sub`,
  `BIOSChannel.biosMutualInfo_le_biosCapacity`, `BIOSChannel.biosCapacity_le_one`,
  `biosMutualInfo_biosChannelOfDiscrete`, `biosCapacity_biosChannelOfDiscrete`,
  `BIOSChannel.continuousOn_partialMutualInfo0`, `BIOSChannel.hasDerivAt_partialMutualInfo0`,
  `BIOSChannel.hasDerivWithinAt_partialMutualInfo0_zero`,
  `BIOSChannel.differentiableOn_partialMutualInfo0`, `BIOSChannel.strictMonoOn_partialMutualInfo0`,
  `BIOSChannel.isNondegenerate_iff_biosCapacity_pos`.
- Errata counterexample: `discretePartialMutualInfo0`, `discretePartialMutualInfo1`,
  `discreteMutualInfo`, `exists_bijective_nonInvolutive_partialMutualInfo_ne`.

## Source correspondence

In `Systematic_Bernoulli_Generator_Matrix_Codes.tex`:
- Section II-A: `BIOSChannel`, `sysBlockMeasure`, `sysBlockDensity`,
  `frameErrorRate`, `bitErrorRate`.
- Section IV-A: `BIOSChannel.partialMutualInfo0`,
  `BIOSChannel.partialMutualInfo1`, `BIOSChannel.biosMutualInfo`, `BIOSChannel.biosCapacity`, and
  `\label{lemma_for_I}` (`BIOSChannel.partialMutualInfo0_zero`,
  `BIOSChannel.continuousOn_partialMutualInfo0`, `BIOSChannel.differentiableOn_partialMutualInfo0`,
  `BIOSChannel.strictMonoOn_partialMutualInfo0`).

## Formalization Notes

In Section II-A (`arXiv:2504.13731v1`), the BIOS symmetry map $\pi : \mathcal{Y} \to \mathcal{Y}$
is written with $\pi^{-1}(\pi(y)) = y$ rather than $\pi(\pi(y)) = y$; using only injectivity
allows $I_0(1/2) \neq I_1(1/2)$ and $I(1/2) < \sup_p I(p)$
(`exists_bijective_nonInvolutive_partialMutualInfo_ne`). `BIOSChannel` uses `Function.Involutive`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2504_13731

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma integrable_of_integral_eq_one {Z : Type*} [MeasurableSpace Z]
    {μ : MeasureTheory.Measure Z} {f : Z → ℝ} (hf : ∫ z, f z ∂μ = 1) :
    MeasureTheory.Integrable f μ := by
  by_contra h; rw [MeasureTheory.integral_undef h] at hf; norm_num at hf

/-! ### Measure-theoretic BIOS channels -/

section BIOSChannelDef

/-- A binary-input output-symmetric (BIOS) memoryless channel with binary input alphabet
`ZMod 2` ($\mathbb{F}_2$) and measurable output space `Y`, supporting both discrete channels (with
counting measure) and continuous channels (such as BPSK-AWGN with Lebesgue measure). -/
structure BIOSChannel (Y : Type*) [MeasurableSpace Y] where
  /-- Reference sigma-finite measure on `Y` (counting measure or Lebesgue measure). -/
  baseMeasure : MeasureTheory.Measure Y
  /-- Sigma-finiteness of `baseMeasure`, enabling finite memoryless product measures. -/
  sigmaFinite_baseMeasure : MeasureTheory.SigmaFinite baseMeasure := by infer_instance
  /-- Conditional probability mass or density $P_{Y|X}(y \mid x)$ for $x \in \mathbb{F}_2$. -/
  condDensity : ZMod 2 → Y → ℝ
  /-- Measurability of `condDensity x` for each binary input `x`. -/
  measurable_condDensity : ∀ x, Measurable (condDensity x)
  /-- Pointwise nonnegativity of `condDensity`. -/
  condDensity_nonneg : ∀ x y, 0 ≤ condDensity x y
  /-- Normalization $\int_{\mathcal{Y}} P_{Y|X}(y \mid x)\,d\nu(y) = 1$ for each $x$. -/
  integral_condDensity_eq_one : ∀ x, ∫ y, condDensity x y ∂baseMeasure = 1
  /-- Output symmetry involution $\pi : \mathcal{Y} \to \mathcal{Y}$. -/
  symmMap : Y → Y
  /-- Measurability of `symmMap`. -/
  measurable_symmMap : Measurable symmMap
  /-- Involutivity $\pi(\pi(y)) = y$ of the output symmetry map. -/
  involutive_symmMap : Function.Involutive symmMap
  /-- Measure preservation of `baseMeasure` under `symmMap`. -/
  measurePreserving_symmMap : MeasureTheory.MeasurePreserving symmMap baseMeasure baseMeasure
  /-- BIOS symmetry condition $P_{Y|X}(y \mid 1) = P_{Y|X}(\pi(y) \mid 0)$. -/
  condDensity_one : ∀ y, condDensity 1 y = condDensity 0 (symmMap y)

namespace BIOSChannel
variable {Y : Type*} [MeasurableSpace Y]

/-- Expose `SigmaFinite C.baseMeasure` for product-measure typeclass synthesis. -/
instance instSigmaFiniteBaseMeasure (C : BIOSChannel Y) :
    MeasureTheory.SigmaFinite C.baseMeasure := C.sigmaFinite_baseMeasure

/-- Output symmetry involution bundled as a measurable equivalence `Y ≃ᵐ Y`. -/
def symmMeasurableEquiv (C : BIOSChannel Y) : Y ≃ᵐ Y where
  toEquiv := C.involutive_symmMap.toPerm C.symmMap
  measurable_toFun := C.measurable_symmMap
  measurable_invFun := C.measurable_symmMap

@[simp] theorem symmMeasurableEquiv_apply (C : BIOSChannel Y) (y : Y) :
    C.symmMeasurableEquiv y = C.symmMap y := rfl

@[simp] theorem symmMeasurableEquiv_symm_apply (C : BIOSChannel Y) (y : Y) :
    C.symmMeasurableEquiv.symm y = C.symmMap y := rfl

/-- Dual BIOS symmetry identity $P_{Y|X}(y \mid 0) = P_{Y|X}(\pi(y) \mid 1)$. -/
theorem condDensity_zero (C : BIOSChannel Y) (y : Y) :
    C.condDensity 0 y = C.condDensity 1 (C.symmMap y) := by
  rw [C.condDensity_one (C.symmMap y), C.involutive_symmMap y]

/-- General binary shift symmetry $P_{Y|X}(y \mid x + 1) = P_{Y|X}(\pi(y) \mid x)$. -/
theorem condDensity_add_one (C : BIOSChannel Y) (x : ZMod 2) (y : Y) :
    C.condDensity (x + 1) y = C.condDensity x (C.symmMap y) := by
  rcases zmod2_cases x with rfl | rfl
  · rw [zero_add, C.condDensity_one y]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, C.condDensity_zero y]

/-- Every conditional density `C.condDensity x` is integrable with respect to `C.baseMeasure`. -/
theorem integrable_condDensity (C : BIOSChannel Y) (x : ZMod 2) :
    MeasureTheory.Integrable (C.condDensity x) C.baseMeasure :=
  integrable_of_integral_eq_one (C.integral_condDensity_eq_one x)

/-- Nondegeneracy predicate $\nu(\{y \mid P_{Y|X}(y \mid 0) \neq P_{Y|X}(y \mid 1)\}) \neq 0$. -/
def IsNondegenerate (C : BIOSChannel Y) : Prop :=
  C.baseMeasure {y | C.condDensity 0 y ≠ C.condDensity 1 y} ≠ 0

lemma isNondegenerate_def (C : BIOSChannel Y) :
    C.IsNondegenerate ↔ C.baseMeasure {y | C.condDensity 0 y ≠ C.condDensity 1 y} ≠ 0 := Iff.rfl

@[simp] theorem isNondegenerate_iff (C : BIOSChannel Y) :
    C.IsNondegenerate ↔ C.baseMeasure {y | C.condDensity 0 y ≠ C.condDensity 1 y} ≠ 0 := Iff.rfl

end BIOSChannel
end BIOSChannelDef

/-! ### Discrete bridges and concrete channels -/

section DiscreteBridges

/-- Equivalence between `ZMod 2` ($\mathbb{F}_2$) and `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

@[simp] theorem zmod2EquivBool_zero : zmod2EquivBool 0 = false := rfl
@[simp] theorem zmod2EquivBool_one : zmod2EquivBool 1 = true := rfl
@[simp] theorem zmod2EquivBool_symm_false : zmod2EquivBool.symm false = 0 := rfl
@[simp] theorem zmod2EquivBool_symm_true : zmod2EquivBool.symm true = 1 := rfl

private lemma sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [← Equiv.sum_comp zmod2EquivBool.symm, Fintype.sum_bool, add_comm]; simp

/-- Bernoulli($p$) probability mass function on `ZMod 2` with `P(1) = p` and `P(0) = 1 - p`. -/
def bernoulliZMod2PMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype (fun x : ZMod 2 ↦ ENNReal.ofReal (if x = 0 then 1 - p else p)) (by
    rw [sum_zmod2]; simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one])

@[simp] theorem bernoulliZMod2PMF_apply_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliZMod2PMF p hp0 hp1 0 = ENNReal.ofReal (1 - p) := rfl

@[simp] theorem bernoulliZMod2PMF_apply_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliZMod2PMF p hp0 hp1 1 = ENNReal.ofReal p := by
  change ENNReal.ofReal (if (1 : ZMod 2) = 0 then 1 - p else p) = ENNReal.ofReal p
  simp [show (1 : ZMod 2) ≠ 0 by decide]

/-- Real-valued probability of `0` under `bernoulliZMod2PMF p`. -/
theorem toReal_bernoulliZMod2PMF_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliZMod2PMF p hp0 hp1 0).toReal = 1 - p := by
  rw [bernoulliZMod2PMF_apply_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Real-valued probability of `1` under `bernoulliZMod2PMF p`. -/
theorem toReal_bernoulliZMod2PMF_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliZMod2PMF p hp0 hp1 1).toReal = p := by
  rw [bernoulliZMod2PMF_apply_one, ENNReal.toReal_ofReal hp0]

/-- Uniform input `bernoulliZMod2PMF (1 / 2)` coincides with `PMF.uniformFintype (ZMod 2)`. -/
theorem bernoulliZMod2PMF_half :
    bernoulliZMod2PMF (1 / 2) (by norm_num) (by norm_num) = PMF.uniformFintype (ZMod 2) := by
  have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  ext x; rcases zmod2_cases x with rfl | rfl
  · rw [bernoulliZMod2PMF_apply_zero, PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat]
    norm_num [h2]
  · rw [bernoulliZMod2PMF_apply_one, PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat, h2]

/-- Construct a `BIOSChannel Y` from a finite-output `InformationTheory.DiscreteChannel (ZMod 2) Y`
and a symmetry involution `π : Y → Y` satisfying `W 1 y = W 0 (π y)`. -/
def biosChannelOfDiscrete {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (π : Y → Y) (hπ_inv : Function.Involutive π) (hπ_symm : ∀ y, W 1 y = W 0 (π y)) :
    BIOSChannel Y where
  baseMeasure := MeasureTheory.Measure.count
  sigmaFinite_baseMeasure := inferInstance
  condDensity x y := (W x y).toReal
  measurable_condDensity _ _ _ := (Set.toFinite _).measurableSet
  condDensity_nonneg _ _ := ENNReal.toReal_nonneg
  integral_condDensity_eq_one x := by
    rw [MeasureTheory.integral_count]; exact PMF.sum_toReal_eq_one (W x)
  symmMap := π
  measurable_symmMap _ _ := (Set.toFinite _).measurableSet
  involutive_symmMap := hπ_inv
  measurePreserving_symmMap := by
    have hm : Measurable π := fun _ _ ↦ (Set.toFinite _).measurableSet
    refine ⟨hm, ?_⟩; ext s hs
    rw [MeasureTheory.Measure.map_apply hm hs, MeasureTheory.Measure.count_apply hs,
      MeasureTheory.Measure.count_apply (hs.preimage hm), ← hπ_inv.injective.encard_image,
      hπ_inv.surjective.image_preimage]
  condDensity_one y := congrArg ENNReal.toReal (hπ_symm y)

@[simp] theorem biosChannelOfDiscrete_baseMeasure {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (π : Y → Y) (hπ_inv : Function.Involutive π) (hπ_symm : ∀ y, W 1 y = W 0 (π y)) :
    (biosChannelOfDiscrete W π hπ_inv hπ_symm).baseMeasure = MeasureTheory.Measure.count := rfl

@[simp] theorem biosChannelOfDiscrete_condDensity {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (π : Y → Y) (hπ_inv : Function.Involutive π) (hπ_symm : ∀ y, W 1 y = W 0 (π y))
    (x : ZMod 2) (y : Y) :
    (biosChannelOfDiscrete W π hπ_inv hπ_symm).condDensity x y = (W x y).toReal := rfl

@[simp] theorem biosChannelOfDiscrete_symmMap {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (π : Y → Y) (hπ_inv : Function.Involutive π) (hπ_symm : ∀ y, W 1 y = W 0 (π y)) :
    (biosChannelOfDiscrete W π hπ_inv hπ_symm).symmMap = π := rfl

/-- Noiseless binary discrete channel on `ZMod 2`, sending `x` deterministically to `x`. -/
def noiselessDiscreteChannel : InformationTheory.DiscreteChannel (ZMod 2) (ZMod 2) :=
  fun x ↦ PMF.pure x

/-- Noiseless binary channel as a `BIOSChannel (ZMod 2)` with $W(y \mid x) = \mathbf{1}_{y=x}$
and symmetry involution $\pi(y) = y + 1$. -/
def noiselessBIOSChannel : BIOSChannel (ZMod 2) :=
  biosChannelOfDiscrete noiselessDiscreteChannel (fun y ↦ y + 1)
    (fun y ↦ by dsimp only; rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero])
    (fun y ↦ by
      rcases zmod2_cases y with rfl | rfl <;>
        simp [noiselessDiscreteChannel, show (1 : ZMod 2) + 1 = 0 by decide])

@[simp] theorem noiselessBIOSChannel_baseMeasure :
    noiselessBIOSChannel.baseMeasure = MeasureTheory.Measure.count := rfl

/-- Pointwise conditional density of `noiselessBIOSChannel`. -/
theorem noiselessBIOSChannel_condDensity (x y : ZMod 2) :
    noiselessBIOSChannel.condDensity x y = if y = x then 1 else 0 := by
  change (PMF.pure x y).toReal = _; by_cases h : y = x <;> simp [h]

/-- `noiselessBIOSChannel` is nondegenerate. -/
theorem noiselessBIOSChannel_isNondegenerate : noiselessBIOSChannel.IsNondegenerate := by
  rw [BIOSChannel.isNondegenerate_iff, noiselessBIOSChannel_baseMeasure,
    MeasureTheory.Measure.count_ne_zero_iff]
  exact ⟨0, by simp [noiselessBIOSChannel_condDensity]⟩

/-- Binary symmetric channel $\mathrm{BSC}(\varepsilon)$ on `ZMod 2`, obtained by transporting
`InformationTheory.binarySymmetricChannel` along `zmod2EquivBool`. -/
def bscZMod2DiscreteChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    InformationTheory.DiscreteChannel (ZMod 2) (ZMod 2) :=
  fun x ↦ (InformationTheory.binarySymmetricChannel ε hε0 hε1 (zmod2EquivBool x)).map
    zmod2EquivBool.symm

@[simp] theorem bscZMod2DiscreteChannel_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x y : ZMod 2) :
    bscZMod2DiscreteChannel ε hε0 hε1 x y =
      InformationTheory.binarySymmetricChannel ε hε0 hε1 (zmod2EquivBool x) (zmod2EquivBool y) := by
  rw [bscZMod2DiscreteChannel, PMF.map_apply, tsum_eq_single (zmod2EquivBool y)]
  · simp
  · intro b hb; have hne : y ≠ zmod2EquivBool.symm b := fun h ↦ hb (by simp [h]); simp [hne]

/-- Binary symmetric channel $\mathrm{BSC}(\varepsilon)$ as a `BIOSChannel (ZMod 2)` with
$W(x \mid x) = 1 - \varepsilon$, $W(x+1 \mid x) = \varepsilon$, and $\pi(y) = y + 1$. -/
def bscBIOSChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : BIOSChannel (ZMod 2) :=
  biosChannelOfDiscrete (bscZMod2DiscreteChannel ε hε0 hε1) (fun y ↦ y + 1)
    (fun y ↦ by dsimp only; rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero])
    (fun y ↦ by
      rcases zmod2_cases y with rfl | rfl <;>
        simp [InformationTheory.binarySymmetricChannel_apply, show (1 : ZMod 2) + 1 = 0 by decide])

@[simp] theorem bscBIOSChannel_baseMeasure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bscBIOSChannel ε hε0 hε1).baseMeasure = MeasureTheory.Measure.count := rfl

/-- Real-valued transition density of `bscBIOSChannel ε hε0 hε1`. -/
theorem bscBIOSChannel_condDensity (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : ZMod 2) :
    (bscBIOSChannel ε hε0 hε1).condDensity x y = if y = x then 1 - ε else ε := by
  change (bscZMod2DiscreteChannel ε hε0 hε1 x y).toReal = _
  rw [bscZMod2DiscreteChannel_apply, InformationTheory.toReal_binarySymmetricChannel_apply]
  simp only [zmod2EquivBool.injective.eq_iff]

/-- Bridge between `bscBIOSChannel` and `InformationTheory.binarySymmetricChannel`. -/
theorem bscBIOSChannel_condDensity_eq_binarySymmetricChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x y : ZMod 2) :
    (bscBIOSChannel ε hε0 hε1).condDensity x y =
      (InformationTheory.binarySymmetricChannel ε hε0 hε1
        (zmod2EquivBool x) (zmod2EquivBool y)).toReal := by
  change (bscZMod2DiscreteChannel ε hε0 hε1 x y).toReal = _
  rw [bscZMod2DiscreteChannel_apply]

/-- `bscBIOSChannel ε` is nondegenerate if and only if $\varepsilon \neq 1 / 2$. -/
theorem bscBIOSChannel_isNondegenerate_iff (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bscBIOSChannel ε hε0 hε1).IsNondegenerate ↔ ε ≠ 1 / 2 := by
  rw [BIOSChannel.isNondegenerate_iff, bscBIOSChannel_baseMeasure,
    MeasureTheory.Measure.count_ne_zero_iff]
  constructor
  · rintro ⟨y, hy⟩ hhalf
    rw [Set.mem_ofPred_eq, bscBIOSChannel_condDensity, bscBIOSChannel_condDensity] at hy
    rcases zmod2_cases y with rfl | rfl <;> simp [hhalf] at hy <;> norm_num at hy
  · intro hne; refine ⟨0, ?_⟩
    rw [Set.mem_ofPred_eq, bscBIOSChannel_condDensity, bscBIOSChannel_condDensity]
    simp only [↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide]
    intro h; exact hne (by linarith)

end DiscreteBridges

/-! ### Partial mutual information, capacity, and Lemma 1 -/

namespace BIOSChannel
variable {Y : Type*} [MeasurableSpace Y]

/-- Induced output density $P_Y(y) = (1 - p) P_{Y|X}(y \mid 0) + p P_{Y|X}(y \mid 1)$ for input
probability $P_X(1) = p$. -/
def outputDensity (C : BIOSChannel Y) (p : ℝ) (y : Y) : ℝ :=
  (1 - p) * C.condDensity 0 y + p * C.condDensity 1 y

lemma outputDensity_def (C : BIOSChannel Y) (p : ℝ) (y : Y) :
    C.outputDensity p y = (1 - p) * C.condDensity 0 y + p * C.condDensity 1 y := rfl

theorem measurable_outputDensity (C : BIOSChannel Y) (p : ℝ) : Measurable (C.outputDensity p) :=
  ((C.measurable_condDensity 0).const_mul (1 - p)).add ((C.measurable_condDensity 1).const_mul p)

theorem outputDensity_nonneg (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Y) :
    0 ≤ C.outputDensity p y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (C.condDensity_nonneg 0 y))
    (mul_nonneg hp0 (C.condDensity_nonneg 1 y))

theorem integrable_outputDensity (C : BIOSChannel Y) (p : ℝ) :
    MeasureTheory.Integrable (C.outputDensity p) C.baseMeasure :=
  ((C.integrable_condDensity 0).const_mul (1 - p)).add ((C.integrable_condDensity 1).const_mul p)

theorem integral_outputDensity_eq_one (C : BIOSChannel Y) (p : ℝ) :
    ∫ y, C.outputDensity p y ∂C.baseMeasure = 1 := by
  simp_rw [outputDensity_def]
  rw [MeasureTheory.integral_add ((C.integrable_condDensity 0).const_mul _)
    ((C.integrable_condDensity 1).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    C.integral_condDensity_eq_one 0, C.integral_condDensity_eq_one 1]
  ring

/-- Symmetry of `outputDensity` under the channel symmetry map: $P_{p}(\pi(y)) = P_{1 - p}(y)$. -/
theorem outputDensity_symmMap (C : BIOSChannel Y) (p : ℝ) (y : Y) :
    C.outputDensity p (C.symmMap y) = C.outputDensity (1 - p) y := by
  simp only [outputDensity_def, ← C.condDensity_one y, ← C.condDensity_zero y]; ring

/-- Partial mutual information conditioned on input `0` (in bits). -/
def partialMutualInfo0 (C : BIOSChannel Y) (p : ℝ) : ℝ :=
  ∫ y, C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y) ∂C.baseMeasure

lemma partialMutualInfo0_def (C : BIOSChannel Y) (p : ℝ) :
    C.partialMutualInfo0 p =
      ∫ y, C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y)
        ∂C.baseMeasure := rfl

/-- Partial mutual information conditioned on input `1` (in bits). -/
def partialMutualInfo1 (C : BIOSChannel Y) (p : ℝ) : ℝ :=
  ∫ y, C.condDensity 1 y * Real.logb 2 (C.condDensity 1 y / C.outputDensity p y) ∂C.baseMeasure

lemma partialMutualInfo1_def (C : BIOSChannel Y) (p : ℝ) :
    C.partialMutualInfo1 p =
      ∫ y, C.condDensity 1 y * Real.logb 2 (C.condDensity 1 y / C.outputDensity p y)
        ∂C.baseMeasure := rfl

/-- Full mutual information $I(p) = (1 - p) I_0(p) + p I_1(p)$ (in bits). -/
def biosMutualInfo (C : BIOSChannel Y) (p : ℝ) : ℝ :=
  (1 - p) * C.partialMutualInfo0 p + p * C.partialMutualInfo1 p

lemma biosMutualInfo_def (C : BIOSChannel Y) (p : ℝ) :
    C.biosMutualInfo p = (1 - p) * C.partialMutualInfo0 p + p * C.partialMutualInfo1 p := rfl

/-- Capacity $C = I(1/2)$ of a BIOS channel (in bits). -/
def biosCapacity (C : BIOSChannel Y) : ℝ := C.biosMutualInfo (1 / 2)

lemma biosCapacity_def (C : BIOSChannel Y) : C.biosCapacity = C.biosMutualInfo (1 / 2) := rfl

/-- Symmetry relation $I_1(p) = I_0(1 - p)$ for a BIOS channel. -/
theorem partialMutualInfo1_eq_partialMutualInfo0_one_sub (C : BIOSChannel Y) (p : ℝ) :
    C.partialMutualInfo1 p = C.partialMutualInfo0 (1 - p) := by
  rw [partialMutualInfo0_def, partialMutualInfo1_def]
  have hmp : MeasureTheory.MeasurePreserving C.symmMeasurableEquiv C.baseMeasure C.baseMeasure :=
    C.measurePreserving_symmMap
  rw [← hmp.integral_comp' (f := C.symmMeasurableEquiv)
    (fun y ↦ C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity (1 - p) y))]
  refine MeasureTheory.integral_congr_ae (ae_of_all C.baseMeasure fun y ↦ ?_)
  simp only [symmMeasurableEquiv_apply, ← C.condDensity_one y, C.outputDensity_symmMap,
    sub_sub_cancel]

/-- At uniform input $p = 1/2$, $I_0(1/2) = I_1(1/2)$. -/
theorem partialMutualInfo0_one_half_eq_partialMutualInfo1 (C : BIOSChannel Y) :
    C.partialMutualInfo0 (1 / 2) = C.partialMutualInfo1 (1 / 2) := by
  rw [partialMutualInfo1_eq_partialMutualInfo0_one_sub]; norm_num

/-- Capacity equals $I_0(1/2)$. -/
theorem biosCapacity_eq_partialMutualInfo0_one_half (C : BIOSChannel Y) :
    C.biosCapacity = C.partialMutualInfo0 (1 / 2) := by
  rw [biosCapacity_def, biosMutualInfo_def, ← partialMutualInfo0_one_half_eq_partialMutualInfo1]
  ring

/-- Capacity equals $I_1(1/2)$. -/
theorem biosCapacity_eq_partialMutualInfo1_one_half (C : BIOSChannel Y) :
    C.biosCapacity = C.partialMutualInfo1 (1 / 2) := by
  rw [biosCapacity_eq_partialMutualInfo0_one_half,
    partialMutualInfo0_one_half_eq_partialMutualInfo1]

/-- Symmetry of full mutual information: $I(1 - p) = I(p)$. -/
theorem biosMutualInfo_one_sub (C : BIOSChannel Y) (p : ℝ) :
    C.biosMutualInfo (1 - p) = C.biosMutualInfo p := by
  simp only [biosMutualInfo_def, partialMutualInfo1_eq_partialMutualInfo0_one_sub, sub_sub_cancel]
  ring

private lemma pointwise_mul_log_div_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : v = 0 → u = 0) :
    u - v ≤ u * Real.log (u / v) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [hv]
  · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hu_pos.ne'))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [← inv_div, Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    rw [inv_div, mul_sub, mul_div_cancel₀ _ hu_pos.ne', mul_one, mul_neg] at hmul; linarith

private lemma outputDensity_pos_of_pos0 (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {y : Y} (hy : 0 < C.condDensity 0 y) : 0 < C.outputDensity p y :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hp1) hy)
    (by linarith [C.outputDensity_def p y, mul_nonneg hp0 (C.condDensity_nonneg 1 y)])

private lemma partialMutualInfo0_integrand_measurable (C : BIOSChannel Y) (p : ℝ) :
    Measurable fun y ↦
      C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y) :=
  (C.measurable_condDensity 0).mul
    (((C.measurable_condDensity 0).div (C.measurable_outputDensity p)).log.div_const _)

private lemma partialMutualInfo0_integrand_bound (C : BIOSChannel Y) {p r : ℝ}
    (hp0 : 0 ≤ p) (hpr : p ≤ r) (hr1 : r < 1) (y : Y) :
    ‖C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y)‖ ≤
      (-Real.logb 2 (1 - r)) * C.condDensity 0 y + C.condDensity 1 y / Real.log 2 := by
  have hw0 := C.condDensity_nonneg 0 y; have hw1 := C.condDensity_nonneg 1 y
  have hr_pos : 0 < 1 - r := sub_pos.mpr hr1
  rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
  · simp [← hw0_eq, div_nonneg hw1 log_two_pos.le]
  · have hP_ge : (1 - r) * C.condDensity 0 y ≤ C.outputDensity p y := by
      rw [outputDensity_def]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - r ≤ 1 - p) hw0, mul_nonneg hp0 hw1]
    have hP_pos : 0 < C.outputDensity p y := lt_of_lt_of_le (mul_pos hr_pos hw0_pos) hP_ge
    have hratio_le : C.condDensity 0 y / C.outputDensity p y ≤ (1 - r)⁻¹ := by
      rw [div_le_iff₀ hP_pos]
      calc C.condDensity 0 y = (1 - r)⁻¹ * ((1 - r) * C.condDensity 0 y) := by
            field_simp [hr_pos.ne']
        _ ≤ (1 - r)⁻¹ * C.outputDensity p y := by gcongr
    have hlog_upper : Real.log (C.condDensity 0 y / C.outputDensity p y) ≤ -Real.log (1 - r) := by
      rw [← Real.log_inv]; exact Real.log_le_log (div_pos hw0_pos hP_pos) hratio_le
    have hupper : C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y) ≤
        (-Real.logb 2 (1 - r)) * C.condDensity 0 y := by
      rw [Real.logb, Real.logb, ← neg_div, mul_comm (-Real.log (1 - r) / Real.log 2)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_upper log_two_pos.le) hw0
    have hlower : -(C.condDensity 1 y / Real.log 2) ≤
        C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y) := by
      have hkl := pointwise_mul_log_div_ge hw0 hP_pos.le (fun h ↦ absurd h hP_pos.ne')
      have hsub : -C.condDensity 1 y ≤ C.condDensity 0 y - C.outputDensity p y := by
        rw [outputDensity_def]; nlinarith [mul_nonneg hp0 hw0, hpr.trans hr1.le]
      rw [Real.logb, ← mul_div_assoc, ← neg_div]
      exact div_le_div_of_nonneg_right (hsub.trans hkl) log_two_pos.le
    have hneg_log_nn : 0 ≤ -Real.logb 2 (1 - r) := by
      rw [Real.logb, ← neg_div]
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hr_pos.le (by linarith))) log_two_pos.le
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [mul_nonneg hneg_log_nn hw0], by linarith [div_nonneg hw1 log_two_pos.le]⟩

private lemma integrable_partialMutualInfo0_integrand (C : BIOSChannel Y) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    MeasureTheory.Integrable
      (fun y ↦ C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y))
      C.baseMeasure :=
  MeasureTheory.Integrable.mono'
    (((C.integrable_condDensity 0).const_mul (-Real.logb 2 (1 - p))).add
      ((C.integrable_condDensity 1).div_const (Real.log 2)))
    (partialMutualInfo0_integrand_measurable C p).aestronglyMeasurable
    (ae_of_all C.baseMeasure fun y ↦ partialMutualInfo0_integrand_bound C hp0 le_rfl hp1 y)

private lemma integrable_partialMutualInfo1_integrand (C : BIOSChannel Y) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    MeasureTheory.Integrable
      (fun y ↦ C.condDensity 1 y * Real.logb 2 (C.condDensity 1 y / C.outputDensity p y))
      C.baseMeasure := by
  have hint := integrable_partialMutualInfo0_integrand C (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0)
  have hmp : MeasureTheory.MeasurePreserving C.symmMeasurableEquiv C.baseMeasure C.baseMeasure :=
    C.measurePreserving_symmMap
  refine ((hmp.symm C.symmMeasurableEquiv).integrable_comp_emb
    C.symmMeasurableEquiv.symm.measurableEmbedding).mpr hint |>.congr
    (ae_of_all C.baseMeasure fun y ↦ ?_)
  simp only [Function.comp_apply, symmMeasurableEquiv_symm_apply, ← C.condDensity_one y,
    C.outputDensity_symmMap, sub_sub_cancel]

/-- At $p = 0$, the partial mutual information $I_0(0)$ vanishes. -/
theorem partialMutualInfo0_zero (C : BIOSChannel Y) : C.partialMutualInfo0 0 = 0 := by
  rw [partialMutualInfo0_def]
  refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all C.baseMeasure fun y ↦ ?_)
  dsimp only; rw [show C.outputDensity 0 y = C.condDensity 0 y by simp [outputDensity_def]]
  by_cases hy : C.condDensity 0 y = 0 <;> simp [hy]

/-- Nonnegativity of $I_0(p)$ for all $p \in [0, 1)$. -/
theorem partialMutualInfo0_nonneg (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ C.partialMutualInfo0 p := by
  have hlin_int := ((C.integrable_condDensity 0).sub (C.integrable_outputDensity p)).div_const
    (Real.log 2)
  have hlin_zero : ∫ y, (C.condDensity 0 y - C.outputDensity p y) / Real.log 2
      ∂C.baseMeasure = 0 := by
    rw [MeasureTheory.integral_div,
      MeasureTheory.integral_sub (C.integrable_condDensity 0) (C.integrable_outputDensity p),
      C.integral_condDensity_eq_one 0, C.integral_outputDensity_eq_one p, sub_self, zero_div]
  rw [← hlin_zero, partialMutualInfo0_def]
  refine MeasureTheory.integral_mono hlin_int (integrable_partialMutualInfo0_integrand C hp0 hp1)
    fun y ↦ ?_
  have hw0 := C.condDensity_nonneg 0 y; have hP := C.outputDensity_nonneg hp0 hp1.le y
  rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
  · rw [← hw0_eq, zero_mul, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP) log_two_pos.le
  · have hP_pos := C.outputDensity_pos_of_pos0 hp0 hp1 hw0_pos
    simpa [Real.logb, mul_div_assoc] using div_le_div_of_nonneg_right
      (pointwise_mul_log_div_ge hw0 hP_pos.le (fun h ↦ absurd h hP_pos.ne')) log_two_pos.le

/-- Nonnegativity of $I(p)$ for all $p \in [0, 1]$. -/
theorem biosMutualInfo_nonneg (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ C.biosMutualInfo p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0_pos
  · simp [biosMutualInfo_def, C.partialMutualInfo0_zero]
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · simp [biosMutualInfo_def, partialMutualInfo1_eq_partialMutualInfo0_one_sub,
      C.partialMutualInfo0_zero]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (C.partialMutualInfo0_nonneg hp0 hp1_lt))
    (mul_nonneg hp0_pos.le ((C.partialMutualInfo1_eq_partialMutualInfo0_one_sub p).symm ▸
      C.partialMutualInfo0_nonneg (sub_nonneg.mpr hp1) (sub_lt_self 1 hp0_pos)))

private lemma biosCapacity_sub_biosMutualInfo_integrand (C : BIOSChannel Y) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (y : Y) :
    (1 - p) * (C.condDensity 0 y *
        Real.logb 2 (C.condDensity 0 y / C.outputDensity (1 / 2) y) -
      C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y)) +
    p * (C.condDensity 1 y *
        Real.logb 2 (C.condDensity 1 y / C.outputDensity (1 / 2) y) -
      C.condDensity 1 y * Real.logb 2 (C.condDensity 1 y / C.outputDensity p y)) =
    C.outputDensity p y * Real.logb 2 (C.outputDensity p y / C.outputDensity (1 / 2) y) := by
  have hw0 := C.condDensity_nonneg 0 y; have hw1 := C.condDensity_nonneg 1 y
  have hlog_sub : ∀ {w Pp Ph : ℝ}, 0 ≤ w → 0 < Pp → 0 < Ph →
      w * Real.logb 2 (w / Ph) - w * Real.logb 2 (w / Pp) = w * Real.logb 2 (Pp / Ph) := by
    intro w Pp Ph hw hPp hPh; rcases eq_or_lt_of_le hw with rfl | hw_pos
    · simp
    · simp only [Real.logb, Real.log_div hw_pos.ne' hPh.ne', Real.log_div hw_pos.ne' hPp.ne',
        Real.log_div hPp.ne' hPh.ne']; ring
  rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
  · rcases eq_or_lt_of_le hw1 with hw1_eq | hw1_pos
    · simp [← hw0_eq, ← hw1_eq, outputDensity_def]
    · have hPp : 0 < C.outputDensity p y := by rw [outputDensity_def, ← hw0_eq]; nlinarith
      have hPh : 0 < C.outputDensity (1 / 2) y := by rw [outputDensity_def, ← hw0_eq]; nlinarith
      rw [← hw0_eq, zero_mul, zero_mul, sub_self, mul_zero, zero_add, hlog_sub hw1 hPp hPh,
        outputDensity_def, ← hw0_eq, mul_zero, zero_add, mul_assoc]
  · have hPp := C.outputDensity_pos_of_pos0 hp0.le hp1 hw0_pos
    have hPh := C.outputDensity_pos_of_pos0 (p := 1 / 2) (by norm_num) (by norm_num) hw0_pos
    rw [hlog_sub hw0 hPp hPh, hlog_sub hw1 hPp hPh, outputDensity_def]; ring

/-- Capacity optimality: $I(p) \le C = I(1/2)$ for every $p \in [0, 1]$. -/
theorem biosMutualInfo_le_biosCapacity (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    C.biosMutualInfo p ≤ C.biosCapacity := by
  have hcap_nn : 0 ≤ C.biosCapacity := C.biosMutualInfo_nonneg (by norm_num) (by norm_num)
  rcases eq_or_lt_of_le hp0 with rfl | hp0_pos
  · simpa [biosMutualInfo_def, C.partialMutualInfo0_zero] using hcap_nn
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · simpa [biosMutualInfo_def, partialMutualInfo1_eq_partialMutualInfo0_one_sub,
      C.partialMutualInfo0_zero] using hcap_nn
  have h0h := integrable_partialMutualInfo0_integrand C (p := 1 / 2) (by norm_num) (by norm_num)
  have h1h := integrable_partialMutualInfo1_integrand C (p := 1 / 2) (by norm_num) (by norm_num)
  have h0p := integrable_partialMutualInfo0_integrand C hp0_pos.le hp1_lt
  have h1p := integrable_partialMutualInfo1_integrand C hp0_pos hp1_lt.le
  have hrhs_int : MeasureTheory.Integrable
      (fun y ↦ C.outputDensity p y * Real.logb 2 (C.outputDensity p y / C.outputDensity (1 / 2) y))
      C.baseMeasure :=
    (((h0h.sub h0p).const_mul _).add ((h1h.sub h1p).const_mul _)).congr
      (ae_of_all C.baseMeasure (biosCapacity_sub_biosMutualInfo_integrand C hp0_pos hp1_lt))
  have hlin_int :=
    ((C.integrable_outputDensity p).sub (C.integrable_outputDensity (1 / 2))).div_const (Real.log 2)
  have hlin_zero : ∫ y, (C.outputDensity p y - C.outputDensity (1 / 2) y) / Real.log 2
      ∂C.baseMeasure = 0 := by
    rw [MeasureTheory.integral_div,
      MeasureTheory.integral_sub (C.integrable_outputDensity p) (C.integrable_outputDensity _),
      C.integral_outputDensity_eq_one p, C.integral_outputDensity_eq_one _, sub_self, zero_div]
  have hkl_nonneg : 0 ≤ ∫ y, C.outputDensity p y *
      Real.logb 2 (C.outputDensity p y / C.outputDensity (1 / 2) y) ∂C.baseMeasure := by
    rw [← hlin_zero]; refine MeasureTheory.integral_mono hlin_int hrhs_int fun y ↦ ?_
    have hPp := C.outputDensity_nonneg hp0_pos.le hp1_lt.le y
    have hPh := C.outputDensity_nonneg (p := 1 / 2) (by norm_num) (by norm_num) y
    have himp : C.outputDensity (1 / 2) y = 0 → C.outputDensity p y = 0 := by
      intro h0; have hw0 := C.condDensity_nonneg 0 y; have hw1 := C.condDensity_nonneg 1 y
      norm_num [outputDensity_def] at h0
      simp [outputDensity_def, show C.condDensity 0 y = 0 by nlinarith,
        show C.condDensity 1 y = 0 by nlinarith]
    simpa [Real.logb, mul_div_assoc] using
      div_le_div_of_nonneg_right (pointwise_mul_log_div_ge hPp hPh himp) log_two_pos.le
  have hi := MeasureTheory.integral_add ((h0h.sub h0p).const_mul (1 - p))
    ((h1h.sub h1p).const_mul p)
  simp only [Pi.sub_apply] at hi
  have hdiff_eq : C.biosCapacity - C.biosMutualInfo p =
      ∫ y, C.outputDensity p y * Real.logb 2 (C.outputDensity p y / C.outputDensity (1 / 2) y)
        ∂C.baseMeasure := by
    rw [← MeasureTheory.integral_congr_ae
      (ae_of_all C.baseMeasure (biosCapacity_sub_biosMutualInfo_integrand C hp0_pos hp1_lt)),
      hi, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub h0h h0p, MeasureTheory.integral_sub h1h h1p,
      C.biosCapacity_eq_partialMutualInfo0_one_half,
      show C.partialMutualInfo0 (1 / 2) =
        (1 - p) * C.partialMutualInfo0 (1 / 2) + p * C.partialMutualInfo1 (1 / 2) by
          rw [← C.partialMutualInfo0_one_half_eq_partialMutualInfo1]; ring,
      C.biosMutualInfo_def]
    simp only [partialMutualInfo0_def, partialMutualInfo1_def]
    ring
  linarith

/-- Nonnegativity of BIOS channel capacity: $0 \le C$. -/
theorem biosCapacity_nonneg (C : BIOSChannel Y) : 0 ≤ C.biosCapacity :=
  C.biosMutualInfo_nonneg (by norm_num) (by norm_num)

/-- Binary input upper bound on BIOS channel capacity: $C \le 1$ bit. -/
theorem biosCapacity_le_one (C : BIOSChannel Y) : C.biosCapacity ≤ 1 := by
  rw [C.biosCapacity_eq_partialMutualInfo0_one_half, partialMutualInfo0_def]
  refine le_trans (MeasureTheory.integral_mono
    (integrable_partialMutualInfo0_integrand C (p := 1 / 2) (by norm_num) (by norm_num))
    (C.integrable_condDensity 0) fun y ↦ ?_) (C.integral_condDensity_eq_one 0).le
  have hw0 := C.condDensity_nonneg 0 y
  rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
  · simp [← hw0_eq]
  · have hPh : (1 / 2 : ℝ) * C.condDensity 0 y ≤ C.outputDensity (1 / 2) y := by
      rw [outputDensity_def]
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (C.condDensity_nonneg 1 y)]
    have hPh_pos : 0 < C.outputDensity (1 / 2) y :=
      lt_of_lt_of_le (mul_pos (by norm_num) hw0_pos) hPh
    have hlog_le : Real.logb 2 (C.condDensity 0 y / C.outputDensity (1 / 2) y) ≤ 1 := by
      rw [Real.logb, div_le_one log_two_pos]
      exact Real.log_le_log (div_pos hw0_pos hPh_pos) ((div_le_iff₀ hPh_pos).mpr (by linarith))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog_le hw0

end BIOSChannel

section DiscreteCapacityBridge

/-- For a discrete BIOS channel `biosChannelOfDiscrete W π hπ_inv hπ_symm`, `biosMutualInfo p`
matches `InformationTheory.channelMutualInfo (bernoulliZMod2PMF p hp0 hp1) W`. -/
theorem biosMutualInfo_biosChannelOfDiscrete {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (π : Y → Y) (hπ_inv : Function.Involutive π) (hπ_symm : ∀ y, W 1 y = W 0 (π y))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (biosChannelOfDiscrete W π hπ_inv hπ_symm).biosMutualInfo p =
      InformationTheory.channelMutualInfo (bernoulliZMod2PMF p hp0 hp1) W := by
  let C := biosChannelOfDiscrete W π hπ_inv hπ_symm
  have hout : ∀ y : Y,
      (InformationTheory.channelOutputPMF (bernoulliZMod2PMF p hp0 hp1) W y).toReal =
        C.outputDensity p y := fun y ↦ by
    rw [InformationTheory.toReal_channelOutputPMF_apply, sum_zmod2,
      toReal_bernoulliZMod2PMF_zero p hp0 hp1, toReal_bernoulliZMod2PMF_one p hp0 hp1,
      BIOSChannel.outputDensity_def, biosChannelOfDiscrete_condDensity,
      biosChannelOfDiscrete_condDensity]
  rw [InformationTheory.channelMutualInfo_eq_sum, sum_zmod2,
    toReal_bernoulliZMod2PMF_zero p hp0 hp1, toReal_bernoulliZMod2PMF_one p hp0 hp1,
    BIOSChannel.biosMutualInfo_def, BIOSChannel.partialMutualInfo0_def,
    BIOSChannel.partialMutualInfo1_def, biosChannelOfDiscrete_baseMeasure,
    MeasureTheory.integral_count, MeasureTheory.integral_count, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ ?_ <;>
    simp only [C, biosChannelOfDiscrete_condDensity, hout y, mul_assoc]

/-- Capacity `biosCapacity` of a discrete BIOS channel equals `InformationTheory.infoCapacity W`. -/
theorem biosCapacity_biosChannelOfDiscrete {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (W : InformationTheory.DiscreteChannel (ZMod 2) Y)
    (π : Y → Y) (hπ_inv : Function.Involutive π) (hπ_symm : ∀ y, W 1 y = W 0 (π y)) :
    (biosChannelOfDiscrete W π hπ_inv hπ_symm).biosCapacity = InformationTheory.infoCapacity W := by
  let C := biosChannelOfDiscrete W π hπ_inv hπ_symm
  refine le_antisymm ?_ ?_
  · rw [BIOSChannel.biosCapacity_def,
      biosMutualInfo_biosChannelOfDiscrete W π hπ_inv hπ_symm (by norm_num) (by norm_num)]
    exact InformationTheory.channelMutualInfo_le_infoCapacity _ W
  · rw [InformationTheory.infoCapacity_def]
    refine csSup_le ⟨_, ⟨PMF.uniformFintype (ZMod 2), rfl⟩⟩ ?_
    rintro _ ⟨q, rfl⟩
    let p : ℝ := (q 1).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one 1)
    have hq_eq : q = bernoulliZMod2PMF p hp0 hp1 := by
      have hsum : (q 0).toReal + (q 1).toReal = 1 := by
        rw [← sum_zmod2 (fun x ↦ (q x).toReal)]; exact PMF.sum_toReal_eq_one q
      ext x; rcases zmod2_cases x with rfl | rfl
      · exact (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top 0)
          ((bernoulliZMod2PMF p hp0 hp1).apply_ne_top 0)).mp
          (by rw [toReal_bernoulliZMod2PMF_zero p hp0 hp1]; linarith)
      · exact (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top 1)
          ((bernoulliZMod2PMF p hp0 hp1).apply_ne_top 1)).mp
          (by rw [toReal_bernoulliZMod2PMF_one p hp0 hp1])
    dsimp only; rw [hq_eq, ← biosMutualInfo_biosChannelOfDiscrete W π hπ_inv hπ_symm hp0 hp1]
    exact C.biosMutualInfo_le_biosCapacity hp0 hp1

/-- Partial mutual information $I_0(p) = -\log_2(1 - p)$ for the noiseless binary channel when
$p < 1$. -/
theorem noiselessBIOSChannel_partialMutualInfo0 {p : ℝ} (hp1 : p < 1) :
    noiselessBIOSChannel.partialMutualInfo0 p = -Real.logb 2 (1 - p) := by
  rw [BIOSChannel.partialMutualInfo0_def, noiselessBIOSChannel_baseMeasure,
    MeasureTheory.integral_count, sum_zmod2]
  have h00 : noiselessBIOSChannel.condDensity 0 0 = 1 := by simp [noiselessBIOSChannel_condDensity]
  have h01 : noiselessBIOSChannel.condDensity 0 1 = 0 := by simp [noiselessBIOSChannel_condDensity]
  have h10 : noiselessBIOSChannel.condDensity 1 0 = 0 := by simp [noiselessBIOSChannel_condDensity]
  have hout0 : noiselessBIOSChannel.outputDensity p 0 = 1 - p := by
    simp [BIOSChannel.outputDensity_def, h00, h10]
  rw [h00, h01, hout0, zero_mul, add_zero, one_mul, Real.logb,
    Real.log_div one_ne_zero (sub_pos.mpr hp1).ne', Real.log_one, zero_sub, neg_div]
  rfl

/-- Capacity of the noiseless binary channel equals `1` bit. -/
theorem noiselessBIOSChannel_biosCapacity : noiselessBIOSChannel.biosCapacity = 1 := by
  rw [BIOSChannel.biosCapacity_eq_partialMutualInfo0_one_half,
    noiselessBIOSChannel_partialMutualInfo0 (by norm_num), Real.logb,
    show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, neg_div, neg_neg,
    div_self log_two_pos.ne']

private lemma channelMutualInfo_bscZMod2 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (p : PMF (ZMod 2)) :
    InformationTheory.channelMutualInfo p (bscZMod2DiscreteChannel ε hε0 hε1) =
      InformationTheory.channelMutualInfo (p.map zmod2EquivBool)
        (InformationTheory.binarySymmetricChannel ε hε0 hε1) := by
  have hpmf : ∀ b : Bool, (p.map zmod2EquivBool) b = p (zmod2EquivBool.symm b) := fun b ↦ by
    rw [PMF.map_apply, tsum_eq_single (zmod2EquivBool.symm b)]
    · simp
    · intro x hx
      simp [show b ≠ zmod2EquivBool x from fun h ↦ hx (by rw [h, Equiv.symm_apply_apply])]
  simp only [InformationTheory.channelMutualInfo_eq_sum]
  rw [← Equiv.sum_comp zmod2EquivBool.symm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Equiv.sum_comp zmod2EquivBool.symm]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  have hout : InformationTheory.channelOutputPMF (p.map zmod2EquivBool)
      (InformationTheory.binarySymmetricChannel ε hε0 hε1) b' =
      InformationTheory.channelOutputPMF p (bscZMod2DiscreteChannel ε hε0 hε1)
        (zmod2EquivBool.symm b') := by
    rw [InformationTheory.channelOutputPMF_apply_fintype,
      InformationTheory.channelOutputPMF_apply_fintype, ← Equiv.sum_comp zmod2EquivBool.symm]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [hpmf, bscZMod2DiscreteChannel_apply]
  simp [hpmf, hout, bscZMod2DiscreteChannel_apply]

/-- Capacity of `bscBIOSChannel ε` equals $1 - H_2(\varepsilon)$. -/
theorem bscBIOSChannel_biosCapacity (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bscBIOSChannel ε hε0 hε1).biosCapacity = 1 - Real.qaryEntropyBase 2 ε := by
  have hbridge : (bscBIOSChannel ε hε0 hε1).biosCapacity =
      InformationTheory.infoCapacity (bscZMod2DiscreteChannel ε hε0 hε1) :=
    biosCapacity_biosChannelOfDiscrete _ _ _ _
  have heq : (Set.range fun p : PMF (ZMod 2) ↦
        InformationTheory.channelMutualInfo p (bscZMod2DiscreteChannel ε hε0 hε1)) =
      (Set.range fun q : PMF Bool ↦ InformationTheory.channelMutualInfo q
        (InformationTheory.binarySymmetricChannel ε hε0 hε1)) := by
    ext r; simp only [Set.mem_range]; constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.map zmod2EquivBool, (channelMutualInfo_bscZMod2 ε hε0 hε1 p).symm⟩
    · rintro ⟨q, rfl⟩; refine ⟨q.map zmod2EquivBool.symm, ?_⟩
      rw [channelMutualInfo_bscZMod2, PMF.map_comp,
        show zmod2EquivBool ∘ zmod2EquivBool.symm = id from
          funext zmod2EquivBool.apply_symm_apply, PMF.map_id]
  rw [hbridge, InformationTheory.infoCapacity_def, heq, ← InformationTheory.infoCapacity_def,
    InformationTheory.infoCapacity_binarySymmetricChannel ε hε0 hε1]

/-- Expanded log-base-2 form of the BSC capacity:
$C(\mathrm{BSC}(\varepsilon)) = 1 + \varepsilon \log_2 \varepsilon +
(1 - \varepsilon) \log_2 (1 - \varepsilon)$. -/
theorem bscBIOSChannel_biosCapacity_eq (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bscBIOSChannel ε hε0 hε1).biosCapacity =
      1 + ε * Real.logb 2 ε + (1 - ε) * Real.logb 2 (1 - ε) := by
  rw [bscBIOSChannel_biosCapacity, Real.qaryEntropyBase_eq_logb]; norm_num [Real.logb_one]; ring

end DiscreteCapacityBridge

/-! ### Lemma 1: Continuity, differentiability, and strict monotonicity of $I_0(p)$ -/

namespace BIOSChannel
variable {Y : Type*} [MeasurableSpace Y]

/-- Continuity of $I_0(p)$ on $[0, 1)$. -/
theorem continuousOn_partialMutualInfo0_Ico (C : BIOSChannel Y) :
    ContinuousOn C.partialMutualInfo0 (Set.Ico 0 1) := by
  intro p₀ hp₀
  let r : ℝ := (1 + p₀) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith [hp₀.2]
  have hnhds : Set.Ico 0 r ∈ 𝓝[Set.Ico 0 1] p₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio r, Iio_mem_nhds (by dsimp [r]; linarith [hp₀.2]), fun p hp ↦ ⟨hp.2.1, hp.1⟩⟩
  refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun y ↦
    (-Real.logb 2 (1 - r)) * C.condDensity 0 y + C.condDensity 1 y / Real.log 2)
    (Filter.Eventually.of_forall fun p ↦
      (partialMutualInfo0_integrand_measurable C p).aestronglyMeasurable)
    (by filter_upwards [hnhds] with p hp; exact ae_of_all C.baseMeasure fun y ↦
      partialMutualInfo0_integrand_bound C hp.1 hp.2.le hr1 y)
    (((C.integrable_condDensity 0).const_mul _).add ((C.integrable_condDensity 1).div_const _))
    (ae_of_all C.baseMeasure fun y ↦ ?_)
  rcases eq_or_lt_of_le (C.condDensity_nonneg 0 y) with hw0_eq | hw0_pos
  · simp only [← hw0_eq, zero_mul]; exact continuousWithinAt_const
  · have hP0 := (C.outputDensity_pos_of_pos0 hp₀.1 hp₀.2 hw0_pos).ne'
    have hcont_P : ContinuousWithinAt (fun p ↦ C.outputDensity p y) (Set.Ico 0 1) p₀ := by
      unfold outputDensity; fun_prop
    have hcont_log : ContinuousWithinAt (fun p ↦ Real.log (C.outputDensity p y))
        (Set.Ico 0 1) p₀ :=
      ContinuousAt.comp_continuousWithinAt (g := Real.log) (f := fun p ↦ C.outputDensity p y)
        (Real.continuousAt_log hP0) hcont_P
    have hev :
        (fun p ↦ C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y)) =ᶠ[
          𝓝[Set.Ico 0 1] p₀]
        fun p ↦ (C.condDensity 0 y / Real.log 2) *
          (Real.log (C.condDensity 0 y) - Real.log (C.outputDensity p y)) := by
      filter_upwards [hcont_P.eventually_ne hP0] with p hp
      simp only [Real.logb, Real.log_div hw0_pos.ne' hp]; ring
    exact (continuousWithinAt_const.mul
      (continuousWithinAt_const.sub hcont_log)).congr_of_eventuallyEq hev
      (by simp [Real.logb, Real.log_div hw0_pos.ne' hP0]; ring)

/-- Continuity of $I_0(p)$ on $[0, 1/2]$ (Lemma 1). -/
theorem continuousOn_partialMutualInfo0 (C : BIOSChannel Y) :
    ContinuousOn C.partialMutualInfo0 (Set.Icc 0 (1 / 2)) :=
  C.continuousOn_partialMutualInfo0_Ico.mono (Set.Icc_subset_Ico_right (by norm_num))

private lemma deriv_integrand_bound (C : BIOSChannel Y) {a b q : ℝ}
    (ha0 : 0 < a) (hb1 : b < 1) (hqa : a ≤ q) (hqb : q ≤ b) (y : Y) :
    |C.condDensity 0 y * (C.condDensity 0 y - C.condDensity 1 y) / C.outputDensity q y| ≤
      (1 / (1 - b) + 1 / a) * C.condDensity 0 y := by
  have hw0 := C.condDensity_nonneg 0 y; have hw1 := C.condDensity_nonneg 1 y
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
  · simp [← hw0_eq]
  · have hPq_ge0 : (1 - b) * C.condDensity 0 y ≤ C.outputDensity q y := by
      rw [outputDensity_def]
      linarith [mul_le_mul_of_nonneg_right (by linarith : 1 - b ≤ 1 - q) hw0,
        mul_nonneg (ha0.le.trans hqa) hw1]
    have hPq_ge1 : a * C.condDensity 1 y ≤ C.outputDensity q y := by
      rw [outputDensity_def]
      linarith [mul_le_mul_of_nonneg_right hqa hw1,
        mul_nonneg (sub_nonneg.mpr (hqb.trans hb1.le)) hw0]
    have hPq_pos : 0 < C.outputDensity q y := lt_of_lt_of_le (mul_pos h1b hw0_pos) hPq_ge0
    have hdiv0 : C.condDensity 0 y / C.outputDensity q y ≤ 1 / (1 - b) := by
      rw [div_le_div_iff₀ hPq_pos h1b, one_mul, mul_comm]; exact hPq_ge0
    have hdiv1 : C.condDensity 1 y / C.outputDensity q y ≤ 1 / a := by
      rw [div_le_div_iff₀ hPq_pos ha0, one_mul, mul_comm]; exact hPq_ge1
    have habs : |C.condDensity 0 y - C.condDensity 1 y| ≤
        C.condDensity 0 y + C.condDensity 1 y := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_div, abs_mul, abs_of_nonneg hw0, abs_of_pos hPq_pos]
    calc C.condDensity 0 y * |C.condDensity 0 y - C.condDensity 1 y| / C.outputDensity q y
        ≤ C.condDensity 0 y * (C.condDensity 0 y + C.condDensity 1 y) / C.outputDensity q y := by
          gcongr
      _ = C.condDensity 0 y * (C.condDensity 0 y / C.outputDensity q y +
            C.condDensity 1 y / C.outputDensity q y) := by ring
      _ ≤ C.condDensity 0 y * (1 / (1 - b) + 1 / a) := by gcongr
      _ = (1 / (1 - b) + 1 / a) * C.condDensity 0 y := mul_comm _ _

private lemma integrable_deriv_integrand (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    MeasureTheory.Integrable (fun y ↦
      C.condDensity 0 y * (C.condDensity 0 y - C.condDensity 1 y) / C.outputDensity p y)
      C.baseMeasure :=
  MeasureTheory.Integrable.mono'
    ((C.integrable_condDensity 0).const_mul (1 / (1 - p) + 1 / p))
    (((C.measurable_condDensity 0).mul ((C.measurable_condDensity 0).sub
      (C.measurable_condDensity 1))).div (C.measurable_outputDensity p)).aestronglyMeasurable
    (ae_of_all C.baseMeasure fun y ↦ by
      rw [Real.norm_eq_abs]; exact deriv_integrand_bound C hp0 hp1 le_rfl le_rfl y)

private lemma hasDerivAt_outputDensity (C : BIOSChannel Y) (y : Y) (q : ℝ) :
    HasDerivAt (fun t ↦ C.outputDensity t y) (C.condDensity 1 y - C.condDensity 0 y) q := by
  rw [show (fun t ↦ C.outputDensity t y) =
      fun t ↦ C.condDensity 0 y + t * (C.condDensity 1 y - C.condDensity 0 y) from
    funext fun t ↦ by simp only [outputDensity_def]; ring]
  simpa using ((hasDerivAt_id q).mul_const (C.condDensity 1 y - C.condDensity 0 y)).const_add
    (C.condDensity 0 y)

/-- Exact derivative of $I_0(p)$ on $(0, 1)$:
$I_0'(p) = \frac{1}{\log 2} \int_{\mathcal{Y}}
  \frac{P_{Y|X}(y \mid 0)(P_{Y|X}(y \mid 0) - P_{Y|X}(y \mid 1))}{P_p(y)}\,d\nu(y)$. -/
theorem hasDerivAt_partialMutualInfo0 (C : BIOSChannel Y) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt C.partialMutualInfo0
      ((1 / Real.log 2) * ∫ y, C.condDensity 0 y *
        (C.condDensity 0 y - C.condDensity 1 y) / C.outputDensity p y ∂C.baseMeasure) p := by
  let a : ℝ := p / 2; let b : ℝ := (1 + p) / 2; let s : Set ℝ := Set.Ioo a b
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hs_nhds : s ∈ 𝓝 p := isOpen_Ioo.mem_nhds ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let F : ℝ → Y → ℝ := fun q y ↦
    C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity q y)
  let F' : ℝ → Y → ℝ := fun q y ↦
    (1 / Real.log 2) * (C.condDensity 0 y *
      (C.condDensity 0 y - C.condDensity 1 y) / C.outputDensity q y)
  let bound : Y → ℝ := fun y ↦ (1 / Real.log 2) * (1 / (1 - b) + 1 / a) * C.condDensity 0 y
  have h_bound : ∀ᵐ y ∂C.baseMeasure, ∀ q ∈ s, ‖F' q y‖ ≤ bound y :=
    ae_of_all C.baseMeasure fun y q hq ↦ by
      rw [Real.norm_eq_abs]
      simp only [F', bound, abs_mul, abs_of_nonneg (div_nonneg zero_le_one log_two_pos.le),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (deriv_integrand_bound C ha0 hb1 hq.1.le hq.2.le y)
        (div_nonneg zero_le_one log_two_pos.le)
  have h_diff : ∀ᵐ y ∂C.baseMeasure, ∀ q ∈ s, HasDerivAt (F · y) (F' q y) q :=
    ae_of_all C.baseMeasure fun y q hq ↦ by
      rcases eq_or_lt_of_le (C.condDensity_nonneg 0 y) with hw0_eq | hw0_pos
      · simp only [F, F', ← hw0_eq, zero_mul, zero_div, mul_zero]; exact hasDerivAt_const q 0
      · have hPq_pos := C.outputDensity_pos_of_pos0 (ha0.trans hq.1).le (hq.2.trans hb1) hw0_pos
        have hcont_P : Continuous (fun t ↦ C.outputDensity t y) := by unfold outputDensity; fun_prop
        have hev : (fun t ↦ F t y) =ᶠ[𝓝 q] (fun t ↦ (C.condDensity 0 y / Real.log 2) *
            (Real.log (C.condDensity 0 y) - Real.log (C.outputDensity t y))) := by
          filter_upwards [hcont_P.continuousAt.eventually_ne hPq_pos.ne'] with t ht
          simp only [F, Real.logb, Real.log_div hw0_pos.ne' ht]; ring
        have hd_mul := (((hasDerivAt_outputDensity C y q).log hPq_pos.ne').const_sub
          (Real.log (C.condDensity 0 y))).const_mul (C.condDensity 0 y / Real.log 2)
        refine (hd_mul.congr_of_eventuallyEq hev).congr_deriv ?_
        simp only [F']; field_simp [log_two_pos.ne', hPq_pos.ne']; ring
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Filter.Eventually.of_forall fun q ↦
      (partialMutualInfo0_integrand_measurable C q).aestronglyMeasurable)
    (integrable_partialMutualInfo0_integrand C hp0.le hp1)
    ((integrable_deriv_integrand C hp0 hp1).const_mul _ |>.aestronglyMeasurable)
    h_bound ((C.integrable_condDensity 0).const_mul _) h_diff
  rw [show C.partialMutualInfo0 = fun q ↦ ∫ y, F q y ∂C.baseMeasure from rfl]
  convert hderiv using 1; dsimp only [F']; rw [MeasureTheory.integral_const_mul]

private lemma slope_partialMutualInfo0_bound (C : BIOSChannel Y) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (y : Y) :
    ‖(C.condDensity 0 y / p) * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y)‖ ≤
      (2 * C.condDensity 0 y + C.condDensity 1 y) / Real.log 2 := by
  have hw0 := C.condDensity_nonneg 0 y; have hw1 := C.condDensity_nonneg 1 y
  rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
  · simp only [← hw0_eq, zero_div, zero_mul, norm_zero]
    exact div_nonneg (by linarith) log_two_pos.le
  · have hP_ge : (1 / 2 : ℝ) * C.condDensity 0 y ≤ C.outputDensity p y := by
      rw [outputDensity_def]; nlinarith
    have hP_pos : 0 < C.outputDensity p y := lt_of_lt_of_le (mul_pos (by norm_num) hw0_pos) hP_ge
    have hG_upper : (C.condDensity 0 y / p) *
        Real.logb 2 (C.condDensity 0 y / C.outputDensity p y) ≤
        2 * C.condDensity 0 y / Real.log 2 := by
      have hsub : C.condDensity 0 y / C.outputDensity p y - 1 =
          p * (C.condDensity 0 y - C.condDensity 1 y) / C.outputDensity p y := by
        field_simp [hP_pos.ne']; rw [outputDensity_def]; ring
      have hlog : Real.log (C.condDensity 0 y / C.outputDensity p y) ≤
          p * (C.condDensity 0 y - C.condDensity 1 y) / C.outputDensity p y := by
        linarith [Real.log_le_sub_one_of_pos (div_pos hw0_pos hP_pos)]
      have h1 : (C.condDensity 0 y / p) *
          Real.logb 2 (C.condDensity 0 y / C.outputDensity p y) ≤
          C.condDensity 0 y * (C.condDensity 0 y - C.condDensity 1 y) /
            C.outputDensity p y / Real.log 2 := by
        rw [Real.logb, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ log_two_pos.le
        calc (C.condDensity 0 y / p) * Real.log (C.condDensity 0 y / C.outputDensity p y)
            ≤ (C.condDensity 0 y / p) *
                (p * (C.condDensity 0 y - C.condDensity 1 y) / C.outputDensity p y) :=
              mul_le_mul_of_nonneg_left hlog (div_pos hw0_pos hp0).le
          _ = C.condDensity 0 y * (C.condDensity 0 y - C.condDensity 1 y) /
                C.outputDensity p y := by field_simp [hp0.ne']
      have h2 : C.condDensity 0 y * (C.condDensity 0 y - C.condDensity 1 y) /
          C.outputDensity p y ≤ 2 * C.condDensity 0 y := by
        rw [div_le_iff₀ hP_pos]
        nlinarith [mul_nonneg hw0 hw1,
          mul_nonneg (by linarith : 0 ≤ 2 * C.condDensity 0 y) (sub_nonneg.mpr hP_ge)]
      exact h1.trans (div_le_div_of_nonneg_right h2 log_two_pos.le)
    have hG_lower : -(C.condDensity 1 y / Real.log 2) ≤
        (C.condDensity 0 y / p) * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y) := by
      have hsub : C.outputDensity p y / C.condDensity 0 y - 1 =
          p * (C.condDensity 1 y - C.condDensity 0 y) / C.condDensity 0 y := by
        field_simp [hw0_pos.ne']; rw [outputDensity_def]; ring
      have hlog : Real.log (C.outputDensity p y / C.condDensity 0 y) ≤
          p * (C.condDensity 1 y - C.condDensity 0 y) / C.condDensity 0 y := by
        linarith [Real.log_le_sub_one_of_pos (div_pos hP_pos hw0_pos)]
      have hmul : C.condDensity 0 y / (p * Real.log 2) *
          Real.log (C.outputDensity p y / C.condDensity 0 y) ≤
          (C.condDensity 1 y - C.condDensity 0 y) / Real.log 2 := by
        calc C.condDensity 0 y / (p * Real.log 2) *
              Real.log (C.outputDensity p y / C.condDensity 0 y)
            ≤ C.condDensity 0 y / (p * Real.log 2) *
                (p * (C.condDensity 1 y - C.condDensity 0 y) / C.condDensity 0 y) :=
              mul_le_mul_of_nonneg_left hlog (div_pos hw0_pos (mul_pos hp0 log_two_pos)).le
          _ = (C.condDensity 1 y - C.condDensity 0 y) / Real.log 2 := by
              field_simp [hp0.ne', hw0_pos.ne', log_two_pos.ne']
      have hGeq : (C.condDensity 0 y / p) *
          Real.logb 2 (C.condDensity 0 y / C.outputDensity p y) =
          -(C.condDensity 0 y / (p * Real.log 2) *
            Real.log (C.outputDensity p y / C.condDensity 0 y)) := by
        simp only [Real.logb]
        rw [Real.log_div hw0_pos.ne' hP_pos.ne', Real.log_div hP_pos.ne' hw0_pos.ne']
        field_simp [hp0.ne', log_two_pos.ne', hw0_pos.ne']; ring
      have hneg : -(C.condDensity 1 y / Real.log 2) ≤
          -((C.condDensity 1 y - C.condDensity 0 y) / Real.log 2) := by
        rw [neg_le_neg_iff, sub_div]; linarith [div_nonneg hw0 log_two_pos.le]
      linarith
    rw [Real.norm_eq_abs, abs_le]
    have hle1 : -((2 * C.condDensity 0 y + C.condDensity 1 y) / Real.log 2) ≤
        -(C.condDensity 1 y / Real.log 2) := by
      rw [neg_le_neg_iff]; exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le
    have hle2 : 2 * C.condDensity 0 y / Real.log 2 ≤
        (2 * C.condDensity 0 y + C.condDensity 1 y) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) log_two_pos.le
    exact ⟨hle1.trans hG_lower, hG_upper.trans hle2⟩

/-- Right-hand derivative of $I_0(p)$ at $p = 0$ within $[0, 1/2]$. -/
theorem hasDerivWithinAt_partialMutualInfo0_zero (C : BIOSChannel Y) :
    HasDerivWithinAt C.partialMutualInfo0
      ((1 / Real.log 2) * ∫ y,
        (if C.condDensity 0 y = 0 then 0 else C.condDensity 0 y - C.condDensity 1 y)
        ∂C.baseMeasure) (Set.Icc 0 (1 / 2)) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let G : ℝ → Y → ℝ := fun p y ↦
    (C.condDensity 0 y / p) * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y)
  let g : Y → ℝ := fun y ↦
    (1 / Real.log 2) * (if C.condDensity 0 y = 0 then 0 else C.condDensity 0 y - C.condDensity 1 y)
  have hG_meas : ∀ p, Measurable (G p) := fun p ↦
    ((C.measurable_condDensity 0).div_const p).mul
      (((C.measurable_condDensity 0).div (C.measurable_outputDensity p)).log.div_const _)
  have hbound_int := (((C.integrable_condDensity 0).const_mul 2).add
    (C.integrable_condDensity 1)).div_const (Real.log 2)
  have h_bound : ∀ᶠ p in 𝓝[Set.Icc 0 (1 / 2) \ {0}] 0, ∀ᵐ y ∂C.baseMeasure,
      ‖G p y‖ ≤ (2 * C.condDensity 0 y + C.condDensity 1 y) / Real.log 2 := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact ae_of_all C.baseMeasure fun y ↦
      slope_partialMutualInfo0_bound C (lt_of_le_of_ne hp.1.1 (Ne.symm hp.2)) hp.1.2 y
  have h_lim : ∀ᵐ y ∂C.baseMeasure,
      Tendsto (fun p ↦ G p y) (𝓝[Set.Icc 0 (1 / 2) \ {0}] 0) (𝓝 (g y)) :=
    ae_of_all C.baseMeasure fun y ↦ by
      rcases eq_or_lt_of_le (C.condDensity_nonneg 0 y) with hw0_eq | hw0_pos
      · simp only [G, g, ← hw0_eq, ↓reduceIte, zero_div, zero_mul, mul_zero, tendsto_const_nhds]
      · let h : ℝ → ℝ := fun p ↦
          C.condDensity 0 y * Real.logb 2 (C.condDensity 0 y / C.outputDensity p y)
        have h0 : h 0 = 0 := by simp [h, outputDensity_def, hw0_pos.ne']
        have hcont_P : Continuous (fun p ↦ C.outputDensity p y) := by unfold outputDensity; fun_prop
        have hP0_pos : 0 < C.outputDensity 0 y := by simpa [outputDensity_def] using hw0_pos
        have hev : h =ᶠ[𝓝 0] fun p ↦ (C.condDensity 0 y / Real.log 2) *
            (Real.log (C.condDensity 0 y) - Real.log (C.outputDensity p y)) := by
          filter_upwards [hcont_P.continuousAt.eventually_ne hP0_pos.ne'] with p hp
          simp only [h, Real.logb, Real.log_div hw0_pos.ne' hp]; ring
        have hd_h : HasDerivAt h (g y) 0 := by
          have hd_mul := (((hasDerivAt_outputDensity C y 0).log hP0_pos.ne').const_sub
            (Real.log (C.condDensity 0 y))).const_mul (C.condDensity 0 y / Real.log 2)
          refine (hd_mul.congr_of_eventuallyEq hev).congr_deriv ?_
          simp only [g, hw0_pos.ne', ↓reduceIte, outputDensity_def, sub_zero, one_mul, zero_mul,
            add_zero]
          field_simp [log_two_pos.ne', hw0_pos.ne']; ring
        refine ((hasDerivAt_iff_tendsto_slope.mp hd_h).mono_left
          (nhdsWithin_mono (s := Set.Icc 0 (1 / 2) \ {0}) (t := ({0} : Set ℝ)ᶜ) 0
            fun _ hx ↦ hx.2)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p _
        simp only [slope_def_field, h0, sub_zero, h, G]; ring
  have htend_int := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ (2 * C.condDensity 0 y + C.condDensity 1 y) / Real.log 2)
    (Filter.Eventually.of_forall fun p ↦ (hG_meas p).aestronglyMeasurable)
    h_bound hbound_int h_lim
  rw [show ∫ y, g y ∂C.baseMeasure = (1 / Real.log 2) * ∫ y,
      (if C.condDensity 0 y = 0 then 0 else C.condDensity 0 y - C.condDensity 1 y)
      ∂C.baseMeasure from by simp only [g, MeasureTheory.integral_const_mul]] at htend_int
  refine htend_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p _
  simp only [slope_def_field, C.partialMutualInfo0_zero, sub_zero, partialMutualInfo0_def, G,
    ← MeasureTheory.integral_div]
  exact MeasureTheory.integral_congr_ae (ae_of_all C.baseMeasure fun y ↦ by ring)

/-- Differentiability of $I_0(p)$ on $[0, 1/2]$ (Lemma 1). -/
theorem differentiableOn_partialMutualInfo0 (C : BIOSChannel Y) :
    DifferentiableOn ℝ C.partialMutualInfo0 (Set.Icc 0 (1 / 2)) := fun p hp ↦ by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · exact C.hasDerivWithinAt_partialMutualInfo0_zero.differentiableWithinAt
  · exact (C.hasDerivAt_partialMutualInfo0 hp0
      (lt_of_le_of_lt hp.2 (by norm_num))).differentiableAt.differentiableWithinAt

private lemma integral_deriv_partialMutualInfo0_eq (C : BIOSChannel Y) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ y, C.condDensity 0 y * (C.condDensity 0 y - C.condDensity 1 y) / C.outputDensity p y
        ∂C.baseMeasure =
      p * ∫ y, (C.condDensity 0 y - C.condDensity 1 y) ^ 2 / C.outputDensity p y
        ∂C.baseMeasure := by
  have hdiff_int := (C.integrable_condDensity 0).sub (C.integrable_condDensity 1)
  have hdiff_zero : ∫ y, (C.condDensity 0 y - C.condDensity 1 y) ∂C.baseMeasure = 0 := by
    rw [MeasureTheory.integral_sub (C.integrable_condDensity 0) (C.integrable_condDensity 1),
      C.integral_condDensity_eq_one 0, C.integral_condDensity_eq_one 1, sub_self]
  have hid : ∀ y,
      C.condDensity 0 y * (C.condDensity 0 y - C.condDensity 1 y) / C.outputDensity p y -
      (C.condDensity 0 y - C.condDensity 1 y) =
      p * ((C.condDensity 0 y - C.condDensity 1 y) ^ 2 / C.outputDensity p y) := fun y ↦ by
    have hw0 := C.condDensity_nonneg 0 y; have hw1 := C.condDensity_nonneg 1 y
    by_cases hP : C.outputDensity p y = 0
    · have hP' := hP; rw [outputDensity_def] at hP'
      simp [hP, show C.condDensity 0 y = 0 by nlinarith, show C.condDensity 1 y = 0 by nlinarith]
    · field_simp [hP]; rw [outputDensity_def]; ring
  have hsub := MeasureTheory.integral_sub (integrable_deriv_integrand C hp0 hp1) hdiff_int
  dsimp only [Pi.sub_apply] at hsub
  rw [hdiff_zero, sub_zero] at hsub
  rw [← hsub, MeasureTheory.integral_congr_ae (ae_of_all C.baseMeasure hid),
    MeasureTheory.integral_const_mul]

/-- Under `C.IsNondegenerate`, the derivative of $I_0$ is strictly positive on $(0, 1)$. -/
theorem deriv_partialMutualInfo0_pos (C : BIOSChannel Y) (hC : C.IsNondegenerate) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : 0 < deriv C.partialMutualInfo0 p := by
  rw [(C.hasDerivAt_partialMutualInfo0 hp0 hp1).deriv,
    integral_deriv_partialMutualInfo0_eq C hp0 hp1]
  let g : Y → ℝ := fun y ↦ (C.condDensity 0 y - C.condDensity 1 y) ^ 2 / C.outputDensity p y
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦
    div_nonneg (sq_nonneg _) (C.outputDensity_nonneg hp0.le hp1.le y)
  have hg_int : MeasureTheory.Integrable g C.baseMeasure := by
    have hmul : MeasureTheory.Integrable (fun y ↦ p * g y) C.baseMeasure := by
      refine ((integrable_deriv_integrand C hp0 hp1).sub
        ((C.integrable_condDensity 0).sub (C.integrable_condDensity 1))).congr
        (ae_of_all C.baseMeasure fun y ↦ ?_)
      have hw0 := C.condDensity_nonneg 0 y; have hw1 := C.condDensity_nonneg 1 y
      dsimp only; by_cases hP : C.outputDensity p y = 0
      · have hP' := hP; rw [outputDensity_def] at hP'
        simp [g, hP, show C.condDensity 0 y = 0 by nlinarith,
          show C.condDensity 1 y = 0 by nlinarith]
      · dsimp [g]; field_simp [hP]; rw [outputDensity_def]; ring
    simpa [hp0.ne'] using hmul.const_mul p⁻¹
  have hg_pos : 0 < ∫ y, g y ∂C.baseMeasure := by
    refine lt_of_le_of_ne (MeasureTheory.integral_nonneg hg_nn) (Ne.symm fun h0 ↦ ?_)
    have hae : g =ᵐ[C.baseMeasure] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp h0
    have hsub : {y | C.condDensity 0 y ≠ C.condDensity 1 y} ⊆ {y | g y ≠ 0} := by
      intro y hy; simp only [Set.mem_ofPred_eq] at hy ⊢
      have hP_pos : 0 < C.outputDensity p y := by
        have hw0 := C.condDensity_nonneg 0 y; have hw1 := C.condDensity_nonneg 1 y
        rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_pos
        · have hw1_pos : 0 < C.condDensity 1 y := lt_of_le_of_ne hw1 (fun h ↦ hy (by linarith))
          rw [outputDensity_def]
          linarith [mul_nonneg (sub_nonneg.mpr hp1.le) hw0, mul_pos hp0 hw1_pos]
        · exact C.outputDensity_pos_of_pos0 hp0.le hp1 hw0_pos
      exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) hP_pos).ne'
    exact (C.isNondegenerate_iff.mp hC) (measure_mono_null hsub (MeasureTheory.ae_iff.mp hae))
  exact mul_pos (div_pos one_pos log_two_pos) (mul_pos hp0 hg_pos)

/-- Strict monotonicity of $I_0(p)$ on $[0, 1)$ when `C.IsNondegenerate`. -/
theorem strictMonoOn_partialMutualInfo0_Ico (C : BIOSChannel Y) (hC : C.IsNondegenerate) :
    StrictMonoOn C.partialMutualInfo0 (Set.Ico 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 1) C.continuousOn_partialMutualInfo0_Ico
    (fun _ hp ↦ by rw [interior_Ico] at hp; exact C.deriv_partialMutualInfo0_pos hC hp.1 hp.2)

/-- Strict monotonicity of $I_0(p)$ from $I_0(0) = 0$ to $I_0(1/2) = C$ (Lemma 1). -/
theorem strictMonoOn_partialMutualInfo0 (C : BIOSChannel Y) (hC : C.IsNondegenerate) :
    StrictMonoOn C.partialMutualInfo0 (Set.Icc 0 (1 / 2)) :=
  (C.strictMonoOn_partialMutualInfo0_Ico hC).mono (Set.Icc_subset_Ico_right (by norm_num))

/-- Positivity $0 < I_0(p)$ for $p \in (0, 1/2]$ when `C.IsNondegenerate`. -/
theorem partialMutualInfo0_pos (C : BIOSChannel Y) (hC : C.IsNondegenerate) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) : 0 < C.partialMutualInfo0 p := by
  rw [← C.partialMutualInfo0_zero]
  exact C.strictMonoOn_partialMutualInfo0 hC ⟨le_rfl, by norm_num⟩ ⟨hp0.le, hp1⟩ hp0

/-- Characterization of nondegeneracy: `C.IsNondegenerate ↔ 0 < C.biosCapacity`. -/
theorem isNondegenerate_iff_biosCapacity_pos (C : BIOSChannel Y) :
    C.IsNondegenerate ↔ 0 < C.biosCapacity := by
  constructor
  · intro hC; rw [C.biosCapacity_eq_partialMutualInfo0_one_half]
    exact C.partialMutualInfo0_pos hC (by norm_num) le_rfl
  · intro hpos; by_contra hdeg; rw [isNondegenerate_iff, not_not] at hdeg
    have hae : ∀ᵐ y ∂C.baseMeasure, C.condDensity 0 y = C.condDensity 1 y := by
      simpa [MeasureTheory.ae_iff] using hdeg
    have hzero : C.biosCapacity = 0 := by
      rw [C.biosCapacity_eq_partialMutualInfo0_one_half, partialMutualInfo0_def]
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [hae] with y hy
      rw [show C.outputDensity (1 / 2) y = C.condDensity 0 y by rw [outputDensity_def, ← hy]; ring]
      by_cases h0 : C.condDensity 0 y = 0 <;> simp [h0]
    linarith

end BIOSChannel

/-! ### Source Discrepancy Item 1 Counterexample: Bijective Non-Involutive Symmetry Map -/

section ErrataCounterexample

/-- Discrete partial mutual information $I_0(p)$ for any binary-input discrete channel
`W : ZMod 2 → PMF Y`. -/
def discretePartialMutualInfo0 {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y) (p : ℝ) : ℝ :=
  ∑ y : Y, (W 0 y).toReal *
    Real.logb 2 ((W 0 y).toReal / ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal))

/-- Discrete partial mutual information $I_1(p)$ for any binary-input discrete channel
`W : ZMod 2 → PMF Y`. -/
def discretePartialMutualInfo1 {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y) (p : ℝ) : ℝ :=
  ∑ y : Y, (W 1 y).toReal *
    Real.logb 2 ((W 1 y).toReal / ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal))

/-- Discrete mutual information $I(p) = (1 - p) I_0(p) + p I_1(p)$. -/
def discreteMutualInfo {Y : Type*} [Fintype Y] (W : ZMod 2 → PMF Y) (p : ℝ) : ℝ :=
  (1 - p) * discretePartialMutualInfo0 W p + p * discretePartialMutualInfo1 W p

private lemma discreteMutualInfo_eq_channelMutualInfo {Y : Type*} [Fintype Y]
    (W : ZMod 2 → PMF Y) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    discreteMutualInfo W p =
      InformationTheory.channelMutualInfo (bernoulliZMod2PMF p hp0 hp1) W := by
  have hout : ∀ y : Y,
      (InformationTheory.channelOutputPMF (bernoulliZMod2PMF p hp0 hp1) W y).toReal =
        (1 - p) * (W 0 y).toReal + p * (W 1 y).toReal := fun y ↦ by
    rw [InformationTheory.toReal_channelOutputPMF_apply, sum_zmod2,
      toReal_bernoulliZMod2PMF_zero p hp0 hp1, toReal_bernoulliZMod2PMF_one p hp0 hp1]
  rw [InformationTheory.channelMutualInfo_eq_sum, sum_zmod2,
    toReal_bernoulliZMod2PMF_zero p hp0 hp1, toReal_bernoulliZMod2PMF_one p hp0 hp1,
    discreteMutualInfo, discretePartialMutualInfo0, discretePartialMutualInfo1,
    Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ ?_ <;> rw [hout y, mul_assoc]

private lemma hasDerivAt_ce_half :
    HasDerivAt (fun p : ℝ ↦
      ((1 - p) * ((3 / 4) * Real.logb 2 ((3 / 4) / ((1 - p) * (3 / 4) + p * (1 / 4)))) +
        p * ((1 / 4) * Real.logb 2 ((1 / 4) / ((1 - p) * (3 / 4) + p * (1 / 4))))) +
      ((1 - p) * ((1 / 4) * Real.logb 2 ((1 / 4) / ((1 - p) * (1 / 4)))) +
        p * ((3 / 4) * Real.logb 2 ((3 / 4) / (p * (3 / 4))))))
      (1 / 2 - ((3 / 4) * Real.logb 2 (3 / 2) + 1 / 4)) (1 / 2) := by
  have h1mp : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
  have hP : HasDerivAt (fun p : ℝ ↦ (1 - p) * (3 / 4 : ℝ) + p * (1 / 4)) (-1 / 2) (1 / 2) := by
    rw [show (fun p : ℝ ↦ (1 - p) * (3 / 4 : ℝ) + p * (1 / 4)) = fun p ↦ 3 / 4 + p * (-1 / 2)
      from by funext p; ring]
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).mul_const (-1 / 2)).const_add (3 / 4)
  have hP_val : (1 - (1 / 2 : ℝ)) * (3 / 4) + (1 / 2) * (1 / 4) = 1 / 2 := by norm_num
  have hlog_fn : ∀ c : ℝ, 0 < c → HasDerivAt (fun p : ℝ ↦
      c * Real.logb 2 (c / ((1 - p) * (3 / 4) + p * (1 / 4)))) (c / Real.log 2) (1 / 2) := by
    intro c hc
    have hdiv := (hasDerivAt_const (1 / 2 : ℝ) c).div hP (by norm_num [hP_val])
    have hlog := ((hdiv.log (by norm_num [hP_val, hc.ne'])).div_const (Real.log 2)).const_mul c
    refine hlog.congr_deriv ?_
    change c * ((0 * ((1 - 1 / 2) * (3 / 4) + 1 / 2 * (1 / 4)) - c * (-1 / 2)) /
        ((1 - 1 / 2) * (3 / 4) + 1 / 2 * (1 / 4)) ^ 2 /
        (c / ((1 - 1 / 2) * (3 / 4) + 1 / 2 * (1 / 4))) / Real.log 2) = c / Real.log 2
    rw [hP_val]; field_simp [hc.ne', log_two_pos.ne']; ring
  have hd0 := (h1mp.mul (hlog_fn (3 / 4) (by norm_num))).add
    ((hasDerivAt_id (1 / 2 : ℝ)).mul (hlog_fn (1 / 4) (by norm_num)))
  have hd_id : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun t : ℝ ↦ t * Real.logb 2 t)
      (Real.logb 2 x + 1 / Real.log 2) x := fun x hx ↦ by
    refine ((hasDerivAt_id x).mul
      (((hasDerivAt_id x).log hx).div_const (Real.log 2))).congr_deriv ?_
    simp only [id_eq, one_mul, Real.logb]; field_simp [hx, log_two_pos.ne']
  have hev1 : (fun p : ℝ ↦ (1 - p) * ((1 / 4) * Real.logb 2 ((1 / 4) / ((1 - p) * (1 / 4))))) =ᶠ[
      𝓝 (1 / 2)] fun p : ℝ ↦ -(1 / 4) * ((1 - p) * Real.logb 2 (1 - p)) := by
    filter_upwards [eventually_lt_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with p hp1
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    simp only [Real.logb, show (1 / 4 : ℝ) / ((1 - p) * (1 / 4)) = (1 - p)⁻¹ by field_simp [h1p],
      Real.log_inv]; ring
  have hev2 : (fun p : ℝ ↦ p * ((3 / 4) * Real.logb 2 ((3 / 4) / (p * (3 / 4))))) =ᶠ[𝓝 (1 / 2)]
      fun p : ℝ ↦ -(3 / 4) * (p * Real.logb 2 p) := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with p hp0
    simp only [Real.logb, show (3 / 4 : ℝ) / (p * (3 / 4)) = p⁻¹ by field_simp [hp0.ne'],
      Real.log_inv]; ring
  have hcomp1 :=
    ((hd_id (1 - (1 / 2 : ℝ)) (by norm_num)).comp (1 / 2) h1mp).const_mul (-(1 / 4 : ℝ))
  have hd12 := (hcomp1.congr_of_eventuallyEq hev1).add
    (((hd_id (1 / 2) (by norm_num)).const_mul (-(3 / 4 : ℝ))).congr_of_eventuallyEq hev2)
  have hhalf : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb, Real.log_inv, neg_div, div_self log_two_pos.ne']
  refine (hd0.add hd12).congr_deriv ?_
  simp only [id_eq]; rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]; norm_num [hhalf]
  field_simp [log_two_pos.ne']; ring

/-- Counterexample showing that replacing the involution axiom $\pi(\pi(y)) = y$ with mere
injectivity/bijectivity $\pi^{-1}(\pi(y)) = y$ breaks both $I_0(1/2) = I_1(1/2)$ and capacity
attainment at $p = 1/2$. -/
theorem exists_bijective_nonInvolutive_partialMutualInfo_ne :
    ∃ (W : ZMod 2 → PMF (Fin 3)) (π : Fin 3 ≃ Fin 3),
      (∀ y, π.symm (π y) = y) ∧
      (∀ y, W 1 y = W 0 (π y)) ∧
      (∀ y, W 0 y ≠ W 1 y) ∧
      discretePartialMutualInfo0 W (1 / 2) ≠ discretePartialMutualInfo1 W (1 / 2) ∧
      (∃ p ∈ Set.Icc (0 : ℝ) 1, discreteMutualInfo W (1 / 2) < discreteMutualInfo W p) ∧
      discreteMutualInfo W (1 / 2) < InformationTheory.infoCapacity W := by
  let p0 : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 / 4 else if i = 1 then 1 / 4 else 0
  let p1 : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 4 else if i = 1 then 0 else 3 / 4
  let w0 : PMF (Fin 3) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p0 i)) (by
    rw [Fin.sum_univ_three]
    simp only [p0, Fin.isValue, Fin.reduceEq, ↓reduceIte, ENNReal.ofReal_zero, add_zero]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let w1 : PMF (Fin 3) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p1 i)) (by
    rw [Fin.sum_univ_three]
    simp only [p1, Fin.isValue, Fin.reduceEq, ↓reduceIte, ENNReal.ofReal_zero, add_zero]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let W : ZMod 2 → PMF (Fin 3) := fun x ↦ if x = 0 then w0 else w1
  let π : Fin 3 ≃ Fin 3 := ⟨(· + 1), (· - 1), fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide⟩
  have hW0 : ∀ i : Fin 3, (W 0 i).toReal = p0 i := fun i ↦ by
    fin_cases i <;> simp [W, w0, p0]; norm_num
  have hW1 : ∀ i : Fin 3, (W 1 i).toReal = p1 i := fun i ↦ by
    fin_cases i <;> simp [W, w1, p1]; norm_num
  have hd : HasDerivAt (discreteMutualInfo W)
      (1 / 2 - ((3 / 4) * Real.logb 2 (3 / 2) + 1 / 4)) (1 / 2) := by
    have heq : discreteMutualInfo W = fun p : ℝ ↦
        ((1 - p) * ((3 / 4) * Real.logb 2 ((3 / 4) / ((1 - p) * (3 / 4) + p * (1 / 4)))) +
          p * ((1 / 4) * Real.logb 2 ((1 / 4) / ((1 - p) * (3 / 4) + p * (1 / 4))))) +
        ((1 - p) * ((1 / 4) * Real.logb 2 ((1 / 4) / ((1 - p) * (1 / 4)))) +
          p * ((3 / 4) * Real.logb 2 ((3 / 4) / (p * (3 / 4))))) := funext fun p ↦ by
      simp only [discreteMutualInfo, discretePartialMutualInfo0, discretePartialMutualInfo1,
        Fin.sum_univ_three, hW0, hW1, p0, p1, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
        add_zero, zero_add, zero_mul]
      ring
    rw [heq]; exact hasDerivAt_ce_half
  have hd_neg : 1 / 2 - ((3 / 4) * Real.logb 2 (3 / 2) + 1 / 4) < 0 := by
    have hlt := Real.log_lt_log (by norm_num) (by norm_num : (2 ^ 4 : ℝ) < 3 ^ 3)
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlt
    have hlog : 4 / 3 < Real.log 3 / Real.log 2 := by rw [lt_div_iff₀ log_two_pos]; linarith
    rw [Real.logb, Real.log_div (by norm_num) (by norm_num), sub_div, div_self log_two_pos.ne']
    linarith
  have hp_ex : ∃ p ∈ Set.Icc (0 : ℝ) 1,
      discreteMutualInfo W (1 / 2) < discreteMutualInfo W p := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (s := Set.Iio (1 / 2)) (t := ({1 / 2} : Set ℝ)ᶜ) (1 / 2)
        fun _ hx ↦ ne_of_lt hx)
    have hIoo_ev : ∀ᶠ p in 𝓝[<] (1 / 2 : ℝ), p ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with p hp0 hp1
      exact ⟨hp0, hp1⟩
    obtain ⟨p, hp_Ioo, hslope_neg⟩ := (hIoo_ev.and (hslope.eventually (gt_mem_nhds hd_neg))).exists
    refine ⟨p, ⟨hp_Ioo.1.le, hp_Ioo.2.le.trans (by norm_num)⟩, ?_⟩
    rw [slope_def_field] at hslope_neg
    have hnum_pos : 0 < discreteMutualInfo W p - discreteMutualInfo W (1 / 2) :=
      (div_neg_iff.mp hslope_neg).elim And.left (fun h ↦ absurd h.2 (sub_neg.mpr hp_Ioo.2).not_gt)
    linarith
  obtain ⟨p, hp_mem, hp_lt⟩ := hp_ex
  have hhalf : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb, Real.log_inv, neg_div, div_self log_two_pos.ne']
  have h2 : Real.logb 2 2 = 1 := by simp [Real.logb, log_two_pos.ne']
  refine ⟨W, π, fun y ↦ π.symm_apply_apply y, fun y ↦ ?_, fun y ↦ ?_, ?_, ⟨p, hp_mem, hp_lt⟩, ?_⟩
  · fin_cases y <;> simp [W, w0, w1, p0, p1, π]
  · intro heq; have h := congrArg ENNReal.toReal heq; rw [hW0, hW1] at h
    fin_cases y <;> simp [p0, p1] at h <;> norm_num at h
  · have hI0 : discretePartialMutualInfo0 W (1 / 2) = (3 / 4) * Real.logb 2 (3 / 2) + 1 / 4 := by
      rw [discretePartialMutualInfo0, Fin.sum_univ_three, hW0, hW0, hW0, hW1, hW1, hW1]
      simp only [p0, p1, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num [Real.logb_one, h2]
    have hI1 : discretePartialMutualInfo1 W (1 / 2) = 1 / 2 := by
      rw [discretePartialMutualInfo1, Fin.sum_univ_three, hW1, hW1, hW1, hW0, hW0, hW0]
      simp only [p0, p1, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num [h2]; rw [hhalf]; ring
    rw [hI0, hI1]; intro heq; linarith
  · rw [discreteMutualInfo_eq_channelMutualInfo W hp_mem.1 hp_mem.2] at hp_lt
    exact lt_of_lt_of_le hp_lt (InformationTheory.channelMutualInfo_le_infoCapacity _ W)

end ErrataCounterexample

end Papers.arxiv_2504_13731
end
