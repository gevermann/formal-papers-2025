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

public import Papers.arxiv_2504_13731.BIOSChannel
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.CharP.Two

/-!
# Memoryless Block Extensions, Error Rates, and Bayes Optimality of ML Decoding

Memoryless block extensions for single-channel and two-channel systematic linear coding models,
conditional and uniform-prior frame error rates (FER), bit error rates (BER), constructive
measurable maximum likelihood decoding (MLD), and Bayes optimality of MLD for
`arXiv:2504.13731v1`.

## Main declarations

- `BIOSChannel.blockMeasure`, `BIOSChannel.blockDensity`, `BIOSChannel.blockSymm`,
  `BIOSChannel.blockSymm_MeasurableEquiv`, `BIOSChannel.measurePreserving_blockSymm`,
  `BIOSChannel.blockDensity_add`.
- `sysBlockMeasure`, `sysBlockDensity`, `sumProdMeasurableEquiv`, `finAddProdMeasurableEquiv`,
  `blockDensity_fromCols_one`, `blockDensity_append_eq_sysBlockDensity`.
- `condFrameError`, `frameErrorRate`, `bitErrorRate`, `bitErrorRate_le_frameErrorRate`,
  `frameErrorRate_le_mul_bitErrorRate`.
- `IsDensityMLDecoder`, `densityMLDecoder`, `measurable_densityMLDecoder`,
  `isDensityMLDecoder_densityMLDecoder`, `frameErrorRate_le_of_isDensityMLDecoder`.

## Source correspondence

In `Systematic_Bernoulli_Generator_Matrix_Codes.tex`:
- Section II-A: two-channel memoryless extension, FER, BER, and MLD.
- Section IV-D / V-C: coset symmetry of block densities and Bayes optimality of MLD.

## Formalization Notes

None (see `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2504_13731

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma integrable_of_integral_eq_one {Z : Type*} [MeasurableSpace Z]
    {μ : MeasureTheory.Measure Z} {f : Z → ℝ} (hf : ∫ z, f z ∂μ = 1) :
    MeasureTheory.Integrable f μ := by
  by_contra h; rw [MeasureTheory.integral_undef h] at hf; norm_num at hf

/-! ### Memoryless block extensions, BER/FER, and measurable ML decoding -/

section BlockExtensions

namespace BIOSChannel
section BlockNoFintype
variable {Y : Type*} [MeasurableSpace Y] {ι : Type*}

/-- Coordinatewise channel symmetry action $(\pi^{\bm{u}}(\bm{y}))_i = \pi^{u_i}(y_i)$. -/
def blockSymm (C : BIOSChannel Y) (u : ι → ZMod 2) (y : ι → Y) : ι → Y :=
  fun i ↦ if u i = 0 then y i else C.symmMap (y i)

lemma blockSymm_def (C : BIOSChannel Y) (u : ι → ZMod 2) (y : ι → Y) :
    C.blockSymm u y = fun i ↦ if u i = 0 then y i else C.symmMap (y i) := rfl

/-- Involutivity of `C.blockSymm u`. -/
theorem involutive_blockSymm (C : BIOSChannel Y) (u : ι → ZMod 2) :
    Function.Involutive (C.blockSymm u) := fun y ↦ by
  funext i; simp only [blockSymm_def]
  by_cases hu : u i = 0
  · simp [hu]
  · simp [hu, C.involutive_symmMap (y i)]

/-- Measurability of `C.blockSymm u`. -/
theorem measurable_blockSymm (C : BIOSChannel Y) (u : ι → ZMod 2) :
    Measurable (C.blockSymm u) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [blockSymm_def]
  by_cases hu : u i = 0
  · simp only [hu, ↓reduceIte, measurable_pi_apply]
  · simp only [hu, ↓reduceIte]; exact C.measurable_symmMap.comp (measurable_pi_apply i)

/-- Block symmetry involution bundled as a measurable equivalence `(ι → Y) ≃ᵐ (ι → Y)`. -/
def blockSymm_MeasurableEquiv (C : BIOSChannel Y) (u : ι → ZMod 2) : (ι → Y) ≃ᵐ (ι → Y) where
  toEquiv := (C.involutive_blockSymm u).toPerm (C.blockSymm u)
  measurable_toFun := C.measurable_blockSymm u
  measurable_invFun := C.measurable_blockSymm u

@[simp] theorem blockSymm_MeasurableEquiv_apply (C : BIOSChannel Y) (u : ι → ZMod 2)
    (y : ι → Y) : C.blockSymm_MeasurableEquiv u y = C.blockSymm u y := rfl

@[simp] theorem blockSymm_MeasurableEquiv_symm_apply (C : BIOSChannel Y) (u : ι → ZMod 2)
    (y : ι → Y) : (C.blockSymm_MeasurableEquiv u).symm y = C.blockSymm u y := rfl

end BlockNoFintype

section BlockMeasureDef
variable {Y : Type*} [MeasurableSpace Y]

/-- Product measure on `ι → Y` for `n`-fold memoryless use of a BIOS channel `C`. -/
def blockMeasure (C : BIOSChannel Y) (ι : Type*) [Fintype ι] : MeasureTheory.Measure (ι → Y) :=
  MeasureTheory.Measure.pi fun _ : ι ↦ C.baseMeasure

/-- Sigma-finiteness of `C.blockMeasure ι`. -/
instance instSigmaFiniteBlockMeasure (C : BIOSChannel Y) (ι : Type*) [Fintype ι] :
    MeasureTheory.SigmaFinite (C.blockMeasure ι) :=
  MeasureTheory.Measure.pi.sigmaFinite _

end BlockMeasureDef

section BlockAPI
variable {Y : Type*} [MeasurableSpace Y] {ι : Type*} [Fintype ι]

/-- Product conditional density $P_{\bm{Y}|\bm{X}}(\bm{y} \mid \bm{x}) =
\prod_{i \in \iota} P_{Y|X}(y_i \mid x_i)$. -/
def blockDensity (C : BIOSChannel Y) (x : ι → ZMod 2) (y : ι → Y) : ℝ :=
  ∏ i : ι, C.condDensity (x i) (y i)

lemma blockMeasure_def (C : BIOSChannel Y) :
    C.blockMeasure ι = MeasureTheory.Measure.pi fun _ : ι ↦ C.baseMeasure := rfl

lemma blockDensity_def (C : BIOSChannel Y) (x : ι → ZMod 2) (y : ι → Y) :
    C.blockDensity x y = ∏ i : ι, C.condDensity (x i) (y i) := rfl

theorem measurable_blockDensity (C : BIOSChannel Y) (x : ι → ZMod 2) :
    Measurable (C.blockDensity x) := by
  unfold blockDensity
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (C.measurable_condDensity (x i)).comp (measurable_pi_apply i)

theorem blockDensity_nonneg (C : BIOSChannel Y) (x : ι → ZMod 2) (y : ι → Y) :
    0 ≤ C.blockDensity x y :=
  Finset.prod_nonneg fun i _ ↦ C.condDensity_nonneg (x i) (y i)

theorem integral_blockDensity_eq_one (C : BIOSChannel Y) (x : ι → ZMod 2) :
    ∫ y, C.blockDensity x y ∂C.blockMeasure ι = 1 := by
  rw [blockMeasure_def]; simp_rw [blockDensity_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun i y ↦ C.condDensity (x i) y)]
  exact Finset.prod_eq_one fun i _ ↦ C.integral_condDensity_eq_one (x i)

theorem integrable_blockDensity (C : BIOSChannel Y) (x : ι → ZMod 2) :
    MeasureTheory.Integrable (C.blockDensity x) (C.blockMeasure ι) :=
  integrable_of_integral_eq_one (C.integral_blockDensity_eq_one x)

/-- `C.blockSymm u` preserves the product measure `C.blockMeasure ι`. -/
theorem measurePreserving_blockSymm (C : BIOSChannel Y) (u : ι → ZMod 2) :
    MeasureTheory.MeasurePreserving (C.blockSymm u) (C.blockMeasure ι) (C.blockMeasure ι) := by
  let f : ι → Y → Y := fun i y ↦ if u i = 0 then y else C.symmMap y
  have hf : ∀ i, MeasureTheory.MeasurePreserving (f i) C.baseMeasure C.baseMeasure := fun i ↦ by
    by_cases hu : u i = 0
    · rw [show f i = id from funext fun y ↦ by simp [f, hu]]
      exact MeasureTheory.MeasurePreserving.id C.baseMeasure
    · simpa [f, hu] using C.measurePreserving_symmMap
  exact MeasureTheory.measurePreserving_pi (fun _ : ι ↦ C.baseMeasure)
    (fun _ : ι ↦ C.baseMeasure) hf

/-- Coset symmetry of block densities:
$P_{\bm{Y}|\bm{X}}(\bm{y} \mid \bm{x} + \bm{u}) =
P_{\bm{Y}|\bm{X}}(\pi^{\bm{u}}(\bm{y}) \mid \bm{x})$. -/
theorem blockDensity_add (C : BIOSChannel Y) (x u : ι → ZMod 2) (y : ι → Y) :
    C.blockDensity (x + u) y = C.blockDensity x (C.blockSymm u y) := by
  simp only [blockDensity_def, blockSymm_def, Pi.add_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases zmod2_cases (u i) with hui | hui
  · simp [hui]
  · simp [hui, show (1 : ZMod 2) ≠ 0 by decide, C.condDensity_add_one]

end BlockAPI
end BIOSChannel

section BlockEquivs

/-- Measurable equivalence `(Fin k ⊕ Fin m → Y) ≃ᵐ ((Fin k → Y) × (Fin m → Y))`. -/
def sumProdMeasurableEquiv (Y : Type*) [MeasurableSpace Y] (k m : ℕ) :
    (Fin k ⊕ Fin m → Y) ≃ᵐ ((Fin k → Y) × (Fin m → Y)) :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m ↦ Y)

/-- Measurable equivalence `(Fin (k + m) → Y) ≃ᵐ ((Fin k → Y) × (Fin m → Y))`. -/
def finAddProdMeasurableEquiv (Y : Type*) [MeasurableSpace Y] (k m : ℕ) :
    (Fin (k + m) → Y) ≃ᵐ ((Fin k → Y) × (Fin m → Y)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + m) ↦ Y) finSumFinEquiv).symm.trans
    (sumProdMeasurableEquiv Y k m)

end BlockEquivs

section TwoChannelSystemModel
variable {V Y : Type*} [MeasurableSpace V] [MeasurableSpace Y]

/-- Product measure `(C₁.blockMeasure (Fin k)).prod (C₂.blockMeasure (Fin m))` on
`(Fin k → V) × (Fin m → Y)` for the two-channel systematic BGM model (Section II-A). -/
def sysBlockMeasure (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) (k m : ℕ) :
    MeasureTheory.Measure ((Fin k → V) × (Fin m → Y)) :=
  (C₁.blockMeasure (Fin k)).prod (C₂.blockMeasure (Fin m))

/-- Conditional density of the two-channel systematic BGM model for message `u : Fin k → ZMod 2`
and parity-check matrix `G : Matrix (Fin k) (Fin m) (ZMod 2)`:
$P_{\bm{V},\bm{Y}|\bm{U}}(\bm{v},\bm{y} \mid \bm{u}) =
P_{\bm{V}|\bm{U}}(\bm{v} \mid \bm{u}) P_{\bm{Y}|\bm{X}}(\bm{y} \mid \bm{u}\mathbf{G})$. -/
def sysBlockDensity (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) (vy : (Fin k → V) × (Fin m → Y)) :
    ℝ :=
  C₁.blockDensity u vy.1 * C₂.blockDensity (u ᵥ* G) vy.2

theorem measurable_sysBlockDensity (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) :
    Measurable (sysBlockDensity C₁ C₂ G u) :=
  ((C₁.measurable_blockDensity u).comp measurable_fst).mul
    ((C₂.measurable_blockDensity (u ᵥ* G)).comp measurable_snd)

theorem sysBlockDensity_nonneg (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) (vy : (Fin k → V) × (Fin m → Y)) :
    0 ≤ sysBlockDensity C₁ C₂ G u vy :=
  mul_nonneg (C₁.blockDensity_nonneg u vy.1) (C₂.blockDensity_nonneg (u ᵥ* G) vy.2)

theorem integral_sysBlockDensity_eq_one (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) :
    ∫ vy, sysBlockDensity C₁ C₂ G u vy ∂sysBlockMeasure C₁ C₂ k m = 1 := by
  rw [sysBlockMeasure]; simp_rw [sysBlockDensity]
  rw [MeasureTheory.integral_prod_mul, C₁.integral_blockDensity_eq_one u,
    C₂.integral_blockDensity_eq_one (u ᵥ* G), mul_one]

theorem integrable_sysBlockDensity (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) :
    MeasureTheory.Integrable (sysBlockDensity C₁ C₂ G u) (sysBlockMeasure C₁ C₂ k m) :=
  integrable_of_integral_eq_one (integral_sysBlockDensity_eq_one C₁ C₂ G u)

/-- Coset symmetry of `sysBlockDensity` under message translation `u + w`. -/
theorem sysBlockDensity_add (C₁ : BIOSChannel V) (C₂ : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u w : Fin k → ZMod 2)
    (vy : (Fin k → V) × (Fin m → Y)) :
    sysBlockDensity C₁ C₂ G (u + w) vy =
      sysBlockDensity C₁ C₂ G u (C₁.blockSymm w vy.1, C₂.blockSymm (w ᵥ* G) vy.2) := by
  simp only [sysBlockDensity, Matrix.add_vecMul, C₁.blockDensity_add, C₂.blockDensity_add]

/-- `sumProdMeasurableEquiv` preserves `C.blockMeasure (Fin k ⊕ Fin m)` to
`sysBlockMeasure C C k m`. -/
theorem measurePreserving_sumProdMeasurableEquiv (C : BIOSChannel Y) (k m : ℕ) :
    MeasureTheory.MeasurePreserving (sumProdMeasurableEquiv Y k m)
      (C.blockMeasure (Fin k ⊕ Fin m)) (sysBlockMeasure C C k m) :=
  MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m ↦ C.baseMeasure)

/-- Single-channel block density with systematic generator `[I_k | G]` equals `sysBlockDensity`
under `sumProdMeasurableEquiv`. -/
theorem blockDensity_fromCols_one (C : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) (z : Fin k ⊕ Fin m → Y) :
    C.blockDensity (u ᵥ* Matrix.fromCols 1 G) z =
      sysBlockDensity C C G u (sumProdMeasurableEquiv Y k m z) := by
  rw [BIOSChannel.blockDensity_def, sysBlockDensity, BIOSChannel.blockDensity_def,
    BIOSChannel.blockDensity_def, Fintype.prod_sum_type]
  simp only [Matrix.vecMul_fromCols, Matrix.vecMul_one, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- `finAddProdMeasurableEquiv` preserves `C.blockMeasure (Fin (k + m))` to
`sysBlockMeasure C C k m`. -/
theorem measurePreserving_finAddProdMeasurableEquiv (C : BIOSChannel Y) (k m : ℕ) :
    MeasureTheory.MeasurePreserving (finAddProdMeasurableEquiv Y k m)
      (C.blockMeasure (Fin (k + m))) (sysBlockMeasure C C k m) :=
  (measurePreserving_sumProdMeasurableEquiv C k m).comp
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (k + m) ↦ C.baseMeasure)
      finSumFinEquiv).symm

/-- Single-channel block density of `Fin.append u (u ᵥ* G)` equals `sysBlockDensity C C G u`
under `finAddProdMeasurableEquiv`. -/
theorem blockDensity_append_eq_sysBlockDensity (C : BIOSChannel Y) {k m : ℕ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (u : Fin k → ZMod 2) (z : Fin (k + m) → Y) :
    C.blockDensity (Fin.append u (u ᵥ* G)) z =
      sysBlockDensity C C G u (finAddProdMeasurableEquiv Y k m z) := by
  rw [BIOSChannel.blockDensity_def, ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
    Fin.append_right]
  rfl

end TwoChannelSystemModel
end BlockExtensions

/-! ### Frame/bit error rates and measurable ML decoding -/

section CondAndFrameError
variable {M Z : Type*} [MeasurableSpace Z]

/-- Conditional frame error probability when message `m` is transmitted over channel density `W`
using decoder `dec`. -/
def condFrameError (μ : MeasureTheory.Measure Z) (W : M → Z → ℝ) (dec : Z → M) (m : M) : ℝ :=
  ∫ z, ({z : Z | dec z ≠ m}).indicator (W m) z ∂μ

/-- Nonnegativity of `condFrameError`. -/
theorem condFrameError_nonneg (μ : MeasureTheory.Measure Z) (W : M → Z → ℝ)
    (hW_nn : ∀ m z, 0 ≤ W m z) (dec : Z → M) (m : M) : 0 ≤ condFrameError μ W dec m :=
  MeasureTheory.integral_nonneg fun z ↦ Set.indicator_nonneg (fun _ _ ↦ hW_nn m z) z

/-- Uniform-prior Frame Error Rate (FER) of decoder `dec` on channel density `W`. -/
def frameErrorRate [Fintype M] (μ : MeasureTheory.Measure Z) (W : M → Z → ℝ) (dec : Z → M) : ℝ :=
  (∑ m : M, condFrameError μ W dec m) / (Fintype.card M : ℝ)

/-- Nonnegativity of `frameErrorRate`. -/
theorem frameErrorRate_nonneg [Fintype M] (μ : MeasureTheory.Measure Z) (W : M → Z → ℝ)
    (hW_nn : ∀ m z, 0 ≤ W m z) (dec : Z → M) : 0 ≤ frameErrorRate μ W dec :=
  div_nonneg (Finset.sum_nonneg fun m _ ↦ condFrameError_nonneg μ W hW_nn dec m) (Nat.cast_nonneg _)

end CondAndFrameError

section BitErrorRate
variable {Z : Type*} [MeasurableSpace Z]

/-- Uniform-prior Bit Error Rate (BER) $\mathbf{E}[W_H(\hat{\bm{U}}^k + \bm{U}^k)] / k$ for
length-`k` binary message vectors. -/
def bitErrorRate {k : ℕ} (μ : MeasureTheory.Measure Z) (W : (Fin k → ZMod 2) → Z → ℝ)
    (dec : Z → (Fin k → ZMod 2)) : ℝ :=
  (∑ u : Fin k → ZMod 2, ∫ z, (hammingNorm (dec z + u) : ℝ) * W u z ∂μ) /
    ((2 ^ k : ℝ) * (k : ℝ))

/-- Nonnegativity of `bitErrorRate`. -/
theorem bitErrorRate_nonneg {k : ℕ} (μ : MeasureTheory.Measure Z) (W : (Fin k → ZMod 2) → Z → ℝ)
    (hW_nn : ∀ u z, 0 ≤ W u z) (dec : Z → (Fin k → ZMod 2)) : 0 ≤ bitErrorRate μ W dec :=
  div_nonneg (Finset.sum_nonneg fun u _ ↦ MeasureTheory.integral_nonneg fun z ↦
    mul_nonneg (Nat.cast_nonneg _) (hW_nn u z)) (by positivity)

private lemma integrable_hammingNorm_mul {k : ℕ} {μ : MeasureTheory.Measure Z}
    {W : (Fin k → ZMod 2) → Z → ℝ} (hW_meas : ∀ u, Measurable (W u))
    (hW_nn : ∀ u z, 0 ≤ W u z) (hW_int : ∀ u, ∫ z, W u z ∂μ = 1)
    {dec : Z → (Fin k → ZMod 2)} (hdec : Measurable dec) (u : Fin k → ZMod 2) :
    MeasureTheory.Integrable (fun z ↦ (hammingNorm (dec z + u) : ℝ) * W u z) μ := by
  have hWu_int := integrable_of_integral_eq_one (hW_int u)
  refine MeasureTheory.Integrable.mono' (hWu_int.const_mul (k : ℝ)) ?_ (ae_of_all μ fun z ↦ ?_)
  · exact (Measurable.mul (f := fun z ↦ (hammingNorm (dec z + u) : ℝ))
      (Measurable.comp (g := fun x : Fin k → ZMod 2 ↦ (hammingNorm x : ℝ))
        (fun _ _ ↦ (Set.toFinite _).measurableSet) (hdec.add measurable_const))
      (hW_meas u)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hW_nn u z))]
    have hwt : (hammingNorm (dec z + u) : ℝ) ≤ k := by
      exact_mod_cast (hammingNorm_le_card_fintype (x := dec z + u)).trans_eq (Fintype.card_fin k)
    exact mul_le_mul_of_nonneg_right hwt (hW_nn u z)

/-- Standard inequality $\mathrm{BER} \le \mathrm{FER}$ for binary block decoding. -/
theorem bitErrorRate_le_frameErrorRate {k : ℕ} (μ : MeasureTheory.Measure Z)
    (W : (Fin k → ZMod 2) → Z → ℝ) (hW_meas : ∀ u, Measurable (W u))
    (hW_nn : ∀ u z, 0 ≤ W u z) (hW_int : ∀ u, ∫ z, W u z ∂μ = 1)
    {dec : Z → (Fin k → ZMod 2)} (hdec : Measurable dec) :
    bitErrorRate μ W dec ≤ frameErrorRate μ W dec := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [bitErrorRate, frameErrorRate_nonneg μ W hW_nn dec]
  · have hterm : ∀ u : Fin k → ZMod 2,
        ∫ z, (hammingNorm (dec z + u) : ℝ) * W u z ∂μ ≤
          (k : ℝ) * condFrameError μ W dec u := fun u ↦ by
      have hrhs_int : MeasureTheory.Integrable
          (fun z ↦ (k : ℝ) * ({z : Z | dec z ≠ u}).indicator (W u) z) μ :=
        ((integrable_of_integral_eq_one (hW_int u)).indicator
          ((measurableSet_singleton u).compl.preimage hdec)).const_mul (k : ℝ)
      rw [condFrameError, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono
        (integrable_hammingNorm_mul hW_meas hW_nn hW_int hdec u) hrhs_int fun z ↦ ?_
      by_cases h : dec z = u
      · rw [h, TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) u,
          Set.indicator_of_notMem (by simp [h])]; simp
      · have hwt : (hammingNorm (dec z + u) : ℝ) ≤ k := by
          exact_mod_cast
            (hammingNorm_le_card_fintype (x := dec z + u)).trans_eq (Fintype.card_fin k)
        rw [Set.indicator_of_mem h]
        exact mul_le_mul_of_nonneg_right hwt (hW_nn u z)
    have hsum_le : ∑ u : Fin k → ZMod 2, ∫ z, (hammingNorm (dec z + u) : ℝ) * W u z ∂μ ≤
        (k : ℝ) * ∑ u : Fin k → ZMod 2, condFrameError μ W dec u := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ ↦ hterm u
    have hcard : (Fintype.card (Fin k → ZMod 2) : ℝ) = 2 ^ k := by simp [ZMod.card]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
    rw [bitErrorRate, frameErrorRate, hcard, div_le_div_iff₀ (mul_pos h2k_pos hk_pos) h2k_pos]
    calc (∑ u, ∫ z, (hammingNorm (dec z + u) : ℝ) * W u z ∂μ) * (2 : ℝ) ^ k
        ≤ ((k : ℝ) * ∑ u, condFrameError μ W dec u) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hsum_le h2k_pos.le
      _ = (∑ u, condFrameError μ W dec u) * ((2 : ℝ) ^ k * k) := by ring

/-- Standard inequality $\mathrm{FER} \le k \cdot \mathrm{BER}$ for binary block decoding. -/
theorem frameErrorRate_le_mul_bitErrorRate {k : ℕ} (μ : MeasureTheory.Measure Z)
    (W : (Fin k → ZMod 2) → Z → ℝ) (hW_meas : ∀ u, Measurable (W u))
    (hW_nn : ∀ u z, 0 ≤ W u z) (hW_int : ∀ u, ∫ z, W u z ∂μ = 1)
    {dec : Z → (Fin k → ZMod 2)} (hdec : Measurable dec) :
    frameErrorRate μ W dec ≤ (k : ℝ) * bitErrorRate μ W dec := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : ∀ u : Fin 0 → ZMod 2, condFrameError μ W dec u = 0 := fun u ↦ by
      rw [condFrameError]
      exact MeasureTheory.integral_eq_zero_of_ae (ae_of_all μ fun z ↦ by
        simp [Subsingleton.elim (dec z) u])
    simp [frameErrorRate, hzero]
  · have hterm : ∀ u : Fin k → ZMod 2,
        condFrameError μ W dec u ≤ ∫ z, (hammingNorm (dec z + u) : ℝ) * W u z ∂μ := fun u ↦ by
      have hlhs_int : MeasureTheory.Integrable
          (fun z ↦ ({z : Z | dec z ≠ u}).indicator (W u) z) μ :=
        (integrable_of_integral_eq_one (hW_int u)).indicator
          ((measurableSet_singleton u).compl.preimage hdec)
      rw [condFrameError]
      refine MeasureTheory.integral_mono hlhs_int
        (integrable_hammingNorm_mul hW_meas hW_nn hW_int hdec u) fun z ↦ ?_
      by_cases h : dec z = u
      · rw [Set.indicator_of_notMem (by simp [h])]
        exact mul_nonneg (Nat.cast_nonneg _) (hW_nn u z)
      · rw [Set.indicator_of_mem h]
        have hne : dec z + u ≠ 0 :=
          fun h0 ↦ h ((TauCeti.add_eq_zero_iff_eq_of_charTwo (ZMod 2)).mp h0)
        have hpos : (1 : ℝ) ≤ hammingNorm (dec z + u) := by
          exact_mod_cast hammingNorm_pos_iff.mpr hne
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpos (hW_nn u z)
    have hsum_le : ∑ u : Fin k → ZMod 2, condFrameError μ W dec u ≤
        ∑ u : Fin k → ZMod 2, ∫ z, (hammingNorm (dec z + u) : ℝ) * W u z ∂μ :=
      Finset.sum_le_sum fun u _ ↦ hterm u
    have hcard : (Fintype.card (Fin k → ZMod 2) : ℝ) = 2 ^ k := by simp [ZMod.card]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
    rw [frameErrorRate, bitErrorRate, hcard, ← mul_div_assoc,
      div_le_div_iff₀ h2k_pos (mul_pos h2k_pos hk_pos)]
    calc (∑ u, condFrameError μ W dec u) * ((2 : ℝ) ^ k * k)
        ≤ (∑ u, ∫ z, (hammingNorm (dec z + u) : ℝ) * W u z ∂μ) * ((2 : ℝ) ^ k * k) :=
          mul_le_mul_of_nonneg_right hsum_le (mul_pos h2k_pos hk_pos).le
      _ = (k : ℝ) * (∑ u, ∫ z, (hammingNorm (dec z + u) : ℝ) * W u z ∂μ) * (2 : ℝ) ^ k := by ring

end BitErrorRate

section MLD
section MLDPred
variable {M Z : Type*}

/-- Maximum likelihood decoder predicate for a channel density family `W : M → Z → ℝ`:
`dec z` maximizes `m ↦ W m z` at every output `z`. -/
def IsDensityMLDecoder (W : M → Z → ℝ) (dec : Z → M) : Prop :=
  ∀ z m, W m z ≤ W (dec z) z

lemma isDensityMLDecoder_def (W : M → Z → ℝ) (dec : Z → M) :
    IsDensityMLDecoder W dec ↔ ∀ z m, W m z ≤ W (dec z) z := Iff.rfl

@[simp] theorem isDensityMLDecoder_iff (W : M → Z → ℝ) (dec : Z → M) :
    IsDensityMLDecoder W dec ↔ ∀ z m, W m z ≤ W (dec z) z := Iff.rfl

end MLDPred

section ConstructiveMLD
variable {M Z : Type*} [Fintype M] [Nonempty M]

/-- Constructive maximum likelihood decoder selecting the first message `m : M` in
`Fintype.equivFin M` order maximizing `W m z`. -/
def densityMLDecoder (W : M → Z → ℝ) : Z → M := fun z ↦ by
  classical
  let e := (Fintype.equivFin M).symm
  have hex : ∃ i : Fin (Fintype.card M), ∀ j : Fin (Fintype.card M), W (e j) z ≤ W (e i) z := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (Fintype.card M)))
      (fun j ↦ W (e j) z) Finset.univ_nonempty
    exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩
  exact e (Fin.find (fun i : Fin (Fintype.card M) ↦
    ∀ j : Fin (Fintype.card M), W (e j) z ≤ W (e i) z) hex)

/-- `densityMLDecoder W` satisfies `IsDensityMLDecoder W`. -/
theorem isDensityMLDecoder_densityMLDecoder (W : M → Z → ℝ) :
    IsDensityMLDecoder W (densityMLDecoder W) := by
  intro z m; classical
  let e := (Fintype.equivFin M).symm
  have hspec := Fin.find_spec (p := fun i : Fin (Fintype.card M) ↦
    ∀ j : Fin (Fintype.card M), W (e j) z ≤ W (e i) z)
    (by
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (Fintype.card M)))
        (fun j ↦ W (e j) z) Finset.univ_nonempty
      exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩)
  simpa only [densityMLDecoder, e, Equiv.symm_apply_apply] using hspec (Fintype.equivFin M m)

/-- Measurability of the constructive ML decoder `densityMLDecoder W` whenever each `W m` is
measurable. -/
theorem measurable_densityMLDecoder [MeasurableSpace M] [MeasurableSpace Z] (W : M → Z → ℝ)
    (hW_meas : ∀ m, Measurable (W m)) : Measurable (densityMLDecoder W) := by
  classical
  let e := (Fintype.equivFin M).symm
  have hpt : ∀ m : M, MeasurableSet (densityMLDecoder W ⁻¹' {m}) := fun m ↦ by
    let i : Fin (Fintype.card M) := Fintype.equivFin M m
    have heq : densityMLDecoder W ⁻¹' {m} =
        (⋂ j : Fin (Fintype.card M), {z : Z | W (e j) z ≤ W (e i) z}) ∩
        (⋂ j : Fin (Fintype.card M), ⋂ (_ : j < i),
          (⋂ k : Fin (Fintype.card M), {z : Z | W (e k) z ≤ W (e j) z})ᶜ) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      rw [densityMLDecoder]
      have hinj : ∀ a : Fin (Fintype.card M), e a = m ↔ a = i := fun a ↦ by
        rw [Equiv.symm_apply_eq]
      rw [hinj, Fin.find_eq_iff]
    rw [heq]
    refine (MeasurableSet.iInter fun j ↦ measurableSet_le (hW_meas (e j)) (hW_meas (e i))).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (MeasurableSet.iInter fun k ↦ measurableSet_le (hW_meas (e k)) (hW_meas (e j))).compl)
  intro s _
  rw [show densityMLDecoder W ⁻¹' s = ⋃ m ∈ s, densityMLDecoder W ⁻¹' {m} by ext z; simp]
  exact MeasurableSet.biUnion (Set.toFinite s).countable fun m _ ↦ hpt m

end ConstructiveMLD

/-- **Bayes optimality of ML decoding**: any measurable ML decoder minimizes uniform-prior
`frameErrorRate` among all measurable decoders. -/
theorem frameErrorRate_le_of_isDensityMLDecoder {M Z : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace Z] (μ : MeasureTheory.Measure Z)
    (W : M → Z → ℝ) (hW_int : ∀ m, ∫ z, W m z ∂μ = 1)
    {decML dec : Z → M} (hML_meas : Measurable decML) (hML : IsDensityMLDecoder W decML)
    (hdec_meas : Measurable dec) :
    frameErrorRate μ W decML ≤ frameErrorRate μ W dec := by
  classical
  have hsum_eq : ∀ {d : Z → M}, Measurable d →
      (∑ m : M, condFrameError μ W d m) = (Fintype.card M : ℝ) - ∫ z, W (d z) z ∂μ :=
    fun {d} hd ↦ by
      have hint_eq : ∀ m : M,
          MeasureTheory.Integrable (fun z ↦ ({z : Z | d z = m}).indicator (W m) z) μ := fun m ↦
        (integrable_of_integral_eq_one (hW_int m)).indicator
          ((measurableSet_singleton m).preimage hd)
      have hint_ne : ∀ m : M,
          MeasureTheory.Integrable (fun z ↦ ({z : Z | d z ≠ m}).indicator (W m) z) μ := fun m ↦
        (integrable_of_integral_eq_one (hW_int m)).indicator
          ((measurableSet_singleton m).compl.preimage hd)
      have hsplit : ∀ m : M,
          condFrameError μ W d m + ∫ z, ({z : Z | d z = m}).indicator (W m) z ∂μ = 1 := fun m ↦ by
        rw [condFrameError, ← MeasureTheory.integral_add (hint_ne m) (hint_eq m)]
        convert hW_int m using 2
        ext z; by_cases h : d z = m <;> simp [Set.indicator, h]
      have hsum1 : (∑ m : M, condFrameError μ W d m) +
          ∑ m : M, ∫ z, ({z : Z | d z = m}).indicator (W m) z ∂μ = (Fintype.card M : ℝ) := by
        rw [← Finset.sum_add_distrib]; simp_rw [hsplit]; simp
      have hsum2 : (∑ m : M, ∫ z, ({z : Z | d z = m}).indicator (W m) z ∂μ) =
          ∫ z, W (d z) z ∂μ := by
        rw [← MeasureTheory.integral_finsetSum _ fun m _ ↦ hint_eq m]
        refine MeasureTheory.integral_congr_ae (ae_of_all μ fun z ↦ ?_); simp [Set.indicator]
      linarith
  have hint_W : ∀ {d : Z → M}, Measurable d →
      MeasureTheory.Integrable (fun z ↦ W (d z) z) μ := fun {d} hd ↦ by
    have heq : (fun z ↦ W (d z) z) =
        fun z ↦ ∑ m : M, ({z : Z | d z = m}).indicator (W m) z := by
      funext z; simp [Set.indicator]
    rw [heq]
    exact MeasureTheory.integrable_finsetSum _ fun m _ ↦
      (integrable_of_integral_eq_one (hW_int m)).indicator ((measurableSet_singleton m).preimage hd)
  have hle : ∫ z, W (dec z) z ∂μ ≤ ∫ z, W (decML z) z ∂μ :=
    MeasureTheory.integral_mono (hint_W hdec_meas) (hint_W hML_meas) fun z ↦ hML z (dec z)
  rw [frameErrorRate, frameErrorRate, hsum_eq hML_meas, hsum_eq hdec_meas]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end MLD
end Papers.arxiv_2504_13731
end
