module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita D. Ramabulana, "Delsarte-type extremal
   problems and convolution roots on homogeneous spaces", arXiv:2511.13908 (v1),
   https://arxiv.org/abs/2511.13908, DOI: https://doi.org/10.1007/s00041-026-10251-5. Original
   paper copyright (c) 2025 Mita D. Ramabulana, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.IntegrallyPositiveDefinite
public import Papers.arxiv_2511_13908.Defs
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution

import PaperLib.RepresentationTheory.PositiveDefinite.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Group.Convolution.Kernel
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Preliminaries: Positive Definite Functions, Autocorrelation, and Spherical Characters

This module formalizes the preliminary harmonic-analysis results in Section 2 of Ramabulana's
paper *"Delsarte-Type Extremal Problems and Convolution Roots on Homogeneous Spaces"*
(`arXiv:2511.13908v1`):

* Elementary properties of real-valued positive definite functions (`main.tex:160-161`).
* Right-translation invariance of Haar integrals over compact subgroups
  (`main.tex:115-117`, `\eqref{compactmodularfuction}`).
* **Proposition 1 (`autocorrelation`, `main.tex:191-193`)**: for `f ∈ L²(G)`, `f * f^#` is a
  continuous positive definite function.
* **Theorem 2 (`dijk_6_1_7`, `main.tex:220-226`, van Dijk Theorem 6.1.7)**: every bounded
  spherical function `φ : G → ℂ` defines a nontrivial character of the convolution algebra
  `L¹(G)^K`, and every nontrivial character of `L¹(G)^K` arises in this way.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped CompactlySupported ComplexOrder ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2511_13908

/-! ### 1. Elementary Properties of Real-Valued Positive Definite Functions -/

/-- If `f : G → ℝ` is positive definite, then `0 ≤ f 1` (`main.tex:160`). -/
theorem IsRealPositiveDefinite.nonneg_one {G : Type*} [Group G] {f : G → ℝ}
    (hf : IsRealPositiveDefinite f) : 0 ≤ f 1 := by
  have h0 := (isRealPositiveDefinite_iff.mp hf).zero_le_re_one
  simpa using h0

/-- If `f : G → ℝ` is positive definite, then `|f g| ≤ f 1` for all `g : G` (`main.tex:160`). -/
theorem IsRealPositiveDefinite.abs_le_apply_one {G : Type*} [Group G] {f : G → ℝ}
    (hf : IsRealPositiveDefinite f) (g : G) : |f g| ≤ f 1 := by
  have h0 := (isRealPositiveDefinite_iff.mp hf).norm_le_re_one g
  simpa [Complex.norm_real] using h0

/-- If `f : G → ℝ` is positive definite with `f 1 = 1`, then `|f g| ≤ 1` (`main.tex:160, 554`). -/
theorem IsRealPositiveDefinite.abs_le_one {G : Type*} [Group G] {f : G → ℝ}
    (hf : IsRealPositiveDefinite f) (h1 : f 1 = 1) (g : G) : |f g| ≤ 1 :=
  h1 ▸ hf.abs_le_apply_one g

/-- If `f : G → ℝ` is positive definite and `f 1 = 0`, then `f = 0` (`main.tex:160`). -/
theorem IsRealPositiveDefinite.eq_zero_of_apply_one_eq_zero {G : Type*} [Group G] {f : G → ℝ}
    (hf : IsRealPositiveDefinite f) (h0 : f 1 = 0) : f = 0 := by
  funext g
  have hz := congr_fun
    ((isRealPositiveDefinite_iff.mp hf).eq_zero_of_re_one_eq_zero (by simpa using h0)) g
  exact Complex.ofReal_injective (by simpa using hz)

/-- A real-valued positive definite function is inversion-symmetric: `f g⁻¹ = f g`
(`main.tex:161`). -/
theorem IsRealPositiveDefinite.map_inv {G : Type*} [Group G] {f : G → ℝ}
    (hf : IsRealPositiveDefinite f) (g : G) : f g⁻¹ = f g := by
  have hi := (isRealPositiveDefinite_iff.mp hf).map_inv_eq_star g
  exact Complex.ofReal_injective (by simpa using hi)

/-- Pointwise sum of real-valued positive definite functions is positive definite
(`main.tex:160`). -/
theorem IsRealPositiveDefinite.add {G : Type*} [Group G] {f₁ f₂ : G → ℝ}
    (hf₁ : IsRealPositiveDefinite f₁) (hf₂ : IsRealPositiveDefinite f₂) :
    IsRealPositiveDefinite (f₁ + f₂) := by
  rw [isRealPositiveDefinite_iff] at hf₁ hf₂ ⊢
  simpa [Pi.add_def] using hf₁.add hf₂

/-- Nonnegative scalar multiple of a real-valued positive definite function is positive definite
(`main.tex:160`). -/
theorem IsRealPositiveDefinite.smul_of_nonneg {G : Type*} [Group G] {f : G → ℝ}
    (hf : IsRealPositiveDefinite f) {a : ℝ} (ha : 0 ≤ a) :
    IsRealPositiveDefinite (a • f) := by
  rw [isRealPositiveDefinite_iff] at hf ⊢
  simpa [Pi.smul_def, Complex.real_smul] using hf.smul_of_nonneg ha

/-- Pointwise product of real-valued positive definite functions is positive definite
(`main.tex:160`). -/
theorem IsRealPositiveDefinite.mul {G : Type*} [Group G] {f₁ f₂ : G → ℝ}
    (hf₁ : IsRealPositiveDefinite f₁) (hf₂ : IsRealPositiveDefinite f₂) :
    IsRealPositiveDefinite (f₁ * f₂) := by
  rw [isRealPositiveDefinite_iff] at hf₁ hf₂ ⊢
  simpa [Pi.mul_def] using hf₁.mul hf₂

/-- The constant function `1` is real-valued positive definite. -/
theorem IsRealPositiveDefinite.const_one {G : Type*} [Group G] :
    IsRealPositiveDefinite (fun _ : G ↦ (1 : ℝ)) := by
  rw [isRealPositiveDefinite_iff]
  exact Group.IsPositiveType.const_one

/-! ### 2. Modular Invariance on Compact Subgroups (`\eqref{compactmodularfuction}`) -/

/-- Right translation by an element `k` of a compact subgroup `K ≤ G` preserves the Haar integral
of compactly supported continuous functions (`main.tex:115-117`, `\eqref{compactmodularfuction}`).
-/
theorem integral_mul_right_mem_isCompact {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure G) [μ.IsHaarMeasure]
    {K : Subgroup G} (hK : IsCompact (K : Set G)) {k : G} (hk : k ∈ K)
    {f : G → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ x, f (x * k) ∂μ = ∫ x, f x ∂μ := by
  rw [TauCeti.integral_mul_right_eq_modularCharacter_smul hf hfc k,
    Measure.modularCharacter_eq_one_of_mem_isCompact hK hk, NNReal.coe_one, one_smul]

/-! ### 3. Proposition 1: `L²` Autocorrelation -/

/-- Representation of `(f * f^#)(x)` as the `L²(G)` inner product `⟪L_x f, f⟫_ℂ`. -/
theorem groupConv_groupSharp_eq_inner {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] {f : G → ℂ} (hf : MemLp f 2 μ) (x : G) :
    groupConv μ f (groupSharp f) x = ⟪Lp.leftTranslation μ 2 ℂ x (hf.toLp f), hf.toLp f⟫_ℂ := by
  rw [groupConv_apply, Lp.inner_leftTranslation_eq_integral hf x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [groupSharp_apply, mul_inv_rev, inv_inv]

/-- **Proposition 1 (`autocorrelation`, `main.tex:191-193`)**: if `f ∈ L²(G)` on a locally compact
group `G`, then `f * f^#` is continuous and positive definite. -/
theorem autocorrelation {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {f : G → ℂ} (hf : MemLp f 2 μ) :
    Continuous (groupConv μ f (groupSharp f)) ∧
      Group.IsPositiveType (groupConv μ f (groupSharp f)) := by
  have heq : groupConv μ f (groupSharp f) =
      fun x : G ↦ ⟪Lp.leftTranslation μ 2 ℂ x (hf.toLp f), hf.toLp f⟫_ℂ :=
    funext (groupConv_groupSharp_eq_inner μ hf)
  rw [heq]
  exact ⟨Lp.continuous_inner_leftTranslation (hf.toLp f),
    Lp.isPositiveType_inner_leftTranslation (hf.toLp f)⟩

/-- Real-valued specialization of Proposition 1 (`autocorrelation`): if `f : G → ℝ` belongs to
`L²(G)`, then `x ↦ (f * (y ↦ f y⁻¹))(x)` is continuous and real-valued positive definite. -/
theorem autocorrelation_real {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] {f : G → ℝ} (hf : MemLp f 2 μ) :
    Continuous (groupConvReal μ f (fun x ↦ f x⁻¹)) ∧
      IsRealPositiveDefinite (groupConvReal μ f (fun x ↦ f x⁻¹)) := by
  let fℂ : G → ℂ := fun x ↦ (f x : ℂ)
  have hfℂ : MemLp fℂ 2 μ := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp_memLp' hf
  have hconv_eq : (fun x : G ↦ (groupConvReal μ f (fun y ↦ f y⁻¹) x : ℂ)) =
      groupConv μ fℂ (groupSharp fℂ) := by
    ext x
    rw [groupConvReal_apply, groupConv_apply]
    have h_inv : MemLp (fun y ↦ f (x⁻¹ * y)) 2 μ :=
      hf.comp_measurePreserving (measurePreserving_mul_left μ x⁻¹)
    have hint_prod : Integrable (fun y ↦ f y * f (y⁻¹ * x)⁻¹) μ :=
      (hf.integrable_mul h_inv).congr
        (.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; rw [mul_inv_rev, inv_inv])
    have hc := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).integral_comp_comm hint_prod
    refine hc.symm.trans (integral_congr_ae (.of_forall fun y ↦ ?_))
    dsimp only [Function.comp_def, fℂ]
    rw [groupSharp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.star_def,
      Complex.conj_ofReal]
  obtain ⟨hcontℂ, hpdℂ⟩ := autocorrelation μ hfℂ
  refine ⟨?_, ?_⟩
  · have hre : groupConvReal μ f (fun y ↦ f y⁻¹) =
        fun x ↦ (groupConv μ fℂ (groupSharp fℂ) x).re := by
      ext x
      rw [← hconv_eq, Complex.ofReal_re]
    rw [hre]
    exact Complex.continuous_re.comp hcontℂ
  · rw [isRealPositiveDefinite_iff, hconv_eq]
    exact hpdℂ

/-! ### 4. Banach Convolution Algebra `L¹(G)^K` and van Dijk Theorem 6.1.7 -/

section L1Characters

/-- The closed subspace `L¹(G)^K ⊆ L¹(G)` of integrable `K`-bi-invariant functions on `G`,
defined by invariance under both left and right `L¹`-translations by `K` (`main.tex:218`). -/
def L1BiInvariant {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) :
    Submodule ℂ (Lp ℂ 1 μ) where
  carrier := {f | ∀ k : K,
    Lp.leftTranslation μ 1 ℂ (k : G) f = f ∧ Lp.rightTranslation μ 1 ℂ (k : G) f = f}
  add_mem' {f g} hf hg k := by
    refine ⟨?_, ?_⟩
    · rw [map_add, (hf k).1, (hg k).1]
    · rw [map_add, (hf k).2, (hg k).2]
  zero_mem' k := ⟨map_zero _, map_zero _⟩
  smul_mem' c {f} hf k := by
    refine ⟨?_, ?_⟩
    · rw [LinearIsometryEquiv.map_smul, (hf k).1]
    · rw [LinearIsometryEquiv.map_smul, (hf k).2]

@[simp]
theorem mem_L1BiInvariant_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G} {f : Lp ℂ 1 μ} :
    f ∈ L1BiInvariant μ K ↔ ∀ k : K,
      Lp.leftTranslation μ 1 ℂ (k : G) f = f ∧ Lp.rightTranslation μ 1 ℂ (k : G) f = f := by
  rfl

/-- `L1BiInvariant μ K` is a closed subspace of `Lp ℂ 1 μ`. -/
theorem isClosed_L1BiInvariant {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) :
    IsClosed (L1BiInvariant μ K : Set (Lp ℂ 1 μ)) := by
  have heq : (L1BiInvariant μ K : Set (Lp ℂ 1 μ)) =
      ⋂ k : K, ({f | Lp.leftTranslation μ 1 ℂ (k : G) f = f} ∩
        {f | Lp.rightTranslation μ 1 ℂ (k : G) f = f}) := by
    ext f
    simp [L1BiInvariant]
  rw [heq]
  exact isClosed_iInter fun k ↦
    (isClosed_eq (Lp.leftTranslation μ 1 ℂ (k : G)).continuous continuous_id).inter
      (isClosed_eq (Lp.rightTranslation μ 1 ℂ (k : G)).continuous continuous_id)

instance instCompleteSpaceL1BiInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) :
    CompleteSpace (L1BiInvariant μ K) :=
  (isClosed_L1BiInvariant μ K).completeSpace_coe

/-- Convolution `f * g` on the Banach subalgebra `L1BiInvariant μ K`. -/
def l1Conv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    (f g : L1BiInvariant μ K) : L1BiInvariant μ K :=
  ⟨Lp.convolutionL μ 1 ENNReal.one_ne_top f.1 g.1, fun k ↦ by
    refine ⟨?_, ?_⟩
    · rw [Lp.leftTranslation_convolutionL, (f.2 k).1]
    · rw [Lp.rightTranslation_convolutionL, (g.2 k).2]⟩

@[simp]
theorem coe_l1Conv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    (f g : L1BiInvariant μ K) :
    (l1Conv μ f g : Lp ℂ 1 μ) = Lp.convolutionL μ 1 ENNReal.one_ne_top f.1 g.1 := by
  rfl

theorem norm_l1Conv_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    (f g : L1BiInvariant μ K) : ‖l1Conv μ f g‖ ≤ ‖f‖ * ‖g‖ :=
  Lp.norm_convolutionL_apply_le f.1 g.1

/-- Left multiplication by `a ∈ L¹(G)^K` as a continuous linear map on `L¹(G)^K`. -/
def l1ConvLeftCLM {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    (a : L1BiInvariant μ K) : L1BiInvariant μ K →L[ℂ] L1BiInvariant μ K :=
  (((Lp.convolutionL μ 1 ENNReal.one_ne_top a.1).comp (L1BiInvariant μ K).subtypeL).codRestrict
    (L1BiInvariant μ K) fun b ↦ (l1Conv μ a b).2)

@[simp]
theorem l1ConvLeftCLM_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    (a b : L1BiInvariant μ K) : l1ConvLeftCLM μ a b = l1Conv μ a b := by
  rfl

private lemma rightTranslation_toL1_ae_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G} [CompactSpace K]
    (f : C_c(G, ℂ)) (k : K) :
    Lp.rightTranslation μ 1 ℂ (k : G)
      ((f.continuous.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport).toL1 f) =ᵐ[μ]
      fun x ↦ f (x * (k : G)) := by
  let u := (f.continuous.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport).toL1 f
  have hu_ae : u =ᵐ[μ] f :=
    (f.continuous.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport).coeFn_toL1
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hmod : Measure.modularCharacter (k : G)⁻¹ = 1 :=
    Measure.modularCharacter_eq_one_of_mem_isCompact hK (K.inv_mem k.2)
  have heLp : eLpNorm (fun x ↦ (u : G → ℂ) (x * (k : G)) - f (x * (k : G))) 1 μ = 0 := by
    have h0 : eLpNorm (fun x ↦ (u : G → ℂ) x - f x) 1 μ = 0 :=
      (eLpNorm_eq_zero_iff one_ne_zero).mpr (hu_ae.mono fun x hx ↦ sub_eq_zero.mpr hx)
    rw [MeasureTheory.eLpNorm_comp_mul_right_of_regular
      (fun x ↦ (u : G → ℂ) x - f x) (k : G) 1, h0, mul_zero]
  have hmul_ae : (fun x ↦ (u : G → ℂ) (x * (k : G))) =ᵐ[μ] fun x ↦ f (x * (k : G)) := by
    filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp heLp] with x hx
    exact sub_eq_zero.mp hx
  filter_upwards [Lp.coeFn_rightTranslation (𝕜 := ℂ) (k : G) u, hmul_ae] with x h1 h2
  rw [h1, hmod]
  simp only [ENNReal.toReal_one, inv_one, NNReal.coe_one, Real.one_rpow, one_smul]
  exact h2

/-- Embedding of a compactly supported continuous `K`-bi-invariant function `f ∈ C_c^K(G)` into
`L¹(G)^K`. -/
def ccBiInvToL1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (f : C_c(G, ℂ)) (hf : TauCeti.IsBiInvariant K f) : L1BiInvariant μ K :=
  ⟨(f.continuous.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport).toL1 f, fun k ↦ by
    let u := (f.continuous.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport).toL1 f
    have hu_ae : u =ᵐ[μ] f :=
      (f.continuous.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport).coeFn_toL1
    refine ⟨Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) (k : G) u,
        (measurePreserving_mul_left μ (k : G)⁻¹).quasiMeasurePreserving.ae hu_ae, hu_ae]
        with x h1 h2 h3
      rw [h1, h2, h3]
      simpa using hf.mul_left x k⁻¹
    · filter_upwards [rightTranslation_toL1_ae_eq μ f k, hu_ae] with x h1 h2
      rw [h1, h2, hf.mul_right x k]⟩

private lemma ccConv_continuous {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (f g : C_c(G, ℂ)) :
    Continuous (groupConv μ f g) := by
  have h_eq : groupConv μ f g = fun x ↦ ∫ y, f y * g (y⁻¹ * x) ∂μ :=
    funext (groupConv_apply μ f g)
  rw [h_eq]
  let F : G → G → ℂ := fun x y ↦ f y * g (y⁻¹ * x)
  have hFc : Continuous (Function.uncurry F) :=
    (f.continuous.comp continuous_snd).mul
      (g.continuous.comp (continuous_snd.inv.mul continuous_fst))
  exact TauCeti.continuous_integral_of_compact_support μ f.hasCompactSupport hFc
    fun _ y hy ↦ subset_tsupport _ (left_ne_zero_of_mul hy)

private lemma ccConv_hasCompactSupport {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G]
    (μ : Measure G) (f g : C_c(G, ℂ)) :
    HasCompactSupport (groupConv μ f g) := by
  refine HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.mul g.hasCompactSupport)
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hx_not
  apply hx
  rw [groupConv_apply]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ tsupport f
  · have hyx : y⁻¹ * x ∉ tsupport g := fun hmem ↦
      hx_not (Set.mem_mul.mpr ⟨y, hy, y⁻¹ * x, hmem, by simp⟩)
    have h0 : g (y⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport hyx
    simp [h0]
  · have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [h0]

private def ccGroupConv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (f g : C_c(G, ℂ)) : C_c(G, ℂ) :=
  ⟨⟨groupConv μ f g, ccConv_continuous μ f g⟩, ccConv_hasCompactSupport μ f g⟩

private lemma isBiInvariant_groupConv {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] {K : Subgroup G} {f g : G → ℂ}
    (hf : TauCeti.IsBiInvariant K f) (hg : TauCeti.IsBiInvariant K g) :
    TauCeti.IsBiInvariant K (groupConv μ f g) := by
  rw [TauCeti.isBiInvariant_iff]
  intro x k₁ k₂
  rw [groupConv_apply, groupConv_apply,
    ← integral_mul_left_eq_self (fun y ↦ f y * g (y⁻¹ * ((k₁ : G) * x * (k₂ : G)))) (k₁ : G)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have h1 : f ((k₁ : G) * y) = f y := hf.mul_left y k₁
  have h2 : ((k₁ : G) * y)⁻¹ * ((k₁ : G) * x * (k₂ : G)) = y⁻¹ * x * (k₂ : G) := by group
  rw [h1, h2, hg.mul_right (y⁻¹ * x) k₂]

private lemma l1Conv_ccBiInvToL1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (f g : C_c(G, ℂ)) (hf : TauCeti.IsBiInvariant K f) (hg : TauCeti.IsBiInvariant K g) :
    l1Conv μ (ccBiInvToL1 μ K f hf) (ccBiInvToL1 μ K g hg) =
      ccBiInvToL1 μ K (ccGroupConv μ f g) (isBiInvariant_groupConv μ hf hg) := by
  apply Subtype.ext
  apply Lp.ext
  have hae := Lp.convolutionL_toL1_ae_eq (μ := μ) f.continuous f.hasCompactSupport
    g.continuous g.hasCompactSupport
  have hto := ((ccGroupConv μ f g).continuous.integrable_of_hasCompactSupport (μ := μ)
    (ccGroupConv μ f g).hasCompactSupport).coeFn_toL1
  filter_upwards [hae, hto] with x hx1 hx2
  have hmid : (∫ y, f y • g (y⁻¹ * x) ∂μ) = (ccGroupConv μ f g) x := by
    change (∫ y, f y • g (y⁻¹ * x) ∂μ) = groupConv μ f g x
    rw [groupConv_apply]
    rfl
  exact hx1.trans (hmid.trans hx2.symm)

private lemma continuous_leftTranslation_uncurry {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    Continuous fun q : G × Lp ℂ 1 μ ↦ Lp.leftTranslation μ 1 ℂ q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, v₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun q : G × Lp ℂ 1 μ ↦ ‖q.2 - v₀‖) (𝓝 (g₀, v₀)) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto (g₀, v₀))
  have h2 : Tendsto (fun q : G × Lp ℂ 1 μ ↦
      ‖Lp.leftTranslation μ 1 ℂ q.1 v₀ - Lp.leftTranslation μ 1 ℂ g₀ v₀‖)
      (𝓝 (g₀, v₀)) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (((Lp.continuous_leftTranslation_apply (𝕜 := ℂ) (μ := μ) (p := 1)
        ENNReal.one_ne_top v₀).comp continuous_fst).tendsto (g₀, v₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ ↦ norm_nonneg _) fun q ↦ ?_
  calc ‖Lp.leftTranslation μ 1 ℂ q.1 q.2 - Lp.leftTranslation μ 1 ℂ g₀ v₀‖
      = ‖(Lp.leftTranslation μ 1 ℂ q.1 (q.2 - v₀)) +
          (Lp.leftTranslation μ 1 ℂ q.1 v₀ - Lp.leftTranslation μ 1 ℂ g₀ v₀)‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖Lp.leftTranslation μ 1 ℂ q.1 (q.2 - v₀)‖ +
          ‖Lp.leftTranslation μ 1 ℂ q.1 v₀ - Lp.leftTranslation μ 1 ℂ g₀ v₀‖ :=
        norm_add_le _ _
    _ = ‖q.2 - v₀‖ + ‖Lp.leftTranslation μ 1 ℂ q.1 v₀ - Lp.leftTranslation μ 1 ℂ g₀ v₀‖ := by
        rw [(Lp.leftTranslation μ 1 ℂ q.1).norm_map]

private lemma continuous_left_right_pair {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) (u : Lp ℂ 1 μ) :
    Continuous fun p : K × K ↦
      Lp.leftTranslation μ 1 ℂ (p.1 : G)⁻¹ (Lp.rightTranslation μ 1 ℂ (p.2 : G) u) :=
  (continuous_leftTranslation_uncurry μ).comp
    ((continuous_subtype_val.comp continuous_fst).inv.prodMk
      ((Lp.continuous_rightTranslation_apply (𝕜 := ℂ) (μ := μ) (p := 1) ENNReal.one_ne_top u).comp
        (continuous_subtype_val.comp continuous_snd)))

private lemma continuous_left_right_inner {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (u : Lp ℂ 1 μ) :
    Continuous fun k₁ : K ↦
      ∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹ (Lp.rightTranslation μ 1 ℂ (k₂ : G) u)
        ∂haarProb K := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (μ := haarProb K) isCompact_univ
    (continuous_left_right_pair μ K u).continuousOn fun _ _ _ hx ↦ (hx (mem_univ _)).elim

private def l1BiInvariantAvgFn {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (u : Lp ℂ 1 μ) : Lp ℂ 1 μ :=
  ∫ k₁ : K, (∫ k₂ : K,
    Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹ (Lp.rightTranslation μ 1 ℂ (k₂ : G) u)
      ∂haarProb K) ∂haarProb K

private lemma l1BiInvariantAvgFn_mem {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (u : Lp ℂ 1 μ) : l1BiInvariantAvgFn μ K u ∈ L1BiInvariant μ K := fun k ↦ by
  let Lk : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
    (Lp.leftTranslation μ 1 ℂ (E := ℂ) (k : G)).toContinuousLinearEquiv.toContinuousLinearMap
  let Rk : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
    (Lp.rightTranslation μ 1 ℂ (E := ℂ) (k : G)).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨?_, ?_⟩
  · change Lk (l1BiInvariantAvgFn μ K u) = l1BiInvariantAvgFn μ K u
    dsimp only [l1BiInvariantAvgFn]
    rw [← Lk.integral_comp_comm ((continuous_left_right_inner μ K u).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hstep : ∀ k₁ : K,
        Lk (∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
          (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) ∂haarProb K) =
          ∫ k₂ : K, Lp.leftTranslation μ 1 ℂ ((k₁ * k⁻¹ : K) : G)⁻¹
            (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) ∂haarProb K := fun k₁ ↦ by
      have hc₂ : Continuous fun k₂ : K ↦ Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
          (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) :=
        (continuous_left_right_pair μ K u).comp (Continuous.prodMk_right k₁)
      rw [← Lk.integral_comp_comm (hc₂.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      refine integral_congr_ae (.of_forall fun k₂ ↦ ?_)
      dsimp only [Lk, Function.comp_def]
      change Lp.leftTranslation μ 1 ℂ (k : G)
        (Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹ (Lp.rightTranslation μ 1 ℂ (k₂ : G) u)) = _
      have hmul : (k : G) * (k₁ : G)⁻¹ = ((k₁ * k⁻¹ : K) : G)⁻¹ := by simp [mul_inv_rev]
      have hcomp := congrArg (fun T : Lp ℂ 1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ ↦
        T (Lp.rightTranslation μ 1 ℂ (k₂ : G) u))
        (map_mul (Lp.leftTranslation μ 1 ℂ) (k : G) (k₁ : G)⁻¹)
      exact hcomp.symm.trans (by rw [hmul])
    simp_rw [hstep]
    exact integral_mul_right_eq_self
      (fun k₁ : K ↦ ∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) ∂haarProb K) k⁻¹
  · change Rk (l1BiInvariantAvgFn μ K u) = l1BiInvariantAvgFn μ K u
    dsimp only [l1BiInvariantAvgFn]
    rw [← Rk.integral_comp_comm ((continuous_left_right_inner μ K u).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (.of_forall fun k₁ ↦ ?_)
    have hc₂ : Continuous fun k₂ : K ↦ Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) :=
      (continuous_left_right_pair μ K u).comp (Continuous.prodMk_right k₁)
    dsimp only [Function.comp_def]
    rw [← Rk.integral_comp_comm (hc₂.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hstep₂ : (fun k₂ : K ↦ Rk (Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) u))) =
        fun k₂ : K ↦ Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
          (Lp.rightTranslation μ 1 ℂ ((k * k₂ : K) : G) u) := by
      refine funext fun k₂ ↦ ?_
      change Lp.rightTranslation μ 1 ℂ (k : G)
        (Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹ (Lp.rightTranslation μ 1 ℂ (k₂ : G) u)) = _
      rw [← Lp.leftTranslation_rightTranslation]
      congr 1
      exact (congrArg (fun T : Lp ℂ 1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ ↦ T u)
        (map_mul (Lp.rightTranslation μ 1 ℂ) (k : G) (k₂ : G))).symm
    rw [hstep₂]
    exact integral_mul_left_eq_self
      (fun k₂ : K ↦ Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) u)) k

private def l1BiInvariantProj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K] :
    Lp ℂ 1 μ →L[ℂ] L1BiInvariant μ K :=
  (({ toFun := l1BiInvariantAvgFn μ K
      map_add' := fun u v ↦ by
        dsimp only [l1BiInvariantAvgFn]
        rw [← integral_add
          ((continuous_left_right_inner μ K u).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((continuous_left_right_inner μ K v).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
        refine integral_congr_ae (.of_forall fun k₁ ↦ ?_)
        have hc_u : Continuous fun k₂ : K ↦ Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
            (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) :=
          (continuous_left_right_pair μ K u).comp (Continuous.prodMk_right k₁)
        have hc_v : Continuous fun k₂ : K ↦ Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
            (Lp.rightTranslation μ 1 ℂ (k₂ : G) v) :=
          (continuous_left_right_pair μ K v).comp (Continuous.prodMk_right k₁)
        dsimp only
        rw [← integral_add
          (hc_u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hc_v.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        refine integral_congr_ae (.of_forall fun k₂ ↦ ?_)
        dsimp only
        rw [map_add, map_add]
      map_smul' := fun c u ↦ by
        dsimp only [l1BiInvariantAvgFn, RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun k₁ ↦ ?_)
        dsimp only
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun k₂ ↦ ?_)
        dsimp only
        rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul] } :
      Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, l1BiInvariantAvgFn]
    have hnorm_in : ∀ k₁ : K,
        ‖∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
          (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) ∂haarProb K‖ ≤ ‖u‖ := fun k₁ ↦ by
      calc ‖∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
              (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) ∂haarProb K‖
          ≤ ∫ _ : K, ‖u‖ ∂haarProb K := by
            refine norm_integral_le_of_norm_le (integrable_const ‖u‖) (.of_forall fun k₂ ↦ ?_)
            rw [(Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹).norm_map,
              (Lp.rightTranslation μ 1 ℂ (k₂ : G)).norm_map]
        _ = ‖u‖ := by rw [integral_const, probReal_univ, one_smul]
    calc ‖∫ k₁ : K, (∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
            (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) ∂haarProb K) ∂haarProb K‖
        ≤ ∫ _ : K, ‖u‖ ∂haarProb K :=
          norm_integral_le_of_norm_le (integrable_const ‖u‖) (.of_forall hnorm_in)
      _ = ‖u‖ := by rw [integral_const, probReal_univ, one_smul]).codRestrict
    (L1BiInvariant μ K) (l1BiInvariantAvgFn_mem μ K)

private lemma coe_l1BiInvariantProj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (u : Lp ℂ 1 μ) : (l1BiInvariantProj μ K u : Lp ℂ 1 μ) = l1BiInvariantAvgFn μ K u :=
  rfl

private lemma norm_l1BiInvariantProj_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (u : Lp ℂ 1 μ) : ‖l1BiInvariantProj μ K u‖ ≤ ‖u‖ := by
  change ‖l1BiInvariantAvgFn μ K u‖ ≤ ‖u‖
  dsimp only [l1BiInvariantAvgFn]
  have hnorm_in : ∀ k₁ : K,
      ‖∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) ∂haarProb K‖ ≤ ‖u‖ := fun k₁ ↦ by
    calc ‖∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
            (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) ∂haarProb K‖
        ≤ ∫ _ : K, ‖u‖ ∂haarProb K := by
          refine norm_integral_le_of_norm_le (integrable_const ‖u‖) (.of_forall fun k₂ ↦ ?_)
          rw [(Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹).norm_map,
            (Lp.rightTranslation μ 1 ℂ (k₂ : G)).norm_map]
      _ = ‖u‖ := by rw [integral_const, probReal_univ, one_smul]
  calc ‖∫ k₁ : K, (∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
          (Lp.rightTranslation μ 1 ℂ (k₂ : G) u) ∂haarProb K) ∂haarProb K‖
      ≤ ∫ _ : K, ‖u‖ ∂haarProb K :=
        norm_integral_le_of_norm_le (integrable_const ‖u‖) (.of_forall hnorm_in)
    _ = ‖u‖ := by rw [integral_const, probReal_univ, one_smul]

private lemma l1BiInvariantProj_eq_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (f : L1BiInvariant μ K) : l1BiInvariantProj μ K f.1 = f := by
  apply Subtype.ext
  rw [coe_l1BiInvariantProj]
  dsimp only [l1BiInvariantAvgFn]
  have hconst : ∀ (k₁ k₂ : K),
      Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹ (Lp.rightTranslation μ 1 ℂ (k₂ : G) f.1) = f.1 :=
    fun k₁ k₂ ↦ by rw [(f.2 k₂).2, ← Subgroup.coe_inv, (f.2 k₁⁻¹).1]
  simp_rw [hconst, integral_const, probReal_univ, one_smul]

private lemma l1BiInvariantProj_toL1_eq_ccBiInvToL1 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (ψ : C_c(G, ℂ)) :
    let ψK : C_c(G, ℂ) := ⟨⟨kAverage K ψ, continuous_kAverage K ψ.continuous⟩,
      hasCompactSupport_kAverage K ψ.hasCompactSupport⟩
    l1BiInvariantProj μ K
      ((ψ.continuous.integrable_of_hasCompactSupport (μ := μ) ψ.hasCompactSupport).toL1 ψ) =
      ccBiInvToL1 μ K ψK (isBiInvariant_kAverage K ψ) := by
  intro ψK
  apply Subtype.ext
  let u₀ : Lp ℂ 1 μ :=
    (ψ.continuous.integrable_of_hasCompactSupport (μ := μ) ψ.hasCompactSupport).toL1 ψ
  rw [coe_l1BiInvariantProj]
  have hshift_eq : ∀ k₁ k₂ : K,
      Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹ (Lp.rightTranslation μ 1 ℂ (k₂ : G) u₀) =ᵐ[μ]
        fun x ↦ ψ ((k₁ : G) * x * (k₂ : G)) := fun k₁ k₂ ↦ by
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) (k₁ : G)⁻¹
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) u₀),
      (measurePreserving_mul_left μ (k₁ : G)).quasiMeasurePreserving.ae
        (rightTranslation_toL1_ae_eq μ ψ k₂)] with x h1 h2
    rw [inv_inv] at h1
    exact h1.trans h2
  apply Lp.ext
  have hrhs_ae : (ccBiInvToL1 μ K ψK (isBiInvariant_kAverage K ψ)).1 =ᵐ[μ] ψK :=
    (ψK.continuous.integrable_of_hasCompactSupport (μ := μ) ψK.hasCompactSupport).coeFn_toL1
  refine ((L1.integrable_coeFn (l1BiInvariantAvgFn μ K u₀)).ae_eq_of_forall_setIntegral_eq _ _
    (ψK.continuous.integrable_of_hasCompactSupport (μ := μ) ψK.hasCompactSupport)
    fun s hs hμs ↦ ?_).trans hrhs_ae.symm
  let Ts : Lp ℂ 1 μ →L[ℂ] ℂ :=
    (L1.integralCLM' (μ := μ.restrict s) ℂ).comp (LpToLpRestrictCLM G ℂ ℂ μ 1 s)
  have hTs (v : Lp ℂ 1 μ) : Ts v = ∫ x in s, v x ∂μ := by
    rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq', L1.integral_eq_integral]
    exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℂ s v)
  rw [← hTs (l1BiInvariantAvgFn μ K u₀)]
  dsimp only [l1BiInvariantAvgFn]
  rw [← Ts.integral_comp_comm ((continuous_left_right_inner μ K u₀).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  have hinner_Ts : ∀ k₁ : K,
      Ts (∫ k₂ : K, Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) u₀) ∂haarProb K) =
        ∫ k₂ : K, ∫ x in s, ψ ((k₁ : G) * x * (k₂ : G)) ∂μ ∂haarProb K := fun k₁ ↦ by
    have hc₂ : Continuous fun k₂ : K ↦ Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹
        (Lp.rightTranslation μ 1 ℂ (k₂ : G) u₀) :=
      (continuous_left_right_pair μ K u₀).comp (Continuous.prodMk_right k₁)
    rw [← Ts.integral_comp_comm (hc₂.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (.of_forall fun k₂ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [hTs]
    exact integral_congr_ae (ae_restrict_of_ae (hshift_eq k₁ k₂))
  simp_rw [hinner_Ts]
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs⟩
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hswap₂ : ∀ k₁ : K,
      (∫ k₂ : K, ∫ x in s, ψ ((k₁ : G) * x * (k₂ : G)) ∂μ ∂haarProb K) =
        ∫ x in s, (∫ k₂ : K, ψ ((k₁ : G) * x * (k₂ : G)) ∂haarProb K) ∂μ := fun k₁ ↦ by
    let F₂ : K → G → ℂ := fun k₂ x ↦ ψ ((k₁ : G) * x * (k₂ : G))
    have hF₂_cont : Continuous F₂.uncurry :=
      ψ.continuous.comp ((continuous_const.mul continuous_snd).mul
        (continuous_subtype_val.comp continuous_fst))
    have hF₂_supp : HasCompactSupport F₂.uncurry :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ.prod ((hK.mul ψ.hasCompactSupport).mul hK))
        fun ⟨k₂, x⟩ hne ↦ ⟨mem_univ _, ⟨(k₁⁻¹ : G) * ((k₁ : G) * x * (k₂ : G)),
          ⟨(k₁⁻¹ : G), K.inv_mem k₁.2, _, subset_tsupport _ hne, rfl⟩,
          (k₂⁻¹ : G), K.inv_mem k₂.2, by group⟩⟩
    exact integral_integral_swap_of_hasCompactSupport (f := F₂) (μ := haarProb K)
      (ν := μ.restrict s) hF₂_cont hF₂_supp
  simp_rw [hswap₂]
  let F₁ : K → G → ℂ := fun k₁ x ↦ ∫ k₂ : K, ψ ((k₁ : G) * x * (k₂ : G)) ∂haarProb K
  have hF₁_cont : Continuous F₁.uncurry := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (μ := haarProb K) isCompact_univ
      (ψ.continuous.comp (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_snd.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))).continuousOn
      fun _ _ _ hx ↦ (hx (mem_univ _)).elim
  have hF₁_supp : HasCompactSupport F₁.uncurry := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ.prod ((hK.mul ψ.hasCompactSupport).mul hK))
      fun ⟨k₁, x⟩ hne ↦ ⟨mem_univ _, ?_⟩
    by_contra hx_not
    apply hne
    refine integral_eq_zero_of_ae (.of_forall fun k₂ ↦ ?_)
    have hnot : (k₁ : G) * x * (k₂ : G) ∉ tsupport ψ := fun hmem ↦
      hx_not ⟨(k₁⁻¹ : G) * ((k₁ : G) * x * (k₂ : G)),
        ⟨(k₁⁻¹ : G), K.inv_mem k₁.2, _, hmem, rfl⟩,
        (k₂⁻¹ : G), K.inv_mem k₂.2, by group⟩
    exact image_eq_zero_of_notMem_tsupport hnot
  have hswap₁ := integral_integral_swap_of_hasCompactSupport (f := F₁) (μ := haarProb K)
    (ν := μ.restrict s) hF₁_cont hF₁_supp
  change ∫ k₁ : K, (∫ x in s, F₁ k₁ x ∂μ) ∂haarProb K = _
  rw [hswap₁]
  refine setIntegral_congr_fun hs fun x _ ↦ ?_
  change (∫ k₁ : K, ∫ k₂ : K, ψ ((k₁ : G) * x * (k₂ : G)) ∂haarProb K ∂haarProb K) =
    kAverage K ψ x
  exact (kAverage_apply K ψ x).symm

private lemma dense_ccBiInvToL1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K] :
    Dense {f : L1BiInvariant μ K |
      ∃ (ψ : C_c(G, ℂ)) (hψ : TauCeti.IsBiInvariant K ψ), f = ccBiInvToL1 μ K ψ hψ} := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hdense := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ)
    (p := 1) ENNReal.one_ne_top
  obtain ⟨u, hu_dist, ⟨ψ₀, hψ₀c, hψ₀s, hu_ae⟩⟩ := Metric.dense_iff.mp hdense f.1 ε hε
  let ψ : C_c(G, ℂ) := ⟨⟨ψ₀, hψ₀c⟩, hψ₀s⟩
  have hu_eq : u =
      (ψ.continuous.integrable_of_hasCompactSupport (μ := μ) ψ.hasCompactSupport).toL1 ψ :=
    Lp.ext (hu_ae.trans
      (ψ.continuous.integrable_of_hasCompactSupport (μ := μ) ψ.hasCompactSupport).coeFn_toL1.symm)
  let ψK : C_c(G, ℂ) := ⟨⟨kAverage K ψ, continuous_kAverage K ψ.continuous⟩,
    hasCompactSupport_kAverage K ψ.hasCompactSupport⟩
  refine ⟨ccBiInvToL1 μ K ψK (isBiInvariant_kAverage K ψ), ?_,
    ⟨ψK, isBiInvariant_kAverage K ψ, rfl⟩⟩
  rw [Metric.mem_ball, ← l1BiInvariantProj_toL1_eq_ccBiInvToL1 μ K ψ, ← hu_eq]
  have hf_eq : f = l1BiInvariantProj μ K f.1 := (l1BiInvariantProj_eq_self μ K f).symm
  rw [dist_eq_norm, hf_eq, ← map_sub]
  exact (norm_l1BiInvariantProj_le μ K (u - f.1)).trans_lt
    (by simpa [Metric.mem_ball, dist_eq_norm] using hu_dist)

private lemma eq_on_univ_of_dense {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {S : Set α} (hS : Dense S) {F₁ F₂ : α → β}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (hEq : ∀ x ∈ S, F₁ x = F₂ x) :
    ∀ x : α, F₁ x = F₂ x := by
  have hsub : S ⊆ {x : α | F₁ x = F₂ x} := fun x hx ↦ hEq x hx
  have hcl := (isClosed_eq hF₁ hF₂).closure_subset_iff.mpr hsub
  rw [hS.closure_eq] at hcl
  exact fun x ↦ hcl (mem_univ x)

private lemma continuous_l1Conv_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    (g : L1BiInvariant μ K) : Continuous fun x : L1BiInvariant μ K ↦ l1Conv μ x g :=
  continuous_induced_rng.mpr
    (((Lp.convolutionL (E := ℂ) (𝕜 := ℂ) μ 1 ENNReal.one_ne_top).continuous.comp
      continuous_subtype_val).clm_apply continuous_const)

/-- For a Gelfand pair `(G, K)`, the Banach convolution algebra `L¹(G)^K` is commutative
(`main.tex:218`). -/
theorem IsGelfandPair.l1Conv_comm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G} [CompactSpace K]
    (hGP : IsGelfandPair μ K) (f g : L1BiInvariant μ K) :
    l1Conv μ f g = l1Conv μ g f := by
  let S : Set (L1BiInvariant μ K) :=
    {x | ∃ (ψ : C_c(G, ℂ)) (hψ : TauCeti.IsBiInvariant K ψ), x = ccBiInvToL1 μ K ψ hψ}
  have hS : Dense S := dense_ccBiInvToL1 μ K
  have hstep1 : ∀ (ψ : C_c(G, ℂ)) (hψ : TauCeti.IsBiInvariant K ψ),
      l1Conv μ (ccBiInvToL1 μ K ψ hψ) g = l1Conv μ g (ccBiInvToL1 μ K ψ hψ) := fun ψ hψ ↦ by
    refine eq_on_univ_of_dense hS
      (l1ConvLeftCLM μ (ccBiInvToL1 μ K ψ hψ)).continuous
      (continuous_l1Conv_left μ (ccBiInvToL1 μ K ψ hψ)) ?_ g
    rintro _ ⟨η, hη, rfl⟩
    rw [l1ConvLeftCLM_apply, l1Conv_ccBiInvToL1 μ K ψ η hψ hη, l1Conv_ccBiInvToL1 μ K η ψ hη hψ]
    have hcomm : ccGroupConv μ ψ η = ccGroupConv μ η ψ := by
      ext x
      exact congr_fun ((isGelfandPair_iff μ K).mp hGP ψ η hψ hη) x
    simp_rw [hcomm]
  refine eq_on_univ_of_dense hS (continuous_l1Conv_left μ g) (l1ConvLeftCLM μ g).continuous ?_ f
  rintro _ ⟨ψ, hψ, rfl⟩
  exact hstep1 ψ hψ

/-- A nontrivial character of `L¹(G)^K` is a nonzero linear functional `χ : L¹(G)^K →ₗ[ℂ] ℂ`
satisfying `χ(f * g) = χ(f) χ(g)` (`main.tex:218`). -/
def IsL1Character {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G)
    (χ : L1BiInvariant μ K →ₗ[ℂ] ℂ) : Prop :=
  (∃ f : L1BiInvariant μ K, χ f ≠ 0) ∧
    ∀ f g : L1BiInvariant μ K, χ (l1Conv μ f g) = χ f * χ g

theorem isL1Character_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    {χ : L1BiInvariant μ K →ₗ[ℂ] ℂ} :
    IsL1Character μ K χ ↔
      (∃ f : L1BiInvariant μ K, χ f ≠ 0) ∧
        ∀ f g : L1BiInvariant μ K, χ (l1Conv μ f g) = χ f * χ g :=
  Iff.rfl

/-- Every character `χ` of the Banach convolution algebra `L¹(G)^K` is automatically bounded
with operator norm `≤ 1` (`‖χ f‖ ≤ ‖f‖`). -/
theorem norm_apply_le_of_isL1Character {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {K : Subgroup G}
    {χ : L1BiInvariant μ K →ₗ[ℂ] ℂ} (hχ : IsL1Character μ K χ) (f : L1BiInvariant μ K) :
    ‖χ f‖ ≤ ‖f‖ := by
  by_contra! hgt
  have hχf_pos : 0 < ‖χ f‖ := (norm_nonneg f).trans_lt hgt
  have hχf_ne : χ f ≠ 0 := norm_ne_zero_iff.mp hχf_pos.ne'
  let a : L1BiInvariant μ K := (χ f)⁻¹ • f
  have hχa : χ a = 1 := by simp [a, map_smul, inv_mul_cancel₀ hχf_ne]
  have ha_lt : ‖a‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ hχf_pos).mpr (by simpa using hgt)
  let powA : ℕ → L1BiInvariant μ K := fun n ↦ Nat.rec a (fun _ prev ↦ l1Conv μ a prev) n
  have hpow_norm : ∀ n : ℕ, ‖powA n‖ ≤ ‖a‖ ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [powA]
    | succ n ih =>
      calc ‖l1Conv μ a (powA n)‖ ≤ ‖a‖ * ‖powA n‖ := norm_l1Conv_le μ a (powA n)
        _ ≤ ‖a‖ * ‖a‖ ^ (n + 1) := mul_le_mul_of_nonneg_left ih (norm_nonneg a)
        _ = ‖a‖ ^ (n + 2) := by ring
  have hsum_geom : Summable fun n : ℕ ↦ ‖a‖ ^ (n + 1) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one (norm_nonneg a) ha_lt).mul_left ‖a‖
  have hsum_pow : Summable powA := Summable.of_norm_bounded hsum_geom hpow_norm
  let s : L1BiInvariant μ K := ∑' n : ℕ, powA n
  have hmap : HasSum (fun n : ℕ ↦ powA (n + 1)) (l1Conv μ a s) :=
    (l1ConvLeftCLM μ a).hasSum hsum_pow.hasSum
  have hshift : HasSum (fun n : ℕ ↦ powA (n + 1)) (s - a) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hsum_pow.hasSum
    simpa [Finset.sum_range_one, powA, s] using h0
  have heq : s - a = l1Conv μ a s := hshift.unique hmap
  have hχ_eq : χ s - χ a = χ a * χ s := by
    rw [← map_sub, heq, hχ.2 a s]
  rw [hχa, one_mul] at hχ_eq
  linarith [congrArg Complex.re hχ_eq]

/-- Linear functional `f ↦ ∫_G f(g) φ(g⁻¹) dμ(g)` on `L¹(G)^K` induced by a bounded function
`φ : G → ℂ`. -/
def l1FunctionalOfBounded {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G)
    (φ : G → ℂ) (hφ_cont : Continuous φ) (hφ_bdd : ∃ M : ℝ, ∀ g : G, ‖φ g‖ ≤ M) :
    L1BiInvariant μ K →ₗ[ℂ] ℂ where
  toFun f := sphericalTransform μ f.1 φ
  map_add' f g := by
    obtain ⟨M, hM⟩ := hφ_bdd
    have hφ_meas : AEStronglyMeasurable (fun x ↦ φ x⁻¹) μ :=
      (hφ_cont.comp continuous_inv).aestronglyMeasurable
    have hφ_ae : ∀ᵐ x ∂μ, ‖φ x⁻¹‖ ≤ M := .of_forall fun x ↦ hM x⁻¹
    have hif : Integrable (fun x ↦ (f.1 : G → ℂ) x * φ x⁻¹) μ :=
      (L1.integrable_coeFn f.1).mul_bdd hφ_meas hφ_ae
    have hig : Integrable (fun x ↦ (g.1 : G → ℂ) x * φ x⁻¹) μ :=
      (L1.integrable_coeFn g.1).mul_bdd hφ_meas hφ_ae
    rw [sphericalTransform_apply, sphericalTransform_apply, sphericalTransform_apply,
      ← integral_add hif hig]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f.1 g.1] with x hx
    change ((f + g : L1BiInvariant μ K).1 : G → ℂ) x * φ x⁻¹ = _
    rw [Submodule.coe_add, hx, Pi.add_apply, add_mul]
  map_smul' c f := by
    rw [sphericalTransform_apply, sphericalTransform_apply, RingHom.id_apply, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f.1] with x hx
    change ((c • f : L1BiInvariant μ K).1 : G → ℂ) x * φ x⁻¹ = _
    rw [Submodule.coe_smul, hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

@[simp]
theorem l1FunctionalOfBounded_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G)
    (φ : G → ℂ) (hφ_cont : Continuous φ) (hφ_bdd : ∃ M : ℝ, ∀ g : G, ‖φ g‖ ≤ M)
    (f : L1BiInvariant μ K) :
    l1FunctionalOfBounded μ K φ hφ_cont hφ_bdd f = sphericalTransform μ f.1 φ := by
  rfl

/-- **Theorem 2, forward direction (`main.tex:220-226`, van Dijk Theorem 6.1.7)**: every bounded
spherical function `φ : G → ℂ` induces a nontrivial character of `L¹(G)^K`. -/
theorem dijk_6_1_7_isL1Character {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    {φ : G → ℂ} (hφ : IsSphericalFunction μ K φ) (hφ_bdd : ∃ M : ℝ, ∀ g : G, ‖φ g‖ ≤ M) :
    IsL1Character μ K
      (l1FunctionalOfBounded μ K φ ((isSphericalFunction_iff μ K).mp hφ).1 hφ_bdd) := by
  obtain ⟨hφ_cont, _, ⟨f₀, hf₀_bi, hf₀_ne⟩, hφ_mult⟩ := (isSphericalFunction_iff μ K).mp hφ
  have ⟨M₀, hM₀⟩ := hφ_bdd
  let M : ℝ := max M₀ 0
  have hM (g : G) : ‖φ g‖ ≤ M := (hM₀ g).trans (le_max_left _ _)
  let χ := l1FunctionalOfBounded μ K φ hφ_cont hφ_bdd
  have hχ_cc (f : C_c(G, ℂ)) (hf : TauCeti.IsBiInvariant K f) :
      χ (ccBiInvToL1 μ K f hf) = sphericalTransform μ f φ := by
    rw [l1FunctionalOfBounded_apply, sphericalTransform_apply, sphericalTransform_apply]
    refine integral_congr_ae ?_
    filter_upwards
      [(f.continuous.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport).coeFn_toL1]
      with x hx
    exact congrArg (· * φ x⁻¹) hx
  have hχ_cont : Continuous χ := by
    let χL : L1BiInvariant μ K →L[ℂ] ℂ := χ.mkContinuous M fun f ↦ by
      rw [l1FunctionalOfBounded_apply, sphericalTransform_apply]
      have hnorm : ∀ x : G, ‖(f.1 : G → ℂ) x * φ x⁻¹‖ ≤ M * ‖(f.1 : G → ℂ) x‖ := fun x ↦ by
        rw [norm_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM x⁻¹) (norm_nonneg _)
      calc ‖∫ g, (f.1 : G → ℂ) g * φ g⁻¹ ∂μ‖
          ≤ ∫ g, M * ‖(f.1 : G → ℂ) g‖ ∂μ :=
            norm_integral_le_of_norm_le ((L1.integrable_coeFn f.1).norm.const_mul M)
              (.of_forall hnorm)
        _ = M * ‖f.1‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]
        _ = M * ‖f‖ := rfl
    exact χL.continuous
  refine ⟨⟨ccBiInvToL1 μ K f₀ hf₀_bi, by rw [hχ_cc]; exact hf₀_ne⟩, fun f g ↦ ?_⟩
  let S : Set (L1BiInvariant μ K) :=
    {x | ∃ (ψ : C_c(G, ℂ)) (hψ : TauCeti.IsBiInvariant K ψ), x = ccBiInvToL1 μ K ψ hψ}
  have hS : Dense S := dense_ccBiInvToL1 μ K
  have hstep1 : ∀ (ψ : C_c(G, ℂ)) (hψ : TauCeti.IsBiInvariant K ψ),
      χ (l1Conv μ (ccBiInvToL1 μ K ψ hψ) g) = χ (ccBiInvToL1 μ K ψ hψ) * χ g := fun ψ hψ ↦ by
    refine eq_on_univ_of_dense hS
      (hχ_cont.comp (l1ConvLeftCLM μ (ccBiInvToL1 μ K ψ hψ)).continuous)
      (continuous_const.mul hχ_cont) ?_ g
    rintro _ ⟨η, hη, rfl⟩
    dsimp only [Function.comp_def, Pi.mul_apply]
    have hbi_conv : TauCeti.IsBiInvariant K (ccGroupConv μ ψ η) := isBiInvariant_groupConv μ hψ hη
    rw [l1ConvLeftCLM_apply, l1Conv_ccBiInvToL1 μ K ψ η hψ hη,
      hχ_cc (ccGroupConv μ ψ η) hbi_conv, hχ_cc ψ hψ, hχ_cc η hη]
    exact hφ_mult ψ η hψ hη
  refine eq_on_univ_of_dense hS
    (hχ_cont.comp (continuous_l1Conv_left μ g)) (hχ_cont.mul continuous_const) ?_ f
  rintro _ ⟨ψ, hψ, rfl⟩
  exact hstep1 ψ hψ

/-- **Theorem 2, converse direction (`main.tex:220-226`, van Dijk Theorem 6.1.7)**: every
nontrivial character `χ` of `L¹(G)^K` is given by integration against a bounded spherical
function `φ : G → ℂ`. -/
theorem dijk_6_1_7_exists_spherical {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    {χ : L1BiInvariant μ K →ₗ[ℂ] ℂ} (hχ : IsL1Character μ K χ) :
    ∃ φ : G → ℂ, IsSphericalFunction μ K φ ∧ (∃ M : ℝ, ∀ g : G, ‖φ g‖ ≤ M) ∧
      ∀ f : L1BiInvariant μ K, χ f = sphericalTransform μ f.1 φ := by
  let χL : L1BiInvariant μ K →L[ℂ] ℂ :=
    χ.mkContinuous 1 fun f ↦ by rw [one_mul]; exact norm_apply_le_of_isL1Character hχ f
  have hχL_apply (f : L1BiInvariant μ K) : χL f = χ f := rfl
  let S : Set (L1BiInvariant μ K) :=
    {x | ∃ (ψ : C_c(G, ℂ)) (hψ : TauCeti.IsBiInvariant K ψ), x = ccBiInvToL1 μ K ψ hψ}
  have hS : Dense S := dense_ccBiInvToL1 μ K
  have hnot_all_zero : ∃ (f₀ : C_c(G, ℂ)) (hf₀ : TauCeti.IsBiInvariant K f₀),
      χ (ccBiInvToL1 μ K f₀ hf₀) ≠ 0 := by
    by_contra! hall
    obtain ⟨f, hf_ne⟩ := hχ.1
    have hzero : ∀ x : L1BiInvariant μ K, χL x = 0 :=
      eq_on_univ_of_dense hS χL.continuous continuous_const
        (by rintro _ ⟨ψ, hψ, rfl⟩; exact hall ψ hψ)
    exact hf_ne (hzero f)
  obtain ⟨f₀, hf₀_bi, hf₀_ne⟩ := hnot_all_zero
  let u₀ : L1BiInvariant μ K := ccBiInvToL1 μ K f₀ hf₀_bi
  let c₀ : ℂ := χ u₀
  have hc₀ : c₀ ≠ 0 := hf₀_ne
  let η : G → L1BiInvariant μ K := fun g ↦
    l1BiInvariantProj μ K (Lp.leftTranslation μ 1 ℂ g u₀.1)
  have hη_cont : Continuous η :=
    (l1BiInvariantProj μ K).continuous.comp
      (Lp.continuous_leftTranslation_apply (𝕜 := ℂ) (μ := μ) (p := 1) ENNReal.one_ne_top u₀.1)
  let φ : G → ℂ := fun g ↦ c₀⁻¹ * χL (η g⁻¹)
  have hφ_cont : Continuous φ :=
    continuous_const.mul (χL.continuous.comp (hη_cont.comp continuous_inv))
  have hφ_bdd : ∃ M : ℝ, ∀ g : G, ‖φ g‖ ≤ M := by
    refine ⟨‖c₀‖⁻¹ * ‖u₀‖, fun g ↦ ?_⟩
    dsimp only [φ]
    rw [norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg c₀))
    calc ‖χL (η g⁻¹)‖ ≤ ‖η g⁻¹‖ := norm_apply_le_of_isL1Character hχ (η g⁻¹)
      _ ≤ ‖Lp.leftTranslation μ 1 ℂ g⁻¹ u₀.1‖ := norm_l1BiInvariantProj_le μ K _
      _ = ‖u₀‖ := (Lp.leftTranslation μ 1 ℂ g⁻¹).norm_map u₀.1
  have hφ_bi : TauCeti.IsBiInvariant K φ := by
    rw [TauCeti.isBiInvariant_iff]
    intro g k₁ k₂
    dsimp only [φ]
    congr 1
    congr 1
    have hinv : ((k₁ : G) * g * (k₂ : G))⁻¹ = (k₂ : G)⁻¹ * (g⁻¹ * (k₁ : G)⁻¹) := by group
    dsimp only [η]
    have hmul1 : Lp.leftTranslation μ 1 ℂ ((k₂ : G)⁻¹ * (g⁻¹ * (k₁ : G)⁻¹)) u₀.1 =
        Lp.leftTranslation μ 1 ℂ (k₂ : G)⁻¹
          (Lp.leftTranslation μ 1 ℂ g⁻¹ (Lp.leftTranslation μ 1 ℂ (k₁ : G)⁻¹ u₀.1)) := by
      have h1 := congrArg (fun T : Lp ℂ 1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ ↦ T u₀.1)
        (map_mul (Lp.leftTranslation μ 1 ℂ) (k₂ : G)⁻¹ (g⁻¹ * (k₁ : G)⁻¹))
      have h2 := congrArg (fun T : Lp ℂ 1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ ↦ T u₀.1)
        (map_mul (Lp.leftTranslation μ 1 ℂ) g⁻¹ (k₁ : G)⁻¹)
      exact h1.trans (congrArg (Lp.leftTranslation μ 1 ℂ (k₂ : G)⁻¹) h2)
    have hk₁ : ((k₁⁻¹ : K) : G) = (k₁ : G)⁻¹ := K.coe_inv k₁
    rw [hinv, hmul1, ← hk₁, (u₀.2 k₁⁻¹).1]
    apply Subtype.ext
    rw [coe_l1BiInvariantProj, coe_l1BiInvariantProj]
    dsimp only [l1BiInvariantAvgFn]
    have hshift : ∀ a : K,
        (∫ k₂' : K, Lp.leftTranslation μ 1 ℂ (a : G)⁻¹
          (Lp.rightTranslation μ 1 ℂ (k₂' : G)
            (Lp.leftTranslation μ 1 ℂ (k₂ : G)⁻¹ (Lp.leftTranslation μ 1 ℂ g⁻¹ u₀.1)))
          ∂haarProb K) =
        ∫ k₂' : K, Lp.leftTranslation μ 1 ℂ ((k₂ * a : K) : G)⁻¹
          (Lp.rightTranslation μ 1 ℂ (k₂' : G) (Lp.leftTranslation μ 1 ℂ g⁻¹ u₀.1))
          ∂haarProb K := fun a ↦ by
      refine integral_congr_ae (.of_forall fun b ↦ ?_)
      dsimp only
      rw [← Lp.leftTranslation_rightTranslation]
      have hm : (a : G)⁻¹ * (k₂ : G)⁻¹ = ((k₂ * a : K) : G)⁻¹ := by simp [mul_inv_rev]
      have hc := (congrArg (fun T : Lp ℂ 1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ ↦
        T (Lp.rightTranslation μ 1 ℂ (b : G) (Lp.leftTranslation μ 1 ℂ g⁻¹ u₀.1)))
        (map_mul (Lp.leftTranslation μ 1 ℂ) (a : G)⁻¹ (k₂ : G)⁻¹)).symm
      exact hc.trans (by rw [hm])
    simp_rw [hshift]
    exact integral_mul_left_eq_self
      (fun a : K ↦ ∫ b : K, Lp.leftTranslation μ 1 ℂ (a : G)⁻¹
        (Lp.rightTranslation μ 1 ℂ (b : G) (Lp.leftTranslation μ 1 ℂ g⁻¹ u₀.1)) ∂haarProb K) k₂
  have h_rep : ∀ f : L1BiInvariant μ K, χ f = sphericalTransform μ f.1 φ := fun f ↦ by
    have hconv_eq : l1Conv μ f u₀ = ∫ y, (f.1 : G → ℂ) y • η y ∂μ := by
      have hint_L1 : Integrable (fun y ↦ (f.1 : G → ℂ) y •
          Lp.leftTranslation μ 1 ℂ y u₀.1) μ :=
        Lp.integrable_smul_leftTranslation ENNReal.one_ne_top (L1.integrable_coeFn f.1) u₀.1
      have hproj_comm := ((l1BiInvariantProj μ K).integral_comp_comm hint_L1).symm
      have hlhs : l1BiInvariantProj μ K (l1Conv μ f u₀).1 = l1Conv μ f u₀ :=
        l1BiInvariantProj_eq_self μ K (l1Conv μ f u₀)
      rw [← hlhs, coe_l1Conv, Lp.convolutionL_apply, hproj_comm]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [η]
    have hint_η : Integrable (fun y ↦ (f.1 : G → ℂ) y • η y) μ := by
      have hint_L1 : Integrable (fun y ↦ (f.1 : G → ℂ) y •
          Lp.leftTranslation μ 1 ℂ y u₀.1) μ :=
        Lp.integrable_smul_leftTranslation ENNReal.one_ne_top (L1.integrable_coeFn f.1) u₀.1
      simpa [η] using (l1BiInvariantProj μ K).integrable_comp hint_L1
    have hχ_prod : χ f * c₀ = ∫ y, (f.1 : G → ℂ) y * χL (η y) ∂μ := by
      calc χ f * c₀ = χ (l1Conv μ f u₀) := (hχ.2 f u₀).symm
        _ = χL (∫ y, (f.1 : G → ℂ) y • η y ∂μ) := by rw [← hχL_apply, hconv_eq]
        _ = ∫ y, χL ((f.1 : G → ℂ) y • η y) ∂μ := (χL.integral_comp_comm hint_η).symm
        _ = ∫ y, (f.1 : G → ℂ) y * χL (η y) ∂μ := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            simp
    have hmul_c₀ : (∫ y, (f.1 : G → ℂ) y * φ y⁻¹ ∂μ) * c₀ =
        ∫ y, (f.1 : G → ℂ) y * χL (η y) ∂μ := by
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [φ]
      rw [inv_inv]
      calc (f.1 : G → ℂ) y * (c₀⁻¹ * χL (η y)) * c₀
          = (f.1 : G → ℂ) y * (c₀⁻¹ * c₀) * χL (η y) := by ring
        _ = (f.1 : G → ℂ) y * χL (η y) := by rw [inv_mul_cancel₀ hc₀, mul_one]
    rw [sphericalTransform_apply]
    exact mul_right_cancel₀ hc₀ (hχ_prod.trans hmul_c₀.symm)
  have h_cc (f : C_c(G, ℂ)) (hf : TauCeti.IsBiInvariant K f) :
      sphericalTransform μ f φ = χ (ccBiInvToL1 μ K f hf) := by
    rw [h_rep (ccBiInvToL1 μ K f hf), sphericalTransform_apply, sphericalTransform_apply]
    refine integral_congr_ae ?_
    filter_upwards
      [(f.continuous.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport).coeFn_toL1]
      with x hx
    exact congrArg (· * φ x⁻¹) hx.symm
  refine ⟨φ, ?_, hφ_bdd, h_rep⟩
  rw [isSphericalFunction_iff]
  refine ⟨hφ_cont, hφ_bi, ⟨f₀, hf₀_bi, by rw [h_cc f₀ hf₀_bi]; exact hf₀_ne⟩,
    fun f g hf hg ↦ ?_⟩
  have hfg : sphericalTransform μ (groupConv μ f g) φ =
      sphericalTransform μ (ccGroupConv μ f g) φ := rfl
  rw [hfg, h_cc (ccGroupConv μ f g) (isBiInvariant_groupConv μ hf hg),
    ← l1Conv_ccBiInvToL1 μ K f g hf hg, hχ.2, ← h_cc f hf, ← h_cc g hg]

/-- **Theorem 2 (`dijk_6_1_7`, `main.tex:220-226`, van Dijk Theorem 6.1.7)**: a linear functional
`χ : L¹(G)^K →ₗ[ℂ] ℂ` is a nontrivial character of `L¹(G)^K` if and only if there exists a bounded
spherical function `φ : G → ℂ` such that `χ(f) = ∫_G f(g) φ(g⁻¹) dμ(g)` for all `f ∈ L¹(G)^K`. -/
theorem dijk_6_1_7 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (K : Subgroup G) [CompactSpace K]
    (χ : L1BiInvariant μ K →ₗ[ℂ] ℂ) :
    IsL1Character μ K χ ↔
      ∃ φ : G → ℂ, IsSphericalFunction μ K φ ∧ (∃ M : ℝ, ∀ g : G, ‖φ g‖ ≤ M) ∧
        ∀ f : L1BiInvariant μ K, χ f = sphericalTransform μ f.1 φ := by
  constructor
  · exact dijk_6_1_7_exists_spherical μ K
  · rintro ⟨φ, hφ, hφ_bdd, hχ_eq⟩
    have hEq : χ =
        l1FunctionalOfBounded μ K φ ((isSphericalFunction_iff μ K).mp hφ).1 hφ_bdd := by
      ext f
      exact hχ_eq f
    rw [hEq]
    exact dijk_6_1_7_isL1Character μ K hφ hφ_bdd

end L1Characters

end Papers.arxiv_2511_13908
