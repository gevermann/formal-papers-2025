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

public import PaperLib.MeasureTheory.Group.QuotientCompactHaar
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import PaperLib.RepresentationTheory.Compact.GelfandPair
public import PaperLib.RepresentationTheory.PositiveDefinite.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.RepresentationTheory.PositiveDefinite.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Delsarte-Type Extremal Problems and Convolution Roots on Homogeneous Spaces

This module defines the paper's core spaces, operators, classes of positive definite functions and
kernels, Delsarte/Turán extremal constants, Gelfand-pair structures, and spherical Turán problem on
`𝕊^d` from Ramabulana's paper *"Delsarte-Type Extremal Problems and Convolution Roots on
Homogeneous Spaces"* (`arXiv:2511.13908`).

## Main definitions

* `posPartFun`, `negPartFun`: pointwise positive and negative parts `f_+` and `f_-`.
* `groupConv`, `groupConvReal`, `groupSharp`: convolution `f * g` and involution `f^#`.
* `IsBiInvariantSet`, `kAverage`: `K`-bi-invariant subsets and double `K`-averaging `f^K`.
* `IsRealPositiveDefinite`, `P_GK`, `P1_GK`, `P_GK_complex`: classes `P(G, K)` and `P_1(G, K)`.
* `IsPDKernel`, `IsGInvariantKernel`, `PG_quotComplex`, `PG_quot`, `P1_quot`, `P1G_quot`:
  positive definite and `G`-invariant kernels on `G ⧸ K`.
* `kernelSupportAt`, `kernelSupport`: `supp_g Φ` and `supp Φ := supp_e Φ`.
* `quotMeasure`, `kernelConv`: invariant quotient measure `μ.map QuotientGroup.mk` and kernel
  convolution `Φ₁ * Φ₂`.
* `kernelOfBiInvariant`, `biInvariantOfKernel`: the correspondence maps `J` and `J⁻¹`.
* `IsGelfandPair`, `IsSphericalFunction`, `sphericalTransform`: Gelfand pairs and spherical
  functions.
* `F_quot`, `C_quot`, `F_quot_turan`, `T_quot`, `F_GK`, `C_GK`, `F_GK_turan`, `T_GK`: Delsarte
  and Turán admissible classes and extremal constants on `G ⧸ K` and `G`.
* `UnitSphere`, `greatCircleDist`, `IsIsotropicKernel`, `PsiSphere`, `PsiSphereCap`,
  `TuranSphere`, `sphereConv`: the spherical Turán problem and spherical convolution on `𝕊^d`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped CompactlySupported ComplexOrder ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2511_13908

/-! ### 1. Positive and Negative Parts -/

/-- Pointwise positive part `f_+(x) = max(f(x), 0)` of a real-valued function. -/
def posPartFun {α : Type*} (f : α → ℝ) (x : α) : ℝ := max (f x) 0

/-- Pointwise negative part `f_-(x) = max(-f(x), 0)` of a real-valued function. -/
def negPartFun {α : Type*} (f : α → ℝ) (x : α) : ℝ := max (-f x) 0

@[simp]
theorem posPartFun_apply {α : Type*} (f : α → ℝ) (x : α) :
    posPartFun f x = max (f x) 0 := by rfl

@[simp]
theorem negPartFun_apply {α : Type*} (f : α → ℝ) (x : α) :
    negPartFun f x = max (-f x) 0 := by rfl

theorem posPartFun_nonneg {α : Type*} (f : α → ℝ) (x : α) : 0 ≤ posPartFun f x :=
  le_max_right _ _

theorem negPartFun_nonneg {α : Type*} (f : α → ℝ) (x : α) : 0 ≤ negPartFun f x :=
  le_max_right _ _

theorem posPartFun_sub_negPartFun {α : Type*} (f : α → ℝ) (x : α) :
    posPartFun f x - negPartFun f x = f x := by
  simp only [posPartFun_apply, negPartFun_apply]
  rcases le_total (f x) 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

theorem posPartFun_add_negPartFun {α : Type*} (f : α → ℝ) (x : α) :
    posPartFun f x + negPartFun f x = |f x| := by
  simp only [posPartFun_apply, negPartFun_apply]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]

theorem posPartFun_le_abs {α : Type*} (f : α → ℝ) (x : α) : posPartFun f x ≤ |f x| := by
  rw [← posPartFun_add_negPartFun]
  linarith [negPartFun_nonneg f x]

theorem negPartFun_le_abs {α : Type*} (f : α → ℝ) (x : α) : negPartFun f x ≤ |f x| := by
  rw [← posPartFun_add_negPartFun]
  linarith [posPartFun_nonneg f x]

theorem continuous_posPartFun {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) :
    Continuous (posPartFun f) :=
  hf.max continuous_const

theorem continuous_negPartFun {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) :
    Continuous (negPartFun f) :=
  hf.neg.max continuous_const

/-! ### 2. Group Convolution, Involution, `K`-Bi-Invariance, and `K`-Averaging -/

/-- Complex-valued convolution `(f * g)(x) = ∫_G f(y) g(y⁻¹ x) dμ(y)` on a group `G`. -/
def groupConv {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (f g : G → ℂ) (x : G) : ℂ :=
  ∫ y, f y * g (y⁻¹ * x) ∂μ

@[simp]
theorem groupConv_apply {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (f g : G → ℂ) (x : G) :
    groupConv μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := by rfl

/-- Real-valued convolution `(f * g)(x) = ∫_G f(y) g(y⁻¹ x) dμ(y)` on a group `G`. -/
def groupConvReal {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (f g : G → ℝ) (x : G) : ℝ :=
  ∫ y, f y * g (y⁻¹ * x) ∂μ

@[simp]
theorem groupConvReal_apply {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (f g : G → ℝ) (x : G) :
    groupConvReal μ f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := by rfl

/-- The involution `f^#(x) = star (f x⁻¹)` used in autocorrelation (Proposition 1). -/
def groupSharp {G : Type*} [Group G] (f : G → ℂ) (x : G) : ℂ :=
  star (f x⁻¹)

@[simp]
theorem groupSharp_apply {G : Type*} [Group G] (f : G → ℂ) (x : G) :
    groupSharp f x = star (f x⁻¹) := by rfl

/-- A subset `U ⊆ G` is `K`-bi-invariant if `k₁ * g * k₂ ∈ U` whenever `g ∈ U` and `k₁, k₂ ∈ K`. -/
def IsBiInvariantSet {G : Type*} [Group G] (K : Subgroup G) (U : Set G) : Prop :=
  ∀ g ∈ U, ∀ k₁ k₂ : K, (k₁ : G) * g * (k₂ : G) ∈ U

theorem isBiInvariantSet_def {G : Type*} [Group G] (K : Subgroup G) (U : Set G) :
    IsBiInvariantSet K U = (∀ g ∈ U, ∀ k₁ k₂ : K, (k₁ : G) * g * (k₂ : G) ∈ U) := by rfl

theorem isBiInvariantSet_iff_mem_iff {G : Type*} [Group G] {K : Subgroup G} {U : Set G} :
    IsBiInvariantSet K U ↔ ∀ (g : G) (k₁ k₂ : K), (k₁ : G) * g * (k₂ : G) ∈ U ↔ g ∈ U := by
  constructor
  · intro hU g k₁ k₂
    refine ⟨fun h ↦ ?_, fun hg ↦ hU g hg k₁ k₂⟩
    have h' := hU _ h k₁⁻¹ k₂⁻¹
    simpa [mul_assoc] using h'
  · intro h g hg k₁ k₂
    exact (h g k₁ k₂).mpr hg

theorem isBiInvariantSet_iff_mul {G : Type*} [Group G] {K : Subgroup G} {U : Set G} :
    IsBiInvariantSet K U ↔ (K : Set G) * U * (K : Set G) = U := by
  constructor
  · intro hU
    ext x
    constructor
    · rintro ⟨_, ⟨k₁, hk₁, g, hg, rfl⟩, k₂, hk₂, rfl⟩
      exact hU g hg ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    · intro hx
      exact ⟨1 * x, ⟨1, K.one_mem, x, hx, rfl⟩, 1, K.one_mem, by simp⟩
  · intro hmul g hg k₁ k₂
    rw [← hmul]
    exact ⟨(k₁ : G) * g, ⟨k₁, k₁.2, g, hg, rfl⟩, k₂, k₂.2, rfl⟩

theorem isBiInvariantSet_iff_indicator {G : Type*} [Group G] {K : Subgroup G} {U : Set G} :
    IsBiInvariantSet K U ↔
      TauCeti.IsBiInvariant K (U.indicator (fun _ : G ↦ (1 : ℝ))) := by
  rw [isBiInvariantSet_iff_mem_iff, TauCeti.isBiInvariant_iff]
  refine ⟨fun h g k₁ k₂ ↦ ?_, fun h g k₁ k₂ ↦ ?_⟩
  · by_cases hg : g ∈ U
    · simp [Set.indicator_of_mem hg, Set.indicator_of_mem ((h g k₁ k₂).mpr hg)]
    · simp [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt (h g k₁ k₂).mp hg)]
  · have heq := h g k₁ k₂
    constructor
    · intro hmem
      by_contra hg
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hg] at heq
      norm_num at heq
    · intro hg
      by_contra hmem
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hg] at heq
      norm_num at heq

/-- Double `K`-averaging projection `f^K(g) = ∫_K ∫_K f(k₁ g k₂) dλ_K(k₁) dλ_K(k₂)`. -/
def kAverage {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Subgroup G) [CompactSpace K] (f : G → E) (g : G) : E :=
  ∫ k₁ : K, ∫ k₂ : K, f ((k₁ : G) * g * (k₂ : G)) ∂haarProb K ∂haarProb K

@[simp]
theorem kAverage_apply {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Subgroup G) [CompactSpace K] (f : G → E) (g : G) :
    kAverage K f g =
      ∫ k₁ : K, ∫ k₂ : K, f ((k₁ : G) * g * (k₂ : G)) ∂haarProb K ∂haarProb K := by
  rfl

theorem isBiInvariant_kAverage {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Subgroup G) [CompactSpace K] (f : G → E) :
    TauCeti.IsBiInvariant K (kAverage K f) := by
  rw [TauCeti.isBiInvariant_iff]
  intro g k₁ k₂
  dsimp only [kAverage]
  have hinner : ∀ a : K,
      (∫ b : K, f ((a : G) * ((k₁ : G) * g * (k₂ : G)) * (b : G)) ∂haarProb K) =
        ∫ b : K, f (((a * k₁ : K) : G) * g * (b : G)) ∂haarProb K := fun a ↦ by
    have hshift :
        (fun b : K ↦ f ((a : G) * ((k₁ : G) * g * (k₂ : G)) * (b : G))) =
          fun b : K ↦ f (((a * k₁ : K) : G) * g * ((k₂ * b : K) : G)) := by
      ext b
      simp [mul_assoc]
    rw [hshift]
    exact integral_mul_left_eq_self (fun b : K ↦ f (((a * k₁ : K) : G) * g * (b : G))) k₂
  simp_rw [hinner]
  exact integral_mul_right_eq_self
    (fun a : K ↦ ∫ b : K, f ((a : G) * g * (b : G)) ∂haarProb K) k₁

theorem continuous_kAverage {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Subgroup G) [CompactSpace K] {f : G → E} (hf : Continuous f) :
    Continuous (kAverage K f) := by
  have hinner_cont :
      Continuous fun p : G × K ↦ ∫ k₂ : K, f ((p.2 : G) * p.1 * (k₂ : G)) ∂haarProb K := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (μ := haarProb K) isCompact_univ
      (hf.comp (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_fst.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))).continuousOn
      fun _ _ _ hx ↦ (hx (mem_univ _)).elim
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (μ := haarProb K) isCompact_univ
    hinner_cont.continuousOn fun _ _ _ hx ↦ (hx (mem_univ _)).elim

theorem hasCompactSupport_kAverage {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Subgroup G) [CompactSpace K]
    {f : G → E} (hfc : HasCompactSupport f) :
    HasCompactSupport (kAverage K f) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  refine HasCompactSupport.of_support_subset_isCompact ((hK.mul hfc).mul hK) fun g hg ↦ ?_
  by_contra hg_not
  apply hg
  dsimp only [kAverage]
  refine integral_eq_zero_of_ae (.of_forall fun k₁ ↦ ?_)
  refine integral_eq_zero_of_ae (.of_forall fun k₂ ↦ ?_)
  have hnot : (k₁ : G) * g * (k₂ : G) ∉ tsupport f := fun hmem ↦ by
    apply hg_not
    refine ⟨(k₁⁻¹ : G) * ((k₁ : G) * g * (k₂ : G)),
      ⟨(k₁⁻¹ : G), K.inv_mem k₁.2, (k₁ : G) * g * (k₂ : G), hmem, rfl⟩,
      (k₂⁻¹ : G), K.inv_mem k₂.2, ?_⟩
    group
  exact image_eq_zero_of_notMem_tsupport hnot

/-! ### 3. Positive Definite Functions and Kernels -/

/-- A real-valued function `f : G → ℝ` is positive definite if its coercion to `ℂ` is of positive
type (`Group.IsPositiveType`). -/
def IsRealPositiveDefinite {G : Type*} [Group G] (f : G → ℝ) : Prop :=
  Group.IsPositiveType (fun g : G ↦ (f g : ℂ))

theorem isRealPositiveDefinite_iff {G : Type*} [Group G] {f : G → ℝ} :
    IsRealPositiveDefinite f ↔ Group.IsPositiveType (fun g : G ↦ (f g : ℂ)) := by rfl

/-- `P(G, K)`: real-valued continuous positive definite `K`-bi-invariant functions on `G`. -/
def P_GK (G : Type*) [Group G] [TopologicalSpace G] (K : Subgroup G) : Set (G → ℝ) :=
  {f | Continuous f ∧ IsRealPositiveDefinite f ∧ TauCeti.IsBiInvariant K f}

/-- `P_1(G, K)`: functions `f ∈ P(G, K)` normalized by `f(1) = 1`. -/
def P1_GK (G : Type*) [Group G] [TopologicalSpace G] (K : Subgroup G) : Set (G → ℝ) :=
  {f ∈ P_GK G K | f 1 = 1}

/-- Complex-valued continuous positive definite `K`-bi-invariant functions on `G`. -/
def P_GK_complex (G : Type*) [Group G] [TopologicalSpace G] (K : Subgroup G) : Set (G → ℂ) :=
  {f | Continuous f ∧ Group.IsPositiveType f ∧ TauCeti.IsBiInvariant K f}

@[simp]
theorem mem_P_GK_iff {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G} {f : G → ℝ} :
    f ∈ P_GK G K ↔ Continuous f ∧ IsRealPositiveDefinite f ∧ TauCeti.IsBiInvariant K f := by rfl

@[simp]
theorem mem_P1_GK_iff {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G} {f : G → ℝ} :
    f ∈ P1_GK G K ↔ f ∈ P_GK G K ∧ f 1 = 1 := by rfl

@[simp]
theorem mem_P_GK_complex_iff {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
    {f : G → ℂ} :
    f ∈ P_GK_complex G K ↔ Continuous f ∧ Group.IsPositiveType f ∧ TauCeti.IsBiInvariant K f := by
  rfl

/-- Positive definiteness of a complex-valued kernel `Φ : X → X → ℂ`:
`∑_{i, j} Φ(x_i, x_j) a_i \overline{a_j} ≥ 0` for all finite families `x_i ∈ X`, `a_i ∈ ℂ`. -/
def IsPDKernel {X : Type*} (Φ : X → X → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℂ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, Φ (x i) (x j) * a i * star (a j)

theorem isPDKernel_iff {X : Type*} {Φ : X → X → ℂ} :
    IsPDKernel Φ ↔ ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℂ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, Φ (x i) (x j) * a i * star (a j) := by rfl

/-- Equivalence between `Group.IsPositiveType φ` and `IsPDKernel (fun x y ↦ φ (x⁻¹ * y))`. -/
theorem isPDKernel_inv_mul_iff_isPositiveType {G : Type*} [Group G] (φ : G → ℂ) :
    IsPDKernel (fun x y : G ↦ φ (x⁻¹ * y)) ↔ Group.IsPositiveType φ := by
  rw [isPDKernel_iff, Group.isPositiveType_iff]
  constructor
  · intro h n g c
    have h0 := h n g (fun i ↦ star (c i))
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ ((g j)⁻¹ * g i)) =
          ∑ i : Fin n, ∑ j : Fin n, φ ((g i)⁻¹ * g j) * star (c i) * star (star (c j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_star]
      ring
    rw [hsum]
    have h0' := Complex.nonneg_iff.mp h0
    exact ⟨h0'.2.symm, h0'.1⟩
  · intro h n x a
    have h0 := h n x (fun i ↦ star (a i))
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, φ ((x i)⁻¹ * x j) * a i * star (a j)) =
          ∑ i : Fin n, ∑ j : Fin n, star (a i) * star (star (a j)) * φ ((x j)⁻¹ * x i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_star]
      ring
    rw [hsum]
    exact Complex.nonneg_iff.mpr ⟨h0.2, h0.1.symm⟩

/-- A kernel `Φ : (G ⧸ K) → (G ⧸ K) → E` is `G`-invariant if `Φ(g • x, g • y) = Φ(x, y)`. -/
def IsGInvariantKernel {G E : Type*} [Group G] (K : Subgroup G) (Φ : (G ⧸ K) → (G ⧸ K) → E) :
    Prop :=
  ∀ (g : G) (x y : G ⧸ K), Φ (g • x) (g • y) = Φ x y

@[simp]
theorem isGInvariantKernel_iff {G E : Type*} [Group G] {K : Subgroup G}
    {Φ : (G ⧸ K) → (G ⧸ K) → E} :
    IsGInvariantKernel K Φ ↔ ∀ (g : G) (x y : G ⧸ K), Φ (g • x) (g • y) = Φ x y := by rfl

/-- Complex-valued continuous positive definite `G`-invariant kernels on `G ⧸ K`. -/
def PG_quotComplex (G : Type*) [Group G] [TopologicalSpace G] (K : Subgroup G) :
    Set ((G ⧸ K) → (G ⧸ K) → ℂ) :=
  {Φ | Continuous (Function.uncurry Φ) ∧ IsPDKernel Φ ∧ IsGInvariantKernel K Φ}

/-- Real-valued continuous positive definite `G`-invariant kernels on `G ⧸ K`. -/
def PG_quot (G : Type*) [Group G] [TopologicalSpace G] (K : Subgroup G) :
    Set ((G ⧸ K) → (G ⧸ K) → ℝ) :=
  {Φ | Continuous (Function.uncurry Φ) ∧
    IsPDKernel (fun p q ↦ (Φ p q : ℂ)) ∧ IsGInvariantKernel K Φ}

/-- `P_1(G / K)`: real-valued continuous positive definite kernels normalized on the diagonal. -/
def P1_quot (G : Type*) [Group G] [TopologicalSpace G] (K : Subgroup G) :
    Set ((G ⧸ K) → (G ⧸ K) → ℝ) :=
  {Φ | Continuous (Function.uncurry Φ) ∧
    IsPDKernel (fun p q ↦ (Φ p q : ℂ)) ∧ ∀ q : G ⧸ K, Φ q q = 1}

/-- `P_1^G(G / K)`: real-valued continuous positive definite `G`-invariant kernels with
`Φ(q, q) = 1` for all `q : G ⧸ K`. -/
def P1G_quot (G : Type*) [Group G] [TopologicalSpace G] (K : Subgroup G) :
    Set ((G ⧸ K) → (G ⧸ K) → ℝ) :=
  {Φ ∈ PG_quot G K | ∀ q : G ⧸ K, Φ q q = 1}

@[simp]
theorem mem_PG_quotComplex_iff {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
    {Φ : (G ⧸ K) → (G ⧸ K) → ℂ} :
    Φ ∈ PG_quotComplex G K ↔
      Continuous (Function.uncurry Φ) ∧ IsPDKernel Φ ∧ IsGInvariantKernel K Φ := by rfl

@[simp]
theorem mem_PG_quot_iff {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
    {Φ : (G ⧸ K) → (G ⧸ K) → ℝ} :
    Φ ∈ PG_quot G K ↔
      Continuous (Function.uncurry Φ) ∧
        IsPDKernel (fun p q ↦ (Φ p q : ℂ)) ∧ IsGInvariantKernel K Φ := by rfl

@[simp]
theorem mem_P1G_quot_iff {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
    {Φ : (G ⧸ K) → (G ⧸ K) → ℝ} :
    Φ ∈ P1G_quot G K ↔ Φ ∈ PG_quot G K ∧ ∀ q : G ⧸ K, Φ q q = 1 := by rfl

/-! ### 4. Kernel Supports, Quotient Measure, Kernel Convolution, and Correspondence `J` -/

/-- Support of a kernel `Φ` on `G ⧸ K` with respect to basepoint `g ∈ G`:
`supp_g Φ = closure {x ∈ G | Φ(gK, xK) ≠ 0}`. -/
def kernelSupportAt {G E : Type*} [Group G] [TopologicalSpace G] [Zero E]
    (K : Subgroup G) (Φ : (G ⧸ K) → (G ⧸ K) → E) (g : G) : Set G :=
  closure {x : G | Φ (QuotientGroup.mk g) (QuotientGroup.mk x) ≠ 0}

/-- Support of a `G`-invariant kernel `Φ` anchored at the identity coset `1K`:
`supp Φ := supp_1 Φ = closure {x ∈ G | Φ(1K, xK) ≠ 0}`. -/
def kernelSupport {G E : Type*} [Group G] [TopologicalSpace G] [Zero E]
    (K : Subgroup G) (Φ : (G ⧸ K) → (G ⧸ K) → E) : Set G :=
  kernelSupportAt K Φ 1

theorem kernelSupportAt_def {G E : Type*} [Group G] [TopologicalSpace G] [Zero E]
    (K : Subgroup G) (Φ : (G ⧸ K) → (G ⧸ K) → E) (g : G) :
    kernelSupportAt K Φ g =
      closure {x : G | Φ (QuotientGroup.mk g) (QuotientGroup.mk x) ≠ 0} := by
  rfl

theorem kernelSupport_def {G E : Type*} [Group G] [TopologicalSpace G] [Zero E]
    (K : Subgroup G) (Φ : (G ⧸ K) → (G ⧸ K) → E) :
    kernelSupport K Φ = kernelSupportAt K Φ 1 := by rfl

/-- The pushforward invariant measure `μ.map QuotientGroup.mk` on `G ⧸ K`. -/
def quotMeasure {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) [MeasurableSpace (G ⧸ K)] : Measure (G ⧸ K) :=
  μ.map (QuotientGroup.mk : G → G ⧸ K)

theorem quotMeasure_def {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) [MeasurableSpace (G ⧸ K)] :
    quotMeasure μ K = μ.map (QuotientGroup.mk : G → G ⧸ K) := by rfl

/-- Convolution `(Φ₁ * Φ₂)(xK, yK) = ∫_{G/K} Φ₁(xK, zK) Φ₂(zK, yK) dμ_{G/K}(zK)` of real kernels
on `G ⧸ K`. -/
def kernelConv {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) [MeasurableSpace (G ⧸ K)]
    (Φ₁ Φ₂ : (G ⧸ K) → (G ⧸ K) → ℝ) (p q : G ⧸ K) : ℝ :=
  ∫ z : G ⧸ K, Φ₁ p z * Φ₂ z q ∂(quotMeasure μ K)

@[simp]
theorem kernelConv_apply {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) [MeasurableSpace (G ⧸ K)]
    (Φ₁ Φ₂ : (G ⧸ K) → (G ⧸ K) → ℝ) (p q : G ⧸ K) :
    kernelConv μ K Φ₁ Φ₂ p q = ∫ z : G ⧸ K, Φ₁ p z * Φ₂ z q ∂(quotMeasure μ K) := by rfl

/-- The kernel `J(φ)(xK, yK) = φ(x⁻¹ y)` associated to a `K`-bi-invariant function `φ : G → E`. -/
def kernelOfBiInvariant {G E : Type*} [Group G] (K : Subgroup G)
    (φ : G → E) (hφ : TauCeti.IsBiInvariant K φ) : (G ⧸ K) → (G ⧸ K) → E :=
  fun p q ↦ Quotient.liftOn₂ p q (fun x y ↦ φ (x⁻¹ * y)) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    have hxm : x₁⁻¹ * x₂ ∈ K := QuotientGroup.leftRel_apply.mp hx
    have hym : y₁⁻¹ * y₂ ∈ K := QuotientGroup.leftRel_apply.mp hy
    let k₁ : K := ⟨x₁⁻¹ * x₂, hxm⟩
    let k₂ : K := ⟨y₁⁻¹ * y₂, hym⟩
    have hx₂ : x₂ = x₁ * (k₁ : G) := by simp [k₁]
    have hy₂ : y₂ = y₁ * (k₂ : G) := by simp [k₂]
    have heq : x₂⁻¹ * y₂ = ((k₁⁻¹ : K) : G) * (x₁⁻¹ * y₁) * (k₂ : G) := by
      rw [hx₂, hy₂]
      simp [mul_assoc]
    rw [heq, hφ.apply (x₁⁻¹ * y₁) k₁⁻¹ k₂]

@[simp]
theorem kernelOfBiInvariant_mk {G E : Type*} [Group G] (K : Subgroup G)
    (φ : G → E) (hφ : TauCeti.IsBiInvariant K φ) (x y : G) :
    kernelOfBiInvariant K φ hφ (QuotientGroup.mk x) (QuotientGroup.mk y) = φ (x⁻¹ * y) := by rfl

/-- The `K`-bi-invariant function `φ(g) = Φ(1K, gK)` associated to a kernel `Φ` on `G ⧸ K`. -/
def biInvariantOfKernel {G E : Type*} [Group G] (K : Subgroup G)
    (Φ : (G ⧸ K) → (G ⧸ K) → E) (g : G) : E :=
  Φ (QuotientGroup.mk 1) (QuotientGroup.mk g)

@[simp]
theorem biInvariantOfKernel_apply {G E : Type*} [Group G] (K : Subgroup G)
    (Φ : (G ⧸ K) → (G ⧸ K) → E) (g : G) :
    biInvariantOfKernel K Φ g = Φ (QuotientGroup.mk 1) (QuotientGroup.mk g) := by rfl

/-! ### 5. Gelfand Pairs and Spherical Functions -/

/-- A pair `(G, K)` is a Gelfand pair with respect to Haar measure `μ` if the convolution algebra
`C_c^K(G)` is commutative. -/
def IsGelfandPair {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) : Prop :=
  ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
    groupConv μ f g = groupConv μ g f

theorem isGelfandPair_iff {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) :
    IsGelfandPair μ K ↔
      ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
        groupConv μ f g = groupConv μ g f := by rfl

/-- Spherical Fourier transform `f̂(φ) = ∫_G f(g) φ(g⁻¹) dμ(g)`. -/
def sphericalTransform {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (f φ : G → ℂ) : ℂ :=
  ∫ g, f g * φ g⁻¹ ∂μ

@[simp]
theorem sphericalTransform_apply {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (f φ : G → ℂ) :
    sphericalTransform μ f φ = ∫ g, f g * φ g⁻¹ ∂μ := by rfl

/-- A continuous `K`-bi-invariant function `φ : G → ℂ` is a spherical function for `(G, K)` if
`f ↦ ∫_G f(g) φ(g⁻¹) dμ(g)` is a nontrivial multiplicative functional on `C_c^K(G)`. -/
def IsSphericalFunction {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) (φ : G → ℂ) : Prop :=
  Continuous φ ∧ TauCeti.IsBiInvariant K φ ∧
    (∃ f : C_c(G, ℂ), TauCeti.IsBiInvariant K f ∧ sphericalTransform μ f φ ≠ 0) ∧
    ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
      sphericalTransform μ (groupConv μ f g) φ =
        sphericalTransform μ f φ * sphericalTransform μ g φ

theorem isSphericalFunction_iff {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) {φ : G → ℂ} :
    IsSphericalFunction μ K φ ↔
      Continuous φ ∧ TauCeti.IsBiInvariant K φ ∧
        (∃ f : C_c(G, ℂ), TauCeti.IsBiInvariant K f ∧ sphericalTransform μ f φ ≠ 0) ∧
        ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
          sphericalTransform μ (groupConv μ f g) φ =
            sphericalTransform μ f φ * sphericalTransform μ g φ := by rfl

/-! ### 6. Delsarte and Turán Classes and Extremal Constants -/

/-- Admissible kernel class `𝓕_{G/K}(U, V)` for the Delsarte problem on `G ⧸ K`. -/
def F_quot {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) (U V : Set G) :
    Set ((G ⧸ K) → (G ⧸ K) → ℝ) :=
  {Φ ∈ P1G_quot G K |
    kernelSupport K (fun p q ↦ posPartFun (Φ p) q) ⊆ U ∧
    kernelSupport K (fun p q ↦ negPartFun (Φ p) q) ⊆ V}

@[simp]
theorem mem_F_quot_iff {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
    {U V : Set G} {Φ : (G ⧸ K) → (G ⧸ K) → ℝ} :
    Φ ∈ F_quot K U V ↔
      Φ ∈ P1G_quot G K ∧
        kernelSupport K (fun p q ↦ posPartFun (Φ p) q) ⊆ U ∧
        kernelSupport K (fun p q ↦ negPartFun (Φ p) q) ⊆ V := by rfl

/-- Delsarte extremal constant `𝒞_{G/K}(U, V)` on `G ⧸ K`. -/
def C_quot {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) [MeasurableSpace (G ⧸ K)] (U V : Set G) : ℝ :=
  sSup ((fun Φ ↦ ∫ y : G ⧸ K, Φ (QuotientGroup.mk 1) y ∂(quotMeasure μ K)) '' F_quot K U V)

theorem C_quot_def {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) [MeasurableSpace (G ⧸ K)] (U V : Set G) :
    C_quot μ K U V =
      sSup ((fun Φ ↦ ∫ y : G ⧸ K, Φ (QuotientGroup.mk 1) y ∂(quotMeasure μ K)) ''
        F_quot K U V) := by
  rfl

/-- Turán admissible kernel class `𝓕_{G/K}(U) := 𝓕_{G/K}(U, U)` on `G ⧸ K`. -/
def F_quot_turan {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) (U : Set G) :
    Set ((G ⧸ K) → (G ⧸ K) → ℝ) :=
  F_quot K U U

/-- Turán extremal constant `𝒯_{G/K}(U) := 𝒞_{G/K}(U, U)` on `G ⧸ K`. -/
def T_quot {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) [MeasurableSpace (G ⧸ K)] (U : Set G) : ℝ :=
  C_quot μ K U U

theorem T_quot_eq_C_quot {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) [MeasurableSpace (G ⧸ K)] (U : Set G) :
    T_quot μ K U = C_quot μ K U U := by rfl

/-- Admissible function class `𝓕_G^K(U, V)` for the Delsarte problem on `G`. -/
def F_GK {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) (U V : Set G) :
    Set (G → ℝ) :=
  {φ ∈ P1_GK G K | tsupport (posPartFun φ) ⊆ U ∧ tsupport (negPartFun φ) ⊆ V}

@[simp]
theorem mem_F_GK_iff {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
    {U V : Set G} {φ : G → ℝ} :
    φ ∈ F_GK K U V ↔
      φ ∈ P1_GK G K ∧ tsupport (posPartFun φ) ⊆ U ∧ tsupport (negPartFun φ) ⊆ V := by rfl

/-- Delsarte extremal constant `𝒞_G^K(U, V)` for `K`-bi-invariant functions on `G`. -/
def C_GK {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) (U V : Set G) : ℝ :=
  sSup ((fun φ ↦ ∫ g, φ g ∂μ) '' F_GK K U V)

theorem C_GK_def {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) (U V : Set G) :
    C_GK μ K U V = sSup ((fun φ ↦ ∫ g, φ g ∂μ) '' F_GK K U V) := by rfl

/-- Turán admissible function class `𝓕_G^K(U) := 𝓕_G^K(U, U)` on `G`. -/
def F_GK_turan {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) (U : Set G) :
    Set (G → ℝ) :=
  F_GK K U U

/-- Turán extremal constant `𝒯_G^K(U) := 𝒞_G^K(U, U)` on `G`. -/
def T_GK {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) (U : Set G) : ℝ :=
  C_GK μ K U U

theorem T_GK_eq_C_GK {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (K : Subgroup G) (U : Set G) :
    T_GK μ K U = C_GK μ K U U := by rfl

/-! ### 7. Spherical Turán Problem and Spherical Convolution on `𝕊^d` -/

/-- The unit sphere `𝕊^d ⊆ ℝ^{d+1}` as a canonical subtype of `EuclideanSpace ℝ (Fin (d + 1))`. -/
abbrev UnitSphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- Great-circle distance `θ(x, y) = arccos ⟨x, y⟩` on `𝕊^d`. -/
def greatCircleDist {d : ℕ} (x y : UnitSphere d) : ℝ :=
  Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ

theorem greatCircleDist_def {d : ℕ} (x y : UnitSphere d) :
    greatCircleDist x y =
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by rfl

/-- A kernel `f : 𝕊^d → 𝕊^d → E` is isotropic if it factors through `greatCircleDist`. -/
def IsIsotropicKernel {d : ℕ} {E : Type*} (f : UnitSphere d → UnitSphere d → E) : Prop :=
  ∃ ψ : ℝ → E, ∀ x y : UnitSphere d, f x y = ψ (greatCircleDist x y)

theorem isIsotropicKernel_iff {d : ℕ} {E : Type*} {f : UnitSphere d → UnitSphere d → E} :
    IsIsotropicKernel f ↔ ∃ ψ : ℝ → E, ∀ x y : UnitSphere d, f x y = ψ (greatCircleDist x y) := by
  rfl

/-- `Ψ^d`: continuous functions `ψ : [0, π] → ℝ` with `ψ(0) = 1` whose isotropic kernel
`(x, y) ↦ ψ(θ(x, y))` on `𝕊^d` is positive definite. -/
def PsiSphere (d : ℕ) : Set (ℝ → ℝ) :=
  {ψ | ContinuousOn ψ (Set.Icc 0 Real.pi) ∧ ψ 0 = 1 ∧
    IsPDKernel (fun x y : UnitSphere d ↦ (ψ (greatCircleDist x y) : ℂ))}

/-- `Ψ^d_c`: functions `ψ ∈ Ψ^d` vanishing on `[c, π]`. -/
def PsiSphereCap (d : ℕ) (c : ℝ) : Set (ℝ → ℝ) :=
  {ψ ∈ PsiSphere d | ∀ t ∈ Set.Icc c Real.pi, ψ t = 0}

@[simp]
theorem mem_PsiSphere_iff {d : ℕ} {ψ : ℝ → ℝ} :
    ψ ∈ PsiSphere d ↔
      ContinuousOn ψ (Set.Icc 0 Real.pi) ∧ ψ 0 = 1 ∧
        IsPDKernel (fun x y : UnitSphere d ↦ (ψ (greatCircleDist x y) : ℂ)) := by rfl

@[simp]
theorem mem_PsiSphereCap_iff {d : ℕ} {c : ℝ} {ψ : ℝ → ℝ} :
    ψ ∈ PsiSphereCap d c ↔ ψ ∈ PsiSphere d ∧ ∀ t ∈ Set.Icc c Real.pi, ψ t = 0 := by rfl

/-- Normalized surface measure on `𝕊^d`. -/
def sphereMeasure (d : ℕ) : Measure (UnitSphere d) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

theorem sphereMeasure_def (d : ℕ) :
    sphereMeasure d =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by rfl

/-- Spherical Turán constant `𝒯_{𝕊^d}(c)` anchored at `x ∈ 𝕊^d` with `sphereMeasure d`. -/
def TuranSphere (d : ℕ) (c : ℝ) (x : UnitSphere d) : ℝ :=
  sSup ((fun ψ ↦ ∫ y : UnitSphere d, ψ (greatCircleDist x y) ∂(sphereMeasure d)) ''
    PsiSphereCap d c)

theorem TuranSphere_def (d : ℕ) (c : ℝ) (x : UnitSphere d) :
    TuranSphere d c x =
      sSup ((fun ψ ↦ ∫ y : UnitSphere d, ψ (greatCircleDist x y) ∂(sphereMeasure d)) ''
        PsiSphereCap d c) := by rfl

/-- Spherical convolution `(Φ₁ * Φ₂)(x, y) = ∫_{𝕊^d} Φ₁(x, z) Φ₂(z, y) dσ(z)` on `𝕊^d`. -/
def sphereConv {d : ℕ} (Φ₁ Φ₂ : UnitSphere d → UnitSphere d → ℝ)
    (x y : UnitSphere d) : ℝ :=
  ∫ z : UnitSphere d, Φ₁ x z * Φ₂ z y ∂(sphereMeasure d)

@[simp]
theorem sphereConv_apply {d : ℕ} (Φ₁ Φ₂ : UnitSphere d → UnitSphere d → ℝ)
    (x y : UnitSphere d) :
    sphereConv Φ₁ Φ₂ x y = ∫ z : UnitSphere d, Φ₁ x z * Φ₂ z y ∂(sphereMeasure d) := by rfl

end Papers.arxiv_2511_13908
