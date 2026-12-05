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

public import Papers.arxiv_2511_13908.SphereTuran
public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.PeterWeyl

import PaperLib.Analysis.HarmonicAnalysis.IntegrallyPositiveDefinite
import PaperLib.RepresentationTheory.PositiveDefinite.Basic

/-!
# Compact Gelfand Pairs, Integral Positive Definiteness, and `L²` Convolution

This module develops the compact Gelfand pair and `L²` convolution foundations for **Section 5**
(`main.tex:726-783`) of Ramabulana (`arXiv:2511.13908`):

* `isGelfandPair_haarProb_iff_isCompactGelfandPair`,
  `isCompactGelfandPair_specialOrthogonal_sphereStabilizer`,
  `isGelfandPair_specialOrthogonal_sphereStabilizer`: equivalence of `IsGelfandPair (haarProb G) K`
  and `TauCeti.IsCompactGelfandPair G K`, Gelfand's involution criterion, and proof that
  `(SO(d + 1), sphereStabilizer d)` is a compact Gelfand pair for every `d : ℕ` (`main.tex:742`).
* `IsIntegrallyPDGroup`, `IsIntegrallyPDKernel`: integral positive definiteness of `L²` group
  functions and homogeneous kernels against continuous test functions.
* `continuous_and_fourierOp_groupConv_of_memLp_two`: continuity of `groupConv (haarProb G) u v` and
  Fourier operator multiplicativity `m.fourierOp (u * v) = (m.fourierOp v).comp (m.fourierOp u)` for
  all `u, v ∈ L²(haarProb G)`.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix.SpecialOrthogonalGroup
open MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped CompactlySupported ComplexOrder ENNReal InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2511_13908

/-! ### 1. Compact Gelfand Pairs and `(SO(d + 1), sphereStabilizer d)` (`main.tex:742`) -/

/-- On a compact group `G`, `IsGelfandPair (haarProb G) K` (commutativity on `C_c^K(G)`) is
equivalent to `TauCeti.IsCompactGelfandPair G K` (commutativity on `C(K \ G / K)`). -/
theorem isGelfandPair_haarProb_iff_isCompactGelfandPair {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) :
    IsGelfandPair (haarProb G) K ↔ TauCeti.IsCompactGelfandPair G K := by
  rw [isGelfandPair_iff, TauCeti.isCompactGelfandPair_iff]
  constructor
  · intro h f₁ f₂ hf₁ hf₂
    let F₁ : C_c(G, ℂ) := ⟨f₁, HasCompactSupport.of_compactSpace f₁⟩
    let F₂ : C_c(G, ℂ) := ⟨f₂, HasCompactSupport.of_compactSpace f₂⟩
    have hconv := congr_fun (h F₁ F₂ hf₁ hf₂)
    ext x
    rw [TauCeti.continuousConv_apply_eq_integral_inv_mul,
      TauCeti.continuousConv_apply_eq_integral_inv_mul]
    have hx := hconv x
    rw [groupConv_apply, groupConv_apply] at hx
    exact hx
  · intro h F₁ F₂ hF₁ hF₂
    have hconv := ContinuousMap.ext_iff.mp (h F₁.toContinuousMap F₂.toContinuousMap hF₁ hF₂)
    ext x
    have hx := hconv x
    rw [TauCeti.continuousConv_apply_eq_integral_inv_mul,
      TauCeti.continuousConv_apply_eq_integral_inv_mul] at hx
    rw [groupConv_apply, groupConv_apply]
    exact hx

/-- **Gelfand's involution criterion**: if every `g ∈ G` satisfies `k₁ * g * k₂ = g⁻¹` for some
`k₁, k₂ ∈ K`, then `(G, K)` is a compact Gelfand pair. -/
theorem isCompactGelfandPair_of_forall_exists_mul_eq_inv {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
    (hinv : ∀ g : G, ∃ k₁ ∈ K, ∃ k₂ ∈ K, k₁ * g * k₂ = g⁻¹) :
    TauCeti.IsCompactGelfandPair G K := by
  rw [TauCeti.isCompactGelfandPair_iff]
  have hbi_inv : ∀ {f : C(G, ℂ)}, TauCeti.IsBiInvariant K f → ∀ g : G, f g⁻¹ = f g :=
    fun {f} hf g ↦ by
      obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := hinv g
      rw [← heq]
      exact hf.apply g ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
  intro f₁ f₂ hf₁ hf₂
  have hconv_bi : TauCeti.IsBiInvariant K (TauCeti.continuousConv f₁ f₂) :=
    hf₁.continuousConv hf₂
  ext x
  calc TauCeti.continuousConv f₁ f₂ x
      = TauCeti.continuousConv f₁ f₂ x⁻¹ := (hbi_inv hconv_bi x).symm
    _ = ∫ y, f₁ (x⁻¹ * y⁻¹) * f₂ y ∂haarProb G :=
        TauCeti.continuousConv_apply_eq_integral_mul_inv f₁ f₂ x⁻¹
    _ = ∫ y, f₁ (y * x) * f₂ y ∂haarProb G :=
        integral_congr_ae (.of_forall fun y ↦ by
          dsimp only
          rw [show x⁻¹ * y⁻¹ = (y * x)⁻¹ by group, hbi_inv hf₁ (y * x)])
    _ = ∫ w, f₁ w * f₂ (w * x⁻¹) ∂haarProb G := by
        have hshift := integral_mul_right_eq_self (μ := haarProb G)
          (fun w ↦ f₁ w * f₂ (w * x⁻¹)) x
        simpa [mul_assoc] using hshift
    _ = ∫ w, f₂ (x * w⁻¹) * f₁ w ∂haarProb G :=
        integral_congr_ae (.of_forall fun w ↦ by
          dsimp only
          rw [show w * x⁻¹ = (x * w⁻¹)⁻¹ by group, hbi_inv hf₂ (x * w⁻¹), mul_comm])
    _ = TauCeti.continuousConv f₂ f₁ x :=
        (TauCeti.continuousConv_apply_eq_integral_mul_inv f₂ f₁ x).symm

/-- Every subgroup of a commutative compact group forms a compact Gelfand pair. -/
theorem isCompactGelfandPair_of_mul_comm {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (K : Subgroup G)
    (hcomm : ∀ a b : G, a * b = b * a) :
    TauCeti.IsCompactGelfandPair G K := by
  rw [TauCeti.isCompactGelfandPair_iff]
  intro f₁ f₂ _ _
  have hcl : TauCeti.IsClassFunction f₁ :=
    TauCeti.isClassFunction_iff_mul_comm.mpr fun x y ↦ by rw [hcomm]
  exact hcl.continuousConv_comm

private lemma mul_comm_specialOrthogonal_one
    (a b : Matrix.specialOrthogonalGroup (Fin 1) ℝ) : a * b = b * a := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

private lemma mul_comm_specialOrthogonal_two
    (a b : Matrix.specialOrthogonalGroup (Fin 2) ℝ) : a * b = b * a := by
  obtain ⟨α, rfl⟩ := so2Rotation_surjective a
  obtain ⟨β, rfl⟩ := so2Rotation_surjective b
  rw [← so2Rotation_add, add_comm, so2Rotation_add]

/-- **`(SO(d + 1), sphereStabilizer d)` is a compact Gelfand pair (`main.tex:742`)**. -/
theorem isCompactGelfandPair_specialOrthogonal_sphereStabilizer (d : ℕ) :
    TauCeti.IsCompactGelfandPair
      (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) (sphereStabilizer d) := by
  rcases d with _ | _ | d'
  · exact isCompactGelfandPair_of_mul_comm _ mul_comm_specialOrthogonal_one
  · exact isCompactGelfandPair_of_mul_comm _ mul_comm_specialOrthogonal_two
  · exact isCompactGelfandPair_of_forall_exists_mul_eq_inv
      (exists_sphereStabilizer_mul_eq_inv (by omega))

/-- **`(SO(d + 1), sphereStabilizer d)` satisfies `IsGelfandPair` (`main.tex:742`)**. -/
theorem isGelfandPair_specialOrthogonal_sphereStabilizer (d : ℕ) :
    IsGelfandPair (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
      (sphereStabilizer d) :=
  (isGelfandPair_haarProb_iff_isCompactGelfandPair (sphereStabilizer d)).mpr
    (isCompactGelfandPair_specialOrthogonal_sphereStabilizer d)

/-! ### 2. Integral Positive Definiteness and `L²` Convolution Properties -/

/-- Integral positive definiteness of a function `g : G → ℂ` on a group `(G, μ)`:
`0 ≤ ∫_G ∫_G \overline{φ(y)} φ(x) g(y⁻¹ x) dμ(x) dμ(y)` (real and nonnegative in `ComplexOrder`)
for every continuous test function `φ ∈ C(G, ℂ)`. -/
def IsIntegrallyPDGroup {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (g : G → ℂ) : Prop :=
  ∀ φ : C(G, ℂ), 0 ≤ ∫ y, ∫ x, star (φ y) * φ x * g (y⁻¹ * x) ∂μ ∂μ

/-- Unfolding characterization of `IsIntegrallyPDGroup`. -/
theorem isIntegrallyPDGroup_iff {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) {g : G → ℂ} :
    IsIntegrallyPDGroup μ g ↔
      ∀ φ : C(G, ℂ), 0 ≤ ∫ y, ∫ x, star (φ y) * φ x * g (y⁻¹ * x) ∂μ ∂μ := by rfl

/-- Integral positive definiteness of a kernel `Ψ : X → X → ℂ` on `(X, ν)`:
`0 ≤ ∫_X ∫_X \overline{φ(y)} φ(x) Ψ(y, x) dν(x) dν(y)` for all `φ ∈ C(X, ℂ)`. -/
def IsIntegrallyPDKernel {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) (Ψ : X → X → ℂ) : Prop :=
  ∀ φ : C(X, ℂ), 0 ≤ ∫ y, ∫ x, star (φ y) * φ x * Ψ y x ∂ν ∂ν

/-- Unfolding characterization of `IsIntegrallyPDKernel`. -/
theorem isIntegrallyPDKernel_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) {Ψ : X → X → ℂ} :
    IsIntegrallyPDKernel ν Ψ ↔
      ∀ φ : C(X, ℂ), 0 ≤ ∫ y, ∫ x, star (φ y) * φ x * Ψ y x ∂ν ∂ν := by rfl

/-- Coercion from `ℝ` to `ℂ` preserves `MemLp _ 2 μ`. -/
theorem memLp_ofReal_two {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : MemLp g 2 μ) : MemLp (fun x ↦ (g x : ℂ)) 2 μ :=
  (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp_memLp' hg

section L2Convolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Every `φ : C(G, ℂ)` on a compact group belongs to `L²(haarProb G)`. -/
theorem memLp_two_continuousMap (φ : C(G, ℂ)) : MemLp φ 2 (haarProb G) :=
  MemLp.ae_eq (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) φ)
    (Lp.memLp (ContinuousMap.toLp 2 (haarProb G) ℂ φ))

/-- The map `y ↦ y⁻¹ * x` preserves normalized Haar measure `haarProb G`. -/
theorem measurePreserving_inv_mul_haarProb (x : G) :
    MeasurePreserving (fun y : G ↦ y⁻¹ * x) (haarProb G) (haarProb G) := by
  have heq : (fun y : G ↦ y⁻¹ * x) = Inv.inv ∘ (x⁻¹ * ·) := funext fun y ↦ by
    dsimp only [Function.comp_apply]; group
  rw [heq]
  exact (measurePreserving_inv (haarProb G)).comp (measurePreserving_mul_left (haarProb G) x⁻¹)

/-- Pointwise conjugation preserves membership in `L²(haarProb G)`. -/
theorem memLp_conj_two {u : G → ℂ} (hu : MemLp u 2 (haarProb G)) :
    MemLp (fun y ↦ star (u y)) 2 (haarProb G) :=
  hu.congr_norm (continuous_star.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (.of_forall fun y ↦ (norm_star (u y)).symm)

private lemma groupConv_eq_inner_l2 {u v : G → ℂ}
    (hu : MemLp u 2 (haarProb G)) (hv : MemLp v 2 (haarProb G)) (x : G) :
    groupConv (haarProb G) u v x =
      ⟪(memLp_conj_two hu).toLp (fun y ↦ star (u y)),
        Lp.compMeasurePreserving (fun y ↦ y⁻¹ * x) (measurePreserving_inv_mul_haarProb x)
          (hv.toLp v)⟫_ℂ := by
  rw [groupConv_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_conj_two hu).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving (hv.toLp v) (measurePreserving_inv_mul_haarProb x),
    (measurePreserving_inv_mul_haarProb x).quasiMeasurePreserving.ae hv.coeFn_toLp]
    with y hy_u hy_comp hy_v
  rw [RCLike.inner_apply, hy_u, hy_comp]
  dsimp only [Function.comp_apply] at hy_v ⊢
  rw [hy_v, ← Complex.star_def, star_star, mul_comm]

/-- For `u, v ∈ L²(haarProb G)` and `x ∈ G`, the convolution integrand `y ↦ u y * v (y⁻¹ * x)` is
Haar integrable. -/
theorem integrable_mul_inv_mul_of_memLp_two {u v : G → ℂ}
    (hu : MemLp u 2 (haarProb G)) (hv : MemLp v 2 (haarProb G)) (x : G) :
    Integrable (fun y ↦ u y * v (y⁻¹ * x)) (haarProb G) := by
  let uL := (memLp_conj_two hu).toLp (fun y ↦ star (u y))
  let vL := Lp.compMeasurePreserving (fun y ↦ y⁻¹ * x) (measurePreserving_inv_mul_haarProb x)
    (hv.toLp v)
  have hint := L2.integrable_inner (𝕜 := ℂ) uL vL
  refine hint.congr ?_
  filter_upwards [(memLp_conj_two hu).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving (hv.toLp v) (measurePreserving_inv_mul_haarProb x),
    (measurePreserving_inv_mul_haarProb x).quasiMeasurePreserving.ae hv.coeFn_toLp]
    with y hy_u hy_comp hy_v
  rw [RCLike.inner_apply, hy_u, hy_comp]
  dsimp only [Function.comp_apply] at hy_v ⊢
  rw [hy_v, ← Complex.star_def, star_star, mul_comm]

/-- Cauchy-Schwarz uniform bound `‖(u * v)(x)‖ ≤ ‖u‖_{L²} ‖v‖_{L²}` on `haarProb G`. -/
theorem norm_groupConv_le_l2 {u v : G → ℂ}
    (hu : MemLp u 2 (haarProb G)) (hv : MemLp v 2 (haarProb G)) (x : G) :
    ‖groupConv (haarProb G) u v x‖ ≤ ‖hu.toLp u‖ * ‖hv.toLp v‖ := by
  rw [groupConv_eq_inner_l2 hu hv x]
  have hnorm_u : ‖(memLp_conj_two hu).toLp (fun y ↦ star (u y))‖ = ‖hu.toLp u‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_congr_norm_ae (continuous_star.comp_aestronglyMeasurable hu.aestronglyMeasurable)
        hu.aestronglyMeasurable (.of_forall fun y ↦ norm_star (u y))]
  have hnorm_v :
      ‖Lp.compMeasurePreserving (fun y ↦ y⁻¹ * x) (measurePreserving_inv_mul_haarProb x)
          (hv.toLp v)‖ = ‖hv.toLp v‖ :=
    Lp.norm_compMeasurePreserving (hv.toLp v) (measurePreserving_inv_mul_haarProb x)
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hnorm_u, hnorm_v])

/-- Bilinear `L²`-difference bound for `groupConv` on `haarProb G`. -/
theorem norm_groupConv_sub_le_l2 {u₁ u₂ v₁ v₂ : G → ℂ}
    (hu₁ : MemLp u₁ 2 (haarProb G)) (hu₂ : MemLp u₂ 2 (haarProb G))
    (hv₁ : MemLp v₁ 2 (haarProb G)) (hv₂ : MemLp v₂ 2 (haarProb G)) (x : G) :
    ‖groupConv (haarProb G) u₁ v₁ x - groupConv (haarProb G) u₂ v₂ x‖ ≤
      ‖(hu₁.sub hu₂).toLp (u₁ - u₂)‖ * ‖hv₁.toLp v₁‖ +
        ‖hu₂.toLp u₂‖ * ‖(hv₁.sub hv₂).toLp (v₁ - v₂)‖ := by
  have hdecomp : groupConv (haarProb G) u₁ v₁ x - groupConv (haarProb G) u₂ v₂ x =
      groupConv (haarProb G) (u₁ - u₂) v₁ x + groupConv (haarProb G) u₂ (v₁ - v₂) x := by
    simp only [groupConv_apply]
    rw [← integral_sub (integrable_mul_inv_mul_of_memLp_two hu₁ hv₁ x)
        (integrable_mul_inv_mul_of_memLp_two hu₂ hv₂ x),
      ← integral_add (integrable_mul_inv_mul_of_memLp_two (hu₁.sub hu₂) hv₁ x)
        (integrable_mul_inv_mul_of_memLp_two hu₂ (hv₁.sub hv₂) x)]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp [Pi.sub_apply]; ring)
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_groupConv_le_l2 (hu₁.sub hu₂) hv₁ x)
    (norm_groupConv_le_l2 hu₂ (hv₁.sub hv₂) x))

/-- Pointwise invariance of `groupConv (haarProb G) u v x` under a.e. modifications of `u` and `v`.
-/
theorem groupConv_congr_ae {u₁ u₂ v₁ v₂ : G → ℂ}
    (hu : u₁ =ᵐ[haarProb G] u₂) (hv : v₁ =ᵐ[haarProb G] v₂) (x : G) :
    groupConv (haarProb G) u₁ v₁ x = groupConv (haarProb G) u₂ v₂ x := by
  rw [groupConv_apply, groupConv_apply]
  refine integral_congr_ae ?_
  filter_upwards [hu, (measurePreserving_inv_mul_haarProb x).quasiMeasurePreserving.ae hv]
    with y hyu hyv
  change v₁ (y⁻¹ * x) = v₂ (y⁻¹ * x) at hyv
  rw [hyu, hyv]

/-- On the probability space `(G, haarProb G)`, the `L¹` norm is bounded by the `L²` norm. -/
theorem integral_norm_le_norm_toLp_two {w : G → ℂ} (hw : MemLp w 2 (haarProb G)) :
    ∫ x : G, ‖w x‖ ∂haarProb G ≤ ‖hw.toLp w‖ := by
  have h1 : MemLp (fun _ : G ↦ (1 : ℂ)) 2 (haarProb G) := memLp_const (1 : ℂ)
  have hn_mem : MemLp (fun x : G ↦ (‖w x‖ : ℂ)) 2 (haarProb G) :=
    memLp_ofReal_two hw.norm
  have heq_int : ∫ x : G, ‖w x‖ ∂haarProb G =
      ‖groupConv (haarProb G) (fun x : G ↦ (‖w x‖ : ℂ)) (fun _ ↦ 1) 1‖ := by
    rw [groupConv_apply]
    simp only [mul_one]
    have hcomm := Complex.ofRealCLM.integral_comp_comm (hw.integrable one_le_two).norm
    change ∫ x : G, ‖w x‖ ∂haarProb G =
      ‖∫ x : G, Complex.ofRealCLM ‖w x‖ ∂haarProb G‖
    rw [hcomm, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hn_eq : ‖hn_mem.toLp (fun x : G ↦ (‖w x‖ : ℂ))‖ = ‖hw.toLp w‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_congr_norm_ae hn_mem.aestronglyMeasurable hw.aestronglyMeasurable
        (.of_forall fun x ↦ by simp)]
  have hsq1 : ‖h1.toLp (fun _ : G ↦ (1 : ℂ))‖ ^ 2 = 1 := by
    have hinner := inner_self_eq_norm_sq (𝕜 := ℂ) (h1.toLp (fun _ : G ↦ (1 : ℂ)))
    rw [L2.inner_def] at hinner
    have hae : ∀ᵐ x : G ∂haarProb G,
        ⟪h1.toLp (fun _ : G ↦ (1 : ℂ)) x, h1.toLp (fun _ : G ↦ (1 : ℂ)) x⟫_ℂ = 1 := by
      filter_upwards [h1.coeFn_toLp] with x hx
      rw [hx]; simp
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul] at hinner
    simpa using hinner.symm
  have h1_le : ‖h1.toLp (fun _ : G ↦ (1 : ℂ))‖ ≤ 1 := by
    nlinarith [norm_nonneg (h1.toLp (fun _ : G ↦ (1 : ℂ)))]
  calc ∫ x : G, ‖w x‖ ∂haarProb G
      ≤ ‖hn_mem.toLp _‖ * ‖h1.toLp _‖ := heq_int.trans_le (norm_groupConv_le_l2 hn_mem h1 1)
    _ ≤ ‖hn_mem.toLp _‖ * 1 := mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)
    _ = ‖hw.toLp w‖ := by rw [mul_one, hn_eq]

private lemma denseRange_toLp_two :
    DenseRange (ContinuousMap.toLp (E := ℂ) 2 (haarProb G) ℂ) := by
  let h := TauCeti.isIrrepSkeleton_model ℂ G
  let models := TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)
  have hsub : (Submodule.span ℂ (Set.range (peterWeylFamily models)) :
      Set (Lp ℂ 2 (haarProb G))) ⊆
      Set.range (ContinuousMap.toLp (E := ℂ) 2 (haarProb G) ℂ) := by
    change Submodule.span ℂ (Set.range (peterWeylFamily models)) ≤
      LinearMap.range (ContinuousMap.toLp (E := ℂ) 2 (haarProb G) ℂ).toLinearMap
    rw [Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    rw [peterWeylFamily_eq_toLp]
    exact ⟨_, rfl⟩
  have hdense : Dense (Submodule.span ℂ (Set.range (peterWeylFamily models)) :
      Set (Lp ℂ 2 (haarProb G))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr h.orthogonal_span_peterWeylFamily_eq_bot)
  exact hdense.mono hsub

/-- Convolution of any two `L²(haarProb G)` functions on a compact group is continuous everywhere
on `G`, and `fourierOp` sends `groupConv` to reversed operator composition. -/
theorem continuous_and_fourierOp_groupConv_of_memLp_two {u v : G → ℂ}
    (hu : MemLp u 2 (haarProb G)) (hv : MemLp v 2 (haarProb G)) :
    Continuous (groupConv (haarProb G) u v) ∧
      ∀ m : IrrepModel ℂ G,
        m.fourierOp (groupConv (haarProb G) u v) = (m.fourierOp v).comp (m.fourierOp u) := by
  have hex_u : ∀ n : ℕ, ∃ φ : C(G, ℂ),
      ‖hu.toLp u - ContinuousMap.toLp 2 (haarProb G) ℂ φ‖ < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    simpa [dist_eq_norm, norm_sub_rev] using
      Metric.mem_closure_iff.mp (denseRange_toLp_two (hu.toLp u)) (((n : ℝ) + 1)⁻¹) (by positivity)
  have hex_v : ∀ n : ℕ, ∃ ψ : C(G, ℂ),
      ‖hv.toLp v - ContinuousMap.toLp 2 (haarProb G) ℂ ψ‖ < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    simpa [dist_eq_norm, norm_sub_rev] using
      Metric.mem_closure_iff.mp (denseRange_toLp_two (hv.toLp v)) (((n : ℝ) + 1)⁻¹) (by positivity)
  choose φ hφ using hex_u
  choose ψ hψ using hex_v
  have hφ_mem (n : ℕ) : MemLp (φ n) 2 (haarProb G) := memLp_two_continuousMap (φ n)
  have hψ_mem (n : ℕ) : MemLp (ψ n) 2 (haarProb G) := memLp_two_continuousMap (ψ n)
  have htoLp_φ (n : ℕ) :
      (hφ_mem n).toLp (φ n) = ContinuousMap.toLp 2 (haarProb G) ℂ (φ n) := by
    apply Lp.ext
    exact (hφ_mem n).coeFn_toLp.trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) (φ n)).symm
  have htoLp_ψ (n : ℕ) :
      (hψ_mem n).toLp (ψ n) = ContinuousMap.toLp 2 (haarProb G) ℂ (ψ n) := by
    apply Lp.ext
    exact (hψ_mem n).coeFn_toLp.trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) (ψ n)).symm
  have hsub_u (n : ℕ) :
      ‖(hu.sub (hφ_mem n)).toLp (u - ⇑(φ n))‖ < ((n : ℝ) + 1)⁻¹ := by
    have heq : (hu.sub (hφ_mem n)).toLp (u - ⇑(φ n)) =
        hu.toLp u - ContinuousMap.toLp 2 (haarProb G) ℂ (φ n) := by
      rw [← htoLp_φ n]; exact MemLp.toLp_sub hu (hφ_mem n)
    rw [heq]; exact hφ n
  have hsub_v (n : ℕ) :
      ‖(hv.sub (hψ_mem n)).toLp (v - ⇑(ψ n))‖ < ((n : ℝ) + 1)⁻¹ := by
    have heq : (hv.sub (hψ_mem n)).toLp (v - ⇑(ψ n)) =
        hv.toLp v - ContinuousMap.toLp 2 (haarProb G) ℂ (ψ n) := by
      rw [← htoLp_ψ n]; exact MemLp.toLp_sub hv (hψ_mem n)
    rw [heq]; exact hψ n
  have hφ_bdd (n : ℕ) : ‖(hφ_mem n).toLp (φ n)‖ ≤ ‖hu.toLp u‖ + 1 := by
    rw [htoLp_φ n]
    have h1 : (((n : ℝ) + 1)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have htri : ‖ContinuousMap.toLp 2 (haarProb G) ℂ (φ n)‖ ≤
        ‖hu.toLp u‖ + ‖hu.toLp u - ContinuousMap.toLp 2 (haarProb G) ℂ (φ n)‖ := by
      simpa [sub_eq_add_neg, add_comm] using
        norm_sub_le (hu.toLp u) (hu.toLp u - ContinuousMap.toLp 2 (haarProb G) ℂ (φ n))
    linarith [hφ n]
  have hunif : TendstoUniformly (fun n : ℕ ↦ TauCeti.continuousConv (φ n) (ψ n))
      (groupConv (haarProb G) u v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht0 : Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1)⁻¹ * ‖hv.toLp v‖ + (‖hu.toLp u‖ + 1) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hi : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
      simpa using (hi.mul_const ‖hv.toLp v‖).add (hi.const_mul (‖hu.toLp u‖ + 1))
    filter_upwards [(tendsto_order.mp ht0).2 ε hε] with n hn x
    rw [dist_eq_norm]
    have hcc : TauCeti.continuousConv (φ n) (ψ n) x = groupConv (haarProb G) (φ n) (ψ n) x :=
      (TauCeti.continuousConv_apply_eq_integral_inv_mul (φ n) (ψ n) x).trans
        (groupConv_apply (haarProb G) (φ n) (ψ n) x).symm
    rw [hcc]
    have hle := norm_groupConv_sub_le_l2 hu (hφ_mem n) hv (hψ_mem n) x
    have hstep1 : ‖(hu.sub (hφ_mem n)).toLp (u - ⇑(φ n))‖ * ‖hv.toLp v‖ ≤
        ((n : ℝ) + 1)⁻¹ * ‖hv.toLp v‖ :=
      mul_le_mul_of_nonneg_right (hsub_u n).le (norm_nonneg _)
    have hstep2 : ‖(hφ_mem n).toLp (φ n)‖ * ‖(hv.sub (hψ_mem n)).toLp (v - ⇑(ψ n))‖ ≤
        (‖hu.toLp u‖ + 1) * ((n : ℝ) + 1)⁻¹ :=
      mul_le_mul (hφ_bdd n) (hsub_v n).le (norm_nonneg _) (by positivity)
    linarith
  have hcont : Continuous (groupConv (haarProb G) u v) :=
    hunif.continuous (.of_forall fun n ↦ (TauCeti.continuousConv (φ n) (ψ n)).continuous)
  refine ⟨hcont, fun m ↦ ?_⟩
  have hfour_lim : ∀ {w : G → ℂ} (hw : MemLp w 2 (haarProb G)) (ξ : ℕ → C(G, ℂ)),
      (∀ n, ‖hw.toLp w - ContinuousMap.toLp 2 (haarProb G) ℂ (ξ n)‖ < ((n : ℝ) + 1)⁻¹) →
      Tendsto (fun n : ℕ ↦ m.fourierOp (ξ n)) atTop (𝓝 (m.fourierOp w)) := by
    intro w hw ξ hξ
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hi : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
    filter_upwards [(tendsto_order.mp hi).2 ε hε] with n hn
    rw [dist_eq_norm, ← m.fourierOp_sub (integrable_continuousMap G (ξ n))
      (hw.integrable one_le_two), IrrepModel.fourierOp_def]
    have hm : MemLp (ξ n) 2 (haarProb G) := memLp_two_continuousMap (ξ n)
    have hdiff_mem : MemLp (fun x ↦ ξ n x - w x) 2 (haarProb G) := hm.sub hw
    have hsub_lp : hdiff_mem.toLp (fun x ↦ ξ n x - w x) =
        ContinuousMap.toLp 2 (haarProb G) ℂ (ξ n) - hw.toLp w := by
      apply Lp.ext
      filter_upwards [hdiff_mem.coeFn_toLp,
        Lp.coeFn_sub (ContinuousMap.toLp 2 (haarProb G) ℂ (ξ n)) (hw.toLp w),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) (ξ n),
        hw.coeFn_toLp] with x h1x h2x h3x h4x
      rw [h1x, h2x, Pi.sub_apply, h3x, h4x]
    calc ‖∫ x, (ξ n x - w x) • (m.rep x).adjoint ∂haarProb G‖
        ≤ ∫ x, ‖ξ n x - w x‖ ∂haarProb G :=
          norm_integral_le_of_norm_le (hdiff_mem.integrable one_le_two).norm
            (.of_forall fun x ↦ by
              rw [norm_smul, m.isUnitary.adjoint_eq_inv]
              exact mul_le_of_le_one_right (norm_nonneg _) (m.isUnitary.norm_le_one x⁻¹))
      _ ≤ ‖hdiff_mem.toLp (fun x ↦ ξ n x - w x)‖ := integral_norm_le_norm_toLp_two hdiff_mem
      _ = ‖hw.toLp w - ContinuousMap.toLp 2 (haarProb G) ℂ (ξ n)‖ := by
          rw [hsub_lp, norm_sub_rev]
      _ < ε := (hξ n).trans hn
  have hlim_lhs : Tendsto (fun n : ℕ ↦ m.fourierOp (TauCeti.continuousConv (φ n) (ψ n)))
      atTop (𝓝 (m.fourierOp (groupConv (haarProb G) u v))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.mp hunif) (ε / 2) (half_pos hε)] with n hn
    rw [dist_eq_norm, ← m.fourierOp_sub
      (integrable_continuousMap G (TauCeti.continuousConv (φ n) (ψ n)))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      IrrepModel.fourierOp_def]
    calc ‖∫ x, (TauCeti.continuousConv (φ n) (ψ n) x - groupConv (haarProb G) u v x) •
            (m.rep x).adjoint ∂haarProb G‖
        ≤ ∫ _ : G, (ε / 2) ∂haarProb G :=
          norm_integral_le_of_norm_le (integrable_const (ε / 2)) (.of_forall fun x ↦ by
            rw [norm_smul, m.isUnitary.adjoint_eq_inv]
            have hx : ‖TauCeti.continuousConv (φ n) (ψ n) x - groupConv (haarProb G) u v x‖ <
                ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hn x
            exact (mul_le_of_le_one_right (norm_nonneg _) (m.isUnitary.norm_le_one x⁻¹)).trans
              hx.le)
      _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
      _ < ε := half_lt_self hε
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (m.fourierOp (ψ n)).comp (m.fourierOp (φ n)))
      atTop (𝓝 ((m.fourierOp v).comp (m.fourierOp u))) :=
    ((continuous_fst.clm_comp continuous_snd).tendsto _).comp
      ((hfour_lim hv ψ hψ).prodMk_nhds (hfour_lim hu φ hφ))
  have heq_n (n : ℕ) : m.fourierOp (TauCeti.continuousConv (φ n) (ψ n)) =
      (m.fourierOp (ψ n)).comp (m.fourierOp (φ n)) :=
    m.fourierOp_continuousConv (φ n) (ψ n)
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (heq_n n).symm)

end L2Convolution

end Papers.arxiv_2511_13908
