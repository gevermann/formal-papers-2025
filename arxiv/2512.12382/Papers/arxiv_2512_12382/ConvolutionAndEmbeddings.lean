module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, Isiaka Aremua, "Spectral
   Barron spaces of vector-valued functions on compact groups", arXiv:2512.12382,
   https://arxiv.org/abs/2512.12382v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12382.SpectralBarronSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Prod

/-!
# Convolution and Continuous Embeddings for Spectral Barron Spaces

This module formalizes Subsection 3.2 (convolution of Banach-algebra-valued functions in
`L¹(G, A)` and `𝔅^s_γ(G, A)`) and Subsection 3.3 (continuous embeddings between spectral Barron
spaces, from spectral Sobolev spaces `H^s_γ(G, A)` into `𝔅^t_γ(G, A)`, and from `𝔅^s_γ(G, A)`
into `L^∞(G, A)`) of Yaogan Mensah and Isiaka Aremua, *Spectral Barron spaces of vector-valued
functions on compact groups* (`arXiv:2512.12382`).

## Main definitions

* `Papers.arxiv_2512_12382.convLp`: Bochner convolution `(f * g)(x) = ∫ y, f y * g (y⁻¹ * x)`
  on `L¹(G, A)` for a complex Banach algebra `A`.
* `Papers.arxiv_2512_12382.convSpectralBarron` and
  `Papers.arxiv_2512_12382.convLeftCLM`: left convolution by `f ∈ L¹(G, A)` as a bounded linear
  operator `𝔅^s_γ(G, A) →L[ℂ] 𝔅^s_γ(G, A)` when `sup_σ d_σ ≤ ρ`.
* `Papers.arxiv_2512_12382.SpectralBarronSpace.embeddingOfLe`: the contractive continuous
  inclusion `𝔅^t_γ(G, A) →L[ℂ] 𝔅^s_γ(G, A)` for `s ≤ t`.
* `Papers.arxiv_2512_12382.MemSobolevSpace` and `Papers.arxiv_2512_12382.SobolevSpace`:
  the vector-valued spectral Sobolev space `H^s_γ(G, A)` of `L²(G, A)` functions whose weighted
  Fourier coefficients lie in `𝒮_2(Ĝ, A)`.
* `Papers.arxiv_2512_12382.SobolevSpace.sobolevToSpectralBarronCLM`: continuous embedding
  `H^s_γ(G, A) →L[ℂ] 𝔅^t_γ(G, A)` when `κ₃ = ∑_σ d_σ^3 (1 + γ(σ)^2)^(t - s) < ∞`.
* `Papers.arxiv_2512_12382.SpectralBarronSpace.toLpTop` and
  `Papers.arxiv_2512_12382.SpectralBarronSpace.toLpTopCLM`: the contractive continuous
  embedding `𝔅^s_γ(G, A) →L[ℂ] L^∞(G, A)` for `s ≥ 0`.

## Main statements

* `Papers.arxiv_2512_12382.norm_convLp_le`: Young's inequality `‖f * g‖_{L¹} ≤ ‖f‖_{L¹} ‖g‖_{L¹}`.
* `Papers.arxiv_2512_12382.fourierCoeffBasis_convLp`: matrix multiplication of basis Fourier
  coefficients `(f * g)^_{ji}(σ) = ∑_k f̂_{jk}(σ) ĝ_{ki}(σ)`.
* `Papers.arxiv_2512_12382.norm_convSpectralBarron_le`: the convolution bound
  `‖f * g‖_{𝔅^s_γ} ≤ ρ ‖f‖_{L¹} ‖g‖_{𝔅^s_γ}`.
* `Papers.arxiv_2512_12382.SpectralBarronSpace.norm_embeddingOfLe_le`:
  `‖embeddingOfLe hskel hst‖ ≤ 1` for `s ≤ t`.
* `Papers.arxiv_2512_12382.SobolevSpace.norm_toSpectralBarron_le` and
  `Papers.arxiv_2512_12382.SobolevSpace.norm_toSpectralBarron_le_of_dim_le`: the sharp non-abelian
  Sobolev-to-Barron bound `‖f‖_{𝔅^t_γ} ≤ √κ₃ ‖f‖_{H^s_γ}` and its bounded-dimension / abelian
  specialization `‖f‖_{𝔅^t_γ} ≤ d_max √κ ‖f‖_{H^s_γ}`.
* `Papers.arxiv_2512_12382.SpectralBarronSpace.norm_toLpTop_le` and
  `Papers.arxiv_2512_12382.SpectralBarronSpace.norm_toLpTopCLM_le`: `‖f‖_{L^∞} ≤ ‖f‖_{𝔅^s_γ}`
  for `s ≥ 0`.

## Source correspondence

Formalizes Subsection 3.2 (Theorem 3.7, convolution in `𝔅^s_γ(G, A)`, lines 345--379) and
Subsection 3.3 (Theorems 3.8--3.10, continuous embedding results for spectral Barron spaces,
lines 381--438) of `Spectral_Barron_space_Assiamoua.tex` (`arXiv:2512.12382v4`).

## Formalization notes

* In Subsection 3.2, Eq. (17) (`line 354`) writes `(k, i)` and `(j, k)` instead of `(j, k)` and
  `(k, i)` in the matrix product for `(f * g)^_{ji}(σ)`; `fourierCoeffBasis_convLp` formalizes
  the exact matrix product `(j, k)` followed by `(k, i)`.
* In Subsection 3.3, Theorem 3.8 (`lines 384--392`) states `𝔅^t_γ(G, A)` embeds continuously into
  `𝔅^s_γ(G, A)` with `‖f‖_{𝔅^s_γ} ≤ ‖f‖_{𝔅^t_γ}` for `0 ≤ s < t` (with the quantifier written as
  `∀ f ∈ 𝔅^s_γ(G, A)` on line 385 instead of `∀ f ∈ 𝔅^t_γ(G, A)`);
  `SpectralBarronSpace.embeddingOfLe` formalizes this contractive inclusion for all `s ≤ t`
  (see `README.md`, `## Formalization Notes`).
* In Subsection 3.3, the Cauchy--Schwarz step in Theorem 3.9 (`lines 412--423`) omits the block
  cardinality factor `d_σ^2` from `∑_{i,j=1}^{d_σ} 1^2 = d_σ^2`;
  `SobolevSpace.norm_toSpectralBarron_le` proves the sharp bound with
  `κ₃ = ∑_σ d_σ^3 (1 + γ^2)^{t-s}` and `SobolevSpace.norm_toSpectralBarron_le_of_dim_le`
  recovers `κ^{1/2}` when `d_σ = 1` (see `README.md`, `## Formalization Notes`).

## References

* Y. Mensah, I. Aremua, *Spectral Barron spaces of vector-valued functions on compact groups*,
  arXiv:2512.12382v4 (2026).
* V. S. K. Assiamoua, Y. Mensah, *The Fourier algebra `A_1(G, A)` of vector valued functions on
  compact groups*, Contemp. Probl. Math. Phys., ICMPA-UNESCO Chair, Cotonou (2008), 223--230.
* Y. Mensah, *Sobolev spaces of vector-valued functions on compact groups*, Math. Commun. **30**
  (2025), 153--160.
-/

public section

namespace Papers.arxiv_2512_12382

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

/-! ### Convolution on `L¹(G, A)` and Fourier coefficient multiplication -/

section ConvolutionLp

variable {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A]

omit [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- Joint integrability of `(y, x) ↦ f y * g (y⁻¹ * x)` on `G × G` with respect to
`haarProb G × haarProb G`, together with the `L¹` product integral bound. -/
private theorem integrable_convKernel
    (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    Integrable (fun p : G × G ↦ f p.1 * g (p.1⁻¹ * p.2))
      ((TauCeti.haarProb G).prod (TauCeti.haarProb G)) ∧
    ∫ p : G × G, ‖f p.1 * g (p.1⁻¹ * p.2)‖
      ∂((TauCeti.haarProb G).prod (TauCeti.haarProb G)) ≤ ‖f‖ * ‖g‖ := by
  let μ := TauCeti.haarProb G
  let f' : G → A := (Lp.aestronglyMeasurable f).mk f
  let g' : G → A := (Lp.aestronglyMeasurable g).mk g
  have hshear : MeasurePreserving (fun p : G × G ↦ (p.1, p.1⁻¹ * p.2)) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_prod_inv_mul μ μ
  have hae1 : (fun p : G × G ↦ f p.1) =ᵐ[μ.prod μ] fun p ↦ f' p.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp (Lp.aestronglyMeasurable f).ae_eq_mk
  have hae2 : (fun p : G × G ↦ g (p.1⁻¹ * p.2)) =ᵐ[μ.prod μ] fun p ↦ g' (p.1⁻¹ * p.2) :=
    (measurePreserving_snd.comp hshear).quasiMeasurePreserving.ae_eq_comp
      (Lp.aestronglyMeasurable g).ae_eq_mk
  have hmeas : AEStronglyMeasurable (fun p : G × G ↦ f p.1 * g (p.1⁻¹ * p.2)) (μ.prod μ) := by
    refine ⟨fun p ↦ f' p.1 * g' (p.1⁻¹ * p.2),
      ((Lp.aestronglyMeasurable f).stronglyMeasurable_mk.comp_measurable measurable_fst).mul
        ((Lp.aestronglyMeasurable g).stronglyMeasurable_mk.comp_measurable
          (measurable_fst.inv.mul measurable_snd)), ?_⟩
    filter_upwards [hae1, hae2] with p hp1 hp2; simp [hp1, hp2]
  have hdom : Integrable (fun p : G × G ↦ ‖f p.1‖ * ‖g (p.1⁻¹ * p.2)‖) (μ.prod μ) :=
    hshear.integrable_comp_of_integrable
      ((L1.integrable_coeFn f).norm.mul_prod (L1.integrable_coeFn g).norm)
  refine ⟨hdom.mono' hmeas (Filter.Eventually.of_forall fun _ ↦ norm_mul_le _ _), ?_⟩
  calc
    ∫ p : G × G, ‖f p.1 * g (p.1⁻¹ * p.2)‖ ∂(μ.prod μ)
        ≤ ∫ p : G × G, ‖f p.1‖ * ‖g (p.1⁻¹ * p.2)‖ ∂(μ.prod μ) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
        (Filter.Eventually.of_forall fun _ ↦ norm_mul_le _ _)
    _ = ∫ p : G × G, ‖f p.1‖ * ‖g p.2‖ ∂(μ.prod μ) :=
      hshear.integral_comp (MeasurableEquiv.shearMulRight G).symm.measurableEmbedding
        (fun p : G × G ↦ ‖f p.1‖ * ‖g p.2‖)
    _ = (∫ y, ‖f y‖ ∂μ) * (∫ z, ‖g z‖ ∂μ) := integral_prod_mul (fun y ↦ ‖f y‖) (fun z ↦ ‖g z‖)
    _ = ‖f‖ * ‖g‖ := by rw [← L1.norm_eq_integral_norm f, ← L1.norm_eq_integral_norm g]

/-- Pointwise Bochner integral representative `x ↦ ∫ y, f y * g (y⁻¹ * x)` of convolution. -/
noncomputable def convRaw
    (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (x : G) : A :=
  ∫ y, f y * g (y⁻¹ * x) ∂(TauCeti.haarProb G)

omit [MeasurableMul₂ G] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
theorem convRaw_def
    (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (x : G) :
    convRaw f g x = ∫ y, f y * g (y⁻¹ * x) ∂(TauCeti.haarProb G) := by
  unfold convRaw; rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- Integrability of the pointwise convolution `x ↦ ∫ y, f y * g (y⁻¹ * x)` in `L¹(G, A)`. -/
theorem memLp_convRaw (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    MemLp (convRaw f g) 1 (TauCeti.haarProb G) := by
  rw [memLp_one_iff_integrable]
  exact (integrable_convKernel f g).1.swap.integral_prod_left

/-- **Convolution `(f * g)(x) = ∫ y, f y * g (y⁻¹ * x)` in `L¹(G, A)`** for a complex Banach
algebra `A`. -/
noncomputable def convLp
    (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    MeasureTheory.Lp A 1 (TauCeti.haarProb G) :=
  (memLp_convRaw f g).toLp (convRaw f g)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
theorem convLp_def (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    convLp f g = (memLp_convRaw f g).toLp (convRaw f g) := by
  unfold convLp; rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- Almost-everywhere pointwise formula for `convLp f g`. -/
theorem coeFn_convLp (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    (convLp f g : G → A) =ᵐ[TauCeti.haarProb G]
      fun x ↦ ∫ y, f y * g (y⁻¹ * x) ∂(TauCeti.haarProb G) :=
  (memLp_convRaw f g).coeFn_toLp

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- **Young's `L¹` convolution inequality**: `‖f * g‖_{L¹} ≤ ‖f‖_{L¹} * ‖g‖_{L¹}`. -/
theorem norm_convLp_le (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    ‖convLp f g‖ ≤ ‖f‖ * ‖g‖ := by
  let μ := TauCeti.haarProb G
  obtain ⟨hK, hK_le⟩ := integrable_convKernel f g
  have hnorm_eq : ‖convLp f g‖ = ∫ x, ‖∫ y, f y * g (y⁻¹ * x) ∂μ‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (by filter_upwards [coeFn_convLp f g] with x hx; rw [hx])
  rw [hnorm_eq]
  calc
    ∫ x, ‖∫ y, f y * g (y⁻¹ * x) ∂μ‖ ∂μ
        ≤ ∫ x, ∫ y, ‖f y * g (y⁻¹ * x)‖ ∂μ ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        hK.swap.norm.integral_prod_left
        (Filter.Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _)
    _ = ∫ p : G × G, ‖f p.1 * g (p.1⁻¹ * p.2)‖ ∂(μ.prod μ) := (integral_prod_symm _ hK.norm).symm
    _ ≤ ‖f‖ * ‖g‖ := hK_le

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- Convolution on `L¹(G, A)` is additive in its second argument. -/
theorem convLp_add_right (f g₁ g₂ : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    convLp f (g₁ + g₂) = convLp f g₁ + convLp f g₂ := by
  let μ := TauCeti.haarProb G
  refine Lp.ext ?_
  filter_upwards [coeFn_convLp f (g₁ + g₂), Lp.coeFn_add (convLp f g₁) (convLp f g₂),
    coeFn_convLp f g₁, coeFn_convLp f g₂, (integrable_convKernel f g₁).1.prod_left_ae,
    (integrable_convKernel f g₂).1.prod_left_ae] with x hx12 hxadd hx1 hx2 hint1 hint2
  rw [hx12, hxadd, Pi.add_apply, hx1, hx2, ← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  have hinv : MeasurePreserving (fun y : G ↦ y⁻¹ * x) μ μ :=
    (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
  filter_upwards [hinv.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add g₁ g₂)] with y hy
  simp only [Function.comp_apply, Pi.add_apply] at hy; rw [hy, mul_add]

omit [IsScalarTower ℂ A A] [CompleteSpace A] in
/-- Convolution on `L¹(G, A)` is `ℂ`-homogeneous in its second argument. -/
theorem convLp_smul_right (c : ℂ) (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    convLp f (c • g) = c • convLp f g := by
  let μ := TauCeti.haarProb G
  refine Lp.ext ?_
  filter_upwards [coeFn_convLp f (c • g), Lp.coeFn_smul c (convLp f g),
    coeFn_convLp f g] with x hxc hxsmul hx
  rw [hxc, hxsmul, Pi.smul_apply, hx, ← integral_smul]
  refine integral_congr_ae ?_
  have hinv : MeasurePreserving (fun y : G ↦ y⁻¹ * x) μ μ :=
    (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
  filter_upwards [hinv.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g)] with y hy
  simp only [Function.comp_apply, Pi.smul_apply] at hy; rw [hy, mul_smul_comm]

/-- **Fourier coefficient multiplication formula for convolution**:
`(f * g)^_{ji}(m) = ∑_k f̂_{jk}(m) * ĝ_{ki}(m)`.

Note: Eq. (17) (`line 354`) in `arXiv:2512.12382v4` writes transposed matrix indices
`(k, i)` and `(j, k)` instead of `(j, k)` and `(k, i)`. -/
theorem fourierCoeffBasis_convLp
    (f g : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (m : TauCeti.IrrepModel ℂ G) (j i : Fin m.dim) :
    fourierCoeffBasis (convLp f g) m j i =
      ∑ k : Fin m.dim, fourierCoeffBasis f m j k * fourierCoeffBasis g m k i := by
  let μ := TauCeti.haarProb G
  obtain ⟨hK, _⟩ := integrable_convKernel f g
  have hcoeff_le : ∀ (a b : Fin m.dim) (x : G), ‖⟪m.rep x (m.basis b), m.basis a⟫_ℂ‖ ≤ 1 :=
    fun a b x ↦ by
      rw [← inner_conj_symm, RCLike.norm_conj]
      simpa [matrixCoeffEntry_apply] using norm_matrixCoeffEntry_le_one m a b x
  have hH_int : Integrable
      (Function.uncurry fun x y : G ↦
        ⟪m.rep x (m.basis i), m.basis j⟫_ℂ • (f y * g (y⁻¹ * x))) (μ.prod μ) :=
    hK.swap.norm.mono'
      ((((Continuous.inner (m.continuous_rep.clm_apply continuous_const)
        continuous_const).aestronglyMeasurable).comp_measurable measurable_fst).smul hK.swap.1)
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry, Function.comp_apply, Prod.swap_prod_mk]
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hcoeff_le j i p.1))
  have hint_entry : ∀ (h : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (a b : Fin m.dim),
      Integrable (fun z ↦ ⟪m.rep z (m.basis b), m.basis a⟫_ℂ • h z) μ := fun h a b ↦
    ((L1.integrable_coeFn h).norm).mono'
      (((Continuous.inner (m.continuous_rep.clm_apply continuous_const)
        continuous_const).aestronglyMeasurable).smul (Lp.aestronglyMeasurable h))
      (Filter.Eventually.of_forall fun z ↦ by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hcoeff_le a b z))
  have hae :
      fourierCoeffBasis (convLp f g) m j i =
        ∫ x, ∫ y, ⟪m.rep x (m.basis i), m.basis j⟫_ℂ • (f y * g (y⁻¹ * x)) ∂μ ∂μ := by
    rw [fourierCoeffBasis_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_convLp f g] with x hx; rw [hx, ← integral_smul]
  rw [hae, integral_integral_swap hH_int]
  have hinner : ∀ y : G,
      (∫ x, ⟪m.rep x (m.basis i), m.basis j⟫_ℂ • (f y * g (y⁻¹ * x)) ∂μ) =
        ∑ k : Fin m.dim,
          (⟪m.rep y (m.basis k), m.basis j⟫_ℂ • f y) * fourierCoeffBasis g m k i := by
    intro y
    rw [← integral_mul_left_eq_self
      (fun x ↦ ⟪m.rep x (m.basis i), m.basis j⟫_ℂ • (f y * g (y⁻¹ * x))) y]
    have hpt : ∀ z : G,
        ⟪m.rep (y * z) (m.basis i), m.basis j⟫_ℂ • (f y * g (y⁻¹ * (y * z))) =
          ∑ k : Fin m.dim,
            (⟪m.rep y (m.basis k), m.basis j⟫_ℂ • f y) *
              (⟪m.rep z (m.basis i), m.basis k⟫_ℂ • g z) := by
      intro z
      rw [inv_mul_cancel_left]
      have hmc :
          ⟪m.rep (y * z) (m.basis i), m.basis j⟫_ℂ =
            ∑ k : Fin m.dim,
              ⟪m.rep y (m.basis k), m.basis j⟫_ℂ * ⟪m.rep z (m.basis i), m.basis k⟫_ℂ := by
        simpa [ContRepresentation.matrixCoeff_apply] using
          ContRepresentation.matrixCoeff_apply_mul_eq_sum m.rep m.continuous_rep m.basis
            (m.basis i) (m.basis j) y z
      rw [hmc, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul, smul_mul_assoc, mul_smul_comm]
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fourierCoeffBasis_def]
      simpa only [ContinuousLinearMap.mul_apply'] using (ContinuousLinearMap.mul ℂ A
        (⟪m.rep y (m.basis k), m.basis j⟫_ℂ • f y)).integral_comp_comm (hint_entry g k i)
    · intro k _
      exact (ContinuousLinearMap.mul ℂ A
        (⟪m.rep y (m.basis k), m.basis j⟫_ℂ • f y)).integrable_comp (hint_entry g k i)
  simp_rw [hinner]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierCoeffBasis_def (f := f)]
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] using
      ((ContinuousLinearMap.mul ℂ A).flip (fourierCoeffBasis g m k i)).integral_comp_comm
        (hint_entry f j k)
  · intro k _
    exact ((ContinuousLinearMap.mul ℂ A).flip
      (fourierCoeffBasis g m k i)).integrable_comp (hint_entry f j k)

end ConvolutionLp

section BarronHelpers

private theorem barronWeight_sq {ι : Type*} (γ : ι → ℝ) (s : ℝ) (σ : ι) :
    barronWeight γ s σ ^ 2 = (1 + γ σ ^ 2) ^ s := by
  rw [sq, ← barronWeight_add, ← two_mul, barronWeight_two_mul]

variable {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ}

omit [CompleteSpace A] in
/-- Unpack `MemSpectralBarronSpace` into summability of expanded weighted coefficient norms. -/
private theorem summable_barron_entries {s : ℝ}
    {f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)}
    (hf : MemSpectralBarronSpace models γ s f) :
    Summable fun x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim ↦
      ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
        ‖fourierCoeffBasis f (models x.1) x.2.1 x.2.2‖ :=
  (memSpectralBarronSpace_iff_summable models γ s f).mp hf

end BarronHelpers

/-! ### Convolution theorem in `𝔅^s_γ(G, A)` -/

section ConvolutionBarron

variable {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A]
  {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ} {s : ℝ}

/-- Blockwise bound for the weighted Fourier coefficients of `convLp f g.toLp`. -/
private theorem conv_block_bound {ρ : ℝ} (hρ : ∀ σ : ι, ((models σ).dim : ℝ) ≤ ρ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G))
    (g : SpectralBarronSpace models γ s A) (σ : ι) :
    (∑ p : Fin (models σ).dim × Fin (models σ).dim,
        ((models σ).dim : ℝ) * barronWeight γ s σ *
          ‖fourierCoeffBasis (convLp f g.toLp) (models σ) p.1 p.2‖) ≤
      ρ * ‖f‖ *
        ∑ p : Fin (models σ).dim × Fin (models σ).dim,
          ((models σ).dim : ℝ) * barronWeight γ s σ *
            ‖fourierCoeffBasis g.toLp (models σ) p.1 p.2‖ := by
  let d : ℝ := ((models σ).dim : ℝ)
  let w : ℝ := barronWeight γ s σ
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hw0 : 0 ≤ w := (barronWeight_pos γ s σ).le
  have hterm : ∀ p : Fin (models σ).dim × Fin (models σ).dim,
      d * w * ‖fourierCoeffBasis (convLp f g.toLp) (models σ) p.1 p.2‖ ≤
        ∑ k : Fin (models σ).dim,
          d * w * (‖f‖ * ‖fourierCoeffBasis g.toLp (models σ) k p.2‖) := fun p ↦ by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hd0 hw0)
    rw [fourierCoeffBasis_convLp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (norm_fourierCoeffBasis_le f (models σ) p.1 k) (norm_nonneg _)
  calc
    (∑ p : Fin (models σ).dim × Fin (models σ).dim,
        d * w * ‖fourierCoeffBasis (convLp f g.toLp) (models σ) p.1 p.2‖)
        ≤ ∑ p : Fin (models σ).dim × Fin (models σ).dim,
            ∑ k : Fin (models σ).dim,
              d * w * (‖f‖ * ‖fourierCoeffBasis g.toLp (models σ) k p.2‖) :=
      Finset.sum_le_sum fun p _ ↦ hterm p
    _ = ∑ j : Fin (models σ).dim, ∑ i : Fin (models σ).dim, ∑ k : Fin (models σ).dim,
          d * w * (‖f‖ * ‖fourierCoeffBasis g.toLp (models σ) k i‖) := Fintype.sum_prod_type _
    _ = ∑ k : Fin (models σ).dim, ∑ i : Fin (models σ).dim,
          d * (d * w * (‖f‖ * ‖fourierCoeffBasis g.toLp (models σ) k i‖)) := by
      refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [d]
    _ ≤ ∑ k : Fin (models σ).dim, ∑ i : Fin (models σ).dim,
          ρ * ‖f‖ * (d * w * ‖fourierCoeffBasis g.toLp (models σ) k i‖) := by
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      have heq1 :
          d * (d * w * (‖f‖ * ‖fourierCoeffBasis g.toLp (models σ) k i‖)) =
            d * (w * ‖f‖ * (d * ‖fourierCoeffBasis g.toLp (models σ) k i‖)) := by ring
      have heq2 :
          ρ * ‖f‖ * (d * w * ‖fourierCoeffBasis g.toLp (models σ) k i‖) =
            ρ * (w * ‖f‖ * (d * ‖fourierCoeffBasis g.toLp (models σ) k i‖)) := by ring
      rw [heq1, heq2]; exact mul_le_mul_of_nonneg_right (hρ σ) (by positivity)
    _ = ρ * ‖f‖ *
          ∑ p : Fin (models σ).dim × Fin (models σ).dim,
            d * w * ‖fourierCoeffBasis g.toLp (models σ) p.1 p.2‖ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]

omit [MeasurableMul₂ G] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- Unpack `MemSpectralBarronSpace` into summability of the representation-block sums. -/
private theorem summable_barron_blocks {f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)}
    (hf : MemSpectralBarronSpace models γ s f) :
    Summable fun σ : ι ↦
      ∑ p : Fin (models σ).dim × Fin (models σ).dim,
        ((models σ).dim : ℝ) * barronWeight γ s σ *
          ‖fourierCoeffBasis f (models σ) p.1 p.2‖ := by
  have h := ((summable_sigma_of_nonneg
    (f := fun x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim ↦
      ((models x.1).dim : ℝ) * barronWeight γ s x.1 *
        ‖fourierCoeffBasis f (models x.1) x.2.1 x.2.2‖)
    (fun x ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s x.1).le)
      (norm_nonneg _))).mp (summable_barron_entries hf)).2
  simpa only [tsum_fintype] using h

/-- **Convolution membership in `𝔅^s_γ(G, A)`**: if `sup_σ d_σ ≤ ρ`, `f ∈ L¹(G, A)`,
and `g ∈ 𝔅^s_γ(G, A)`, then `f * g ∈ 𝔅^s_γ(G, A)`. -/
theorem memSpectralBarronSpace_convLp {ρ : ℝ} (hρ : ∀ σ : ι, ((models σ).dim : ℝ) ≤ ρ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (g : SpectralBarronSpace models γ s A) :
    MemSpectralBarronSpace models γ s (convLp f g.toLp) := by
  rw [memSpectralBarronSpace_iff_summable]
  refine (summable_sigma_of_nonneg (fun x ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s x.1).le)
      (norm_nonneg _))).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  simp_rw [tsum_fintype]
  exact ((summable_barron_blocks g.property).mul_left (ρ * ‖f‖)).of_nonneg_of_le
    (fun σ ↦ Finset.sum_nonneg fun p _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s σ).le) (norm_nonneg _))
    (conv_block_bound hρ f g)

/-- Convolution `f * g` in `𝔅^s_γ(G, A)` for `f ∈ L¹(G, A)` and `g ∈ 𝔅^s_γ(G, A)` when
`sup_σ d_σ ≤ ρ`. -/
noncomputable def convSpectralBarron {ρ : ℝ} (hρ : ∀ σ : ι, ((models σ).dim : ℝ) ≤ ρ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (g : SpectralBarronSpace models γ s A) :
    SpectralBarronSpace models γ s A :=
  ⟨convLp f g.toLp, memSpectralBarronSpace_convLp hρ f g⟩

@[simp] theorem toLp_convSpectralBarron {ρ : ℝ} (hρ : ∀ σ : ι, ((models σ).dim : ℝ) ≤ ρ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (g : SpectralBarronSpace models γ s A) :
    (convSpectralBarron hρ f g).toLp = convLp f g.toLp := by
  unfold convSpectralBarron; rfl

/-- **Convolution norm bound in `𝔅^s_γ(G, A)`**:
`‖f * g‖_{𝔅^s_γ} ≤ ρ * ‖f‖_{L¹} * ‖g‖_{𝔅^s_γ}`. -/
theorem norm_convSpectralBarron_le {ρ : ℝ} (hρ : ∀ σ : ι, ((models σ).dim : ℝ) ≤ ρ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (g : SpectralBarronSpace models γ s A) :
    ‖convSpectralBarron hρ f g‖ ≤ ρ * ‖f‖ * ‖g‖ := by
  have hfg := summable_barron_entries (convSpectralBarron hρ f g).property
  have hg := summable_barron_entries g.property
  simp only [toLp_convSpectralBarron] at hfg
  rw [SpectralBarronSpace.norm_eq_tsum, SpectralBarronSpace.norm_eq_tsum]
  simp only [toLp_convSpectralBarron]
  rw [hfg.tsum_sigma' (fun _ ↦ Summable.of_finite),
    hg.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  simp_rw [tsum_fintype, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (conv_block_bound hρ f g)
    (summable_barron_blocks (convSpectralBarron hρ f g).property)
    ((summable_barron_blocks g.property).mul_left (ρ * ‖f‖))

/-- Left convolution `g ↦ f * g` as a bounded `ℂ`-linear operator
`𝔅^s_γ(G, A) →L[ℂ] 𝔅^s_γ(G, A)` for `f ∈ L¹(G, A)` when `sup_σ d_σ ≤ ρ`. -/
noncomputable def convLeftCLM (hskel : TauCeti.IsIrrepSkeleton models)
    {ρ : ℝ} (hρ : ∀ σ : ι, ((models σ).dim : ℝ) ≤ ρ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace models γ s A →L[ℂ] SpectralBarronSpace models γ s A :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous
    { toFun := convSpectralBarron hρ f
      map_add' := fun g₁ g₂ ↦ SpectralBarronSpace.ext (convLp_add_right f g₁.toLp g₂.toLp)
      map_smul' := fun c g ↦ SpectralBarronSpace.ext (convLp_smul_right c f g.toLp) }
    (ρ * ‖f‖) (norm_convSpectralBarron_le hρ f)

@[simp] theorem convLeftCLM_apply (hskel : TauCeti.IsIrrepSkeleton models)
    {ρ : ℝ} (hρ : ∀ σ : ι, ((models σ).dim : ℝ) ≤ ρ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) (g : SpectralBarronSpace models γ s A) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    convLeftCLM hskel hρ f g = convSpectralBarron hρ f g := by
  unfold convLeftCLM; rfl

/-- Operator norm bound `‖convLeftCLM ... f‖ ≤ ρ * ‖f‖`. -/
theorem norm_convLeftCLM_le (hskel : TauCeti.IsIrrepSkeleton models)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ σ : ι, ((models σ).dim : ℝ) ≤ ρ)
    (f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    ‖convLeftCLM (models := models) (γ := γ) (s := s) hskel hρ f‖ ≤ ρ * ‖f‖ :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous_norm_le _ (mul_nonneg hρ0 (norm_nonneg f))
    (norm_convSpectralBarron_le hρ f)

end ConvolutionBarron

/-! ### Continuous embeddings for spectral Barron spaces -/

section BarronEmbeddings

variable {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ}

/-! #### Monotonicity between spectral Barron spaces (`s ≤ t`) -/

omit [CompleteSpace A] in
/-- Monotonicity of spectral Barron membership: if `s ≤ t`, then `𝔅^t_γ(G, A) ⊆ 𝔅^s_γ(G, A)`. -/
theorem MemSpectralBarronSpace.of_le {s t : ℝ} (hst : s ≤ t)
    {f : MeasureTheory.Lp A 1 (TauCeti.haarProb G)}
    (hf : MemSpectralBarronSpace models γ t f) :
    MemSpectralBarronSpace models γ s f := by
  rw [memSpectralBarronSpace_iff_summable] at hf ⊢
  refine Summable.of_nonneg_of_le (fun x ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s x.1).le) (norm_nonneg _))
    (fun x ↦ ?_) hf
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (barronWeight_le_barronWeight γ hst x.1) (Nat.cast_nonneg _))
    (norm_nonneg _)

/-- Inclusion of `𝔅^t_γ(G, A)` into `𝔅^s_γ(G, A)` for `s ≤ t`. -/
noncomputable def SpectralBarronSpace.ofLe {s t : ℝ} (hst : s ≤ t)
    (f : SpectralBarronSpace models γ t A) : SpectralBarronSpace models γ s A :=
  ⟨f.toLp, f.property.of_le hst⟩

@[simp] theorem SpectralBarronSpace.toLp_ofLe {s t : ℝ} (hst : s ≤ t)
    (f : SpectralBarronSpace models γ t A) :
    (SpectralBarronSpace.ofLe hst f).toLp = f.toLp := by
  unfold SpectralBarronSpace.ofLe; rfl

/-- Contractive norm inequality `‖f‖_{𝔅^s_γ} ≤ ‖f‖_{𝔅^t_γ}` for `s ≤ t`. -/
theorem SpectralBarronSpace.norm_ofLe_le {s t : ℝ} (hst : s ≤ t)
    (f : SpectralBarronSpace models γ t A) : ‖SpectralBarronSpace.ofLe hst f‖ ≤ ‖f‖ := by
  rw [SpectralBarronSpace.norm_eq_tsum, SpectralBarronSpace.norm_eq_tsum]
  refine Summable.tsum_le_tsum (fun x ↦ ?_)
    (summable_barron_entries (SpectralBarronSpace.ofLe hst f).property)
    (summable_barron_entries f.property)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (barronWeight_le_barronWeight γ hst x.1) (Nat.cast_nonneg _))
    (norm_nonneg _)

/-- **Continuous embedding between spectral Barron spaces (`s ≤ t`)**:
`𝔅^t_γ(G, A) →L[ℂ] 𝔅^s_γ(G, A)` is a contractive linear embedding.

Note: Theorem 3.8 (Subsection 3.3, `lines 384--392`) of `arXiv:2512.12382v4` states this
inclusion `𝔅^t_γ(G, A) ↪ 𝔅^s_γ(G, A)` with `‖f‖_{𝔅^s_γ} ≤ ‖f‖_{𝔅^t_γ}` for `0 ≤ s < t`
(with the quantifier written as `∀ f ∈ 𝔅^s_γ(G, A)` on line 385 instead of `∀ f ∈ 𝔅^t_γ(G, A)`;
see `README.md`, `## Formalization Notes`). -/
noncomputable def SpectralBarronSpace.embeddingOfLe
    (hskel : TauCeti.IsIrrepSkeleton models) {s t : ℝ} (hst : s ≤ t) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace models γ t A →L[ℂ] SpectralBarronSpace models γ s A :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous
    { toFun := SpectralBarronSpace.ofLe hst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ (SpectralBarronSpace.norm_ofLe_le hst f).trans_eq (one_mul _).symm)

@[simp] theorem SpectralBarronSpace.embeddingOfLe_apply
    (hskel : TauCeti.IsIrrepSkeleton models) {s t : ℝ} (hst : s ≤ t)
    (f : SpectralBarronSpace models γ t A) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace.embeddingOfLe hskel hst f = SpectralBarronSpace.ofLe hst f := by
  unfold SpectralBarronSpace.embeddingOfLe; rfl

/-- Operator norm bound `‖embeddingOfLe hskel hst‖ ≤ 1` for `s ≤ t`. -/
theorem SpectralBarronSpace.norm_embeddingOfLe_le
    (hskel : TauCeti.IsIrrepSkeleton models) {s t : ℝ} (hst : s ≤ t) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    ‖SpectralBarronSpace.embeddingOfLe (models := models) (γ := γ) (A := A) hskel hst‖ ≤ 1 :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous_norm_le _ zero_le_one
    (fun f ↦ (SpectralBarronSpace.norm_ofLe_le hst f).trans_eq (one_mul _).symm)

/-! #### Spectral Sobolev spaces `H^s_γ(G, A)` and continuous embedding into `𝔅^t_γ(G, A)` -/

/-- Canonical embedding `L²(G, A) → L¹(G, A)` on the compact group `G` equipped with the
normalized Haar probability measure `TauCeti.haarProb G`. -/
noncomputable def lpTwoToOne (f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) :
    MeasureTheory.Lp A 1 (TauCeti.haarProb G) :=
  ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f

omit [NormedSpace ℂ A] [CompleteSpace A] in
theorem lpTwoToOne_def (f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) :
    lpTwoToOne f = ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f := by
  unfold lpTwoToOne; rfl

omit [NormedSpace ℂ A] [CompleteSpace A] in
/-- Almost-everywhere pointwise formula for `lpTwoToOne f`. -/
theorem coeFn_lpTwoToOne (f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) :
    (lpTwoToOne f : G → A) =ᵐ[TauCeti.haarProb G] f :=
  MemLp.coeFn_toLp _

omit [NormedSpace ℂ A] [CompleteSpace A] in
@[simp] theorem lpTwoToOne_zero :
    lpTwoToOne (0 : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpTwoToOne (0 : MeasureTheory.Lp A 2 (TauCeti.haarProb G)),
    Lp.coeFn_zero A 2 (TauCeti.haarProb G),
    Lp.coeFn_zero A 1 (TauCeti.haarProb G)] with x h1 h2 h3
  rw [h1, h2, h3]

omit [NormedSpace ℂ A] [CompleteSpace A] in
@[simp] theorem lpTwoToOne_add (f g : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) :
    lpTwoToOne (f + g) = lpTwoToOne f + lpTwoToOne g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpTwoToOne (f + g), Lp.coeFn_add (lpTwoToOne f) (lpTwoToOne g),
    Lp.coeFn_add f g, coeFn_lpTwoToOne f, coeFn_lpTwoToOne g] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]

omit [NormedSpace ℂ A] [CompleteSpace A] in
@[simp] theorem lpTwoToOne_neg (f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) :
    lpTwoToOne (-f) = -lpTwoToOne f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpTwoToOne (-f), Lp.coeFn_neg (lpTwoToOne f),
    Lp.coeFn_neg f, coeFn_lpTwoToOne f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.neg_apply, h3, Pi.neg_apply, h4]

omit [NormedSpace ℂ A] [CompleteSpace A] in
@[simp] theorem lpTwoToOne_sub (f g : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) :
    lpTwoToOne (f - g) = lpTwoToOne f - lpTwoToOne g := by
  rw [sub_eq_add_neg, lpTwoToOne_add, lpTwoToOne_neg, sub_eq_add_neg]

omit [CompleteSpace A] in
@[simp] theorem lpTwoToOne_smul (c : ℂ) (f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) :
    lpTwoToOne (c • f) = c • lpTwoToOne f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpTwoToOne (c • f), Lp.coeFn_smul c (lpTwoToOne f),
    Lp.coeFn_smul c f, coeFn_lpTwoToOne f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4]

omit [NormedSpace ℂ A] [CompleteSpace A] in
private theorem lpTwoToOne_injective : Function.Injective (lpTwoToOne (G := G) (A := A)) := by
  refine fun f g hfg ↦ Lp.ext ?_
  filter_upwards [coeFn_lpTwoToOne f, coeFn_lpTwoToOne g] with x hf hg
  have hfgx : (lpTwoToOne f : G → A) x = (lpTwoToOne g : G → A) x := by rw [hfg]
  rw [← hf, ← hg, hfgx]

omit [CompleteSpace A] in
/-- Membership predicate for the spectral Sobolev space `H^s_γ(G, A)`: `f ∈ L²(G, A)` belongs to
`H^s_γ(G, A)` when `(1 + γ(σ)^2)^(s / 2) f̂(σ)` lies in the Assiamoua space `𝒮_2(Ĝ, A)`. -/
def MemSobolevSpace (models : ι → TauCeti.IrrepModel ℂ G)
    (γ : ι → ℝ) (s : ℝ) (f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) : Prop :=
  MemAssiamouaSpace models 2 (weightedSesq γ s (fourierSesqOfLp models (lpTwoToOne f)))

omit [CompleteSpace A] in
theorem MemSobolevSpace_def (models : ι → TauCeti.IrrepModel ℂ G)
    (γ : ι → ℝ) (s : ℝ) (f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) :
    MemSobolevSpace models γ s f ↔
      MemAssiamouaSpace models 2 (weightedSesq γ s (fourierSesqOfLp models (lpTwoToOne f))) := by
  unfold MemSobolevSpace; rfl

omit [CompleteSpace A] in
/-- Sigma-indexed summability characterization of `MemSobolevSpace models γ s f`. -/
theorem memSobolevSpace_iff_summable (models : ι → TauCeti.IrrepModel ℂ G)
    (γ : ι → ℝ) (s : ℝ) (f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) :
    MemSobolevSpace models γ s f ↔
      Summable fun x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim ↦
        ((models x.1).dim : ℝ) * (1 + γ x.1 ^ 2) ^ s *
          ‖fourierCoeffBasis (lpTwoToOne f) (models x.1) x.2.1 x.2.2‖ ^ 2 := by
  rw [MemSobolevSpace_def, memAssiamouaSpace_two_iff_summable]
  refine summable_congr fun x ↦ ?_
  simp only [weightedSesq_apply, LinearMap.smul_apply, fourierSesqOfLp_apply_basis,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_pos γ s x.1).le,
    mul_pow, barronWeight_sq, mul_assoc]

end BarronEmbeddings

section SobolevEmbeddings

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **The spectral Sobolev space `H^s_γ(G, A)`** of order `s` on a compact Hausdorff group `G`
valued in a complex Banach space `A`, with spectral weight `γ : ι → ℝ`. -/
structure SobolevSpace (models : ι → TauCeti.IrrepModel ℂ G)
    (γ : ι → ℝ) (s : ℝ) (A : Type*)
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A] where
  /-- The underlying `L²(G, A)` function class. -/
  toLp : MeasureTheory.Lp A 2 (TauCeti.haarProb G)
  /-- Summability of the weighted Fourier coefficients in `𝒮_2(Ĝ, A)`. -/
  property : MemSobolevSpace models γ s toLp

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ}

namespace SobolevSpace

variable {s : ℝ}

@[ext] theorem ext {f g : SobolevSpace models γ s A} (h : f.toLp = g.toLp) : f = g := by
  rcases f with ⟨f₁, _⟩; rcases g with ⟨g₁, _⟩; cases h; rfl

/-- The weighted sesquilinear Fourier coefficient family in `𝒮_2(Ĝ, A)` attached to
`f ∈ H^s_γ(G, A)`. -/
noncomputable def toAssiamouaTwo (f : SobolevSpace models γ s A) :
    AssiamouaSpace models 2 A where
  toSesq := weightedSesq γ s (fourierSesqOfLp models (lpTwoToOne f.toLp))
  mem_schatten := f.property

theorem toAssiamouaTwo_toSesq (f : SobolevSpace models γ s A) :
    (toAssiamouaTwo f).toSesq =
      weightedSesq γ s (fourierSesqOfLp models (lpTwoToOne f.toLp)) := by
  unfold toAssiamouaTwo; rfl

@[simp]
theorem toAssiamouaTwo_toSesq_basis (f : SobolevSpace models γ s A) (σ : ι)
    (i j : Fin (models σ).dim) :
    (toAssiamouaTwo f).toSesq σ ((models σ).basis i) ((models σ).basis j) =
      barronWeight γ s σ • fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) j i := by
  simp only [toAssiamouaTwo_toSesq, weightedSesq_apply, LinearMap.smul_apply,
    fourierSesqOfLp_apply_basis, Complex.coe_smul]

noncomputable instance instNorm : Norm (SobolevSpace models γ s A) := ⟨fun f ↦ ‖toAssiamouaTwo f‖⟩

theorem norm_def (f : SobolevSpace models γ s A) : ‖f‖ = ‖toAssiamouaTwo f‖ := rfl

theorem norm_nonneg' (f : SobolevSpace models γ s A) : 0 ≤ ‖f‖ := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [norm_def]
  exact norm_nonneg (toAssiamouaTwo f)

/-- Squared Sobolev norm `‖f‖_{H^s_γ}^2 = ∑' (σ, j, i), d_σ (1 + γ(σ)^2)^s ‖f̂_{ji}(σ)‖_A^2`. -/
theorem norm_sq_eq_tsum (f : SobolevSpace models γ s A) :
    ‖f‖ ^ 2 =
      ∑' x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim,
        ((models x.1).dim : ℝ) * (1 + γ x.1 ^ 2) ^ s *
          ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models x.1) x.2.1 x.2.2‖ ^ 2 := by
  rw [norm_def, AssiamouaSpace.norm_two_sq_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  simp only [toAssiamouaTwo_toSesq_basis, norm_smul,
    Real.norm_of_nonneg (barronWeight_pos γ s x.1).le,
    mul_pow, barronWeight_sq, mul_assoc]

/-- Sobolev norm `‖f‖_{H^s_γ}` expressed as the square root of the weighted `ℓ²` series. -/
theorem norm_eq_sqrt_tsum (f : SobolevSpace models γ s A) :
    ‖f‖ =
      Real.sqrt
        (∑' x : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim,
          ((models x.1).dim : ℝ) * (1 + γ x.1 ^ 2) ^ s *
            ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models x.1) x.2.1 x.2.2‖ ^ 2) := by
  rw [← norm_sq_eq_tsum, Real.sqrt_sq (norm_nonneg' f)]

omit [CompleteSpace A] in
theorem zero_mem :
    MemSobolevSpace models γ s (0 : MeasureTheory.Lp A 2 (TauCeti.haarProb G)) := by
  rw [MemSobolevSpace_def, lpTwoToOne_zero, fourierSesqOfLp_zero, weightedSesq_zero]
  exact (0 : AssiamouaSpace models 2 A).mem_schatten

omit [CompleteSpace A] in
theorem add_mem {f g : MeasureTheory.Lp A 2 (TauCeti.haarProb G)}
    (hf : MemSobolevSpace models γ s f) (hg : MemSobolevSpace models γ s g) :
    MemSobolevSpace models γ s (f + g) := by
  rw [MemSobolevSpace_def, lpTwoToOne_add, fourierSesqOfLp_add, weightedSesq_add]
  exact ((⟨_, hf⟩ : AssiamouaSpace models 2 A) + ⟨_, hg⟩).mem_schatten

omit [CompleteSpace A] in
theorem neg_mem {f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)}
    (hf : MemSobolevSpace models γ s f) : MemSobolevSpace models γ s (-f) := by
  rw [MemSobolevSpace_def, lpTwoToOne_neg, fourierSesqOfLp_neg, weightedSesq_neg]
  exact (-(⟨_, hf⟩ : AssiamouaSpace models 2 A)).mem_schatten

omit [CompleteSpace A] in
theorem sub_mem {f g : MeasureTheory.Lp A 2 (TauCeti.haarProb G)}
    (hf : MemSobolevSpace models γ s f) (hg : MemSobolevSpace models γ s g) :
    MemSobolevSpace models γ s (f - g) := by
  rw [sub_eq_add_neg]
  exact add_mem hf (neg_mem hg)

omit [CompleteSpace A] in
theorem smul_mem (c : ℂ) {f : MeasureTheory.Lp A 2 (TauCeti.haarProb G)}
    (hf : MemSobolevSpace models γ s f) : MemSobolevSpace models γ s (c • f) := by
  rw [MemSobolevSpace_def, lpTwoToOne_smul, fourierSesqOfLp_smul, weightedSesq_smul]
  exact (c • (⟨_, hf⟩ : AssiamouaSpace models 2 A)).mem_schatten

noncomputable instance instZero : Zero (SobolevSpace models γ s A) := ⟨⟨0, zero_mem⟩⟩
noncomputable instance instAdd : Add (SobolevSpace models γ s A) :=
  ⟨fun f g ↦ ⟨f.toLp + g.toLp, add_mem f.property g.property⟩⟩
noncomputable instance instNeg : Neg (SobolevSpace models γ s A) := ⟨fun f ↦ ⟨-f.toLp, neg_mem f.2⟩⟩
noncomputable instance instSub : Sub (SobolevSpace models γ s A) :=
  ⟨fun f g ↦ ⟨f.toLp - g.toLp, sub_mem f.property g.property⟩⟩
noncomputable instance instSMul : SMul ℂ (SobolevSpace models γ s A) :=
  ⟨fun c f ↦ ⟨c • f.toLp, smul_mem c f.property⟩⟩

@[simp] theorem toLp_zero : (0 : SobolevSpace models γ s A).toLp = 0 := rfl
@[simp] theorem toLp_add (f g : SobolevSpace models γ s A) : (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem toLp_neg (f : SobolevSpace models γ s A) : (-f).toLp = -f.toLp := rfl
@[simp] theorem toLp_sub (f g : SobolevSpace models γ s A) : (f - g).toLp = f.toLp - g.toLp := rfl
@[simp] theorem toLp_smul (c : ℂ) (f : SobolevSpace models γ s A) : (c • f).toLp = c • f.toLp := rfl

@[simp] theorem toAssiamouaTwo_zero :
    (0 : SobolevSpace models γ s A).toAssiamouaTwo = 0 := by
  ext1
  simp only [toAssiamouaTwo_toSesq, toLp_zero, lpTwoToOne_zero, fourierSesqOfLp_zero,
    weightedSesq_zero, CompactGroupHarmonic.SchattenSeq.zero_toSesq]

@[simp] theorem toAssiamouaTwo_add (f g : SobolevSpace models γ s A) :
    (f + g).toAssiamouaTwo = f.toAssiamouaTwo + g.toAssiamouaTwo := by
  ext1
  simp only [toAssiamouaTwo_toSesq, toLp_add, lpTwoToOne_add, fourierSesqOfLp_add,
    weightedSesq_add, CompactGroupHarmonic.SchattenSeq.add_toSesq]

@[simp] theorem toAssiamouaTwo_neg (f : SobolevSpace models γ s A) :
    (-f).toAssiamouaTwo = -f.toAssiamouaTwo := by
  ext1
  simp only [toAssiamouaTwo_toSesq, toLp_neg, lpTwoToOne_neg, fourierSesqOfLp_neg,
    weightedSesq_neg, CompactGroupHarmonic.SchattenSeq.neg_toSesq]

@[simp] theorem toAssiamouaTwo_sub (f g : SobolevSpace models γ s A) :
    (f - g).toAssiamouaTwo = f.toAssiamouaTwo - g.toAssiamouaTwo := by
  ext1
  simp only [toAssiamouaTwo_toSesq, toLp_sub, lpTwoToOne_sub, fourierSesqOfLp_sub,
    weightedSesq_sub, CompactGroupHarmonic.SchattenSeq.sub_toSesq]

@[simp] theorem toAssiamouaTwo_smul (c : ℂ) (f : SobolevSpace models γ s A) :
    (c • f).toAssiamouaTwo = c • f.toAssiamouaTwo := by
  ext1
  simp only [toAssiamouaTwo_toSesq, toLp_smul, lpTwoToOne_smul, fourierSesqOfLp_smul,
    weightedSesq_smul, CompactGroupHarmonic.SchattenSeq.smul_toSesq]

noncomputable instance instAddCommGroup : AddCommGroup (SobolevSpace models γ s A) where
  add := (· + ·); zero := 0; neg := (- ·); sub := (· - ·); nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)

noncomputable instance instModule : Module ℂ (SobolevSpace models γ s A) where
  smul := (· • ·); one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul _ := ext (zero_smul _ _)

noncomputable instance instNormedAddCommGroup
    [hskel : Fact (TauCeti.IsIrrepSkeleton models)] :
    NormedAddCommGroup (SobolevSpace models γ s A) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, toAssiamouaTwo_zero, norm_zero]
      neg' := fun f ↦ by
        rw [norm_def, toAssiamouaTwo_neg, norm_neg, norm_def]
      add_le' := fun f g ↦ by
        rw [norm_def, toAssiamouaTwo_add]
        exact norm_add_le _ _
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def, norm_eq_zero] at hf
        ext1
        have h1 : lpTwoToOne f.toLp = 0 := by
          refine eq_zero_of_fourierCoeffBasis_eq_zero hskel.out fun σ j i ↦ ?_
          have h0 :
              (toAssiamouaTwo f).toSesq σ ((models σ).basis i) ((models σ).basis j) = 0 := by
            rw [hf, CompactGroupHarmonic.SchattenSeq.zero_toSesq]
            rfl
          simp only [toAssiamouaTwo_toSesq_basis, smul_eq_zero] at h0
          exact h0.resolve_left (barronWeight_pos γ s σ).ne'
        exact lpTwoToOne_injective (h1.trans lpTwoToOne_zero.symm) }

noncomputable instance instNormedSpace [hskel : Fact (TauCeti.IsIrrepSkeleton models)] :
    NormedSpace ℂ (SobolevSpace models γ s A) where
  norm_smul_le c f := by
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    rw [norm_def, toAssiamouaTwo_smul, norm_smul, norm_def]

/-- Blockwise Cauchy--Schwarz inequality comparing a `𝔅^t_γ` representation block to its `H^s_γ`
representation block. -/
private theorem sobolev_block_bound {t : ℝ} (f : SobolevSpace models γ s A) (σ : ι) :
    (∑ p : Fin (models σ).dim × Fin (models σ).dim,
        ((models σ).dim : ℝ) * barronWeight γ t σ *
          ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖) ≤
      Real.sqrt (((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)) *
        Real.sqrt
          (∑ p : Fin (models σ).dim × Fin (models σ).dim,
            ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ s *
              ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ ^ 2) := by
  let d : ℝ := ((models σ).dim : ℝ)
  let base : ℝ := 1 + γ σ ^ 2
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  let B : ℝ := ∑ p : Fin (models σ).dim × Fin (models σ).dim,
    d * barronWeight γ t σ * ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖
  let H : ℝ := ∑ p : Fin (models σ).dim × Fin (models σ).dim,
    d * base ^ s * ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ ^ 2
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg hd0 (barronWeight_pos γ t σ).le) (norm_nonneg _)
  have hcs :
      (∑ p : Fin (models σ).dim × Fin (models σ).dim,
          ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖) ^ 2 ≤
        d ^ 2 * ∑ p : Fin (models σ).dim × Fin (models σ).dim,
          ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ ^ 2 := by
    simpa [d, Fintype.card_prod, sq] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin (models σ).dim × Fin (models σ).dim))
      (fun _ ↦ (1 : ℝ)) (fun p ↦ ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖)
  have hwt_sq : barronWeight γ t σ ^ 2 = base ^ (t - s) * base ^ s := by
    rw [barronWeight_sq, ← Real.rpow_add (one_add_sq_pos γ σ), sub_add_cancel]
  have hsq : B ^ 2 ≤ (d ^ 3 * base ^ (t - s)) * H := by
    have hB_eq : B = d * barronWeight γ t σ * ∑ p : Fin (models σ).dim × Fin (models σ).dim,
        ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ := by
      simp only [B, ← Finset.mul_sum]
    have hH_eq : H = d * base ^ s * ∑ p : Fin (models σ).dim × Fin (models σ).dim,
        ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ ^ 2 := by
      simp only [H, ← Finset.mul_sum]
    rw [hB_eq, hH_eq, mul_pow, mul_pow, hwt_sq]
    calc
      d ^ 2 * (base ^ (t - s) * base ^ s) *
          (∑ p : Fin (models σ).dim × Fin (models σ).dim,
            ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖) ^ 2
          ≤ d ^ 2 * (base ^ (t - s) * base ^ s) *
              (d ^ 2 * ∑ p : Fin (models σ).dim × Fin (models σ).dim,
                ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (d ^ 3 * base ^ (t - s)) *
            (d * base ^ s * ∑ p : Fin (models σ).dim × Fin (models σ).dim,
              ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ ^ 2) := by ring
  calc
    B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB0).symm
    _ ≤ Real.sqrt ((d ^ 3 * base ^ (t - s)) * H) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (d ^ 3 * base ^ (t - s)) * Real.sqrt H := Real.sqrt_mul (by positivity) H

/-- Summability of `H^s_γ` representation blocks. -/
private theorem summable_sobolev_blocks (f : SobolevSpace models γ s A) :
    Summable fun σ : ι ↦
      ∑ p : Fin (models σ).dim × Fin (models σ).dim,
        ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ s *
          ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ ^ 2 := by
  have hsum := (memSobolevSpace_iff_summable models γ s f.toLp).mp f.property
  have h2 := ((summable_sigma_of_nonneg (fun _ ↦ by positivity)).mp hsum).2
  simpa only [tsum_fintype] using h2

/-- **Sobolev-to-Barron membership**: if
`κ₃ = ∑' σ, d_σ^3 (1 + γ(σ)^2)^(t - s)` is summable and `f ∈ H^s_γ(G, A)`, then
`lpTwoToOne f.toLp ∈ 𝔅^t_γ(G, A)`. -/
theorem memSpectralBarronSpace_lpTwoToOne {t : ℝ}
    (hκ₃ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s))
    (f : SobolevSpace models γ s A) :
    MemSpectralBarronSpace models γ t (lpTwoToOne f.toLp) := by
  rw [memSpectralBarronSpace_iff_summable]
  refine (summable_sigma_of_nonneg (fun x ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ t x.1).le)
      (norm_nonneg _))).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  simp_rw [tsum_fintype]
  refine ((hκ₃.add (summable_sobolev_blocks f)).div_const 2).of_nonneg_of_le
    (fun σ ↦ Finset.sum_nonneg fun p _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ t σ).le) (norm_nonneg _))
    fun σ ↦ ?_
  let u : ℝ := Real.sqrt (((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s))
  let v : ℝ := Real.sqrt (∑ p : Fin (models σ).dim × Fin (models σ).dim,
    ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ s *
      ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ ^ 2)
  have huv : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by linarith [sq_nonneg (u - v)]
  rw [Real.sq_sqrt (by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)] at huv
  exact (sobolev_block_bound (t := t) f σ).trans huv

/-- View `f ∈ H^s_γ(G, A)` as an element of `𝔅^t_γ(G, A)` when
`∑' σ, d_σ^3 (1 + γ(σ)^2)^(t - s)` is summable. -/
noncomputable def toSpectralBarron {t : ℝ}
    (hκ₃ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s))
    (f : SobolevSpace models γ s A) : SpectralBarronSpace models γ t A :=
  ⟨lpTwoToOne f.toLp, memSpectralBarronSpace_lpTwoToOne hκ₃ f⟩

@[simp] theorem toLp_toSpectralBarron {t : ℝ}
    (hκ₃ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s))
    (f : SobolevSpace models γ s A) :
    (toSpectralBarron hκ₃ f).toLp = lpTwoToOne f.toLp := by
  unfold toSpectralBarron; rfl

/-- **Sharp Sobolev-to-Barron norm inequality**:
`‖f‖_{𝔅^t_γ} ≤ √(∑' σ, d_σ^3 (1 + γ(σ)^2)^(t - s)) * ‖f‖_{H^s_γ}`.

Note: the proof of Theorem 3.9 in Subsection 3.3 (`lines 412--423`) of `arXiv:2512.12382v4`
omits the block cardinality factor `d_σ^2` from `∑_{i,j=1}^{d_σ} 1^2 = d_σ^2` when applying
Cauchy--Schwarz over matrix indices, obtaining `κ = ∑_σ d_σ (1 + γ(σ)^2)^(t - s)` instead of
`κ₃ = ∑_σ d_σ^3 (1 + γ(σ)^2)^(t - s)` (see `README.md`, `## Formalization Notes`). -/
theorem norm_toSpectralBarron_le {t : ℝ}
    (hκ₃ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s))
    (f : SobolevSpace models γ s A) :
    ‖toSpectralBarron hκ₃ f‖ ≤
      Real.sqrt (∑' σ : ι, ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)) * ‖f‖ := by
  let κ₃ : ℝ := ∑' σ : ι, ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)
  let H : ι → ℝ := fun σ ↦ ∑ p : Fin (models σ).dim × Fin (models σ).dim,
    ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ s *
      ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖ ^ 2
  have hH_sum : Summable H := summable_sobolev_blocks f
  have hH_all := (memSobolevSpace_iff_summable models γ s f.toLp).mp f.property
  have hH_tsum : (∑' σ : ι, H σ) = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_tsum, hH_all.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    simp_rw [H, tsum_fintype]
  have hB_all := summable_barron_entries (toSpectralBarron hκ₃ f).property
  simp only [toLp_toSpectralBarron] at hB_all
  rw [SpectralBarronSpace.norm_eq_tsum]; simp only [toLp_toSpectralBarron]
  rw [hB_all.tsum_sigma' (fun _ ↦ Summable.of_finite)]; simp_rw [tsum_fintype]
  refine Real.tsum_le_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ t _).le)
      (norm_nonneg _)) fun S ↦ ?_
  let u : ι → ℝ := fun σ ↦ Real.sqrt (((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s))
  let v : ι → ℝ := fun σ ↦ Real.sqrt (H σ)
  have hcs_fin : ∑ σ ∈ S, u σ * v σ ≤
      Real.sqrt (∑ σ ∈ S, u σ ^ 2) * Real.sqrt (∑ σ ∈ S, v σ ^ 2) :=
    calc
      ∑ σ ∈ S, u σ * v σ = Real.sqrt ((∑ σ ∈ S, u σ * v σ) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm
      _ ≤ Real.sqrt ((∑ σ ∈ S, u σ ^ 2) * ∑ σ ∈ S, v σ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S u v)
      _ = Real.sqrt (∑ σ ∈ S, u σ ^ 2) * Real.sqrt (∑ σ ∈ S, v σ ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hu_tsum : ∑ σ ∈ S, u σ ^ 2 ≤ κ₃ := by
    have heq : (fun σ ↦ u σ ^ 2) = fun σ ↦ ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s) :=
      funext fun _ ↦ Real.sq_sqrt (by positivity)
    rw [heq]; exact hκ₃.sum_le_tsum S (fun _ _ ↦ by positivity)
  have hv_tsum : ∑ σ ∈ S, v σ ^ 2 ≤ ‖f‖ ^ 2 := by
    have heq : (fun σ ↦ v σ ^ 2) = H :=
      funext fun _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [heq, ← hH_tsum]
    exact hH_sum.sum_le_tsum S (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  calc
    (∑ σ ∈ S, ∑ p : Fin (models σ).dim × Fin (models σ).dim,
        ((models σ).dim : ℝ) * barronWeight γ t σ *
          ‖fourierCoeffBasis (lpTwoToOne f.toLp) (models σ) p.1 p.2‖)
        ≤ Real.sqrt (∑ σ ∈ S, u σ ^ 2) * Real.sqrt (∑ σ ∈ S, v σ ^ 2) :=
      (Finset.sum_le_sum fun σ _ ↦ sobolev_block_bound (t := t) f σ).trans hcs_fin
    _ ≤ Real.sqrt κ₃ * Real.sqrt (‖f‖ ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hu_tsum) (Real.sqrt_le_sqrt hv_tsum)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt κ₃ * ‖f‖ := by rw [Real.sqrt_sq (norm_nonneg' f)]

/-- **Continuous embedding `H^s_γ(G, A) →L[ℂ] 𝔅^t_γ(G, A)`** under the summability condition
`κ₃ = ∑' σ, d_σ^3 (1 + γ(σ)^2)^(t - s) < ∞`. -/
noncomputable def sobolevToSpectralBarronCLM
    (hskel : TauCeti.IsIrrepSkeleton models) {t : ℝ}
    (hκ₃ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SobolevSpace models γ s A →L[ℂ] SpectralBarronSpace models γ t A :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous
    { toFun := toSpectralBarron hκ₃
      map_add' := fun f g ↦ SpectralBarronSpace.ext (lpTwoToOne_add f.toLp g.toLp)
      map_smul' := fun c f ↦ SpectralBarronSpace.ext (lpTwoToOne_smul c f.toLp) }
    (Real.sqrt (∑' σ : ι, ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)))
    (norm_toSpectralBarron_le hκ₃)

@[simp] theorem sobolevToSpectralBarronCLM_apply
    (hskel : TauCeti.IsIrrepSkeleton models) {t : ℝ}
    (hκ₃ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s))
    (f : SobolevSpace models γ s A) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    sobolevToSpectralBarronCLM hskel hκ₃ f = toSpectralBarron hκ₃ f := by
  unfold sobolevToSpectralBarronCLM; rfl

/-- Operator norm bound `‖sobolevToSpectralBarronCLM hskel hκ₃‖ ≤ √κ₃`. -/
theorem norm_sobolevToSpectralBarronCLM_le
    (hskel : TauCeti.IsIrrepSkeleton models) {t : ℝ}
    (hκ₃ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    ‖sobolevToSpectralBarronCLM (models := models) (γ := γ) (A := A) hskel hκ₃‖ ≤
      Real.sqrt (∑' σ : ι, ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)) :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) (norm_toSpectralBarron_le hκ₃)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem dim_cube_weight_le {t d_max : ℝ} (hd0 : 0 ≤ d_max)
    (hd : ∀ σ : ι, ((models σ).dim : ℝ) ≤ d_max) (σ : ι) :
    ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s) ≤
      d_max ^ 2 * (((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s)) := by
  have hd_sq : ((models σ).dim : ℝ) ^ 2 ≤ d_max ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hd0]; exact hd σ)
  calc
    ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)
        = ((models σ).dim : ℝ) ^ 2 * (((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s)) := by ring
    _ ≤ d_max ^ 2 * (((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s)) :=
      mul_le_mul_of_nonneg_right hd_sq (by positivity)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- When representation dimensions are uniformly bounded by `d_max`, summability of
`∑_σ d_σ (1 + γ(σ)^2)^(t - s)` implies summability of `∑_σ d_σ^3 (1 + γ(σ)^2)^(t - s)`. -/
theorem summable_dim_cube_of_dim_le {t d_max : ℝ}
    (hd0 : 0 ≤ d_max) (hd : ∀ σ : ι, ((models σ).dim : ℝ) ≤ d_max)
    (hκ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s)) :
    Summable fun σ : ι ↦ ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s) :=
  (hκ.mul_left (d_max ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) (dim_cube_weight_le hd0 hd)

/-- **Bounded-dimension Sobolev embedding bound**: when `d_σ ≤ d_max` for all `σ`,
`‖f‖_{𝔅^t_γ} ≤ d_max * √(∑' σ, d_σ (1 + γ(σ)^2)^(t - s)) * ‖f‖_{H^s_γ}`. -/
theorem norm_toSpectralBarron_le_of_dim_le {t d_max : ℝ}
    (hd0 : 0 ≤ d_max) (hd : ∀ σ : ι, ((models σ).dim : ℝ) ≤ d_max)
    (hκ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s))
    (f : SobolevSpace models γ s A) :
    ‖toSpectralBarron (summable_dim_cube_of_dim_le hd0 hd hκ) f‖ ≤
      d_max * Real.sqrt (∑' σ : ι, ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s)) * ‖f‖ := by
  have hκ₃ := summable_dim_cube_of_dim_le hd0 hd hκ
  have htsum_le :
      (∑' σ : ι, ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)) ≤
        d_max ^ 2 * ∑' σ : ι, ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (dim_cube_weight_le hd0 hd) hκ₃ (hκ.mul_left (d_max ^ 2))
  have hsqrt_le :
      Real.sqrt (∑' σ : ι, ((models σ).dim : ℝ) ^ 3 * (1 + γ σ ^ 2) ^ (t - s)) ≤
        d_max * Real.sqrt (∑' σ : ι, ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s)) :=
    (Real.sqrt_le_sqrt htsum_le).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg d_max), Real.sqrt_sq hd0])
  exact (norm_toSpectralBarron_le hκ₃ f).trans
    (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg' f))

/-- **Abelian Sobolev embedding bound**: when every irreducible representation has dimension `1`,
`‖f‖_{𝔅^t_γ} ≤ √(∑' σ, d_σ (1 + γ(σ)^2)^(t - s)) * ‖f‖_{H^s_γ}`. -/
theorem norm_toSpectralBarron_le_abelian {t : ℝ} (hd1 : ∀ σ : ι, (models σ).dim = 1)
    (hκ : Summable fun σ : ι ↦ ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s))
    (f : SobolevSpace models γ s A) :
    ‖toSpectralBarron
        (summable_dim_cube_of_dim_le zero_le_one (fun σ ↦ by simp [hd1 σ]) hκ) f‖ ≤
      Real.sqrt (∑' σ : ι, ((models σ).dim : ℝ) * (1 + γ σ ^ 2) ^ (t - s)) * ‖f‖ := by
  simpa using norm_toSpectralBarron_le_of_dim_le zero_le_one (fun σ ↦ by simp [hd1 σ]) hκ f

end SobolevSpace

/-! #### Continuous embedding `𝔅^s_γ(G, A) →L[ℂ] L^∞(G, A)` for `s ≥ 0` -/

section LInfinityEmbedding

variable {s : ℝ}

/-- The `L^∞(G, A)` class represented by the continuous Fourier synthesis of `f ∈ 𝔅^s_γ(G, A)`
for `s ≥ 0`. -/
noncomputable def SpectralBarronSpace.toLpTop (hs : 0 ≤ s)
    (f : SpectralBarronSpace models γ s A) : MeasureTheory.Lp A ⊤ (TauCeti.haarProb G) :=
  continuousMapToLp ⊤ (fourierSynthesisCont
    ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩)

theorem SpectralBarronSpace.toLpTop_def (hs : 0 ≤ s)
    (f : SpectralBarronSpace models γ s A) :
    SpectralBarronSpace.toLpTop hs f =
      continuousMapToLp ⊤ (fourierSynthesisCont
        ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩) := by
  unfold SpectralBarronSpace.toLpTop; rfl

/-- For `s ≥ 0`, `SpectralBarronSpace.toLpTop hs f` agrees almost everywhere with `f.toLp`. -/
theorem SpectralBarronSpace.coeFn_toLpTop (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) (f : SpectralBarronSpace models γ s A) :
    (SpectralBarronSpace.toLpTop hs f : G → A) =ᵐ[TauCeti.haarProb G] f.toLp := by
  let φ : AssiamouaSpace models 1 A :=
    ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩
  have h1_ae :
      (continuousMapToLp 1 (fourierSynthesisCont φ) : G → A) =ᵐ[TauCeti.haarProb G] f.toLp := by
    rw [toLp_fourierSynthesisCont_eq hskel φ
      (fun σ j i ↦ fourierSesqOfLp_apply_basis models f.toLp σ i j)]
  rw [SpectralBarronSpace.toLpTop_def]
  filter_upwards [coeFn_continuousMapToLp ⊤ (fourierSynthesisCont φ),
    coeFn_continuousMapToLp 1 (fourierSynthesisCont φ), h1_ae] with x htop h1' h1f
  exact htop.trans (h1'.symm.trans h1f)

/-- **Pointwise / `L^∞` norm bound**: `‖f‖_{L^∞} ≤ ‖f‖_{𝔅^s_γ}` for `s ≥ 0`. -/
theorem SpectralBarronSpace.norm_toLpTop_le (hs : 0 ≤ s)
    (f : SpectralBarronSpace models γ s A) : ‖SpectralBarronSpace.toLpTop hs f‖ ≤ ‖f‖ := by
  let φ : AssiamouaSpace models 1 A :=
    ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩
  have hφ_le : ‖φ‖ ≤ ‖f‖ := by
    have hp := (memAssiamouaSpace_one_iff_summable _).mp (f.property.memAssiamouaSpace_one hs)
    simp only [fourierSesqOfLp_apply_basis] at hp
    rw [AssiamouaSpace.norm_one_eq_tsum, SpectralBarronSpace.norm_eq_tsum]
    simp only [φ, fourierSesqOfLp_apply_basis]
    refine Summable.tsum_le_tsum (fun x ↦ ?_) hp
      ((memSpectralBarronSpace_iff_summable models γ s f.toLp).mp f.property)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_barronWeight γ hs x.1)) (norm_nonneg _)
  rw [SpectralBarronSpace.toLpTop_def]
  exact (norm_continuousMapToLp_le ⊤ (fourierSynthesisCont φ)).trans
    ((norm_fourierSynthesisCont_le φ).trans hφ_le)

/-- **Continuous embedding `𝔅^s_γ(G, A) →L[ℂ] L^∞(G, A)`** for `s ≥ 0`. -/
noncomputable def SpectralBarronSpace.toLpTopCLM
    (hskel : TauCeti.IsIrrepSkeleton models) (hs : 0 ≤ s) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace models γ s A →L[ℂ] MeasureTheory.Lp A ⊤ (TauCeti.haarProb G) :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous
    { toFun := SpectralBarronSpace.toLpTop hs
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [SpectralBarronSpace.coeFn_toLpTop hskel hs (f + g),
          Lp.coeFn_add (SpectralBarronSpace.toLpTop hs f) (SpectralBarronSpace.toLpTop hs g),
          Lp.coeFn_add f.toLp g.toLp, SpectralBarronSpace.coeFn_toLpTop hskel hs f,
          SpectralBarronSpace.coeFn_toLpTop hskel hs g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, SpectralBarronSpace.toLp_add, h3, Pi.add_apply, h4, h5])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [SpectralBarronSpace.coeFn_toLpTop hskel hs (c • f),
          Lp.coeFn_smul c (SpectralBarronSpace.toLpTop hs f),
          Lp.coeFn_smul c f.toLp, SpectralBarronSpace.coeFn_toLpTop hskel hs f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, SpectralBarronSpace.toLp_smul] at h1 ⊢
        rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4]) }
    1 (fun f ↦ (SpectralBarronSpace.norm_toLpTop_le hs f).trans_eq (one_mul _).symm)

@[simp] theorem SpectralBarronSpace.toLpTopCLM_apply
    (hskel : TauCeti.IsIrrepSkeleton models) (hs : 0 ≤ s) (f : SpectralBarronSpace models γ s A) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace.toLpTopCLM hskel hs f = SpectralBarronSpace.toLpTop hs f := by
  unfold SpectralBarronSpace.toLpTopCLM; rfl

/-- Operator norm bound `‖toLpTopCLM hskel hs‖ ≤ 1` for `s ≥ 0`. -/
theorem SpectralBarronSpace.norm_toLpTopCLM_le (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    ‖SpectralBarronSpace.toLpTopCLM (models := models) (γ := γ) (A := A) hskel hs‖ ≤ 1 :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous_norm_le _ zero_le_one
    (fun f ↦ (SpectralBarronSpace.norm_toLpTop_le hs f).trans_eq (one_mul _).symm)

end LInfinityEmbedding
end SobolevEmbeddings
end Papers.arxiv_2512_12382
