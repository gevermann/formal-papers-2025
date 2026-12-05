module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario P. Maletzki,
"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits", arXiv:2511.16489 (v1), https://arxiv.org/abs/2511.16489.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Papers.arxiv_2511_16489.PoissonKernel
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence

/-!
# Isometric Algebra Embedding of $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$

This module formalizes Section 2 (and the radial boundary-value map of Section 3) of Mario P.
Maletzki, *"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without
non-tangential limits"* (`arXiv:2511.16489v1`).

Using Hahn--Banach duality $(L^1(\mathbb{T}))^* \cong L^\infty(\mathbb{T})$ and the
$L^1(\mathbb{T})$ approximate identity property of the Poisson kernel, we prove that the linear
span of $\{P_z\}_{z \in \mathbb{D}}$ is dense in $L^1(\mathbb{T})$, extract unique radial boundary
representatives $u^* \in L^\infty(\mathbb{T})$ via weak-$*$ sequential compactness in the closed
dual ball, establish the linear isometry $h^\infty_{\mathbb{C}}(\mathbb{D}) \toₗᵢ[\mathbb{C}]
L^\infty(\mathbb{T})$, and prove that its restriction to $H^\infty(\mathbb{D})$ is an isometric
$\mathbb{C}$-algebra homomorphism $H^\infty(\mathbb{D}) \hookrightarrow L^\infty(\mathbb{T})$.

## Main declarations

* `BoundedHarmonicDisk`, `instCompleteSpaceBoundedHarmonicDisk`, `hInftyToBoundedHarmonic`: the
  complex Banach space $h^\infty_{\mathbb{C}}(\mathbb{D})$ of bounded complex-valued harmonic
  functions on $\mathbb{D} = B(0, 1)$ and the canonical linear isometric embedding
  $H^\infty(\mathbb{D}) \hookrightarrow h^\infty_{\mathbb{C}}(\mathbb{D})$.
* `topologicalClosure_span_diskPoissonKernelL1_eq_top`: density of the linear span of
  $\{P_z\}_{z \in \mathbb{D}}$ in $L^1(\mathbb{T})$.
* `radialSliceLinfty`, `norm_radialSliceLinfty_le`: radial dilations $u_r \in L^\infty(\mathbb{T})$
  for $u \in h^\infty_{\mathbb{C}}(\mathbb{D})$ and $0 \le r < 1$.
* `existsUnique_boundaryLinfty_of_boundedHarmonic`, `harmonicBoundaryLinearIsometry`,
  `integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry`,
  `intervalIntegral_harmonicBoundaryLinearIsometry`: unique boundary representation
  $u(r e^{i\sigma}) = \frac{1}{2\pi}\int_{-\pi}^{\pi} u^*(e^{it}) P_r(\sigma - t)\,dt$ and
  linear isometry $u \mapsto u^*$.
* `hInftyBoundaryHom`, `isometry_hInftyBoundaryHom`, `norm_hInftyBoundaryHom`,
  `intervalIntegral_hInftyBoundaryHom`, `existsUnique_boundaryLinfty_of_hInfty`: the isometric
  $\mathbb{C}$-algebra homomorphism $H^\infty(\mathbb{D}) \toₐ[\mathbb{C}] L^\infty(\mathbb{T})$.

## Source correspondence

* Section 2, Lemma 2 (lines 230--235): `topologicalClosure_span_diskPoissonKernelL1_eq_top`.
* Section 2, Theorem 1 (lines 225--245, `\label{boundary-behaviour}`):
  `existsUnique_boundaryLinfty_of_boundedHarmonic`, `harmonicBoundaryLinearIsometry`,
  `intervalIntegral_harmonicBoundaryLinearIsometry`, `hInftyBoundaryHom`,
  `isometry_hInftyBoundaryHom`, `norm_hInftyBoundaryHom`, `intervalIntegral_hInftyBoundaryHom`,
  `existsUnique_boundaryLinfty_of_hInfty`.
* Section 3, extension of the boundary-value map to $h^\infty_{\mathbb{C}}(\mathbb{D})$ (lines
  249--256, `\label{isometria h(D)}`): `BoundedHarmonicDisk`, `hInftyToBoundedHarmonic`,
  `harmonicBoundaryLinearIsometry`.

## Formalization Notes

* In Section 3 (`\label{isometria h(D)}`, lines 249--256 of `arXiv:2511.16489v1`), the
  boundary-value map $u \mapsto u^*$ on $h^\infty_{\mathbb{C}}(\mathbb{D})$ is a linear isometry
  (`LinearIsometry`) rather than an algebra homomorphism, whereas its restriction
  `hInftyBoundaryHom` to $H^\infty(\mathbb{D})$ is an isometric algebra homomorphism.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Probability
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2511_16489

local instance instFactOneLeTop : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩

local instance instFactOneNeTop : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

/-! ### 1. Bounded Harmonic Functions on $\mathbb{D}$ and Inclusion of $H^\infty(\mathbb{D})$ -/

/-- The complex Banach subspace $h^\infty_{\mathbb{C}}(\mathbb{D}) \subseteq C_b(\mathbb{D},
\mathbb{C})$ of bounded continuous functions on $\mathbb{D} = B(0, 1)$ whose zero-extension is
complex-valued harmonic on $\mathbb{D}$. -/
def BoundedHarmonicDisk : Submodule ℂ (ball (0 : ℂ) 1 →ᵇ ℂ) where
  carrier := {u : ball (0 : ℂ) 1 →ᵇ ℂ | HarmonicOnNhd (bcfZeroExtend u) (ball 0 1)}
  add_mem' {u v} hu hv := by
    intro z hz
    have heq : bcfZeroExtend (u + v) =ᶠ[𝓝 z] fun w ↦ bcfZeroExtend u w + bcfZeroExtend v w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [bcfZeroExtend_of_mem _ hw, bcfZeroExtend_of_mem _ hw, bcfZeroExtend_of_mem _ hw]
      rfl
    exact (harmonicAt_congr_nhds heq).mpr ((hu z hz).add (hv z hz))
  zero_mem' := by
    intro z hz
    have heq : bcfZeroExtend (0 : ball (0 : ℂ) 1 →ᵇ ℂ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [bcfZeroExtend_of_mem _ hw]
      rfl
    exact (harmonicAt_congr_nhds heq).mpr (harmonicAt_const 0)
  smul_mem' c {u} hu := by
    intro z hz
    have heq : bcfZeroExtend (c • u) =ᶠ[𝓝 z]
        fun w ↦ ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ) (bcfZeroExtend u w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [bcfZeroExtend_of_mem _ hw, bcfZeroExtend_of_mem _ hw]
      rfl
    exact (harmonicAt_congr_nhds heq).mpr
      ((hu z hz).comp_CLM ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ))

/-- Membership characterization for `BoundedHarmonicDisk`. -/
@[simp, grind =]
theorem mem_BoundedHarmonicDisk_iff {u : ball (0 : ℂ) 1 →ᵇ ℂ} :
    u ∈ BoundedHarmonicDisk ↔ HarmonicOnNhd (bcfZeroExtend u) (ball 0 1) := by
  rw [BoundedHarmonicDisk]
  rfl

/-- Explicit carrier formula for `BoundedHarmonicDisk`. -/
theorem boundedHarmonicDisk_def :
    (BoundedHarmonicDisk : Set (ball (0 : ℂ) 1 →ᵇ ℂ)) =
      {u : ball (0 : ℂ) 1 →ᵇ ℂ | HarmonicOnNhd (bcfZeroExtend u) (ball 0 1)} := by
  rw [BoundedHarmonicDisk]
  rfl

/-- Norm-closedness of $h^\infty_{\mathbb{C}}(\mathbb{D})$ inside $C_b(\mathbb{D}, \mathbb{C})$. -/
theorem isClosed_BoundedHarmonicDisk :
    IsClosed (BoundedHarmonicDisk : Set (ball (0 : ℂ) 1 →ᵇ ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro U u hU hlim
  have hunif : TendstoUniformlyOn (fun n ↦ bcfZeroExtend (U n)) (bcfZeroExtend u) atTop
      (ball 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn z hz
    rw [bcfZeroExtend_of_mem u hz, bcfZeroExtend_of_mem (U n) hz, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨z, hz⟩).trans_lt hn
  have hre_unif : TendstoUniformlyOn (fun n ↦ Complex.reCLM ∘ bcfZeroExtend (U n))
      (Complex.reCLM ∘ bcfZeroExtend u) atTop (ball 0 1) :=
    Complex.reCLM.uniformContinuous.comp_tendstoUniformlyOn hunif
  have him_unif : TendstoUniformlyOn (fun n ↦ Complex.imCLM ∘ bcfZeroExtend (U n))
      (Complex.imCLM ∘ bcfZeroExtend u) atTop (ball 0 1) :=
    Complex.imCLM.uniformContinuous.comp_tendstoUniformlyOn hunif
  have hre : HarmonicOnNhd (Complex.reCLM ∘ bcfZeroExtend u) (ball 0 1) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun n ↦ ((mem_BoundedHarmonicDisk_iff.mp (hU n)).comp_CLM
        Complex.reCLM))
      hre_unif.tendstoLocallyUniformlyOn
  have him : HarmonicOnNhd (Complex.imCLM ∘ bcfZeroExtend u) (ball 0 1) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun n ↦ ((mem_BoundedHarmonicDisk_iff.mp (hU n)).comp_CLM
        Complex.imCLM))
      him_unif.tendstoLocallyUniformlyOn
  rw [SetLike.mem_coe, mem_BoundedHarmonicDisk_iff]
  intro z hz
  let mulICLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  have heq : bcfZeroExtend u =
      fun w ↦ Complex.ofRealCLM ((Complex.reCLM ∘ bcfZeroExtend u) w) +
        mulICLM ((Complex.imCLM ∘ bcfZeroExtend u) w) := by
    ext w
    simp [mulICLM, Complex.re_add_im]
  rw [heq]
  exact ((hre z hz).comp_CLM Complex.ofRealCLM).add ((him z hz).comp_CLM mulICLM)

/-- Complete complex Banach-space instance on $h^\infty_{\mathbb{C}}(\mathbb{D})$. -/
instance instCompleteSpaceBoundedHarmonicDisk : CompleteSpace BoundedHarmonicDisk :=
  isClosed_BoundedHarmonicDisk.completeSpace_coe

/-- Canonical linear isometric embedding $H^\infty(\mathbb{D}) \hookrightarrow
h^\infty_{\mathbb{C}}(\mathbb{D})$. -/
def hInftyToBoundedHarmonic :
    HInftyBanachAlg (ball (0 : ℂ) 1) →ₗᵢ[ℂ] BoundedHarmonicDisk where
  toFun f := ⟨f.1, mem_BoundedHarmonicDisk_iff.mpr fun z hz ↦
    ((f.2.analyticOnNhd isOpen_ball z hz).harmonicAt)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem coe_hInftyToBoundedHarmonic (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (hInftyToBoundedHarmonic f : ball (0 : ℂ) 1 →ᵇ ℂ) = f.1 := by
  rw [hInftyToBoundedHarmonic]
  rfl

/-- `BoundedHarmonicDisk` is nontrivial (witnessed by the constant function `1`). -/
instance instNontrivialBoundedHarmonicDisk : Nontrivial BoundedHarmonicDisk :=
  ⟨⟨hInftyToBoundedHarmonic 1, 0, fun h ↦ by
    have h0 := congrArg (fun u : BoundedHarmonicDisk ↦ u.1 ⟨0, mem_ball_self zero_lt_one⟩) h
    exact one_ne_zero h0⟩⟩

/-! ### 2. Density of $\mathrm{span}\{P_z\}_{z \in \mathbb{D}}$ in $L^1(\mathbb{T})$ -/

private theorem eq_top_of_isClosed_of_forall_dual_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (K : Submodule ℂ E) (hK : IsClosed (K : Set E))
    (hdual : ∀ φ : StrongDual ℂ E, (∀ x ∈ K, φ x = 0) → φ = 0) :
    K = ⊤ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x : E, x ∉ K := by
    by_contra hall
    push Not at hall
    exact hne (Submodule.eq_top_iff'.mpr hall)
  have hq_ne : ‖(Submodule.Quotient.mk x : E ⧸ K)‖ ≠ 0 := by
    have hcl : closure (K.toAddSubgroup : Set E) = (K : Set E) := hK.closure_eq
    change ‖(QuotientAddGroup.mk x : E ⧸ K.toAddSubgroup)‖ ≠ 0
    rwa [ne_eq, QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure, hcl, SetLike.mem_coe]
  obtain ⟨g, -, hgx⟩ := exists_dual_vector (𝕜 := ℂ) (Submodule.Quotient.mk x : E ⧸ K) hq_ne
  let φ : StrongDual ℂ E := g.comp K.mkQL
  have hφ0 : ∀ y ∈ K, φ y = 0 := fun y hy ↦ by
    simp [φ, Submodule.mkQL_apply, (Submodule.Quotient.mk_eq_zero K).mpr hy]
  have hφ_eq : φ = 0 := hdual φ hφ0
  have hφx : φ x = 0 := by rw [hφ_eq]; rfl
  have hgx_ne : g (Submodule.Quotient.mk x : E ⧸ K) ≠ 0 := by
    rw [hgx]
    exact Complex.ofReal_ne_zero.mpr hq_ne
  exact hgx_ne hφx

private def linftyToL1Circle (f : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    Lp ℂ 1 (uniformSphereMeasure ℂ) :=
  ((Lp.memLp f).mono_exponent le_top).toLp f

private lemma coeFn_linftyToL1Circle (f : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    ⇑(linftyToL1Circle f) =ᵐ[uniformSphereMeasure ℂ] ⇑f :=
  MemLp.coeFn_toLp _

private lemma linftyToL1Circle_eq_zero_iff {f : Lp ℂ ∞ (uniformSphereMeasure ℂ)} :
    linftyToL1Circle f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [coeFn_linftyToL1Circle f,
      Lp.coeFn_zero (E := ℂ) (p := 1) (μ := uniformSphereMeasure ℂ),
      Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := uniformSphereMeasure ℂ)] with ζ h1 h2 h3
    have hval : linftyToL1Circle f ζ = (0 : Lp ℂ 1 (uniformSphereMeasure ℂ)) ζ := by rw [h]
    rw [h1, h2] at hval
    exact hval.trans h3.symm
  · rintro rfl
    apply Lp.ext
    filter_upwards [coeFn_linftyToL1Circle 0,
      Lp.coeFn_zero (E := ℂ) (p := 1) (μ := uniformSphereMeasure ℂ),
      Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := uniformSphereMeasure ℂ)] with ζ h1 h2 h3
    rw [h1, h3, h2]

/-- **Density of Poisson kernels in $L^1(\mathbb{T})$**: the closed linear span of
$\{P_z\}_{z \in \mathbb{D}}$ is all of $L^1(\mathbb{T})$. -/
theorem topologicalClosure_span_diskPoissonKernelL1_eq_top :
    (Submodule.span ℂ (Set.range diskPoissonKernelL1)).topologicalClosure = ⊤ := by
  set S : Submodule ℂ (Lp ℂ 1 (uniformSphereMeasure ℂ)) :=
    Submodule.span ℂ (Set.range diskPoissonKernelL1)
  refine eq_top_of_isClosed_of_forall_dual_eq_zero S.topologicalClosure
    S.isClosed_topologicalClosure fun φ hφ ↦ ?_
  let Φ := Lp.dualEquivOfHolderConjugate ℂ (uniformSphereMeasure ℂ) ∞ 1 ENNReal.one_ne_top
  set f : Lp ℂ ∞ (uniformSphereMeasure ℂ) := Φ.symm φ
  have hf_ker : ∀ z : ball (0 : ℂ) 1,
      ∫ ζ : Circle, f ζ * (diskPoissonKernelCircle z.1 ζ : ℂ) ∂(uniformSphereMeasure ℂ) = 0 := by
    intro z
    have hzS : diskPoissonKernelL1 z ∈ S.topologicalClosure :=
      Submodule.le_topologicalClosure S (Submodule.subset_span ⟨z, rfl⟩)
    have hφz : φ (diskPoissonKernelL1 z) = 0 := hφ _ hzS
    have hdual_z : ∫ ζ : Circle, f ζ * diskPoissonKernelL1 z ζ ∂(uniformSphereMeasure ℂ) = 0 := by
      change ∫ ζ, Φ.symm φ ζ * diskPoissonKernelL1 z ζ ∂(uniformSphereMeasure ℂ) = 0
      rw [Lp.integral_dualEquivOfHolderConjugate_symm_mul]
      exact hφz
    refine Eq.trans ?_ hdual_z
    refine integral_congr_ae ?_
    filter_upwards [coeFn_diskPoissonKernelL1 z] with (ζ : Circle) hζ
    have hζ' : diskPoissonKernelL1 z ζ = (diskPoissonKernelCircle z.1 ζ : ℂ) := hζ
    rw [hζ']
  have hconv_zero : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      unitCirclePoissonConvL1 r (linftyToL1Circle f) = 0 := by
    intro r hr0 hr1
    apply Lp.ext
    filter_upwards [coeFn_unitCirclePoissonConvL1 r (linftyToL1Circle f),
      Lp.coeFn_zero (E := ℂ) (p := 1) (μ := uniformSphereMeasure ℂ)] with (ζ : Circle) h1 h2
    have h1' : unitCirclePoissonConvL1 r (linftyToL1Circle f) ζ =
        unitCirclePoissonConv r (fun ξ : Circle ↦ linftyToL1Circle f ξ) ζ := h1
    have h2' : (0 : Lp ℂ 1 (uniformSphereMeasure ℂ)) ζ = 0 := h2
    rw [h1', h2', unitCirclePoissonConv_def]
    have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
    simp only [habs, ↓reduceIte]
    have hz : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
      exact hr1
    have hint_eq :
        (∫ ξ : Circle, linftyToL1Circle f ξ *
            (diskPoissonKernelCircle ((r : ℂ) * (ζ : ℂ)) ξ : ℂ) ∂(uniformSphereMeasure ℂ)) =
          ∫ ξ : Circle, f ξ *
            (diskPoissonKernelCircle ((r : ℂ) * (ζ : ℂ)) ξ : ℂ) ∂(uniformSphereMeasure ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_linftyToL1Circle f] with (ξ : Circle) hξ
      have hξ' : linftyToL1Circle f ξ = f ξ := hξ
      rw [hξ']
    rw [hint_eq]
    exact hf_ker ⟨(r : ℂ) * (ζ : ℂ), hz⟩
  have hlim0 : Tendsto (fun r : ℝ ↦ unitCirclePoissonConvL1 r (linftyToL1Circle f))
      (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (hconv_zero hr.1.le hr.2).symm
  have hlimf : Tendsto (fun r : ℝ ↦ unitCirclePoissonConvL1 r (linftyToL1Circle f))
      (𝓝[<] 1) (𝓝 (linftyToL1Circle f)) :=
    tendsto_unitCirclePoissonConvL1 (linftyToL1Circle f)
  have hf1_zero : linftyToL1Circle f = 0 := tendsto_nhds_unique hlimf hlim0
  have hf_zero : f = 0 := linftyToL1Circle_eq_zero_iff.mp hf1_zero
  exact Φ.symm.injective (hf_zero.trans (map_zero Φ.symm).symm)

/-! ### 3. Radial Dilations $u_r \in L^\infty(\mathbb{T})$ and Weak-$*$ Sequential Limit -/

private lemma mul_circle_mem_unitBall {r : ℝ} (hr : |r| < 1) (ζ : Circle) :
    (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
  exact hr

/-- Continuous radial dilation slice $\zeta \mapsto u(r\zeta)$ on `Circle` for $|r| < 1$ (and $0$
otherwise). -/
def radialSliceContinuousMap (u : BoundedHarmonicDisk) (r : ℝ) : C(Circle, ℂ) :=
  by
    classical
    exact if hr : |r| < 1 then
      ⟨fun ζ : Circle ↦ u.1 ⟨(r : ℂ) * (ζ : ℂ), mul_circle_mem_unitBall hr ζ⟩,
        u.1.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
    else 0

private lemma norm_unitCircleToLp_top_le (F : C(Circle, ℂ)) :
    ‖unitCircleToLp ℂ ℂ ∞ F‖ ≤ ‖F‖ := by
  have hbound : ∀ᵐ ζ ∂(uniformSphereMeasure ℂ), ‖unitCircleToLp ℂ ℂ ∞ F ζ‖ ≤ ‖F‖ := by
    filter_upwards [coeFn_unitCircleToLp (𝕜 := ℂ) (E := ℂ) (p := ∞) F] with ζ hζ
    have hζ' : unitCircleToLp ℂ ℂ ∞ F ζ = F ζ := hζ
    rw [hζ']
    exact F.norm_coe_le_norm _
  simpa using Lp.norm_le_of_ae_bound (norm_nonneg F) hbound

/-- Radial dilation $u_r \in L^\infty(\mathbb{T})$ of $u \in h^\infty_{\mathbb{C}}(\mathbb{D})$. -/
def radialSliceLinfty (u : BoundedHarmonicDisk) (r : ℝ) : Lp ℂ ∞ (uniformSphereMeasure ℂ) :=
  unitCircleToLp ℂ ℂ ∞ (radialSliceContinuousMap u r)

/-- Explicit definition of `radialSliceLinfty`. -/
theorem radialSliceLinfty_def (u : BoundedHarmonicDisk) (r : ℝ) :
    radialSliceLinfty u r = unitCircleToLp ℂ ℂ ∞ (radialSliceContinuousMap u r) := by
  rw [radialSliceLinfty]

/-- Uniform $L^\infty(\mathbb{T})$ norm bound $\|u_r\|_{L^\infty(\mathbb{T})} \le \|u\|$. -/
theorem norm_radialSliceLinfty_le (u : BoundedHarmonicDisk) (r : ℝ) :
    ‖radialSliceLinfty u r‖ ≤ ‖u‖ := by
  rw [radialSliceLinfty_def]
  refine (norm_unitCircleToLp_top_le _).trans ?_
  refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun ζ ↦ ?_
  classical
  simp only [radialSliceContinuousMap]
  split_ifs with hr
  · exact BoundedContinuousFunction.norm_coe_le_norm u.1 _
  · simp [norm_nonneg]

private lemma coeFn_radialSliceLinfty {u : BoundedHarmonicDisk} {r : ℝ} (hr : |r| < 1) :
    ⇑(radialSliceLinfty u r) =ᵐ[uniformSphereMeasure ℂ]
      fun ζ : Circle ↦ u.1 ⟨(r : ℂ) * (ζ : ℂ), mul_circle_mem_unitBall hr ζ⟩ := by
  rw [radialSliceLinfty_def]
  refine (coeFn_unitCircleToLp (𝕜 := ℂ) (E := ℂ) (p := ∞)
    (radialSliceContinuousMap u r)).trans ?_
  refine Eventually.of_forall fun ζ ↦ ?_
  classical
  simp [radialSliceContinuousMap, hr]

private lemma harmonic_radial_dilation_circle_integral (u : BoundedHarmonicDisk) {r ρ : ℝ}
    (hr0 : 0 ≤ r) (hrρ : r < ρ) (hρ1 : ρ < 1) (σ : ℝ) :
    u.1 ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
          norm_exp_ofReal_mul_I, mul_one]
        exact hrρ.trans hρ1⟩ =
      ∫ ζ : Circle,
        (diskPoissonKernelCircle (((r / ρ : ℝ) : ℂ) * exp ((σ : ℂ) * I)) ζ : ℂ) *
          radialSliceLinfty u ρ ζ ∂(uniformSphereMeasure ℂ) := by
  have hρ0 : 0 < ρ := hr0.trans_lt hrρ
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
  have hz_mem : (r : ℂ) * exp ((σ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
      norm_exp_ofReal_mul_I, mul_one]
    exact hrρ.trans hρ1
  have hform := harmonicOnNhd_unitDisk_poissonIntegral_radial_dilation (u.2) hr0 hrρ hρ1 σ
  rw [bcfZeroExtend_of_mem u.1 hz_mem] at hform
  have hae_int :
      (∫ ζ : Circle,
        (diskPoissonKernelCircle (((r / ρ : ℝ) : ℂ) * exp ((σ : ℂ) * I)) ζ : ℂ) *
          radialSliceLinfty u ρ ζ ∂(uniformSphereMeasure ℂ)) =
      ∫ ζ : Circle,
        (diskPoissonKernelCircle (((r / ρ : ℝ) : ℂ) * exp ((σ : ℂ) * I)) ζ : ℂ) *
          u.1 ⟨(ρ : ℂ) * (ζ : ℂ), mul_circle_mem_unitBall hρ_abs ζ⟩
        ∂(uniformSphereMeasure ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_radialSliceLinfty (u := u) hρ_abs] with (ζ : Circle) hζ
    have hζ' : radialSliceLinfty u ρ ζ =
        u.1 ⟨(ρ : ℂ) * (ζ : ℂ), mul_circle_mem_unitBall hρ_abs ζ⟩ := hζ
    rw [hζ']
  rw [hae_int, integral_uniformSphereMeasure_eq_intervalIntegral_complex, hform]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have ht_mem : (ρ : ℂ) * exp ((t : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le,
      norm_exp_ofReal_mul_I, mul_one]
    exact hρ1
  have hu_eq :
      u.1 ⟨(ρ : ℂ) * exp ((t : ℂ) * I), ht_mem⟩ =
        u.1 ⟨(ρ : ℂ) * (Circle.exp t : ℂ), mul_circle_mem_unitBall hρ_abs (Circle.exp t)⟩ :=
    congrArg u.1 (Subtype.ext (by dsimp only; rw [Circle.coe_exp]))
  rw [bcfZeroExtend_of_mem u.1 ht_mem, diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel, hu_eq,
    mul_comm]

private lemma integrable_diskPoissonKernelCircle_mul (z : ball (0 : ℂ) 1)
    (g : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    Integrable (fun ζ : Circle ↦ (diskPoissonKernelCircle z.1 ζ : ℂ) * g ζ)
      (uniformSphereMeasure ℂ) := by
  have hmem : MemLp (fun ζ : Circle ↦ (diskPoissonKernelCircle z.1 ζ : ℂ)) 1
      (uniformSphereMeasure ℂ) :=
    (Lp.memLp (diskPoissonKernelL1 z)).ae_eq (coeFn_diskPoissonKernelL1 z)
  exact ((Lp.memLp g).integrable_mul hmem).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma integrable_diskPoissonKernelCircle_real (z : ball (0 : ℂ) 1) :
    Integrable (fun ζ : Circle ↦ diskPoissonKernelCircle z.1 ζ) (uniformSphereMeasure ℂ) := by
  let k : ContinuousMap Circle ℝ :=
    ⟨diskPoissonKernelCircle z.1, continuous_diskPoissonKernelCircle (mem_ball_zero_iff.mp z.2)⟩
  have hmem : MemLp (fun ζ : Circle ↦ diskPoissonKernelCircle z.1 ζ) 1 (uniformSphereMeasure ℂ) :=
    (Lp.memLp (unitCircleToLp ℝ ℝ 1 k)).ae_eq
      (coeFn_unitCircleToLp (𝕜 := ℝ) (E := ℝ) (p := 1) k)
  exact memLp_one_iff_integrable.mp hmem

private lemma exists_polar_unitBall (z : ball (0 : ℂ) 1) :
    ∃ (r σ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1),
      z = ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
          norm_exp_ofReal_mul_I, mul_one]
        exact hr1⟩ := by
  refine ⟨‖z.1‖, Complex.arg z.1, norm_nonneg z.1, mem_ball_zero_iff.mp z.2, ?_⟩
  exact Subtype.ext (norm_mul_exp_arg_mul_I z.1).symm

private lemma integral_diskPoissonKernelCircle_real (z : ball (0 : ℂ) 1) :
    ∫ ζ : Circle, diskPoissonKernelCircle z.1 ζ ∂(uniformSphereMeasure ℂ) = 1 := by
  obtain ⟨r, σ, hr0, hr1, rfl⟩ := exists_polar_unitBall z
  rw [integral_uniformSphereMeasure_eq_intervalIntegral_real]
  have hcongr : (∫ t in -Real.pi..Real.pi,
        diskPoissonKernelCircle ((r : ℂ) * exp ((σ : ℂ) * I)) (Circle.exp t)) =
      ∫ t in -Real.pi..Real.pi, unitDiskPoissonKernel r (σ - t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t]
  have hshift : (∫ t in -Real.pi..Real.pi, unitDiskPoissonKernel r (σ - t)) =
      ∫ u in -Real.pi..Real.pi, unitDiskPoissonKernel r u := by
    rw [intervalIntegral.integral_comp_sub_left (unitDiskPoissonKernel r) σ]
    have hper : Function.Periodic (unitDiskPoissonKernel r) (2 * Real.pi) :=
      periodic_unitDiskPoissonKernel r
    have hp1 := hper.intervalIntegral_add_eq (σ - Real.pi) (-Real.pi)
    have heq1 : σ - Real.pi + 2 * Real.pi = σ - -Real.pi := by ring
    have heq2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [heq1, heq2] at hp1
    exact hp1
  rw [hcongr, hshift]
  exact intervalIntegral_unitDiskPoissonKernel hr0 hr1

private lemma coeFn_norm_le_norm (f : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    ∀ᵐ ζ ∂(uniformSphereMeasure ℂ), ‖f ζ‖ ≤ ‖f‖ := by
  simpa only [← toReal_eLpNorm, ← Lp.norm_def] using ae_le_lpNorm_exponent_top (Lp.memLp f)

private lemma exists_boundaryLinfty_of_boundedHarmonic (u : BoundedHarmonicDisk) :
    ∃ ustar : Lp ℂ ∞ (uniformSphereMeasure ℂ),
      ‖ustar‖ ≤ ‖u‖ ∧
      ∀ z : ball (0 : ℂ) 1,
        u.1 z =
          ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ
            ∂(uniformSphereMeasure ℂ) := by
  let E1 := Lp ℂ 1 (uniformSphereMeasure ℂ)
  let Φ := Lp.dualEquivOfHolderConjugate ℂ (uniformSphereMeasure ℂ) ∞ 1 ENNReal.one_ne_top
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrseq_lt_one : ∀ n : ℕ, rseq n < 1 := fun n ↦ by
    dsimp only [rseq]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hrseq_tendsto : Tendsto rseq atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hrseq_lt_one⟩
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
    simpa [rseq] using h0
  let K : Set (WeakDual ℂ E1) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ E1) ‖u‖
  have hK_seq : IsSeqCompact K := WeakDual.isSeqCompact_closedBall ℂ E1 (0 : StrongDual ℂ E1) ‖u‖
  let ψseq : ℕ → WeakDual ℂ E1 := fun n ↦
    StrongDual.toWeakDual (Φ (radialSliceLinfty u (rseq n)))
  have hψ_mem : ∀ n : ℕ, ψseq n ∈ K := fun n ↦ by
    simp only [K, ψseq, mem_preimage, mem_closedBall, dist_zero_right]
    change ‖Φ (radialSliceLinfty u (rseq n))‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    exact norm_radialSliceLinfty_le u (rseq n)
  obtain ⟨ψlim, hψlim_mem, φ, hφ_mono, hφ_lim⟩ := hK_seq hψ_mem
  let ustar : Lp ℂ ∞ (uniformSphereMeasure ℂ) := Φ.symm (WeakDual.toStrongDual ψlim)
  refine ⟨ustar, ?_, ?_⟩
  · change ‖Φ.symm (WeakDual.toStrongDual ψlim)‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    simpa [K, dist_zero_right] using hψlim_mem
  · intro z
    obtain ⟨r, σ, hr0, hr1, hz_sub⟩ := exists_polar_unitBall z
    let w : ball (0 : ℂ) 1 := ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
        norm_exp_ofReal_mul_I, mul_one]
      exact hr1⟩
    rw [hz_sub]
    have hweak_ker : Tendsto
        (fun k : ℕ ↦
          ∫ ζ : Circle, radialSliceLinfty u (rseq (φ k)) ζ *
            diskPoissonKernelL1 w ζ ∂(uniformSphereMeasure ℂ))
        atTop
        (𝓝 (∫ ζ : Circle, ustar ζ * diskPoissonKernelL1 w ζ ∂(uniformSphereMeasure ℂ))) := by
      have hev := ((WeakDual.eval_continuous (diskPoissonKernelL1 w)).tendsto ψlim).comp hφ_lim
      have hfn : (fun k : ℕ ↦ (ψseq (φ k)) (diskPoissonKernelL1 w)) =
          fun k : ℕ ↦ ∫ ζ : Circle, radialSliceLinfty u (rseq (φ k)) ζ *
            diskPoissonKernelL1 w ζ ∂(uniformSphereMeasure ℂ) := by
        ext k
        change Φ (radialSliceLinfty u (rseq (φ k))) (diskPoissonKernelL1 w) = _
        rw [Lp.dualEquivOfHolderConjugate_apply]
        rfl
      have hlim_eq : ψlim (diskPoissonKernelL1 w) =
          ∫ ζ : Circle, ustar ζ * diskPoissonKernelL1 w ζ ∂(uniformSphereMeasure ℂ) := by
        have h1 : ψlim (diskPoissonKernelL1 w) = (Φ ustar) (diskPoissonKernelL1 w) := by
          change WeakDual.toStrongDual ψlim (diskPoissonKernelL1 w) = _
          rw [Φ.apply_symm_apply]
        rw [h1, Lp.dualEquivOfHolderConjugate_apply]
        rfl
      change Tendsto (fun k : ℕ ↦ (ψseq (φ k)) (diskPoissonKernelL1 w)) atTop
          (𝓝 (ψlim (diskPoissonKernelL1 w))) at hev
      rw [hfn, hlim_eq] at hev
      exact hev
    have hweak_ker' : Tendsto
        (fun k : ℕ ↦
          ∫ ζ : Circle,
            (diskPoissonKernelCircle w.1 ζ : ℂ) *
              radialSliceLinfty u (rseq (φ k)) ζ ∂(uniformSphereMeasure ℂ))
        atTop
        (𝓝 (∫ ζ : Circle,
          (diskPoissonKernelCircle w.1 ζ : ℂ) * ustar ζ ∂(uniformSphereMeasure ℂ))) := by
      have hcongr1 : ∀ k : ℕ,
          (∫ ζ : Circle,
            (diskPoissonKernelCircle w.1 ζ : ℂ) *
              radialSliceLinfty u (rseq (φ k)) ζ ∂(uniformSphereMeasure ℂ)) =
          ∫ ζ : Circle, radialSliceLinfty u (rseq (φ k)) ζ *
            diskPoissonKernelL1 w ζ ∂(uniformSphereMeasure ℂ) := fun k ↦ by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_diskPoissonKernelL1 w] with (ζ : Circle) hζ
        have hζ' : diskPoissonKernelL1 w ζ = (diskPoissonKernelCircle w.1 ζ : ℂ) := hζ
        rw [hζ', mul_comm]
      have hcongr2 :
          (∫ ζ : Circle, (diskPoissonKernelCircle w.1 ζ : ℂ) * ustar ζ ∂(uniformSphereMeasure ℂ)) =
          ∫ ζ : Circle, ustar ζ * diskPoissonKernelL1 w ζ ∂(uniformSphereMeasure ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_diskPoissonKernelL1 w] with (ζ : Circle) hζ
        have hζ' : diskPoissonKernelL1 w ζ = (diskPoissonKernelCircle w.1 ζ : ℂ) := hζ
        rw [hζ', mul_comm]
      simpa only [hcongr1, hcongr2] using hweak_ker
    have hr_ev : ∀ᶠ k : ℕ in atTop, r < rseq (φ k) ∧ rseq (φ k) < 1 := by
      have hlt : ∀ᶠ n : ℕ in atTop, r < rseq n :=
        (tendsto_nhdsWithin_iff.mp hrseq_tendsto).1.eventually (Ioi_mem_nhds hr1)
      filter_upwards [hφ_mono.tendsto_atTop.eventually hlt] with k hk
      exact ⟨hk, hrseq_lt_one (φ k)⟩
    have hker_norm_lim : Tendsto
        (fun k : ℕ ↦
          if h : r < rseq (φ k) ∧ rseq (φ k) < 1 then
            ‖diskPoissonKernelL1 ⟨((r / rseq (φ k) : ℝ) : ℂ) * exp ((σ : ℂ) * I), by
                rw [mem_ball_zero_iff, norm_mul, norm_real,
                  Real.norm_of_nonneg (div_nonneg hr0 (hr0.trans_lt h.1).le),
                  norm_exp_ofReal_mul_I, mul_one]
                exact (div_lt_one (hr0.trans_lt h.1)).mpr h.1⟩ -
              diskPoissonKernelL1 w‖
          else 0)
        atTop (𝓝 0) :=
      (tendsto_norm_diskPoissonKernelL1_div_sub hr0 hr1 σ).comp
        (hrseq_tendsto.comp hφ_mono.tendsto_atTop)
    have hdiff_lim : Tendsto
        (fun k : ℕ ↦
          u.1 w -
            ∫ ζ : Circle,
              (diskPoissonKernelCircle w.1 ζ : ℂ) *
                radialSliceLinfty u (rseq (φ k)) ζ ∂(uniformSphereMeasure ℂ))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmul_lim : Tendsto (fun k : ℕ ↦ ‖u‖ *
          (if h : r < rseq (φ k) ∧ rseq (φ k) < 1 then
            ‖diskPoissonKernelL1 ⟨((r / rseq (φ k) : ℝ) : ℂ) * exp ((σ : ℂ) * I), by
                rw [mem_ball_zero_iff, norm_mul, norm_real,
                  Real.norm_of_nonneg (div_nonneg hr0 (hr0.trans_lt h.1).le),
                  norm_exp_ofReal_mul_I, mul_one]
                exact (div_lt_one (hr0.trans_lt h.1)).mpr h.1⟩ -
              diskPoissonKernelL1 w‖
          else 0)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := ‖u‖)).mul hker_norm_lim
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmul_lim
      filter_upwards [hr_ev] with k hk
      change ‖u.1 ⟨(r : ℂ) * exp ((σ : ℂ) * I), _⟩ -
          ∫ ζ : Circle,
            (diskPoissonKernelCircle ((r : ℂ) * exp ((σ : ℂ) * I)) ζ : ℂ) *
              radialSliceLinfty u (rseq (φ k)) ζ ∂(uniformSphereMeasure ℂ)‖ ≤ _
      rw [harmonic_radial_dilation_circle_integral u hr0 hk.1 hk.2 σ]
      let w₁ : ball (0 : ℂ) 1 := ⟨((r / rseq (φ k) : ℝ) : ℂ) * exp ((σ : ℂ) * I), by
        rw [mem_ball_zero_iff, norm_mul, norm_real,
          Real.norm_of_nonneg (div_nonneg hr0 (hr0.trans_lt hk.1).le),
          norm_exp_ofReal_mul_I, mul_one]
        exact (div_lt_one (hr0.trans_lt hk.1)).mpr hk.1⟩
      have hsub_int :
          (∫ ζ : Circle,
              (diskPoissonKernelCircle w₁.1 ζ : ℂ) * radialSliceLinfty u (rseq (φ k)) ζ
              ∂(uniformSphereMeasure ℂ)) -
            (∫ ζ : Circle,
              (diskPoissonKernelCircle w.1 ζ : ℂ) * radialSliceLinfty u (rseq (φ k)) ζ
              ∂(uniformSphereMeasure ℂ)) =
          ∫ ζ : Circle,
            radialSliceLinfty u (rseq (φ k)) ζ *
              (diskPoissonKernelL1 w₁ - diskPoissonKernelL1 w) ζ
            ∂(uniformSphereMeasure ℂ) := by
        have hint1 := integrable_diskPoissonKernelCircle_mul w₁ (radialSliceLinfty u (rseq (φ k)))
        have hint2 := integrable_diskPoissonKernelCircle_mul w (radialSliceLinfty u (rseq (φ k)))
        have hsub : (∫ ζ : Circle,
              (diskPoissonKernelCircle w₁.1 ζ : ℂ) * radialSliceLinfty u (rseq (φ k)) ζ
              ∂(uniformSphereMeasure ℂ)) -
            (∫ ζ : Circle,
              (diskPoissonKernelCircle w.1 ζ : ℂ) * radialSliceLinfty u (rseq (φ k)) ζ
              ∂(uniformSphereMeasure ℂ)) =
            ∫ ζ : Circle,
              (diskPoissonKernelCircle w₁.1 ζ : ℂ) * radialSliceLinfty u (rseq (φ k)) ζ -
                (diskPoissonKernelCircle w.1 ζ : ℂ) * radialSliceLinfty u (rseq (φ k)) ζ
              ∂(uniformSphereMeasure ℂ) :=
          (integral_sub hint1 hint2).symm
        rw [hsub]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_diskPoissonKernelL1 w₁, coeFn_diskPoissonKernelL1 w,
          Lp.coeFn_sub (diskPoissonKernelL1 w₁) (diskPoissonKernelL1 w)] with
          (ζ : Circle) h1 h2 hsub_ae
        have h1' : diskPoissonKernelL1 w₁ ζ = (diskPoissonKernelCircle w₁.1 ζ : ℂ) := h1
        have h2' : diskPoissonKernelL1 w ζ = (diskPoissonKernelCircle w.1 ζ : ℂ) := h2
        have hsub' : (diskPoissonKernelL1 w₁ - diskPoissonKernelL1 w) ζ =
            diskPoissonKernelL1 w₁ ζ - diskPoissonKernelL1 w ζ := hsub_ae
        rw [hsub', h1', h2']
        ring
      rw [hsub_int]
      have hholder : ‖∫ ζ : Circle,
          radialSliceLinfty u (rseq (φ k)) ζ *
            (diskPoissonKernelL1 w₁ - diskPoissonKernelL1 w) ζ
          ∂(uniformSphereMeasure ℂ)‖ ≤
          ‖radialSliceLinfty u (rseq (φ k))‖ *
            ‖diskPoissonKernelL1 w₁ - diskPoissonKernelL1 w‖ := by
        have hdual := ContinuousLinearMap.le_opNorm
          (Φ (radialSliceLinfty u (rseq (φ k)))) (diskPoissonKernelL1 w₁ - diskPoissonKernelL1 w)
        rw [LinearIsometryEquiv.norm_map, Lp.dualEquivOfHolderConjugate_apply] at hdual
        exact hdual
      simp only [hk, and_self, ↓reduceDIte]
      exact hholder.trans
        (mul_le_mul_of_nonneg_right (norm_radialSliceLinfty_le u _) (norm_nonneg _))
    have hconst_lim : Tendsto
        (fun k : ℕ ↦
          ∫ ζ : Circle,
            (diskPoissonKernelCircle w.1 ζ : ℂ) *
              radialSliceLinfty u (rseq (φ k)) ζ ∂(uniformSphereMeasure ℂ))
        atTop (𝓝 (u.1 w)) := by
      have hsum := (tendsto_const_nhds (x := u.1 w)).sub hdiff_lim
      simpa using hsum
    exact tendsto_nhds_unique hconst_lim hweak_ker'

/-! ### 4. Uniqueness, Linear Isometry $h^\infty_{\mathbb{C}}(\mathbb{D}) \to L^\infty(\mathbb{T})$,
and Algebra Homomorphism on $H^\infty(\mathbb{D})$ -/

/-- Uniqueness of $L^\infty(\mathbb{T})$ boundary functions from Poisson integrals on $\mathbb{D}$:
if two $L^\infty(\mathbb{T})$ classes have identical Poisson integrals on $\mathbb{D}$, they are
equal. -/
theorem eq_of_integral_diskPoissonKernelCircle_mul_eq
    {g₁ g₂ : Lp ℂ ∞ (uniformSphereMeasure ℂ)}
    (h : ∀ z : ball (0 : ℂ) 1,
      (∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * g₁ ζ ∂(uniformSphereMeasure ℂ)) =
        ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * g₂ ζ ∂(uniformSphereMeasure ℂ)) :
    g₁ = g₂ := by
  let Φ := Lp.dualEquivOfHolderConjugate ℂ (uniformSphereMeasure ℂ) ∞ 1 ENNReal.one_ne_top
  apply sub_eq_zero.mp
  apply Φ.injective
  rw [map_zero]
  ext f
  rw [zero_apply]
  have hf_mem : f ∈ (Submodule.span ℂ (Set.range diskPoissonKernelL1)).topologicalClosure := by
    rw [topologicalClosure_span_diskPoissonKernelL1_eq_top]
    trivial
  have hker_vanish : ∀ x ∈ Submodule.span ℂ (Set.range diskPoissonKernelL1),
      Φ (g₁ - g₂) x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      rw [Lp.dualEquivOfHolderConjugate_apply]
      have hae : (fun ζ : Circle ↦ (g₁ - g₂) ζ * diskPoissonKernelL1 z ζ) =ᵐ[uniformSphereMeasure ℂ]
          fun ζ : Circle ↦
            (diskPoissonKernelCircle z.1 ζ : ℂ) * g₁ ζ -
              (diskPoissonKernelCircle z.1 ζ : ℂ) * g₂ ζ := by
        filter_upwards [Lp.coeFn_sub g₁ g₂, coeFn_diskPoissonKernelL1 z] with (ζ : Circle) hsub hζ
        have hsub' : (g₁ - g₂) ζ = g₁ ζ - g₂ ζ := hsub
        have hζ' : diskPoissonKernelL1 z ζ = (diskPoissonKernelCircle z.1 ζ : ℂ) := hζ
        rw [hsub', hζ']
        ring
      have hint1 := integrable_diskPoissonKernelCircle_mul z g₁
      have hint2 := integrable_diskPoissonKernelCircle_mul z g₂
      refine Eq.trans (integral_congr_ae hae) ?_
      have hsub : (∫ ζ : Circle,
            (diskPoissonKernelCircle z.1 ζ : ℂ) * g₁ ζ -
              (diskPoissonKernelCircle z.1 ζ : ℂ) * g₂ ζ ∂(uniformSphereMeasure ℂ)) =
          (∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * g₁ ζ ∂(uniformSphereMeasure ℂ)) -
            (∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * g₂ ζ ∂(uniformSphereMeasure ℂ)) :=
        integral_sub hint1 hint2
      exact Eq.trans hsub (sub_eq_zero.mpr (h z))
    | zero => simp
    | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
    | smul c u _ ihu => rw [map_smul, ihu, smul_zero]
  have hclosed_ker : IsClosed ((LinearMap.ker (Φ (g₁ - g₂)).toLinearMap :
      Submodule ℂ (Lp ℂ 1 (uniformSphereMeasure ℂ))) : Set (Lp ℂ 1 (uniformSphereMeasure ℂ))) :=
    (Φ (g₁ - g₂)).isClosed_ker
  have hsub_ker : (Submodule.span ℂ (Set.range diskPoissonKernelL1)).topologicalClosure ≤
      LinearMap.ker (Φ (g₁ - g₂)).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (fun x hx ↦ hker_vanish x hx) hclosed_ker
  exact hsub_ker hf_mem

/-- Existence and uniqueness of the boundary function $u^* \in L^\infty(\mathbb{T})$ representing
$u \in h^\infty_{\mathbb{C}}(\mathbb{D})$ via the Poisson integral. -/
theorem existsUnique_boundaryLinfty_of_boundedHarmonic (u : BoundedHarmonicDisk) :
    ∃! ustar : Lp ℂ ∞ (uniformSphereMeasure ℂ),
      ∀ z : ball (0 : ℂ) 1,
        u.1 z =
          ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ
            ∂(uniformSphereMeasure ℂ) := by
  obtain ⟨ustar, -, hustar⟩ := exists_boundaryLinfty_of_boundedHarmonic u
  exact ⟨ustar, hustar, fun g hg ↦
    eq_of_integral_diskPoissonKernelCircle_mul_eq fun z ↦ (hg z).symm.trans (hustar z)⟩

private def boundaryLinftyFun (u : BoundedHarmonicDisk) : Lp ℂ ∞ (uniformSphereMeasure ℂ) :=
  (existsUnique_boundaryLinfty_of_boundedHarmonic u).choose

private lemma boundaryLinftyFun_spec (u : BoundedHarmonicDisk) (z : ball (0 : ℂ) 1) :
    u.1 z =
      ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun u ζ
        ∂(uniformSphereMeasure ℂ) :=
  (existsUnique_boundaryLinfty_of_boundedHarmonic u).choose_spec.1 z

private lemma norm_boundaryLinftyFun_eq (u : BoundedHarmonicDisk) :
    ‖boundaryLinftyFun u‖ = ‖u‖ := by
  obtain ⟨ustar, hle1, hustar⟩ := exists_boundaryLinfty_of_boundedHarmonic u
  have heq : boundaryLinftyFun u = ustar :=
    ((existsUnique_boundaryLinfty_of_boundedHarmonic u).choose_spec.2 ustar hustar).symm
  rw [heq]
  refine le_antisymm hle1 ?_
  refine (BoundedContinuousFunction.norm_le (norm_nonneg ustar)).mpr fun z ↦ ?_
  change ‖u.1 z‖ ≤ ‖ustar‖
  rw [hustar z]
  have hz_norm : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  have hker_nonneg : ∀ ζ : Circle, 0 ≤ diskPoissonKernelCircle z.1 ζ := fun ζ ↦ by
    rw [diskPoissonKernelCircle_def]
    exact div_nonneg (by nlinarith [norm_nonneg z.1, hz_norm]) (sq_nonneg _)
  have hae_bound : ∀ᵐ ζ ∂(uniformSphereMeasure ℂ),
      ‖(diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ‖ ≤
        diskPoissonKernelCircle z.1 ζ * ‖ustar‖ := by
    filter_upwards [coeFn_norm_le_norm ustar] with (ζ : Circle) hζ
    have hζ' : ‖ustar ζ‖ ≤ ‖ustar‖ := hζ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hker_nonneg ζ)]
    exact mul_le_mul_of_nonneg_left hζ' (hker_nonneg ζ)
  have hint_ker : Integrable (fun ζ : Circle ↦ diskPoissonKernelCircle z.1 ζ * ‖ustar‖)
      (uniformSphereMeasure ℂ) :=
    (integrable_diskPoissonKernelCircle_real z).mul_const ‖ustar‖
  have hint_lhs : Integrable (fun ζ : Circle ↦ ‖(diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ‖)
      (uniformSphereMeasure ℂ) :=
    (integrable_diskPoissonKernelCircle_mul z ustar).norm
  have hmono : (∫ ζ : Circle, ‖(diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ‖
        ∂(uniformSphereMeasure ℂ)) ≤
      ∫ ζ : Circle, diskPoissonKernelCircle z.1 ζ * ‖ustar‖ ∂(uniformSphereMeasure ℂ) :=
    integral_mono_ae hint_lhs hint_ker hae_bound
  have hmul : (∫ ζ : Circle, diskPoissonKernelCircle z.1 ζ * ‖ustar‖ ∂(uniformSphereMeasure ℂ)) =
      (∫ ζ : Circle, diskPoissonKernelCircle z.1 ζ ∂(uniformSphereMeasure ℂ)) * ‖ustar‖ :=
    integral_mul_const _ _
  calc ‖∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ ∂(uniformSphereMeasure ℂ)‖
      ≤ ∫ ζ : Circle, ‖(diskPoissonKernelCircle z.1 ζ : ℂ) * ustar ζ‖ ∂(uniformSphereMeasure ℂ) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ζ : Circle, diskPoissonKernelCircle z.1 ζ * ‖ustar‖ ∂(uniformSphereMeasure ℂ) := hmono
    _ = (∫ ζ : Circle, diskPoissonKernelCircle z.1 ζ ∂(uniformSphereMeasure ℂ)) * ‖ustar‖ := hmul
    _ = 1 * ‖ustar‖ := by rw [integral_diskPoissonKernelCircle_real z]
    _ = ‖ustar‖ := one_mul _

/-- The boundary-value linear isometry $h^\infty_{\mathbb{C}}(\mathbb{D}) \toₗᵢ[\mathbb{C}]
L^\infty(\mathbb{T})$ sending $u$ to its unique radial boundary function $u^*$. -/
def harmonicBoundaryLinearIsometry :
    BoundedHarmonicDisk →ₗᵢ[ℂ] Lp ℂ ∞ (uniformSphereMeasure ℂ) where
  toFun := boundaryLinftyFun
  map_add' u v := by
    refine eq_of_integral_diskPoissonKernelCircle_mul_eq fun z ↦ ?_
    have hint1 := integrable_diskPoissonKernelCircle_mul z (boundaryLinftyFun u)
    have hint2 := integrable_diskPoissonKernelCircle_mul z (boundaryLinftyFun v)
    have hae : (fun ζ : Circle ↦
        (diskPoissonKernelCircle z.1 ζ : ℂ) * (boundaryLinftyFun u + boundaryLinftyFun v) ζ)
        =ᵐ[uniformSphereMeasure ℂ]
        fun ζ : Circle ↦
          (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun u ζ +
            (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun v ζ := by
      filter_upwards [Lp.coeFn_add (boundaryLinftyFun u) (boundaryLinftyFun v)] with (ζ : Circle) hζ
      have hζ' : (boundaryLinftyFun u + boundaryLinftyFun v) ζ =
          boundaryLinftyFun u ζ + boundaryLinftyFun v ζ := hζ
      rw [hζ', mul_add]
    have hadd : (∫ ζ : Circle,
          (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun u ζ +
            (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun v ζ
          ∂(uniformSphereMeasure ℂ)) =
        (∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun u ζ
          ∂(uniformSphereMeasure ℂ)) +
          ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun v ζ
            ∂(uniformSphereMeasure ℂ) :=
      integral_add hint1 hint2
    change (∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun (u + v) ζ
        ∂(uniformSphereMeasure ℂ)) =
      ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) *
        (boundaryLinftyFun u + boundaryLinftyFun v) ζ ∂(uniformSphereMeasure ℂ)
    refine (boundaryLinftyFun_spec (u + v) z).symm.trans ?_
    refine Eq.trans ?_ (integral_congr_ae hae).symm
    have huv : (u + v).1 z = u.1 z + v.1 z := rfl
    rw [huv, boundaryLinftyFun_spec u z, boundaryLinftyFun_spec v z, ← hadd]
    rfl
  map_smul' c u := by
    refine eq_of_integral_diskPoissonKernelCircle_mul_eq fun z ↦ ?_
    have hae : (fun ζ : Circle ↦
        (diskPoissonKernelCircle z.1 ζ : ℂ) * (c • boundaryLinftyFun u) ζ)
        =ᵐ[uniformSphereMeasure ℂ]
        fun ζ : Circle ↦
          c * ((diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun u ζ) := by
      filter_upwards [Lp.coeFn_smul c (boundaryLinftyFun u)] with (ζ : Circle) hζ
      have hζ' : (c • boundaryLinftyFun u) ζ = c • boundaryLinftyFun u ζ := hζ
      rw [hζ', smul_eq_mul]
      ring
    have hcmul : (∫ ζ : Circle, c * ((diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun u ζ)
          ∂(uniformSphereMeasure ℂ)) =
        c * ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun u ζ
          ∂(uniformSphereMeasure ℂ) :=
      integral_const_mul _ _
    change (∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * boundaryLinftyFun (c • u) ζ
        ∂(uniformSphereMeasure ℂ)) =
      ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) * (c • boundaryLinftyFun u) ζ
        ∂(uniformSphereMeasure ℂ)
    refine (boundaryLinftyFun_spec (c • u) z).symm.trans ?_
    refine Eq.trans ?_ (integral_congr_ae hae).symm
    have hcu : (c • u).1 z = c * u.1 z := rfl
    rw [hcu, boundaryLinftyFun_spec u z, ← hcmul]
    rfl
  norm_map' := norm_boundaryLinftyFun_eq

/-- Circle Poisson integral representation for `harmonicBoundaryLinearIsometry u`. -/
@[simp]
theorem integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry
    (u : BoundedHarmonicDisk) (z : ball (0 : ℂ) 1) :
    (∫ ζ : Circle,
        (diskPoissonKernelCircle z.1 ζ : ℂ) * harmonicBoundaryLinearIsometry u ζ
          ∂(uniformSphereMeasure ℂ)) = u.1 z :=
  (boundaryLinftyFun_spec u z).symm

/-- Angular $[-\pi, \pi]$ Poisson integral formula for `harmonicBoundaryLinearIsometry u`:
$u(r e^{i\sigma}) = \frac{1}{2\pi} \int_{-\pi}^{\pi} u^*(e^{it}) P_r(\sigma - t)\,dt$. -/
theorem intervalIntegral_harmonicBoundaryLinearIsometry (u : BoundedHarmonicDisk)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : ℝ) :
    (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
      harmonicBoundaryLinearIsometry u (Circle.exp t) *
        (unitDiskPoissonKernel r (σ - t) : ℂ) =
      u.1 ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
          norm_exp_ofReal_mul_I, mul_one]
        exact hr1⟩ := by
  let z : ball (0 : ℂ) 1 := ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
      norm_exp_ofReal_mul_I, mul_one]
    exact hr1⟩
  rw [← integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry u z,
    integral_uniformSphereMeasure_eq_intervalIntegral_complex]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t, mul_comm]

private lemma linftyToL1Circle_radialSliceLinfty_eq_conv {u : BoundedHarmonicDisk} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    linftyToL1Circle (radialSliceLinfty u r) =
      unitCirclePoissonConvL1 r (linftyToL1Circle (harmonicBoundaryLinearIsometry u)) := by
  have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  apply Lp.ext
  filter_upwards [coeFn_linftyToL1Circle (radialSliceLinfty u r),
    coeFn_radialSliceLinfty (u := u) habs,
    coeFn_unitCirclePoissonConvL1 r (linftyToL1Circle (harmonicBoundaryLinearIsometry u))]
    with (ζ : Circle) h1 h2 h3
  have h1' : linftyToL1Circle (radialSliceLinfty u r) ζ = radialSliceLinfty u r ζ := h1
  have h2' : radialSliceLinfty u r ζ = u.1 ⟨(r : ℂ) * (ζ : ℂ), mul_circle_mem_unitBall habs ζ⟩ :=
    h2
  have h3' : unitCirclePoissonConvL1 r (linftyToL1Circle (harmonicBoundaryLinearIsometry u)) ζ =
      unitCirclePoissonConv r (fun ξ : Circle ↦
        linftyToL1Circle (harmonicBoundaryLinearIsometry u) ξ) ζ := h3
  rw [h1', h2', h3', unitCirclePoissonConv_def]
  simp only [habs, ↓reduceIte]
  let z : ball (0 : ℂ) 1 := ⟨(r : ℂ) * (ζ : ℂ), mul_circle_mem_unitBall habs ζ⟩
  rw [← integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry u z]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linftyToL1Circle (harmonicBoundaryLinearIsometry u)] with (ξ : Circle) hξ
  have hξ' : linftyToL1Circle (harmonicBoundaryLinearIsometry u) ξ =
      harmonicBoundaryLinearIsometry u ξ := hξ
  rw [hξ', mul_comm]

private lemma tendsto_linftyToL1Circle_radialSliceLinfty (u : BoundedHarmonicDisk) :
    Tendsto (fun r : ℝ ↦ linftyToL1Circle (radialSliceLinfty u r))
      (𝓝[<] 1) (𝓝 (linftyToL1Circle (harmonicBoundaryLinearIsometry u))) := by
  refine (tendsto_unitCirclePoissonConvL1
    (linftyToL1Circle (harmonicBoundaryLinearIsometry u))).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (linftyToL1Circle_radialSliceLinfty_eq_conv hr.1.le hr.2).symm

private lemma radialSliceLinfty_hInfty_mul (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) {r : ℝ}
    (hr : |r| < 1) :
    radialSliceLinfty (hInftyToBoundedHarmonic (f * g)) r =
      radialSliceLinfty (hInftyToBoundedHarmonic f) r *
        radialSliceLinfty (hInftyToBoundedHarmonic g) r := by
  apply Lp.ext
  filter_upwards [coeFn_radialSliceLinfty (u := hInftyToBoundedHarmonic (f * g)) hr,
    coeFn_radialSliceLinfty (u := hInftyToBoundedHarmonic f) hr,
    coeFn_radialSliceLinfty (u := hInftyToBoundedHarmonic g) hr,
    Lp.coeFn_mul (radialSliceLinfty (hInftyToBoundedHarmonic f) r)
      (radialSliceLinfty (hInftyToBoundedHarmonic g) r)] with (ζ : Circle) hfg hf hg hmul
  have hfg' : radialSliceLinfty (hInftyToBoundedHarmonic (f * g)) r ζ =
      (hInftyToBoundedHarmonic (f * g)).1 ⟨(r : ℂ) * (ζ : ℂ), mul_circle_mem_unitBall hr ζ⟩ :=
    hfg
  have hf' : radialSliceLinfty (hInftyToBoundedHarmonic f) r ζ =
      (hInftyToBoundedHarmonic f).1 ⟨(r : ℂ) * (ζ : ℂ), mul_circle_mem_unitBall hr ζ⟩ := hf
  have hg' : radialSliceLinfty (hInftyToBoundedHarmonic g) r ζ =
      (hInftyToBoundedHarmonic g).1 ⟨(r : ℂ) * (ζ : ℂ), mul_circle_mem_unitBall hr ζ⟩ := hg
  have hmul' : (radialSliceLinfty (hInftyToBoundedHarmonic f) r *
        radialSliceLinfty (hInftyToBoundedHarmonic g) r) ζ =
      radialSliceLinfty (hInftyToBoundedHarmonic f) r ζ *
        radialSliceLinfty (hInftyToBoundedHarmonic g) r ζ := hmul
  rw [hfg', hmul', hf', hg']
  rfl

private lemma norm_linftyToL1Circle_mul_sub_le (a₁ a₂ b₁ b₂ : Lp ℂ ∞ (uniformSphereMeasure ℂ)) :
    ‖linftyToL1Circle (a₁ * b₁) - linftyToL1Circle (a₂ * b₂)‖ ≤
      ‖a₁‖ * ‖linftyToL1Circle b₁ - linftyToL1Circle b₂‖ +
        ‖b₂‖ * ‖linftyToL1Circle a₁ - linftyToL1Circle a₂‖ := by
  have h1 : ‖linftyToL1Circle (a₁ * (b₁ - b₂))‖ ≤
      ‖a₁‖ * ‖linftyToL1Circle b₁ - linftyToL1Circle b₂‖ := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun ζ : Circle ↦ ‖linftyToL1Circle (a₁ * (b₁ - b₂)) ζ‖)
        =ᵐ[uniformSphereMeasure ℂ]
        fun ζ : Circle ↦ ‖a₁ ζ‖ * ‖(linftyToL1Circle b₁ - linftyToL1Circle b₂) ζ‖ := by
      filter_upwards [coeFn_linftyToL1Circle (a₁ * (b₁ - b₂)),
        Lp.coeFn_mul a₁ (b₁ - b₂), Lp.coeFn_sub b₁ b₂,
        Lp.coeFn_sub (linftyToL1Circle b₁) (linftyToL1Circle b₂),
        coeFn_linftyToL1Circle b₁, coeFn_linftyToL1Circle b₂] with (ζ : Circle) hA hB hC hD hE hF
      have hA' : linftyToL1Circle (a₁ * (b₁ - b₂)) ζ = (a₁ * (b₁ - b₂)) ζ := hA
      have hB' : (a₁ * (b₁ - b₂)) ζ = a₁ ζ * (b₁ - b₂) ζ := hB
      have hC' : (b₁ - b₂) ζ = b₁ ζ - b₂ ζ := hC
      have hD' : (linftyToL1Circle b₁ - linftyToL1Circle b₂) ζ =
          linftyToL1Circle b₁ ζ - linftyToL1Circle b₂ ζ := hD
      have hE' : linftyToL1Circle b₁ ζ = b₁ ζ := hE
      have hF' : linftyToL1Circle b₂ ζ = b₂ ζ := hF
      rw [hA', hB', norm_mul, hC', hD', hE', hF']
    have hae2 : (fun ζ : Circle ↦ ‖a₁ ζ‖ * ‖(linftyToL1Circle b₁ - linftyToL1Circle b₂) ζ‖)
        ≤ᵐ[uniformSphereMeasure ℂ]
        fun ζ : Circle ↦ ‖a₁‖ * ‖(linftyToL1Circle b₁ - linftyToL1Circle b₂) ζ‖ := by
      filter_upwards [coeFn_norm_le_norm a₁] with (ζ : Circle) hζ
      have hζ' : ‖a₁ ζ‖ ≤ ‖a₁‖ := hζ
      exact mul_le_mul_of_nonneg_right hζ' (norm_nonneg _)
    have hle : (∫ ζ : Circle, ‖linftyToL1Circle (a₁ * (b₁ - b₂)) ζ‖ ∂(uniformSphereMeasure ℂ)) ≤
        ∫ ζ : Circle, ‖a₁‖ * ‖(linftyToL1Circle b₁ - linftyToL1Circle b₂) ζ‖
          ∂(uniformSphereMeasure ℂ) :=
      integral_mono_ae ((Lp.memLp _).integrable le_rfl).norm
        (((Lp.memLp _).integrable le_rfl).norm.const_mul _) (hae.trans_le hae2)
    have hcm : (∫ ζ : Circle, ‖a₁‖ * ‖(linftyToL1Circle b₁ - linftyToL1Circle b₂) ζ‖
          ∂(uniformSphereMeasure ℂ)) =
        ‖a₁‖ * ∫ ζ : Circle, ‖(linftyToL1Circle b₁ - linftyToL1Circle b₂) ζ‖
          ∂(uniformSphereMeasure ℂ) :=
      integral_const_mul _ _
    calc ∫ ζ : Circle, ‖linftyToL1Circle (a₁ * (b₁ - b₂)) ζ‖ ∂(uniformSphereMeasure ℂ)
        ≤ ∫ ζ : Circle, ‖a₁‖ * ‖(linftyToL1Circle b₁ - linftyToL1Circle b₂) ζ‖
            ∂(uniformSphereMeasure ℂ) := hle
      _ = ‖a₁‖ * ∫ ζ : Circle, ‖(linftyToL1Circle b₁ - linftyToL1Circle b₂) ζ‖
            ∂(uniformSphereMeasure ℂ) := hcm
      _ = ‖a₁‖ * ‖linftyToL1Circle b₁ - linftyToL1Circle b₂‖ := by
          rw [L1.norm_eq_integral_norm]
          rfl
  have h2 : ‖linftyToL1Circle ((a₁ - a₂) * b₂)‖ ≤
      ‖b₂‖ * ‖linftyToL1Circle a₁ - linftyToL1Circle a₂‖ := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun ζ : Circle ↦ ‖linftyToL1Circle ((a₁ - a₂) * b₂) ζ‖)
        =ᵐ[uniformSphereMeasure ℂ]
        fun ζ : Circle ↦ ‖b₂ ζ‖ * ‖(linftyToL1Circle a₁ - linftyToL1Circle a₂) ζ‖ := by
      filter_upwards [coeFn_linftyToL1Circle ((a₁ - a₂) * b₂),
        Lp.coeFn_mul (a₁ - a₂) b₂, Lp.coeFn_sub a₁ a₂,
        Lp.coeFn_sub (linftyToL1Circle a₁) (linftyToL1Circle a₂),
        coeFn_linftyToL1Circle a₁, coeFn_linftyToL1Circle a₂] with (ζ : Circle) hA hB hC hD hE hF
      have hA' : linftyToL1Circle ((a₁ - a₂) * b₂) ζ = ((a₁ - a₂) * b₂) ζ := hA
      have hB' : ((a₁ - a₂) * b₂) ζ = (a₁ - a₂) ζ * b₂ ζ := hB
      have hC' : (a₁ - a₂) ζ = a₁ ζ - a₂ ζ := hC
      have hD' : (linftyToL1Circle a₁ - linftyToL1Circle a₂) ζ =
          linftyToL1Circle a₁ ζ - linftyToL1Circle a₂ ζ := hD
      have hE' : linftyToL1Circle a₁ ζ = a₁ ζ := hE
      have hF' : linftyToL1Circle a₂ ζ = a₂ ζ := hF
      rw [hA', hB', norm_mul, mul_comm, hC', hD', hE', hF']
    have hae2 : (fun ζ : Circle ↦ ‖b₂ ζ‖ * ‖(linftyToL1Circle a₁ - linftyToL1Circle a₂) ζ‖)
        ≤ᵐ[uniformSphereMeasure ℂ]
        fun ζ : Circle ↦ ‖b₂‖ * ‖(linftyToL1Circle a₁ - linftyToL1Circle a₂) ζ‖ := by
      filter_upwards [coeFn_norm_le_norm b₂] with (ζ : Circle) hζ
      have hζ' : ‖b₂ ζ‖ ≤ ‖b₂‖ := hζ
      exact mul_le_mul_of_nonneg_right hζ' (norm_nonneg _)
    have hle : (∫ ζ : Circle, ‖linftyToL1Circle ((a₁ - a₂) * b₂) ζ‖ ∂(uniformSphereMeasure ℂ)) ≤
        ∫ ζ : Circle, ‖b₂‖ * ‖(linftyToL1Circle a₁ - linftyToL1Circle a₂) ζ‖
          ∂(uniformSphereMeasure ℂ) :=
      integral_mono_ae ((Lp.memLp _).integrable le_rfl).norm
        (((Lp.memLp _).integrable le_rfl).norm.const_mul _) (hae.trans_le hae2)
    have hcm : (∫ ζ : Circle, ‖b₂‖ * ‖(linftyToL1Circle a₁ - linftyToL1Circle a₂) ζ‖
          ∂(uniformSphereMeasure ℂ)) =
        ‖b₂‖ * ∫ ζ : Circle, ‖(linftyToL1Circle a₁ - linftyToL1Circle a₂) ζ‖
          ∂(uniformSphereMeasure ℂ) :=
      integral_const_mul _ _
    calc ∫ ζ : Circle, ‖linftyToL1Circle ((a₁ - a₂) * b₂) ζ‖ ∂(uniformSphereMeasure ℂ)
        ≤ ∫ ζ : Circle, ‖b₂‖ * ‖(linftyToL1Circle a₁ - linftyToL1Circle a₂) ζ‖
            ∂(uniformSphereMeasure ℂ) := hle
      _ = ‖b₂‖ * ∫ ζ : Circle, ‖(linftyToL1Circle a₁ - linftyToL1Circle a₂) ζ‖
            ∂(uniformSphereMeasure ℂ) := hcm
      _ = ‖b₂‖ * ‖linftyToL1Circle a₁ - linftyToL1Circle a₂‖ := by
          rw [L1.norm_eq_integral_norm]
          rfl
  have hsplit : linftyToL1Circle (a₁ * b₁) - linftyToL1Circle (a₂ * b₂) =
      linftyToL1Circle (a₁ * (b₁ - b₂)) + linftyToL1Circle ((a₁ - a₂) * b₂) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (linftyToL1Circle (a₁ * b₁)) (linftyToL1Circle (a₂ * b₂)),
      Lp.coeFn_add (linftyToL1Circle (a₁ * (b₁ - b₂))) (linftyToL1Circle ((a₁ - a₂) * b₂)),
      coeFn_linftyToL1Circle (a₁ * b₁), coeFn_linftyToL1Circle (a₂ * b₂),
      coeFn_linftyToL1Circle (a₁ * (b₁ - b₂)), coeFn_linftyToL1Circle ((a₁ - a₂) * b₂),
      Lp.coeFn_mul a₁ b₁, Lp.coeFn_mul a₂ b₂,
      Lp.coeFn_mul a₁ (b₁ - b₂), Lp.coeFn_mul (a₁ - a₂) b₂,
      Lp.coeFn_sub b₁ b₂, Lp.coeFn_sub a₁ a₂]
      with ζ hA hB hC hD hE hF hG hH hI hJ hK hL
    have hA' : (linftyToL1Circle (a₁ * b₁) - linftyToL1Circle (a₂ * b₂)) ζ =
        linftyToL1Circle (a₁ * b₁) ζ - linftyToL1Circle (a₂ * b₂) ζ := hA
    have hB' : (linftyToL1Circle (a₁ * (b₁ - b₂)) + linftyToL1Circle ((a₁ - a₂) * b₂)) ζ =
        linftyToL1Circle (a₁ * (b₁ - b₂)) ζ + linftyToL1Circle ((a₁ - a₂) * b₂) ζ := hB
    have hC' : linftyToL1Circle (a₁ * b₁) ζ = (a₁ * b₁) ζ := hC
    have hD' : linftyToL1Circle (a₂ * b₂) ζ = (a₂ * b₂) ζ := hD
    have hE' : linftyToL1Circle (a₁ * (b₁ - b₂)) ζ = (a₁ * (b₁ - b₂)) ζ := hE
    have hF' : linftyToL1Circle ((a₁ - a₂) * b₂) ζ = ((a₁ - a₂) * b₂) ζ := hF
    have hG' : (a₁ * b₁) ζ = a₁ ζ * b₁ ζ := hG
    have hH' : (a₂ * b₂) ζ = a₂ ζ * b₂ ζ := hH
    have hI' : (a₁ * (b₁ - b₂)) ζ = a₁ ζ * (b₁ - b₂) ζ := hI
    have hJ' : ((a₁ - a₂) * b₂) ζ = (a₁ - a₂) ζ * b₂ ζ := hJ
    have hK' : (b₁ - b₂) ζ = b₁ ζ - b₂ ζ := hK
    have hL' : (a₁ - a₂) ζ = a₁ ζ - a₂ ζ := hL
    rw [hA', hB', hC', hD', hE', hF', hG', hH', hI', hJ', hK', hL']
    ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma harmonicBoundaryLinearIsometry_one :
    harmonicBoundaryLinearIsometry (hInftyToBoundedHarmonic 1) = 1 := by
  refine eq_of_integral_diskPoissonKernelCircle_mul_eq fun z ↦ ?_
  have hae : (fun ζ : Circle ↦
      (diskPoissonKernelCircle z.1 ζ : ℂ) * (1 : Lp ℂ ∞ (uniformSphereMeasure ℂ)) ζ)
      =ᵐ[uniformSphereMeasure ℂ]
      fun ζ : Circle ↦ (diskPoissonKernelCircle z.1 ζ : ℂ) := by
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := uniformSphereMeasure ℂ)] with (ζ : Circle) hζ
    have hζ' : (1 : Lp ℂ ∞ (uniformSphereMeasure ℂ)) ζ = 1 := hζ
    rw [hζ', mul_one]
  refine Eq.trans ?_ (integral_congr_ae hae).symm
  rw [integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry]
  have h1 : (hInftyToBoundedHarmonic 1).1 z = 1 := rfl
  rw [h1]
  change 1 = ∫ ζ : Circle, (diskPoissonKernelCircle z.1 ζ : ℂ) ∂(uniformSphereMeasure ℂ)
  have hreal := integral_diskPoissonKernelCircle_real z
  rw [integral_uniformSphereMeasure_eq_intervalIntegral_real] at hreal
  rw [integral_uniformSphereMeasure_eq_intervalIntegral_complex]
  have hcoe : (∫ t in -Real.pi..Real.pi, (diskPoissonKernelCircle z.1 (Circle.exp t) : ℂ)) =
      ((∫ t in -Real.pi..Real.pi, diskPoissonKernelCircle z.1 (Circle.exp t) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hcoe]
  exact_mod_cast hreal.symm

/-- **Isometric algebra homomorphism $H^\infty(\mathbb{D}) \hookrightarrow L^\infty(\mathbb{T})$**
(Theorem 1 of `arXiv:2511.16489v1`): mapping $f \in H^\infty(\mathbb{D})$ to its unique radial
boundary function $f^* \in L^\infty(\mathbb{T})$ is an isometric $\mathbb{C}$-algebra
homomorphism. -/
def hInftyBoundaryHom :
    HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] Lp ℂ ∞ (uniformSphereMeasure ℂ) where
  toFun f := harmonicBoundaryLinearIsometry (hInftyToBoundedHarmonic f)
  map_one' := harmonicBoundaryLinearIsometry_one
  map_mul' f g := by
    let uf := hInftyToBoundedHarmonic f
    let ug := hInftyToBoundedHarmonic g
    let ufg := hInftyToBoundedHarmonic (f * g)
    let fstar := harmonicBoundaryLinearIsometry uf
    let gstar := harmonicBoundaryLinearIsometry ug
    let fgstar := harmonicBoundaryLinearIsometry ufg
    have hlim_fg : Tendsto (fun r : ℝ ↦ linftyToL1Circle (radialSliceLinfty ufg r))
        (𝓝[<] 1) (𝓝 (linftyToL1Circle fgstar)) :=
      tendsto_linftyToL1Circle_radialSliceLinfty ufg
    have hlim_prod : Tendsto
        (fun r : ℝ ↦ linftyToL1Circle (radialSliceLinfty uf r * radialSliceLinfty ug r))
        (𝓝[<] 1) (𝓝 (linftyToL1Circle (fstar * gstar))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : Tendsto
          (fun r : ℝ ↦
            ‖uf‖ * ‖linftyToL1Circle (radialSliceLinfty ug r) - linftyToL1Circle gstar‖ +
              ‖gstar‖ *
                ‖linftyToL1Circle (radialSliceLinfty uf r) - linftyToL1Circle fstar‖)
          (𝓝[<] 1) (𝓝 (‖uf‖ * 0 + ‖gstar‖ * 0)) := by
        refine ((tendsto_const_nhds (x := ‖uf‖)).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp
            (tendsto_linftyToL1Circle_radialSliceLinfty ug))).add
          ((tendsto_const_nhds (x := ‖gstar‖)).mul
            (tendsto_iff_norm_sub_tendsto_zero.mp
              (tendsto_linftyToL1Circle_radialSliceLinfty uf)))
      rw [mul_zero, mul_zero, add_zero] at hbound
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hbound
      refine (norm_linftyToL1Circle_mul_sub_le
        (radialSliceLinfty uf r) fstar (radialSliceLinfty ug r) gstar).trans ?_
      have hle := mul_le_mul_of_nonneg_right (norm_radialSliceLinfty_le uf r)
        (norm_nonneg (linftyToL1Circle (radialSliceLinfty ug r) - linftyToL1Circle gstar))
      linarith
    have hlim_fg' : Tendsto
        (fun r : ℝ ↦ linftyToL1Circle (radialSliceLinfty uf r * radialSliceLinfty ug r))
        (𝓝[<] 1) (𝓝 (linftyToL1Circle fgstar)) := by
      refine hlim_fg.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have habs : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩
      rw [radialSliceLinfty_hInfty_mul f g habs]
    have h_l1_eq : linftyToL1Circle fgstar = linftyToL1Circle (fstar * gstar) :=
      tendsto_nhds_unique hlim_fg' hlim_prod
    exact sub_eq_zero.mp (linftyToL1Circle_eq_zero_iff.mp (by
      rw [← sub_eq_zero] at h_l1_eq
      apply Lp.ext
      filter_upwards [coeFn_linftyToL1Circle (fgstar - fstar * gstar),
        Lp.coeFn_sub (linftyToL1Circle fgstar) (linftyToL1Circle (fstar * gstar)),
        coeFn_linftyToL1Circle fgstar, coeFn_linftyToL1Circle (fstar * gstar),
        Lp.coeFn_sub fgstar (fstar * gstar),
        Lp.coeFn_zero (E := ℂ) (p := 1) (μ := uniformSphereMeasure ℂ),
        Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := uniformSphereMeasure ℂ)]
        with ζ h1 h2 h3 h4 h5 h6 h7
      have hval : (linftyToL1Circle fgstar - linftyToL1Circle (fstar * gstar)) ζ =
          (0 : Lp ℂ 1 (uniformSphereMeasure ℂ)) ζ := by rw [h_l1_eq]
      rw [h2, Pi.sub_apply, h3, h4, h6, Pi.zero_apply] at hval
      rw [h1, h5, Pi.sub_apply]
      exact hval.trans h7.symm))
  map_zero' := map_zero _
  map_add' f g := map_add harmonicBoundaryLinearIsometry (hInftyToBoundedHarmonic f)
    (hInftyToBoundedHarmonic g)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      harmonicBoundaryLinearIsometry_one]

/-- Explicit definition of `hInftyBoundaryHom`. -/
theorem hInftyBoundaryHom_def (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyBoundaryHom f = harmonicBoundaryLinearIsometry (hInftyToBoundedHarmonic f) := by
  rw [hInftyBoundaryHom]
  rfl

/-- Norm preservation of `hInftyBoundaryHom`: $\|f^*\|_{L^\infty(\mathbb{T})} =
\|f\|_{H^\infty(\mathbb{D})}$. -/
@[simp]
theorem norm_hInftyBoundaryHom (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖hInftyBoundaryHom f‖ = ‖f‖ := by
  rw [hInftyBoundaryHom_def]
  exact (harmonicBoundaryLinearIsometry.norm_map (hInftyToBoundedHarmonic f)).trans
    (hInftyToBoundedHarmonic.norm_map f)

/-- `hInftyBoundaryHom` is a global isometry $H^\infty(\mathbb{D}) \to L^\infty(\mathbb{T})$. -/
theorem isometry_hInftyBoundaryHom : Isometry hInftyBoundaryHom :=
  AddMonoidHomClass.isometry_of_norm hInftyBoundaryHom norm_hInftyBoundaryHom

/-- Injectivity of `hInftyBoundaryHom`. -/
theorem injective_hInftyBoundaryHom : Function.Injective hInftyBoundaryHom :=
  isometry_hInftyBoundaryHom.injective

/-- Angular $[-\pi, \pi]$ Poisson integral formula for `hInftyBoundaryHom f`:
$f(r e^{i\sigma}) = \frac{1}{2\pi} \int_{-\pi}^{\pi} f^*(e^{it}) P_r(\sigma - t)\,dt$. -/
theorem intervalIntegral_hInftyBoundaryHom (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : ℝ) :
    (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
      hInftyBoundaryHom f (Circle.exp t) * (unitDiskPoissonKernel r (σ - t) : ℂ) =
      f.1 ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
          norm_exp_ofReal_mul_I, mul_one]
        exact hr1⟩ := by
  rw [hInftyBoundaryHom_def]
  exact intervalIntegral_harmonicBoundaryLinearIsometry (hInftyToBoundedHarmonic f) hr0 hr1 σ

/-- Complete Theorem 1 (`\label{boundary-behaviour}`) summary for $H^\infty(\mathbb{D})$: every
$f \in H^\infty(\mathbb{D})$ admits a unique boundary representative
$f^* = \mathrm{hInftyBoundaryHom}\, f \in L^\infty(\mathbb{T})$ reproducing $f$ on $\mathbb{D}$ via
the Poisson integral, and `hInftyBoundaryHom` is an isometric $\mathbb{C}$-algebra homomorphism. -/
theorem existsUnique_boundaryLinfty_of_hInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (∃! fstar : Lp ℂ ∞ (uniformSphereMeasure ℂ),
      ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : ℝ),
        f.1 ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
          rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
            norm_exp_ofReal_mul_I, mul_one]
          exact hr1⟩ =
          (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
            fstar (Circle.exp t) * (unitDiskPoissonKernel r (σ - t) : ℂ)) ∧
      (∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : ℝ),
        f.1 ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
          rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
            norm_exp_ofReal_mul_I, mul_one]
          exact hr1⟩ =
          (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
            hInftyBoundaryHom f (Circle.exp t) * (unitDiskPoissonKernel r (σ - t) : ℂ)) ∧
      Isometry hInftyBoundaryHom := by
  refine ⟨⟨hInftyBoundaryHom f, fun {r} hr0 hr1 σ ↦
      (intervalIntegral_hInftyBoundaryHom f hr0 hr1 σ).symm, fun g hg ↦ ?_⟩,
    fun {r} hr0 hr1 σ ↦ (intervalIntegral_hInftyBoundaryHom f hr0 hr1 σ).symm,
    isometry_hInftyBoundaryHom⟩
  refine eq_of_integral_diskPoissonKernelCircle_mul_eq fun z ↦ ?_
  obtain ⟨r, σ, hr0, hr1, hz_sub⟩ := exists_polar_unitBall z
  let w : ball (0 : ℂ) 1 := ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
      norm_exp_ofReal_mul_I, mul_one]
    exact hr1⟩
  rw [hz_sub]
  have h1 : (∫ ζ : Circle, (diskPoissonKernelCircle w.1 ζ : ℂ) *
      g ζ ∂(uniformSphereMeasure ℂ)) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
        g (Circle.exp t) * (unitDiskPoissonKernel r (σ - t) : ℂ) := by
    rw [integral_uniformSphereMeasure_eq_intervalIntegral_complex]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t, mul_comm]
  rw [h1, ← hg hr0 hr1 σ, hInftyBoundaryHom_def]
  rw [integral_diskPoissonKernelCircle_mul_harmonicBoundaryLinearIsometry]
  rfl

end Papers.arxiv_2511_16489
