module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.L2
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Topology.Instances.Rat
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Graphon Kernel Integral Operators, Rayleigh Supremum, and Step-Matrix Kernels

This module develops the $L^2$ integral operator theory for symmetric bounded measurable kernels
(`TauCeti.DenseGraphLimits.SymmKernel`) and graphons (`TauCeti.DenseGraphLimits.Graphon`) under
standard Lean axioms:

- Scalar integral operator `kernelIntegralCLM` on $L^2(\mu; \mathbb{R})$, linearity in the kernel,
  product-integral inner-product representation, self-adjointness, Hilbert–Schmidt norm bound,
  uniform pointwise norm bound, and compactness.
- Rayleigh-quotient largest eigenvalue `kernelLargestEigenvalue` and the Perron–Frobenius
  operator-norm identity for nonnegative kernels and graphons, together with constant-$1$
  witnesses.
- Bochner Hilbert-space-valued integral operator `kernelVectorL2CLM` on $L^2(\mu; H)$ without
  separability assumptions on $H$, and its sharp operator-norm domination by the scalar operator
  norm.
- Piecewise-constant step-matrix symmetric kernels `symmKernelOfSymmMatrix` and step graphons
  `graphonOfSymmMatrix` on the unit interval $[0, 1]$.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal InnerProductSpace unitInterval

namespace Papers.arxiv_2507_00561

/-! ### Private $L^2$ kernel and integral estimates -/

section KernelHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem memLp_symmKernel [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    MemLp (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ) := by
  obtain ⟨C, hC⟩ := K.exists_bound
  exact MemLp.of_bound K.measurable.aestronglyMeasurable C
    (.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hC p.1 p.2)

private theorem enorm_sq_eq_lintegral_enorm_sq {γ E : Type*} [MeasurableSpace γ]
    {ρ : Measure γ} [NormedAddCommGroup E] (f : Lp E 2 ρ) :
    ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ρ := by
  have h : ‖f‖ₑ = eLpNorm f 2 ρ := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [h, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

private theorem norm_symmKernel_toLp_sq [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    ‖(memLp_symmKernel K).toLp (fun p : Ω × Ω ↦ K p.1 p.2)‖ ^ 2 = l2sq μ K := by
  set k := (memLp_symmKernel K).toLp (fun p : Ω × Ω ↦ K p.1 p.2)
  have hinner : ⟪k, k⟫_ℝ = ‖k‖ ^ 2 := real_inner_self_eq_norm_sq k
  rw [← hinner, L2.inner_def, l2sq_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_symmKernel K).coeFn_toLp] with p hp
  rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem norm_symmKernel_toLp [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    ‖(memLp_symmKernel K).toLp (fun p : Ω × Ω ↦ K p.1 p.2)‖ = Real.sqrt (l2sq μ K) := by
  rw [← norm_symmKernel_toLp_sq K, Real.sqrt_sq (norm_nonneg _)]

private theorem integrable_kernel_mul [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f : Lp ℝ 2 μ) (x : Ω) : Integrable (fun y ↦ K x y * f y) μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hK_mem : MemLp (fun y ↦ K x y) 2 μ :=
    MemLp.of_bound (K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC x y)
  exact memLp_one_iff_integrable.1 (hK_mem.mul (Lp.memLp f))

private theorem enorm_integral_mul_le_eLpNorm_two (f g : Ω → ℝ) :
    ‖∫ y, f y * g y ∂μ‖ₑ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ :=
  ((eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one).trans
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g) (p := 2) (q := 2) zero_lt_one)

private theorem eLpNorm_integral_kernel_mul_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f : Lp ℝ 2 μ) :
    eLpNorm (fun x ↦ ∫ y, K x y * f y ∂μ) 2 μ ≤
      eLpNorm (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ) * eLpNorm f 2 μ := by
  have hmeas_p : AEStronglyMeasurable (Function.uncurry fun x y ↦ K x y * f y) (μ.prod μ) :=
    K.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd
  have hsec : AEStronglyMeasurable (fun x ↦ eLpNorm (fun y ↦ K x y) 2 μ) μ :=
    K.measurable.aestronglyMeasurable.eLpNorm_prod_right
  calc eLpNorm (fun x ↦ ∫ y, K x y * f y ∂μ) 2 μ
      ≤ eLpNorm (fun x ↦ eLpNorm (fun y ↦ K x y) 2 μ * eLpNorm f 2 μ) 2 μ :=
        eLpNorm_mono_eNorm hmeas_p.integral_prod_right' fun x ↦ by
          simpa only [eNorm_eq_self] using enorm_integral_mul_le_eLpNorm_two (fun y ↦ K x y) f
    _ = eLpNorm (fun x ↦ eLpNorm (fun y ↦ K x y) 2 μ) 2 μ * eLpNorm f 2 μ := by
        simp_rw [mul_comm _ (eLpNorm f 2 μ)]
        rw [eLpNorm_const_mul_ennreal hsec, mul_comm]
    _ = eLpNorm (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ) * eLpNorm f 2 μ :=
        congrArg (· * eLpNorm (f : Ω → ℝ) 2 μ)
          (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm K.measurable.aestronglyMeasurable).symm

private theorem memLp_integral_kernel_mul [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f : Lp ℝ 2 μ) : MemLp (fun x ↦ ∫ y, K x y * f y ∂μ) 2 μ :=
  (eLpNorm_integral_kernel_mul_le K f).trans_lt
    (ENNReal.mul_lt_top (memLp_symmKernel K).eLpNorm_lt_top (Lp.eLpNorm_lt_top f))

private abbrev kernelApply [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_integral_kernel_mul K f).toLp (fun x ↦ ∫ y, K x y * f y ∂μ)

private theorem norm_kernelApply_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (f : Lp ℝ 2 μ) :
    ‖kernelApply K f‖ ≤ Real.sqrt (l2sq μ K) * ‖f‖ := by
  have hk_norm : (eLpNorm (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ)).toReal =
      Real.sqrt (l2sq μ K) := by
    rw [← norm_symmKernel_toLp K, Lp.norm_toLp]
  rw [Lp.norm_toLp, ← hk_norm, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (memLp_symmKernel K).eLpNorm_ne_top (Lp.eLpNorm_ne_top f))
    (eLpNorm_integral_kernel_mul_le K f)

end KernelHelpers

/-! ### Scalar $L^2$ kernel integral operator -/

section ScalarOperator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The scalar $L^2$ integral operator $T_K \colon L^2(\mu; \mathbb{R}) \to L^2(\mu; \mathbb{R})$
associated with a symmetric bounded measurable kernel $K$, sending $f$ to the class of
$x \mapsto \int K(x, y)\,f(y)\,d\mu(y)$. -/
def kernelIntegralCLM [IsFiniteMeasure μ] (K : SymmKernel Ω μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := kernelApply K
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_integral_kernel_mul K (f + g)),
          Lp.coeFn_add (kernelApply K f) (kernelApply K g),
          MemLp.coeFn_toLp (memLp_integral_kernel_mul K f),
          MemLp.coeFn_toLp (memLp_integral_kernel_mul K g)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, ← integral_add (integrable_kernel_mul K f x)
          (integrable_kernel_mul K g x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_integral_kernel_mul K (c • f)),
          Lp.coeFn_smul c (kernelApply K f),
          MemLp.coeFn_toLp (memLp_integral_kernel_mul K f)] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    (Real.sqrt (l2sq μ K)) fun f ↦ norm_kernelApply_le K f

/-- Almost-everywhere integral formula for `kernelIntegralCLM K f`. -/
theorem coeFn_kernelIntegralCLM [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (f : Lp ℝ 2 μ) :
    (kernelIntegralCLM K f : Ω → ℝ) =ᵐ[μ] fun x ↦ ∫ y, K x y * f y ∂μ :=
  MemLp.coeFn_toLp (memLp_integral_kernel_mul K f)

/-- The scalar integral operator of the zero kernel is zero. -/
@[simp]
theorem kernelIntegralCLM_zero [IsFiniteMeasure μ] :
    kernelIntegralCLM (0 : SymmKernel Ω μ) = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  change ((kernelIntegralCLM (0 : SymmKernel Ω μ) f : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
    ((0 : Lp ℝ 2 μ) : Ω → ℝ)
  filter_upwards [coeFn_kernelIntegralCLM (0 : SymmKernel Ω μ) f, Lp.coeFn_zero ℝ 2 μ] with x h1 h2
  rw [h1, h2, Pi.zero_apply]
  simp

/-- The scalar integral operator commutes with kernel addition. -/
@[simp]
theorem kernelIntegralCLM_add [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    kernelIntegralCLM (K + L) = kernelIntegralCLM K + kernelIntegralCLM L := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  change ((kernelIntegralCLM (K + L) f : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
    ((kernelIntegralCLM K f + kernelIntegralCLM L f : Lp ℝ 2 μ) : Ω → ℝ)
  filter_upwards [coeFn_kernelIntegralCLM (K + L) f,
    Lp.coeFn_add (kernelIntegralCLM K f) (kernelIntegralCLM L f),
    coeFn_kernelIntegralCLM K f, coeFn_kernelIntegralCLM L f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4,
    ← integral_add (integrable_kernel_mul K f x) (integrable_kernel_mul L f x)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_add, Pi.add_apply, Pi.add_apply, add_mul]

/-- The scalar integral operator commutes with kernel subtraction. -/
@[simp]
theorem kernelIntegralCLM_sub [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    kernelIntegralCLM (K - L) = kernelIntegralCLM K - kernelIntegralCLM L := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  change ((kernelIntegralCLM (K - L) f : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
    ((kernelIntegralCLM K f - kernelIntegralCLM L f : Lp ℝ 2 μ) : Ω → ℝ)
  filter_upwards [coeFn_kernelIntegralCLM (K - L) f,
    Lp.coeFn_sub (kernelIntegralCLM K f) (kernelIntegralCLM L f),
    coeFn_kernelIntegralCLM K f, coeFn_kernelIntegralCLM L f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4,
    ← integral_sub (integrable_kernel_mul K f x) (integrable_kernel_mul L f x)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_sub, Pi.sub_apply, Pi.sub_apply, sub_mul]

/-- The scalar integral operator commutes with kernel negation. -/
@[simp]
theorem kernelIntegralCLM_neg [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    kernelIntegralCLM (-K) = -(kernelIntegralCLM K) := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  change ((kernelIntegralCLM (-K) f : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
    ((-(kernelIntegralCLM K f) : Lp ℝ 2 μ) : Ω → ℝ)
  filter_upwards [coeFn_kernelIntegralCLM (-K) f, Lp.coeFn_neg (kernelIntegralCLM K f),
    coeFn_kernelIntegralCLM K f] with x h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_neg, Pi.neg_apply, Pi.neg_apply, neg_mul]

/-- The scalar integral operator commutes with scalar multiplication of kernels. -/
@[simp]
theorem kernelIntegralCLM_smul [IsFiniteMeasure μ] (c : ℝ) (K : SymmKernel Ω μ) :
    kernelIntegralCLM (c • K) = c • kernelIntegralCLM K := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  change ((kernelIntegralCLM (c • K) f : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
    ((c • kernelIntegralCLM K f : Lp ℝ 2 μ) : Ω → ℝ)
  filter_upwards [coeFn_kernelIntegralCLM (c • K) f, Lp.coeFn_smul c (kernelIntegralCLM K f),
    coeFn_kernelIntegralCLM K f] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem integrable_kernel_prod_mul [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f g : Lp ℝ 2 μ) :
    Integrable (fun p : Ω × Ω ↦ K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) := by
  have hgf : MemLp (fun p : Ω × Ω ↦ g p.1 * f p.2) 2 (μ.prod μ) :=
    (Lp.memLp g).mul_prod (Lp.memLp f)
  exact (memLp_one_iff_integrable.1 ((memLp_symmKernel K).mul hgf)).congr
    (.of_forall fun p ↦ by dsimp only [Pi.mul_apply]; ring)

/-- Product-integral representation of the inner product $\langle T_K f, g \rangle_{L^2}$. -/
theorem inner_kernelIntegralCLM_eq_prod [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (f g : Lp ℝ 2 μ) :
    ⟪kernelIntegralCLM K f, g⟫_ℝ = ∫ p : Ω × Ω, K p.1 p.2 * f p.2 * g p.1 ∂(μ.prod μ) := by
  rw [L2.inner_def, integral_prod _ (integrable_kernel_prod_mul K f g)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kernelIntegralCLM K f] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)

/-- Every symmetric kernel integral operator is self-adjoint on $L^2(\mu; \mathbb{R})$. -/
theorem isSelfAdjoint_kernelIntegralCLM [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    IsSelfAdjoint (kernelIntegralCLM K) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪kernelIntegralCLM K f, g⟫_ℝ = ⟪f, kernelIntegralCLM K g⟫_ℝ
  rw [inner_kernelIntegralCLM_eq_prod, real_inner_comm, inner_kernelIntegralCLM_eq_prod]
  rw [← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [K.symm p.2 p.1]
  ring

/-- Hilbert–Schmidt operator-norm upper bound:
$\|T_K\| \le \sqrt{\|K\|_{L^2(\mu \otimes \mu)}^2}$. -/
theorem norm_kernelIntegralCLM_le_sqrt_l2sq [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    ‖kernelIntegralCLM K‖ ≤ Real.sqrt (l2sq μ K) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_kernelApply_le K)

/-- On a probability space, a uniform pointwise bound $|K(x, y)| \le C$ yields $\|T_K\| \le C$. -/
theorem norm_kernelIntegralCLM_le_of_abs_le [IsProbabilityMeasure μ] (K : SymmKernel Ω μ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ x y, |K x y| ≤ C) : ‖kernelIntegralCLM K‖ ≤ C := by
  have hsq : l2sq μ K ≤ C ^ 2 := by
    rw [l2sq_def]
    calc ∫ p, K p.1 p.2 ^ 2 ∂(μ.prod μ)
        ≤ ∫ _ : Ω × Ω, C ^ 2 ∂(μ.prod μ) := by
          refine integral_mono_of_nonneg (.of_forall fun p ↦ sq_nonneg _)
            (integrable_const _) (.of_forall fun p ↦ ?_)
          dsimp only
          rw [← sq_abs (K p.1 p.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK p.1 p.2) 2
      _ = C ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  exact (norm_kernelIntegralCLM_le_sqrt_l2sq K).trans
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hC))

private theorem inner_slice_eq_integral [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (x : Ω)
    (u : Lp ℝ 2 μ) :
    have hK_mem : MemLp (fun y ↦ K x y) 2 μ := by
      obtain ⟨C, hC⟩ := K.exists_bound
      exact MemLp.of_bound
        (K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC x y)
    ⟪hK_mem.toLp (fun y ↦ K x y), u⟫_ℝ = ∫ y, K x y * u y ∂μ := by
  intro hK_mem
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hK_mem.coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

private theorem sum_enorm_sq_integral_kernel_mul_le [IsFiniteMeasure μ] {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (s : Finset ι) (K : SymmKernel Ω μ) (x : Ω) :
    ∑ i ∈ s, ‖∫ y, K x y * b i y ∂μ‖ₑ ^ 2 ≤ ∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ := by
  have hK_mem : MemLp (fun y ↦ K x y) 2 μ := by
    obtain ⟨C, hC⟩ := K.exists_bound
    exact MemLp.of_bound
      (K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC x y)
  set k : Lp ℝ 2 μ := hK_mem.toLp (fun y ↦ K x y)
  have hterm : ∀ i : ι, ‖∫ y, K x y * b i y ∂μ‖ₑ ^ 2 = ENNReal.ofReal (‖⟪b i, k⟫_ℝ‖ ^ 2) :=
    fun i ↦ by
      rw [← inner_slice_eq_integral K x (b i), norm_inner_symm,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc ∑ i ∈ s, ‖∫ y, K x y * b i y ∂μ‖ₑ ^ 2
      = ENNReal.ofReal (∑ i ∈ s, ‖⟪b i, k⟫_ℝ‖ ^ 2) := by
        simp_rw [hterm]
        exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
    _ ≤ ENNReal.ofReal (‖k‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (b.orthonormal.sum_inner_products_le k)
    _ = ‖k‖ₑ ^ 2 := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ∫⁻ y, ‖k y‖ₑ ^ 2 ∂μ := enorm_sq_eq_lintegral_enorm_sq k
    _ = ∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hK_mem.coeFn_toLp] with y hy
        rw [hy]

private theorem hilbertSchmidtEnergy_kernelIntegralCLM_le [IsFiniteMeasure μ] {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (K : SymmKernel Ω μ) :
    (kernelIntegralCLM K).hilbertSchmidtEnergy b ≤ ENNReal.ofReal (l2sq μ K) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hcol : ∀ i : ι, ‖kernelIntegralCLM K (b i)‖ₑ ^ 2 =
      ∫⁻ x, ‖∫ y, K x y * b i y ∂μ‖ₑ ^ 2 ∂μ := fun i ↦ by
    rw [enorm_sq_eq_lintegral_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_kernelIntegralCLM K (b i)] with x hx
    rw [hx]
  have hmeas : ∀ i : ι, AEMeasurable (fun x ↦ ‖∫ y, K x y * b i y ∂μ‖ₑ ^ 2) μ := fun i ↦
    ((memLp_integral_kernel_mul K (b i)).aestronglyMeasurable.eNorm).pow_const 2
  set kLp : Lp ℝ 2 (μ.prod μ) := (memLp_symmKernel K).toLp (fun p : Ω × Ω ↦ K p.1 p.2)
  calc ∑ i ∈ s, ‖kernelIntegralCLM K (b i)‖ₑ ^ 2
      = ∫⁻ x, (∑ i ∈ s, ‖∫ y, K x y * b i y ∂μ‖ₑ ^ 2) ∂μ := by
        simp_rw [hcol]
        exact (lintegral_finsetSum' s fun i _ ↦ hmeas i).symm
    _ ≤ ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ ∂μ :=
        lintegral_mono fun x ↦ sum_enorm_sq_integral_kernel_mul_le b s K x
    _ = ∫⁻ p : Ω × Ω, ‖K p.1 p.2‖ₑ ^ 2 ∂(μ.prod μ) :=
        (lintegral_prod _ (K.measurable.aestronglyMeasurable.eNorm.pow_const 2)).symm
    _ = ∫⁻ p : Ω × Ω, ‖kLp p‖ₑ ^ 2 ∂(μ.prod μ) := by
        refine lintegral_congr_ae ?_
        filter_upwards [(memLp_symmKernel K).coeFn_toLp] with p hp
        rw [hp]
    _ = ‖kLp‖ₑ ^ 2 := (enorm_sq_eq_lintegral_enorm_sq kLp).symm
    _ = ENNReal.ofReal (l2sq μ K) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_symmKernel_toLp_sq K]

/-- Every symmetric kernel integral operator on a finite measure space is compact. -/
theorem isCompactOperator_kernelIntegralCLM [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    IsCompactOperator (kernelIntegralCLM K) := by
  obtain ⟨_, ⟨b⟩⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    ((hilbertSchmidtEnergy_kernelIntegralCLM_le b K).trans_lt ENNReal.ofReal_lt_top).ne

end ScalarOperator

/-! ### Rayleigh supremum and Perron–Frobenius operator-norm identity -/

section Rayleigh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Rayleigh-quotient supremum $\sup_{\|f\|_2 = 1} \langle f, T_K f \rangle$ of the scalar
integral operator associated with a symmetric kernel $K$. -/
def kernelLargestEigenvalue [IsFiniteMeasure μ] (K : SymmKernel Ω μ) : ℝ :=
  sSup {r : ℝ | ∃ f : Lp ℝ 2 μ, ‖f‖ = 1 ∧ r = ⟪f, kernelIntegralCLM K f⟫_ℝ}

/-- Definitional unfolding of `kernelLargestEigenvalue`. -/
theorem kernelLargestEigenvalue_def [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    kernelLargestEigenvalue K =
      sSup {r : ℝ | ∃ f : Lp ℝ 2 μ, ‖f‖ = 1 ∧ r = ⟪f, kernelIntegralCLM K f⟫_ℝ} := by rfl

private theorem bddAbove_rayleigh_set [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    BddAbove {r : ℝ | ∃ f : Lp ℝ 2 μ, ‖f‖ = 1 ∧ r = ⟪f, kernelIntegralCLM K f⟫_ℝ} := by
  refine ⟨‖kernelIntegralCLM K‖, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  have h1 : ⟪f, kernelIntegralCLM K f⟫_ℝ ≤ ‖⟪f, kernelIntegralCLM K f⟫_ℝ‖ := le_abs_self _
  have h2 : ‖⟪f, kernelIntegralCLM K f⟫_ℝ‖ ≤ ‖f‖ * ‖kernelIntegralCLM K f‖ :=
    norm_inner_le_norm _ _
  have h3 : ‖f‖ * ‖kernelIntegralCLM K f‖ ≤ ‖f‖ * (‖kernelIntegralCLM K‖ * ‖f‖) :=
    mul_le_mul_of_nonneg_left ((kernelIntegralCLM K).le_opNorm f) (norm_nonneg f)
  linarith [show ‖f‖ * (‖kernelIntegralCLM K‖ * ‖f‖) = ‖kernelIntegralCLM K‖ by rw [hf]; ring]

/-- The quadratic form $\langle f, T_K f \rangle$ is bounded above by
`kernelLargestEigenvalue K * ‖f‖ ^ 2` for every $f \in L^2(\mu; \mathbb{R})$. -/
theorem inner_kernelIntegralCLM_le_largestEigenvalue_mul_norm_sq [IsFiniteMeasure μ]
    (K : SymmKernel Ω μ) (f : Lp ℝ 2 μ) :
    ⟪f, kernelIntegralCLM K f⟫_ℝ ≤ kernelLargestEigenvalue K * ‖f‖ ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hfn : 0 < ‖f‖ := norm_pos_iff.2 hf
    let u : Lp ℝ 2 μ := ‖f‖⁻¹ • f
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfn.ne']
    have hle : ⟪u, kernelIntegralCLM K u⟫_ℝ ≤ kernelLargestEigenvalue K :=
      le_csSup (bddAbove_rayleigh_set K) ⟨u, hu, rfl⟩
    have hform : ⟪u, kernelIntegralCLM K u⟫_ℝ = ⟪f, kernelIntegralCLM K f⟫_ℝ / ‖f‖ ^ 2 := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      field_simp [hfn.ne']
    rw [hform, div_le_iff₀ (sq_pos_of_pos hfn)] at hle
    exact hle

private theorem abs_inner_kernelIntegralCLM_le_abs [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (hK : ∀ x y, 0 ≤ K x y) (f : Lp ℝ 2 μ) :
    let g : Lp ℝ 2 μ := (Lp.memLp f).abs.toLp |⇑f|
    ‖g‖ = ‖f‖ ∧ |⟪f, kernelIntegralCLM K f⟫_ℝ| ≤ ⟪g, kernelIntegralCLM K g⟫_ℝ := by
  let g : Lp ℝ 2 μ := (Lp.memLp f).abs.toLp |⇑f|
  have hg_ae : (g : Ω → ℝ) =ᵐ[μ] fun x ↦ |f x| := MemLp.coeFn_toLp (Lp.memLp f).abs
  have hg_norm : ‖g‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    calc eLpNorm (g : Ω → ℝ) 2 μ = eLpNorm (fun x ↦ ‖f x‖) 2 μ :=
          eLpNorm_congr_ae (hg_ae.mono fun x hx ↦ by rw [hx]; exact (Real.norm_eq_abs _).symm)
      _ = eLpNorm (f : Ω → ℝ) 2 μ := eLpNorm_norm (f : Ω → ℝ) (Lp.aestronglyMeasurable f)
  refine ⟨hg_norm, ?_⟩
  change |⟪f, kernelIntegralCLM K f⟫_ℝ| ≤ ⟪g, kernelIntegralCLM K g⟫_ℝ
  rw [real_inner_comm (kernelIntegralCLM K f) f, real_inner_comm (kernelIntegralCLM K g) g,
    inner_kernelIntegralCLM_eq_prod, inner_kernelIntegralCLM_eq_prod]
  calc |∫ p, K p.1 p.2 * f p.2 * f p.1 ∂(μ.prod μ)|
      = ‖∫ p, K p.1 p.2 * f p.2 * f p.1 ∂(μ.prod μ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ p, ‖K p.1 p.2 * f p.2 * f p.1‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
    _ = ∫ p, K p.1 p.2 * g p.2 * g p.1 ∂(μ.prod μ) := by
        refine integral_congr_ae ?_
        filter_upwards [QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hg_ae,
          QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hg_ae]
          with p hgfst hgsnd
        dsimp only [Function.comp_apply] at hgfst hgsnd
        rw [hgfst, hgsnd, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK p.1 p.2)]

/-- **Perron–Frobenius operator-norm identity**: for every pointwise nonnegative symmetric kernel
$K$, the Rayleigh supremum `kernelLargestEigenvalue K` equals the operator norm
`‖kernelIntegralCLM K‖`. -/
theorem kernelLargestEigenvalue_eq_norm_of_nonneg [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (hK : ∀ x y, 0 ≤ K x y) : kernelLargestEigenvalue K = ‖kernelIntegralCLM K‖ := by
  rcases subsingleton_or_nontrivial (Lp ℝ 2 μ) with hsub | hnt
  · have hemp : {r : ℝ | ∃ f : Lp ℝ 2 μ, ‖f‖ = 1 ∧ r = ⟪f, kernelIntegralCLM K f⟫_ℝ} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro f hf
      simp [Subsingleton.elim f 0] at hf
    have hnorm0 : ‖kernelIntegralCLM K‖ = 0 := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun f ↦ by simp [Subsingleton.elim f 0])
      (norm_nonneg _)
    rw [kernelLargestEigenvalue_def, hemp, Real.sSup_empty, hnorm0]
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Lp ℝ 2 μ)
    let u₀ : Lp ℝ 2 μ := ‖v₀‖⁻¹ • v₀
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
    have hle : kernelLargestEigenvalue K ≤ ‖kernelIntegralCLM K‖ := by
      refine csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_
      rintro r ⟨f, hf, rfl⟩
      have h1 : ⟪f, kernelIntegralCLM K f⟫_ℝ ≤ ‖⟪f, kernelIntegralCLM K f⟫_ℝ‖ := le_abs_self _
      have h2 : ‖⟪f, kernelIntegralCLM K f⟫_ℝ‖ ≤ ‖f‖ * ‖kernelIntegralCLM K f‖ :=
        norm_inner_le_norm _ _
      have h3 : ‖f‖ * ‖kernelIntegralCLM K f‖ ≤ ‖f‖ * (‖kernelIntegralCLM K‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left ((kernelIntegralCLM K).le_opNorm f) (norm_nonneg f)
      linarith [show ‖f‖ * (‖kernelIntegralCLM K‖ * ‖f‖) = ‖kernelIntegralCLM K‖ by rw [hf]; ring]
    have hnonneg : 0 ≤ kernelLargestEigenvalue K := by
      have ⟨hgn, hgle⟩ := abs_inner_kernelIntegralCLM_le_abs K hK u₀
      exact (abs_nonneg _).trans <| hgle.trans <|
        le_csSup (bddAbove_rayleigh_set K) ⟨_, hgn.trans hu₀, rfl⟩
    refine le_antisymm hle ?_
    rw [(kernelIntegralCLM K).norm_eq_iSup_rayleighQuotient
      (isSelfAdjoint_kernelIntegralCLM K).isSymmetric]
    refine ciSup_le fun f ↦ ?_
    rcases eq_or_ne f 0 with rfl | hf0
    · rw [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      exact hnonneg
    · have hfn : 0 < ‖f‖ := norm_pos_iff.2 hf0
      let u : Lp ℝ 2 μ := ‖f‖⁻¹ • f
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfn.ne']
      have hray : (kernelIntegralCLM K).rayleighQuotient f = ⟪u, kernelIntegralCLM K u⟫_ℝ := by
        rw [← (kernelIntegralCLM K).rayleigh_smul f (inv_ne_zero hfn.ne')]
        change ⟪kernelIntegralCLM K u, u⟫_ℝ / ‖u‖ ^ 2 = ⟪u, kernelIntegralCLM K u⟫_ℝ
        rw [hu, one_pow, div_one, real_inner_comm]
      rw [hray]
      have ⟨hgn, hgle⟩ := abs_inner_kernelIntegralCLM_le_abs K hK u
      exact hgle.trans (le_csSup (bddAbove_rayleigh_set K) ⟨_, hgn.trans hu, rfl⟩)

end Rayleigh

/-! ### Graphon operator norms, Rayleigh supremum, and constant-$1$ witnesses -/

section GraphonCorollaries

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every graphon integral operator is a contraction on $L^2(\mu; \mathbb{R})$. -/
theorem norm_kernelIntegralCLM_graphon_le_one (W : Graphon Ω μ) :
    ‖kernelIntegralCLM W.toSymmKernel‖ ≤ 1 :=
  norm_kernelIntegralCLM_le_of_abs_le W.toSymmKernel zero_le_one fun x y ↦ by
    rw [Graphon.coe_toSymmKernel]
    exact abs_le.2 ⟨by linarith [W.nonneg x y], W.le_one x y⟩

/-- For every graphon $W$, the Rayleigh supremum equals the operator norm of $T_W$. -/
theorem kernelLargestEigenvalue_graphon_eq_norm (W : Graphon Ω μ) :
    kernelLargestEigenvalue W.toSymmKernel = ‖kernelIntegralCLM W.toSymmKernel‖ :=
  kernelLargestEigenvalue_eq_norm_of_nonneg W.toSymmKernel fun x y ↦ W.nonneg x y

/-- The largest eigenvalue (Rayleigh supremum) of a graphon is nonnegative. -/
theorem kernelLargestEigenvalue_graphon_nonneg (W : Graphon Ω μ) :
    0 ≤ kernelLargestEigenvalue W.toSymmKernel := by
  rw [kernelLargestEigenvalue_graphon_eq_norm]
  exact norm_nonneg _

/-- The largest eigenvalue (Rayleigh supremum) of a graphon is at most $1$. -/
theorem kernelLargestEigenvalue_graphon_le_one (W : Graphon Ω μ) :
    kernelLargestEigenvalue W.toSymmKernel ≤ 1 := by
  rw [kernelLargestEigenvalue_graphon_eq_norm]
  exact norm_kernelIntegralCLM_graphon_le_one W

end GraphonCorollaries

section GraphonWitnesses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On any probability space, the constant-$1$ graphon has operator norm $1$. -/
theorem norm_kernelIntegralCLM_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ‖kernelIntegralCLM (Graphon.const μ 1).toSymmKernel‖ = 1 := by
  refine le_antisymm (norm_kernelIntegralCLM_graphon_le_one (Graphon.const μ 1)) ?_
  set u : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    rw [Lp.norm_const' 2 μ (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real]
  have hTu : kernelIntegralCLM (Graphon.const μ 1).toSymmKernel u = u := by
    refine Lp.ext ?_
    filter_upwards [coeFn_kernelIntegralCLM (Graphon.const μ 1).toSymmKernel u,
      Lp.coeFn_const 2 μ (1 : ℝ)] with x hTx hux
    rw [hTx, hux, Function.const_apply]
    have hint : ∫ y, (Graphon.const μ 1).toSymmKernel x y * u y ∂μ = ∫ _ : Ω, (1 : ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
      rw [hy, Function.const_apply, Graphon.coe_toSymmKernel, Graphon.const_apply]
      simp
    rw [hint, integral_const, probReal_univ, one_smul]
  have hle := (kernelIntegralCLM (Graphon.const μ 1).toSymmKernel).le_opNorm u
  rw [hTu, hu_norm, mul_one] at hle
  exact hle

/-- On any probability space, the constant-$1$ graphon has largest eigenvalue $1$. -/
theorem kernelLargestEigenvalue_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    kernelLargestEigenvalue (Graphon.const μ 1).toSymmKernel = 1 := by
  rw [kernelLargestEigenvalue_graphon_eq_norm, norm_kernelIntegralCLM_const_one]

/-- Non-degenerate unit-interval witness: the constant-$1$ graphon on $[0, 1]$ has operator
norm $1$. -/
theorem norm_kernelIntegralCLM_const_one_unitInterval :
    ‖kernelIntegralCLM (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel‖ = 1 :=
  norm_kernelIntegralCLM_const_one (volume : Measure unitInterval)

/-- Non-degenerate unit-interval witness: the constant-$1$ graphon on $[0, 1]$ has largest
eigenvalue $1$. -/
theorem kernelLargestEigenvalue_const_one_unitInterval :
    kernelLargestEigenvalue (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel = 1 :=
  kernelLargestEigenvalue_const_one (volume : Measure unitInterval)

end GraphonWitnesses

/-! ### Bochner Hilbert-space-valued kernel integral operator -/

section VectorHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem integrable_kernel_smul [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (a : Lp H 2 μ) (x : Ω) : Integrable (fun y ↦ K x y • a y) μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  have hK_mem : MemLp (fun y ↦ K x y) 2 μ :=
    MemLp.of_bound (K.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      C (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC x y)
  exact memLp_one_iff_integrable.1 (hK_mem.smul (Lp.memLp a))

private theorem enorm_integral_smul_le_eLpNorm_two (f : Ω → ℝ) (a : Ω → H) :
    ‖∫ y, f y • a y ∂μ‖ₑ ≤ eLpNorm f 2 μ * eLpNorm a 2 μ :=
  ((eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one).trans
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := a) (p := 2) (q := 2) zero_lt_one)

private theorem eLpNorm_integral_kernel_smul_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (a : Lp H 2 μ) :
    eLpNorm (fun x ↦ ∫ y, K x y • a y ∂μ) 2 μ ≤
      eLpNorm (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ) * eLpNorm a 2 μ := by
  have hmeas_p : AEStronglyMeasurable (Function.uncurry fun x y ↦ K x y • a y) (μ.prod μ) :=
    K.measurable.aestronglyMeasurable.smul (Lp.aestronglyMeasurable a).comp_snd
  have hsec : AEStronglyMeasurable (fun x ↦ eLpNorm (fun y ↦ K x y) 2 μ) μ :=
    K.measurable.aestronglyMeasurable.eLpNorm_prod_right
  calc eLpNorm (fun x ↦ ∫ y, K x y • a y ∂μ) 2 μ
      ≤ eLpNorm (fun x ↦ eLpNorm (fun y ↦ K x y) 2 μ * eLpNorm a 2 μ) 2 μ :=
        eLpNorm_mono_eNorm hmeas_p.integral_prod_right' fun x ↦ by
          simpa only [eNorm_eq_self] using enorm_integral_smul_le_eLpNorm_two (fun y ↦ K x y) a
    _ = eLpNorm (fun x ↦ eLpNorm (fun y ↦ K x y) 2 μ) 2 μ * eLpNorm a 2 μ := by
        simp_rw [mul_comm _ (eLpNorm a 2 μ)]
        rw [eLpNorm_const_mul_ennreal hsec, mul_comm]
    _ = eLpNorm (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ) * eLpNorm a 2 μ :=
        congrArg (· * eLpNorm (a : Ω → H) 2 μ)
          (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm K.measurable.aestronglyMeasurable).symm

private theorem memLp_integral_kernel_smul [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (a : Lp H 2 μ) : MemLp (fun x ↦ ∫ y, K x y • a y ∂μ) 2 μ :=
  (eLpNorm_integral_kernel_smul_le K a).trans_lt
    (ENNReal.mul_lt_top (memLp_symmKernel K).eLpNorm_lt_top (Lp.eLpNorm_lt_top a))

private abbrev kernelVectorApply [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (a : Lp H 2 μ) :
    Lp H 2 μ :=
  (memLp_integral_kernel_smul K a).toLp (fun x ↦ ∫ y, K x y • a y ∂μ)

private theorem norm_kernelVectorApply_le [IsFiniteMeasure μ] (K : SymmKernel Ω μ)
    (a : Lp H 2 μ) : ‖kernelVectorApply K a‖ ≤ Real.sqrt (l2sq μ K) * ‖a‖ := by
  have hk_norm : (eLpNorm (fun p : Ω × Ω ↦ K p.1 p.2) 2 (μ.prod μ)).toReal =
      Real.sqrt (l2sq μ K) := by
    rw [← norm_symmKernel_toLp K, Lp.norm_toLp]
  rw [Lp.norm_toLp, ← hk_norm, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (memLp_symmKernel K).eLpNorm_ne_top (Lp.eLpNorm_ne_top a))
    (eLpNorm_integral_kernel_smul_le K a)

end VectorHelpers

section VectorOperator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Bochner Hilbert-space-valued kernel integral operator $T_K \otimes \mathrm{Id}_H \colon
L^2(\mu; H) \to L^2(\mu; H)$ sending $a$ to the class of
$x \mapsto \int K(x, y)\,a(y)\,d\mu(y)$. -/
def kernelVectorL2CLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [IsFiniteMeasure μ] (K : SymmKernel Ω μ) : Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  LinearMap.mkContinuous
    { toFun := kernelVectorApply K
      map_add' := fun a b ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_integral_kernel_smul K (a + b)),
          Lp.coeFn_add (kernelVectorApply K a) (kernelVectorApply K b),
          MemLp.coeFn_toLp (memLp_integral_kernel_smul K a),
          MemLp.coeFn_toLp (memLp_integral_kernel_smul K b)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, ← integral_add (integrable_kernel_smul K a x)
          (integrable_kernel_smul K b x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add a b] with y hy
        rw [hy, Pi.add_apply, smul_add]
      map_smul' := fun c a ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_integral_kernel_smul K (c • a)),
          Lp.coeFn_smul c (kernelVectorApply K a),
          MemLp.coeFn_toLp (memLp_integral_kernel_smul K a)] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c a] with y hy
        rw [hy, Pi.smul_apply, smul_comm] }
    (Real.sqrt (l2sq μ K)) fun a ↦ norm_kernelVectorApply_le K a

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Almost-everywhere Bochner integral formula for `kernelVectorL2CLM H K a`. -/
theorem coeFn_kernelVectorL2CLM [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (a : Lp H 2 μ) :
    (kernelVectorL2CLM H K a : Ω → H) =ᵐ[μ] fun x ↦ ∫ y, K x y • a y ∂μ :=
  MemLp.coeFn_toLp (memLp_integral_kernel_smul K a)

/-- The vector-valued integral operator of the zero kernel is zero. -/
@[simp]
theorem kernelVectorL2CLM_zero [IsFiniteMeasure μ] :
    kernelVectorL2CLM H (0 : SymmKernel Ω μ) = 0 := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change ((kernelVectorL2CLM H (0 : SymmKernel Ω μ) a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((0 : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_kernelVectorL2CLM (0 : SymmKernel Ω μ) a, Lp.coeFn_zero H 2 μ]
    with x h1 h2
  rw [h1, h2, Pi.zero_apply]
  simp

/-- The vector-valued integral operator commutes with kernel addition. -/
@[simp]
theorem kernelVectorL2CLM_add [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    kernelVectorL2CLM H (K + L) = kernelVectorL2CLM H K + kernelVectorL2CLM H L := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change ((kernelVectorL2CLM H (K + L) a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((kernelVectorL2CLM H K a + kernelVectorL2CLM H L a : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_kernelVectorL2CLM (K + L) a,
    Lp.coeFn_add (kernelVectorL2CLM H K a) (kernelVectorL2CLM H L a),
    coeFn_kernelVectorL2CLM K a, coeFn_kernelVectorL2CLM L a] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4,
    ← integral_add (integrable_kernel_smul K a x) (integrable_kernel_smul L a x)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_add, Pi.add_apply, Pi.add_apply, add_smul]

/-- The vector-valued integral operator commutes with kernel subtraction. -/
@[simp]
theorem kernelVectorL2CLM_sub [IsFiniteMeasure μ] (K L : SymmKernel Ω μ) :
    kernelVectorL2CLM H (K - L) = kernelVectorL2CLM H K - kernelVectorL2CLM H L := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change ((kernelVectorL2CLM H (K - L) a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((kernelVectorL2CLM H K a - kernelVectorL2CLM H L a : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_kernelVectorL2CLM (K - L) a,
    Lp.coeFn_sub (kernelVectorL2CLM H K a) (kernelVectorL2CLM H L a),
    coeFn_kernelVectorL2CLM K a, coeFn_kernelVectorL2CLM L a] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4,
    ← integral_sub (integrable_kernel_smul K a x) (integrable_kernel_smul L a x)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_sub, Pi.sub_apply, Pi.sub_apply, sub_smul]

/-- The vector-valued integral operator commutes with kernel negation. -/
@[simp]
theorem kernelVectorL2CLM_neg [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    kernelVectorL2CLM H (-K) = -(kernelVectorL2CLM H K) := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change ((kernelVectorL2CLM H (-K) a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((-(kernelVectorL2CLM H K a) : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_kernelVectorL2CLM (-K) a, Lp.coeFn_neg (kernelVectorL2CLM H K a),
    coeFn_kernelVectorL2CLM K a] with x h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_neg, Pi.neg_apply, Pi.neg_apply, neg_smul]

/-- The vector-valued integral operator commutes with scalar multiplication of kernels. -/
@[simp]
theorem kernelVectorL2CLM_smul [IsFiniteMeasure μ] (c : ℝ) (K : SymmKernel Ω μ) :
    kernelVectorL2CLM H (c • K) = c • kernelVectorL2CLM H K := by
  refine ContinuousLinearMap.ext fun a ↦ Lp.ext ?_
  change ((kernelVectorL2CLM H (c • K) a : Lp H 2 μ) : Ω → H) =ᵐ[μ]
    ((c • kernelVectorL2CLM H K a : Lp H 2 μ) : Ω → H)
  filter_upwards [coeFn_kernelVectorL2CLM (c • K) a, Lp.coeFn_smul c (kernelVectorL2CLM H K a),
    coeFn_kernelVectorL2CLM K a] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [SymmKernel.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_smul]

private theorem isSeparable_topologicalClosure_span_countable {D : Set H} (hD : D.Countable) :
    TopologicalSpace.IsSeparable ((Submodule.span ℝ D).topologicalClosure : Set H) := by
  have : Countable D := hD.to_subtype
  let φ : List (D × ℚ) → H := fun l ↦ (l.map fun p ↦ (p.2 : ℝ) • (p.1 : H)).sum
  refine ⟨Set.range φ, Set.countable_range φ, ?_⟩
  have hspan : (Submodule.span ℝ D : Set H) ⊆ closure (Set.range φ) := by
    intro v hv
    change v ∈ Submodule.span ℝ D at hv
    rw [Submodule.mem_span_set'] at hv
    obtain ⟨n, r, d, rfl⟩ := hv
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hε' : 0 < ε / ((n : ℝ) + 1) := div_pos hε (by positivity)
    have hex : ∀ i : Fin n, ∃ q : ℚ,
        ‖((q : ℝ) - r i) • (d i : H)‖ < ε / ((n : ℝ) + 1) := fun i ↦ by
      by_cases hdi : (d i : H) = 0
      · exact ⟨0, by simp [hdi, hε']⟩
      · have hpos : 0 < ‖(d i : H)‖ := norm_pos_iff.2 hdi
        have hmem : r i ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
          rw [Rat.denseRange_cast.closure_eq]
          trivial
        obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.1 hmem
          (ε / ((n : ℝ) + 1) / ‖(d i : H)‖) (div_pos hε' hpos)
        refine ⟨q, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        rwa [lt_div_iff₀ hpos] at hq
    choose q hq using hex
    let l : List (D × ℚ) := List.ofFn fun i : Fin n ↦ (d i, q i)
    refine ⟨φ l, ⟨l, rfl⟩, ?_⟩
    have hφl : φ l = ∑ i : Fin n, (q i : ℝ) • (d i : H) := by
      simp only [φ, l, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    rw [dist_eq_norm, hφl, ← Finset.sum_sub_distrib]
    have hsum : ‖∑ i : Fin n, (r i • (d i : H) - (q i : ℝ) • (d i : H))‖ ≤
        ∑ i : Fin n, ‖((q i : ℝ) - r i) • (d i : H)‖ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← sub_smul, ← norm_neg, ← neg_smul, neg_sub]
    calc ‖∑ i : Fin n, (r i • (d i : H) - (q i : ℝ) • (d i : H))‖
        ≤ ∑ i : Fin n, ‖((q i : ℝ) - r i) • (d i : H)‖ := hsum
      _ ≤ ∑ _i : Fin n, (ε / ((n : ℝ) + 1)) := Finset.sum_le_sum fun i _ ↦ (hq i).le
      _ = (n : ℝ) * (ε / ((n : ℝ) + 1)) := by simp
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  exact closure_minimal hspan isClosed_closure

private theorem countable_of_orthonormal_separable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {ι : Type*}
    {v : ι → E} (hv : Orthonormal ℝ v) : Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hex : ∀ i : ι, ∃ d : D, dist (v i) (d : E) < 1 / 2 := fun i ↦ by
    obtain ⟨x, hxD, hxd⟩ := Metric.mem_closure_iff.1 (hD_dense (v i)) (1 / 2) (by norm_num)
    exact ⟨⟨x, hxD⟩, hxd⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdist : dist (v i) (v j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hv.1 i, hv.1 j,
        hv.2 hne]
      norm_num
    have htri : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j) ≤ dist (v i) (f i : E) + dist (f i : E) (v j) := dist_triangle _ _ _
        _ = dist (v i) (f i : E) + dist (v j) (f j : E) := by
            rw [hij, dist_comm (f j : E) (v j)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
        _ = 1 := by norm_num
    have h1 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    linarith
  have : Countable D := hD_count.to_subtype
  exact hinj.countable

private theorem enorm_sq_eq_tsum_inner_basis {S : Submodule ℝ H}
    {ι : Type*} (b : HilbertBasis ι ℝ S) (v : S) :
    ‖(v : H)‖ₑ ^ 2 = ∑' i : ι, ‖⟪(b i : H), (v : H)⟫_ℝ‖ₑ ^ 2 := by
  have hnorm : ‖(v : H)‖ = ‖b.repr v‖ := by
    change ‖v‖ = ‖b.repr v‖
    exact (b.repr.norm_map v).symm
  have hsum : HasSum (fun i : ι ↦ ‖b.repr v i‖ ^ 2) (‖b.repr v‖ ^ 2) := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    simpa [ENNReal.toReal_ofNat] using lp.hasSum_norm hp (b.repr v)
  have htsum_real : ‖(v : H)‖ ^ 2 = ∑' i : ι, ‖⟪(b i : H), (v : H)⟫_ℝ‖ ^ 2 := by
    rw [hnorm, ← hsum.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    rw [b.repr_apply_apply]
    rfl
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), htsum_real,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (by simpa [b.repr_apply_apply] using hsum.summable)]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Pointwise operator-norm domination for the Bochner Hilbert-space-valued kernel integral
operator: $\|T_K a\|_{L^2(\mu; H)} \le \|T_K\|\,\|a\|_{L^2(\mu; H)}$ for every Hilbert space $H$
(not necessarily separable) and every $a \in L^2(\mu; H)$. -/
theorem norm_kernelVectorL2CLM_apply_le [CompleteSpace H] [IsFiniteMeasure μ]
    (K : SymmKernel Ω μ) (a : Lp H 2 μ) :
    ‖kernelVectorL2CLM H K a‖ ≤ ‖kernelIntegralCLM K‖ * ‖a‖ := by
  let f : Ω → H := (Lp.aestronglyMeasurable a).mk a
  have hf_sm : StronglyMeasurable f := (Lp.aestronglyMeasurable a).stronglyMeasurable_mk
  have hf_ae : (a : Ω → H) =ᵐ[μ] f := (Lp.aestronglyMeasurable a).ae_eq_mk
  obtain ⟨D, hD_count, hD_sub⟩ := hf_sm.isSeparable_range
  let S : Submodule ℝ H := (Submodule.span ℝ D).topologicalClosure
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hS_sep : TopologicalSpace.IsSeparable (S : Set H) :=
    isSeparable_topologicalClosure_span_countable hD_count
  have : TopologicalSpace.SeparableSpace S := hS_sep.separableSpace
  have hf_mem : ∀ x : Ω, f x ∈ S := fun x ↦
    closure_mono Submodule.subset_span (hD_sub ⟨x, rfl⟩)
  have hint_mem : ∀ x : Ω, (∫ y, K x y • a y ∂μ) ∈ S := fun x ↦ by
    have heq : (∫ y, K x y • a y ∂μ) = ∫ y, K x y • f y ∂μ :=
      integral_congr_ae (hf_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    have hint_f : Integrable (fun y ↦ K x y • f y) μ :=
      (integrable_kernel_smul K a x).congr (hf_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [heq, ← Submodule.starProjection_eq_self_iff]
    rw [← S.starProjection.integral_comp_comm hint_f]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    exact Submodule.starProjection_eq_self_iff.2 (S.smul_mem (K x y) (hf_mem y))
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ S
  have : Countable w := countable_of_orthonormal_separable b.orthonormal
  let coord : w → Lp ℝ 2 μ := fun i ↦ (innerSL ℝ (b i : H)).compLp a
  have hcoord_ae : ∀ i : w, (coord i : Ω → ℝ) =ᵐ[μ] fun x ↦ ⟪(b i : H), a x⟫_ℝ := fun i ↦
    ContinuousLinearMap.coeFn_compLp (innerSL ℝ (b i : H)) a
  have hTcoord_ae : ∀ i : w,
      (kernelIntegralCLM K (coord i) : Ω → ℝ) =ᵐ[μ]
        fun x ↦ ⟪(b i : H), (kernelVectorL2CLM H K a) x⟫_ℝ := by
    intro i
    filter_upwards [coeFn_kernelIntegralCLM K (coord i), coeFn_kernelVectorL2CLM K a]
      with x hTx hTa
    rw [hTx, hTa]
    have hcomm := (innerSL ℝ (b i : H)).integral_comp_comm (integrable_kernel_smul K a x)
    rw [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    refine integral_congr_ae ?_
    filter_upwards [hcoord_ae i] with y hy
    rw [hy, innerSL_apply_apply, inner_smul_right]
  have hLHS : ‖kernelVectorL2CLM H K a‖ₑ ^ 2 = ∑' i : w, ‖kernelIntegralCLM K (coord i)‖ₑ ^ 2 := by
    calc ‖kernelVectorL2CLM H K a‖ₑ ^ 2
        = ∫⁻ x, ‖(kernelVectorL2CLM H K a) x‖ₑ ^ 2 ∂μ := enorm_sq_eq_lintegral_enorm_sq _
      _ = ∫⁻ x, (∑' i : w, ‖(kernelIntegralCLM K (coord i)) x‖ₑ ^ 2) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [coeFn_kernelVectorL2CLM K a, ae_all_iff.2 hTcoord_ae] with x hTa hTc
          have hmem : (kernelVectorL2CLM H K a) x ∈ S := hTa.symm ▸ hint_mem x
          rw [enorm_sq_eq_tsum_inner_basis b ⟨(kernelVectorL2CLM H K a) x, hmem⟩]
          refine tsum_congr fun i ↦ ?_
          rw [hTc i]
      _ = ∑' i : w, ∫⁻ x, ‖(kernelIntegralCLM K (coord i)) x‖ₑ ^ 2 ∂μ :=
          lintegral_tsum fun i ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2
      _ = ∑' i : w, ‖kernelIntegralCLM K (coord i)‖ₑ ^ 2 :=
          tsum_congr fun i ↦ (enorm_sq_eq_lintegral_enorm_sq _).symm
  have hRHS : ‖a‖ₑ ^ 2 = ∑' i : w, ‖coord i‖ₑ ^ 2 := by
    calc ‖a‖ₑ ^ 2
        = ∫⁻ x, ‖a x‖ₑ ^ 2 ∂μ := enorm_sq_eq_lintegral_enorm_sq _
      _ = ∫⁻ x, (∑' i : w, ‖(coord i) x‖ₑ ^ 2) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hf_ae, ae_all_iff.2 hcoord_ae] with x hfx hc
          have hmem : a x ∈ S := hfx.symm ▸ hf_mem x
          rw [enorm_sq_eq_tsum_inner_basis b ⟨a x, hmem⟩]
          refine tsum_congr fun i ↦ ?_
          rw [hc i]
      _ = ∑' i : w, ∫⁻ x, ‖(coord i) x‖ₑ ^ 2 ∂μ :=
          lintegral_tsum fun i ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2
      _ = ∑' i : w, ‖coord i‖ₑ ^ 2 :=
          tsum_congr fun i ↦ (enorm_sq_eq_lintegral_enorm_sq _).symm
  have hsq_enorm : ‖kernelVectorL2CLM H K a‖ₑ ^ 2 ≤ (‖kernelIntegralCLM K‖ₑ * ‖a‖ₑ) ^ 2 := by
    calc ‖kernelVectorL2CLM H K a‖ₑ ^ 2
        = ∑' i : w, ‖kernelIntegralCLM K (coord i)‖ₑ ^ 2 := hLHS
      _ ≤ ∑' i : w, (‖kernelIntegralCLM K‖ₑ * ‖coord i‖ₑ) ^ 2 := by
          refine tsum_le_tsum (fun i ↦ pow_le_pow_left' ?_ 2)
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal ((kernelIntegralCLM K).le_opNorm (coord i))
      _ = ‖kernelIntegralCLM K‖ₑ ^ 2 * ∑' i : w, ‖coord i‖ₑ ^ 2 := by
          simp_rw [mul_pow]
          rw [ENNReal.tsum_mul_left]
      _ = ‖kernelIntegralCLM K‖ₑ ^ 2 * ‖a‖ₑ ^ 2 := by rw [hRHS]
      _ = (‖kernelIntegralCLM K‖ₑ * ‖a‖ₑ) ^ 2 := (mul_pow _ _ 2).symm
  have hsq_real : ‖kernelVectorL2CLM H K a‖ ^ 2 ≤ (‖kernelIntegralCLM K‖ * ‖a‖) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm]
    exact hsq_enorm
  exact le_of_sq_le_sq hsq_real (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The operator norm of the Bochner Hilbert-space-valued kernel integral operator is at most
the scalar operator norm `‖kernelIntegralCLM K‖`. -/
theorem norm_kernelVectorL2CLM_le [CompleteSpace H] [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    ‖kernelVectorL2CLM H K‖ ≤ ‖kernelIntegralCLM K‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (kernelIntegralCLM K))
    (norm_kernelVectorL2CLM_apply_le K)

end VectorOperator

/-! ### Step-matrix symmetric kernels and graphons on the unit interval -/

section StepMatrix

/-- The piecewise-constant symmetric kernel on the unit interval $[0, 1]$ induced by an
$N \times N$ real symmetric matrix $G$ via the uniform cell partition `cellFin N`. -/
def symmKernelOfSymmMatrix {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm) :
    SymmKernel unitInterval (volume : Measure unitInterval) where
  toFun x y := G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y)
  symm' x y := (Matrix.IsSymm.apply hG (TauCeti.unitInterval.cellFin N x)
    (TauCeti.unitInterval.cellFin N y)).symm
  meas' := by
    have hpair : Measurable fun p : unitInterval × unitInterval ↦
        (TauCeti.unitInterval.cellFin N p.1, TauCeti.unitInterval.cellFin N p.2) :=
      (TauCeti.unitInterval.measurable_cellFin.comp measurable_fst).prodMk
        (TauCeti.unitInterval.measurable_cellFin.comp measurable_snd)
    exact (measurable_of_countable (fun ij : Fin N × Fin N ↦ G ij.1 ij.2)).comp hpair
  bdd' := by
    refine ⟨∑ i : Fin N, ∑ j : Fin N, |G i j|, fun x y ↦ ?_⟩
    have hinner : |G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y)| ≤
        ∑ j : Fin N, |G (TauCeti.unitInterval.cellFin N x) j| :=
      Finset.single_le_sum (f := fun j ↦ |G (TauCeti.unitInterval.cellFin N x) j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ _)
    exact hinner.trans (Finset.single_le_sum
      (f := fun i ↦ ∑ j : Fin N, |G i j|)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ _))

/-- Underlying-function characterization of `symmKernelOfSymmMatrix`. -/
theorem symmKernelOfSymmMatrix_def {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.IsSymm) :
    ⇑(symmKernelOfSymmMatrix G hG) =
      fun x y ↦ G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y) := by rfl

/-- Pointwise evaluation of `symmKernelOfSymmMatrix`. -/
@[simp, grind =]
theorem symmKernelOfSymmMatrix_apply {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.IsSymm) (x y : unitInterval) :
    symmKernelOfSymmMatrix G hG x y =
      G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y) := by rfl

/-- Scalar multiplication commutes with `symmKernelOfSymmMatrix`. -/
@[simp]
theorem symmKernelOfSymmMatrix_smul {N : ℕ} [NeZero N] (c : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) :
    symmKernelOfSymmMatrix (c • G) (hG.smul c) = c • symmKernelOfSymmMatrix G hG := by
  ext x y
  simp [Matrix.smul_apply]

/-- Addition commutes with `symmKernelOfSymmMatrix`. -/
@[simp]
theorem symmKernelOfSymmMatrix_add {N : ℕ} [NeZero N] {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hH : H.IsSymm) :
    symmKernelOfSymmMatrix (G + H) (hG.add hH) =
      symmKernelOfSymmMatrix G hG + symmKernelOfSymmMatrix H hH := by
  ext x y
  simp [Matrix.add_apply]

/-- Subtraction commutes with `symmKernelOfSymmMatrix`. -/
@[simp]
theorem symmKernelOfSymmMatrix_sub {N : ℕ} [NeZero N] {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (hH : H.IsSymm) :
    symmKernelOfSymmMatrix (G - H) (hG.sub hH) =
      symmKernelOfSymmMatrix G hG - symmKernelOfSymmMatrix H hH := by
  ext x y
  simp [Matrix.sub_apply]

/-- The piecewise-constant step graphon on $[0, 1]$ induced by a symmetric $[0, 1]$-valued
$N \times N$ matrix $G$. -/
def graphonOfSymmMatrix {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) :
    Graphon unitInterval (volume : Measure unitInterval) where
  toSymmKernel := symmKernelOfSymmMatrix G hG
  mem01' _ _ := h01 _ _

/-- Underlying symmetric kernel of `graphonOfSymmMatrix`. -/
@[simp]
theorem toSymmKernel_graphonOfSymmMatrix {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.IsSymm) (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) :
    (graphonOfSymmMatrix G hG h01).toSymmKernel = symmKernelOfSymmMatrix G hG := by rfl

/-- Underlying-function characterization of `graphonOfSymmMatrix`. -/
theorem graphonOfSymmMatrix_def {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) :
    ⇑(graphonOfSymmMatrix G hG h01) =
      fun x y ↦ G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y) := by rfl

/-- Pointwise evaluation of `graphonOfSymmMatrix`. -/
@[simp, grind =]
theorem graphonOfSymmMatrix_apply {N : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.IsSymm) (h01 : ∀ i j, G i j ∈ Set.Icc (0 : ℝ) 1) (x y : unitInterval) :
    graphonOfSymmMatrix G hG h01 x y =
      G (TauCeti.unitInterval.cellFin N x) (TauCeti.unitInterval.cellFin N y) := by rfl

end StepMatrix

end Papers.arxiv_2507_00561
