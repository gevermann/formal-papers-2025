module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "New
   duality in choices of feature spaces via kernel analysis", arXiv:2501.11206,
   https://arxiv.org/abs/2501.11206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import Papers.arxiv_2501_11206.AnalyticRKHS
public import TauCeti.Analysis.InnerProductSpace.Modulus

import PaperLib.Analysis.PositiveDefinite.KernelTensorPower
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Super/Sub Feature Spaces and Hardy Tensor-Product Realizations

Super and sub feature maps and spaces $H_S^\pm(K)$, operator compression characterizations, the
three $H_2$-Hardy spaces (scalar, vector-valued, and Hilbert–Schmidt operator-valued) with their
completed Hilbert tensor-product realizations, and the trace / Hilbert–Schmidt identities
$\|A\|_{L^1} = \mathrm{tr}(|A|)$ and $\|C^* C\|_{L^1} = \|C\|_{L^2}^2$ from `arXiv:2501.11206`,
proved under standard Lean axioms.

## Main declarations

- `IsSuperFeatureMap`, `IsSubFeatureMap`, `IsSuperFeatureSpace`, `IsSubFeatureSpace`,
  `isSuperFeatureMap_iff_exists_posSqrt_isFeatureMap`,
  `isSubFeatureMap_iff_exists_posSqrt_reproducingVec`,
  `isSuperFeatureMap_bergman_for_szego_strict`, `isSubFeatureMap_szego_for_bergman_strict`.
- `ScalarHardySeq`, `scalarHardyEquiv`, `hasSum_scalarHardyEquiv_apply`, `norm_scalarHardyEquiv_sq`.
- `VectorHardySpace`, `evalVectorHardy`, `vectorSzegoKer`, `inner_vectorSzegoKer`,
  `inner_vectorSzegoKer_self`.
- `OperatorHardySpace`, `norm_operatorHardySpace_sq_eq_tsum_re_trace`, `evalOperatorHardy`,
  `hilbertTensorDualEquivHS`, `lpNatEquivCompletionSzegoTensor`, `vectorHardyEquivSzegoTensor`,
  `operatorHardyEquivSzegoTensorHS`, `operatorHardyEquivTripleTensor`.
- `operatorToVectorHardy`, `vectorToScalarHardy`, `operatorToScalarHardy`,
  `evalVectorHardy_operatorToVectorHardy`, `scalarHardyEquiv_vectorToScalarHardy_apply`,
  `scalarHardyEquiv_operatorToScalarHardy_apply`, `hasSum_inner_evalOperatorHardy`.
- `norm_vectorSzegoKer_sq`, `norm_evalVectorHardy_sq_le`, `norm_evalOperatorHardy_apply_sq_le`,
  `summable_opNorm_mul_pow_unitDisk`, `norm_evalOperatorHardy_apply_le_tsum_opNorm`,
  `evalOperatorHardy_adjoint_comp_mem_traceClass`,
  `re_operatorTrace_adjoint_comp_evalOperatorHardy`,
  `re_operatorTrace_adjoint_comp_evalOperatorHardy_eq_tsum`,
  `exists_operatorHardySpace_not_pointwise_parseval_and_trace`.
- `toReal_nuclearENorm_eq_re_operatorTrace_modulus`,
  `toReal_nuclearENorm_adjoint_comp_self_eq_hilbertSchmidtNorm_sq`.

## Source correspondence

Corresponds to the second half of Section 6 (`H_S^\pm(K)` and Subsections 6.1 and 6.2) of
`arXiv:2501.11206v1`:
- Super/sub feature spaces $H_S^\pm(K)$: `IsSuperFeatureMap`, `IsSubFeatureMap`,
  `IsSuperFeatureSpace`, `IsSubFeatureSpace`,
  `isSuperFeatureMap_iff_exists_posSqrt_isFeatureMap`,
  `isSubFeatureMap_iff_exists_posSqrt_reproducingVec`.
- Subsections 6.1 & 6.2 (`\label{enu:f3}` and `3 → 2 → 1`, `3 → 1`): `ScalarHardySeq`,
  `VectorHardySpace`, `OperatorHardySpace`, `operatorToVectorHardy`, `vectorToScalarHardy`,
  `operatorToScalarHardy`, `hasSum_inner_evalOperatorHardy`, `hilbertTensorDualEquivHS`,
  `vectorHardyEquivSzegoTensor`, `operatorHardyEquivTripleTensor`,
  `norm_evalOperatorHardy_apply_sq_le`, `norm_evalOperatorHardy_apply_le_tsum_opNorm`,
  `re_operatorTrace_adjoint_comp_evalOperatorHardy`,
  `toReal_nuclearENorm_eq_re_operatorTrace_modulus`,
  `toReal_nuclearENorm_adjoint_comp_self_eq_hilbertSchmidtNorm_sq`.

## Formalization Notes

* Subsection 6.2 (`kfr.tex:1321-1338`): for `F(z) = ∑_{n=0}^∞ Q_n z^n` in `OperatorHardySpace H`
  and `z ∈ unitDisk`, the pointwise norm `‖F(z) h‖^2` and trace `Tr(F(z)^* F(z))` do not equal
  `∑_{n=0}^∞ ‖Q_n h‖^2 |z|^{2n}` or `∑_{n=0}^∞ Tr(Q_n^* Q_n) |z|^{2n}` (nor is `‖F(z) h‖^2`
  bounded by `‖h‖^2 ∑_{n=0}^∞ ‖Q_n‖^2 |z|^{2n}`) because cross terms between distinct powers `z^m`
  and `z^n` do not vanish pointwise (`exists_operatorHardySpace_not_pointwise_parseval_and_trace`).
  The sharp disk bounds carry the Szegő factor `(1 - ‖z‖^2)⁻¹` or sum operator norms before
  squaring (`norm_evalOperatorHardy_apply_sq_le`, `norm_evalOperatorHardy_apply_le_tsum_opNorm`,
  `re_operatorTrace_adjoint_comp_evalOperatorHardy`).
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set
  TopologicalSpace Topology UniformSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Real TensorProduct lp

namespace Papers.arxiv_2501_11206

private abbrev SzegoRKHS : Type := KernelRKHS szegoKernel isPosDefKernel_szegoKernel

/-! ### 1. Super and sub feature maps and spaces ($H_S^\pm(K)$) -/

section SuperAndSubFeatureSpaces

variable {X : Type*}

/-- `ψ : X → L` is a **super feature map** for `K` (`ψ ∈ H_S^+(K)`) if `K(x, y) ≤ ⟪ψ x, ψ y⟫_ℂ`. -/
def IsSuperFeatureMap {L : Type*} [SeminormedAddCommGroup L] [InnerProductSpace ℂ L]
    (K : X → X → ℂ) (ψ : X → L) : Prop :=
  KernelLoewnerLe K (fun x y ↦ ⟪ψ x, ψ y⟫_ℂ)

/-- Definitional unfolding of `IsSuperFeatureMap`. -/
theorem isSuperFeatureMap_def {L : Type*} [SeminormedAddCommGroup L] [InnerProductSpace ℂ L]
    (K : X → X → ℂ) (ψ : X → L) :
    IsSuperFeatureMap K ψ = KernelLoewnerLe K (fun x y ↦ ⟪ψ x, ψ y⟫_ℂ) := by rfl

/-- Unfolding equivalence for `IsSuperFeatureMap`. -/
@[simp, grind =] theorem isSuperFeatureMap_iff {L : Type*} [SeminormedAddCommGroup L]
    [InnerProductSpace ℂ L] {K : X → X → ℂ} {ψ : X → L} :
    IsSuperFeatureMap K ψ ↔ KernelLoewnerLe K (fun x y ↦ ⟪ψ x, ψ y⟫_ℂ) := by rfl

/-- `ψ : X → L` is a **sub feature map** for `K` (`ψ ∈ H_S^-(K)`) if `⟪ψ x, ψ y⟫_ℂ ≤ K(x, y)`. -/
def IsSubFeatureMap {L : Type*} [SeminormedAddCommGroup L] [InnerProductSpace ℂ L]
    (K : X → X → ℂ) (ψ : X → L) : Prop :=
  KernelLoewnerLe (fun x y ↦ ⟪ψ x, ψ y⟫_ℂ) K

/-- Definitional unfolding of `IsSubFeatureMap`. -/
theorem isSubFeatureMap_def {L : Type*} [SeminormedAddCommGroup L] [InnerProductSpace ℂ L]
    (K : X → X → ℂ) (ψ : X → L) :
    IsSubFeatureMap K ψ = KernelLoewnerLe (fun x y ↦ ⟪ψ x, ψ y⟫_ℂ) K := by rfl

/-- Unfolding equivalence for `IsSubFeatureMap`. -/
@[simp, grind =] theorem isSubFeatureMap_iff {L : Type*} [SeminormedAddCommGroup L]
    [InnerProductSpace ℂ L] {K : X → X → ℂ} {ψ : X → L} :
    IsSubFeatureMap K ψ ↔ KernelLoewnerLe (fun x y ↦ ⟪ψ x, ψ y⟫_ℂ) K := by rfl

/-- `L` is a **super feature space** for `K` if it admits a super feature map `ψ : X → L`. -/
def IsSuperFeatureSpace (K : X → X → ℂ) (L : Type*)
    [SeminormedAddCommGroup L] [InnerProductSpace ℂ L] : Prop := ∃ ψ : X → L, IsSuperFeatureMap K ψ

/-- Definitional unfolding of `IsSuperFeatureSpace`. -/
theorem isSuperFeatureSpace_def (K : X → X → ℂ) (L : Type*)
    [SeminormedAddCommGroup L] [InnerProductSpace ℂ L] :
    IsSuperFeatureSpace K L = ∃ ψ : X → L, IsSuperFeatureMap K ψ := by rfl

/-- Unfolding equivalence for `IsSuperFeatureSpace`. -/
@[simp, grind =] theorem isSuperFeatureSpace_iff {L : Type*} [SeminormedAddCommGroup L]
    [InnerProductSpace ℂ L] {K : X → X → ℂ} :
    IsSuperFeatureSpace K L ↔ ∃ ψ : X → L, IsSuperFeatureMap K ψ := by rfl

/-- `L` is a **sub feature space** for `K` if it admits a sub feature map `ψ : X → L`. -/
def IsSubFeatureSpace (K : X → X → ℂ) (L : Type*)
    [SeminormedAddCommGroup L] [InnerProductSpace ℂ L] : Prop := ∃ ψ : X → L, IsSubFeatureMap K ψ

/-- Definitional unfolding of `IsSubFeatureSpace`. -/
theorem isSubFeatureSpace_def (K : X → X → ℂ) (L : Type*)
    [SeminormedAddCommGroup L] [InnerProductSpace ℂ L] :
    IsSubFeatureSpace K L = ∃ ψ : X → L, IsSubFeatureMap K ψ := by rfl

/-- Unfolding equivalence for `IsSubFeatureSpace`. -/
@[simp, grind =] theorem isSubFeatureSpace_iff {L : Type*} [SeminormedAddCommGroup L]
    [InnerProductSpace ℂ L] {K : X → X → ℂ} :
    IsSubFeatureSpace K L ↔ ∃ ψ : X → L, IsSubFeatureMap K ψ := by rfl

section Seminormed

variable {L : Type*} [SeminormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Every exact feature map is a super feature map. -/
theorem IsFeatureMap.isSuperFeatureMap {K : X → X → ℂ} {ψ : X → L} (h : IsFeatureMap K ψ) :
    IsSuperFeatureMap K ψ := by
  have heq : K = fun x y ↦ ⟪ψ x, ψ y⟫_ℂ := funext fun x ↦ funext fun y ↦ isFeatureMap_iff.mp h x y
  rw [isSuperFeatureMap_iff, ← heq]

/-- Every exact feature map is a sub feature map. -/
theorem IsFeatureMap.isSubFeatureMap {K : X → X → ℂ} {ψ : X → L} (h : IsFeatureMap K ψ) :
    IsSubFeatureMap K ψ := by
  have heq : K = fun x y ↦ ⟪ψ x, ψ y⟫_ℂ := funext fun x ↦ funext fun y ↦ isFeatureMap_iff.mp h x y
  rw [isSubFeatureMap_iff, ← heq]

/-- Loewner antisymmetry: `H_S(K) = H_S^+(K) ∩ H_S^-(K)`. -/
theorem isFeatureMap_iff_isSuperFeatureMap_and_isSubFeatureMap {K : X → X → ℂ} {ψ : X → L} :
    IsFeatureMap K ψ ↔ IsSuperFeatureMap K ψ ∧ IsSubFeatureMap K ψ :=
  ⟨fun h ↦ ⟨h.isSuperFeatureMap, h.isSubFeatureMap⟩, fun ⟨hsup, hsub⟩ ↦
    isFeatureMap_iff.mpr fun x y ↦ congrFun (congrFun (KernelLoewnerLe.antisymm hsup hsub) x) y⟩

/-- Existence of any sub feature map implies `IsPosDefKernel K`. -/
theorem IsSubFeatureMap.isPosDefKernel {K : X → X → ℂ} {ψ : X → L} (h : IsSubFeatureMap K ψ) :
    IsPosDefKernel K := by
  have hψ :=
    (isFeatureMap_iff.mpr fun (x y : X) ↦ (rfl : ⟪ψ x, ψ y⟫_ℂ = ⟪ψ x, ψ y⟫_ℂ)).isPosDefKernel
  have hdecomp : K = (K - fun x y ↦ ⟪ψ x, ψ y⟫_ℂ) + fun x y ↦ ⟪ψ x, ψ y⟫_ℂ := by abel
  rw [hdecomp]; exact (kernelLoewnerLe_iff.mp h).add hψ

/-- Pointwise diagonal bound `(K x x).re ≤ ‖ψ x‖ ^ 2` for a super feature map `ψ`. -/
theorem IsSuperFeatureMap.re_diag_le_norm_sq {K : X → X → ℂ} {ψ : X → L}
    (h : IsSuperFeatureMap K ψ) (x : X) : (K x x).re ≤ ‖ψ x‖ ^ 2 := by
  have hdiag := (kernelLoewnerLe_iff.mp h).re_diag_nonneg x
  simp only [Pi.sub_apply, Complex.sub_re, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hdiag
  linarith

/-- Pointwise diagonal bound `‖ψ x‖ ^ 2 ≤ (K x x).re` for a sub feature map `ψ`. -/
theorem IsSubFeatureMap.norm_sq_le_re_diag {K : X → X → ℂ} {ψ : X → L}
    (h : IsSubFeatureMap K ψ) (x : X) : ‖ψ x‖ ^ 2 ≤ (K x x).re := by
  have hdiag := (kernelLoewnerLe_iff.mp h).re_diag_nonneg x
  simp only [Pi.sub_apply, Complex.sub_re, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hdiag
  linarith

end Seminormed

/-- **Operator compression characterization of super feature maps (`H_S^+(K)`)**. -/
theorem isSuperFeatureMap_iff_exists_posSqrt_isFeatureMap {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {K : X → X → ℂ} (hK : IsPosDefKernel K) (ψ : X → L) : IsSuperFeatureMap K ψ ↔
      ∃ B : L →L[ℂ] L, B.IsPositive ∧ B ≤ 1 ∧ IsFeatureMap K (fun x ↦ B.posSqrt (ψ x)) := by
  rw [isSuperFeatureMap_iff,
    kernelLoewnerLe_iff_exists_posSqrt_feature (isFeatureMap_reproducingVec K hK)
      (isFeatureMap_iff.mpr fun _ _ ↦ rfl)]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (isFeatureMap_iff (K := K)).symm

/-- **Operator compression characterization of sub feature maps (`H_S^-(K)`)**. -/
theorem isSubFeatureMap_iff_exists_posSqrt_reproducingVec {L : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {K : X → X → ℂ} (hK : IsPosDefKernel K) (ψ : X → L) : IsSubFeatureMap K ψ ↔
      ∃ B : KernelRKHS K hK →L[ℂ] KernelRKHS K hK, B.IsPositive ∧ B ≤ 1 ∧ ∀ x y : X, ⟪ψ x, ψ y⟫_ℂ =
          ⟪B.posSqrt (reproducingVec K hK x), B.posSqrt (reproducingVec K hK y)⟫_ℂ :=
  kernelLoewnerLe_iff_exists_posSqrt_feature
    (isFeatureMap_iff.mpr fun _ _ ↦ rfl) (isFeatureMap_reproducingVec K hK)

private theorem szego_ne_bergman_half :
    let z₁ : unitDisk := ⟨1 / 2, by rw [mem_unitDisk_iff]; norm_num⟩
    szegoKernel z₁ z₁ ≠ bergmanKernel z₁ z₁ := by
  intro z₁ heq
  simp only [szegoKernel_apply, bergmanKernel_apply, z₁, map_div₀, map_one, map_ofNat] at heq
  norm_num at heq

/-- Strict super-feature witness: Bergman reproducing vectors form a strict super feature map for
`szegoKernel` on `unitDisk`. -/
theorem isSuperFeatureMap_bergman_for_szego_strict :
    IsSuperFeatureMap szegoKernel (reproducingVec bergmanKernel isPosDefKernel_bergmanKernel) ∧
      ¬ IsFeatureMap szegoKernel (reproducingVec bergmanKernel isPosDefKernel_bergmanKernel) := by
  have hker : (fun z w ↦ ⟪reproducingVec bergmanKernel isPosDefKernel_bergmanKernel z,
      reproducingVec bergmanKernel isPosDefKernel_bergmanKernel w⟫_ℂ) = bergmanKernel :=
    funext fun z ↦ funext fun w ↦ inner_reproducingVec_self _ _ z w
  refine ⟨by rw [isSuperFeatureMap_iff, hker]; exact szegoKernel_le_bergmanKernel, fun hfeat ↦ ?_⟩
  exact szego_ne_bergman_half ((isFeatureMap_iff.mp hfeat _ _).trans
    (inner_reproducingVec_self _ _ _ _))

/-- Strict sub-feature witness: Szegő reproducing vectors form a strict sub feature map for
`bergmanKernel` on `unitDisk`. -/
theorem isSubFeatureMap_szego_for_bergman_strict :
    IsSubFeatureMap bergmanKernel (reproducingVec szegoKernel isPosDefKernel_szegoKernel) ∧
      ¬ IsFeatureMap bergmanKernel (reproducingVec szegoKernel isPosDefKernel_szegoKernel) := by
  have hker : (fun z w ↦ ⟪reproducingVec szegoKernel isPosDefKernel_szegoKernel z,
      reproducingVec szegoKernel isPosDefKernel_szegoKernel w⟫_ℂ) = szegoKernel :=
    funext fun z ↦ funext fun w ↦ inner_reproducingVec_self _ _ z w
  refine ⟨by rw [isSubFeatureMap_iff, hker]; exact szegoKernel_le_bergmanKernel, fun hfeat ↦ ?_⟩
  exact szego_ne_bergman_half ((isFeatureMap_iff.mp hfeat _ _).trans
    (inner_reproducingVec_self _ _ _ _)).symm

end SuperAndSubFeatureSpaces

/-! ### 2. Three $H_2$-Hardy kernels, tensor-product realizations, and trace-norm dualities -/

section ThreeHardyKernelsAndTraceIdeals

/-- **First Hardy model (scalar sequence space)**: `ℓ²(ℕ, ℂ)` realizing `H_2(𝔻)`. -/
abbrev ScalarHardySeq : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Canonical unitary equivalence `ScalarHardySeq ≃ₗᵢ[ℂ] KernelRKHS szegoKernel ...`. -/
def scalarHardyEquiv : ScalarHardySeq ≃ₗᵢ[ℂ] KernelRKHS szegoKernel isPosDefKernel_szegoKernel :=
  szegoMonomialBasis.repr.symm

/-- Pointwise disk power-series evaluation `(scalarHardyEquiv c)(z) = ∑_{n=0}^∞ c_n z^n`. -/
theorem hasSum_scalarHardyEquiv_apply (c : ScalarHardySeq) (z : unitDisk) :
    HasSum (fun n : ℕ ↦ c n * (z : ℂ) ^ n) (scalarHardyEquiv c z) := by
  have hev := (RKHS.eval SzegoRKHS z).hasSum (szegoMonomialBasis.hasSum_repr (scalarHardyEquiv c))
  rw [RKHS.eval_apply] at hev
  exact hev.congr_fun fun n ↦ by
    rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, szegoMonomialBasis_apply]
    congr 1; simp [scalarHardyEquiv]

/-- Squared-norm identity `‖scalarHardyEquiv c‖^2 = ∑' n, ‖c n‖^2`. -/
theorem norm_scalarHardyEquiv_sq (c : ScalarHardySeq) :
    ‖scalarHardyEquiv c‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
  rw [scalarHardyEquiv.norm_map]
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c

/-- **Second Hardy model (vector-valued Hardy space `H_2(ℋ)`)**: `ℓ²(ℕ, H)`. -/
abbrev VectorHardySpace (H : Type*) [NormedAddCommGroup H] : Type _ :=
  lp (fun _ : ℕ ↦ H) 2

/-- **Third Hardy model (`H_2(L^2(ℋ))`)**: `ℓ²(ℕ, HilbertSchmidtOp ℂ H H)`. -/
abbrev OperatorHardySpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type _ :=
  lp (fun _ : ℕ ↦ TauCeti.HilbertSchmidtOp ℂ H H) 2

section VectorAndOperatorHardy

variable {H E F ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Parseval `HasSum` identity `HasSum (fun n ↦ ‖f n‖^2) (‖f‖^2)` on `VectorHardySpace H`. -/
theorem hasSum_norm_vectorHardySpace_sq (f : VectorHardySpace H) :
    HasSum (fun n : ℕ ↦ ‖f n‖ ^ 2) (‖f‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num) f

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Squared-norm formula `‖f‖^2 = ∑' n, ‖f n‖^2` on `VectorHardySpace H`. -/
theorem norm_vectorHardySpace_sq (f : VectorHardySpace H) : ‖f‖ ^ 2 = ∑' n : ℕ, ‖f n‖ ^ 2 :=
  (hasSum_norm_vectorHardySpace_sq f).tsum_eq.symm

private theorem memℓp_pow_norm_unitDisk (z : unitDisk) : Memℓp (fun n : ℕ ↦ ‖(z : ℂ)‖ ^ n) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hr : ‖(z : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_coe_unitDisk_lt_one z, norm_nonneg (z : ℂ)]
  exact (summable_geometric_of_lt_one (sq_nonneg _) hr).congr fun n ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n),
      ← pow_mul, ← pow_mul, mul_comm]

omit [CompleteSpace E] in
private theorem summable_norm_zpow_smul_lp (f : lp (fun _ : ℕ ↦ E) 2) (z : unitDisk) :
    Summable fun n : ℕ ↦ ‖((z : ℂ) ^ n) • f n‖ := by
  let gz : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ ‖(z : ℂ)‖ ^ n, memℓp_pow_norm_unitDisk z⟩
  have hcs : Summable fun n : ℕ ↦ ‖gz n‖ * ‖f n‖ := by
    simpa using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm gz) (lp.toNorm f)
  exact hcs.congr fun n ↦ by
    change ‖‖(z : ℂ)‖ ^ n‖ * ‖f n‖ = ‖((z : ℂ) ^ n) • f n‖
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n), norm_smul, norm_pow]

omit [CompleteSpace H] in
/-- Pointwise evaluation `f(z) = ∑_{n=0}^∞ z^n u_n ∈ H` of `f ∈ VectorHardySpace H` on
`unitDisk`. -/
def evalVectorHardy (f : VectorHardySpace H) (z : unitDisk) : H := ∑' n : ℕ, ((z : ℂ) ^ n) • f n

omit [CompleteSpace H] in
/-- Definitional unfolding of `evalVectorHardy`. -/
theorem evalVectorHardy_def (f : VectorHardySpace H) (z : unitDisk) :
    evalVectorHardy f z = ∑' n : ℕ, ((z : ℂ) ^ n) • f n := by rfl

/-- Unconditional convergence `HasSum (fun n ↦ z^n • f n) (evalVectorHardy f z)` in `H`. -/
theorem hasSum_evalVectorHardy (f : VectorHardySpace H) (z : unitDisk) :
    HasSum (fun n : ℕ ↦ ((z : ℂ) ^ n) • f n) (evalVectorHardy f z) :=
  (summable_norm_zpow_smul_lp f z).of_norm.hasSum

omit [CompleteSpace H] in
/-- Vector-valued Szegő reproducing element `K_z v = (\overline{z}^n • v)_{n ∈ ℕ}`. -/
def vectorSzegoKer (z : unitDisk) (v : H) : VectorHardySpace H :=
  ⟨fun n : ℕ ↦ (conj (z : ℂ) ^ n) • v, memℓp_gen <| by
    refine (((memℓp_gen_iff (by norm_num)).mp (memℓp_pow_norm_unitDisk z)).mul_right
      (‖v‖ ^ 2)).congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_pow, Complex.norm_conj,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n), mul_pow]⟩

/-- **Reproducing property of `vectorSzegoKer`**: `⟪vectorSzegoKer z v, f⟫ = ⟪v, f(z)⟫_H`. -/
theorem inner_vectorSzegoKer (z : unitDisk) (v : H) (f : VectorHardySpace H) :
    ⟪vectorSzegoKer z v, f⟫_ℂ = ⟪v, evalVectorHardy f z⟫_ℂ := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (vectorSzegoKer z v) f
  have h2 := ((innerSL ℂ v).hasSum (hasSum_evalVectorHardy f z)).congr_fun fun n ↦ by
    change ⟪(vectorSzegoKer z v) n, f n⟫_ℂ = ⟪v, ((z : ℂ) ^ n) • f n⟫_ℂ
    simp [vectorSzegoKer, inner_smul_left, inner_smul_right]
  exact h1.unique h2

omit [CompleteSpace H] in
/-- **Operator-valued Szegő kernel identity**: `⟪vectorSzegoKer z u, vectorSzegoKer w v⟫ =
szegoKernel z w * ⟪u, v⟫_H`. -/
theorem inner_vectorSzegoKer_self (z w : unitDisk) (u v : H) :
    ⟪vectorSzegoKer z u, vectorSzegoKer w v⟫_ℂ = szegoKernel z w * ⟪u, v⟫_ℂ := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (vectorSzegoKer z u) (vectorSzegoKer w v)
  have h2 := ((hasSum_szegoKernel z w).mul_right ⟪u, v⟫_ℂ).congr_fun fun n ↦ by
    have hvz : (vectorSzegoKer z u) n = conj (z : ℂ) ^ n • u := rfl
    have hvw : (vectorSzegoKer w v) n = conj (w : ℂ) ^ n • v := rfl
    change ⟪(vectorSzegoKer z u) n, (vectorSzegoKer w v) n⟫_ℂ =
      ((z : ℂ) ^ n * conj (w : ℂ) ^ n) * ⟪u, v⟫_ℂ
    rw [hvz, hvw, inner_smul_left, inner_smul_right, ← map_pow, Complex.conj_conj]; ring
  exact h1.unique h2

/-- Parseval `HasSum` identity `HasSum (fun n ↦ ‖B_n‖_{HS}^2) (‖B‖^2)` on `OperatorHardySpace H`. -/
theorem hasSum_norm_operatorHardySpace_sq (B : OperatorHardySpace H) :
    HasSum (fun n : ℕ ↦ (B n).toContinuousLinearMap.hilbertSchmidtNorm ^ 2) (‖B‖ ^ 2) :=
  (hasSum_norm_vectorHardySpace_sq B).congr_fun fun n ↦ by
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]

/-- Squared-norm identity `‖B‖^2 = ∑' n, ‖B_n‖_{HS}^2` on `OperatorHardySpace H`. -/
theorem norm_operatorHardySpace_sq (B : OperatorHardySpace H) :
    ‖B‖ ^ 2 = ∑' n : ℕ, (B n).toContinuousLinearMap.hilbertSchmidtNorm ^ 2 :=
  (hasSum_norm_operatorHardySpace_sq B).tsum_eq.symm

/-- Trace formula `‖B‖^2 = ∑' n, re (tr(B_n† ∘L B_n))` on `OperatorHardySpace H`. -/
theorem norm_operatorHardySpace_sq_eq_tsum_re_trace (B : OperatorHardySpace H) :
    ‖B‖ ^ 2 = ∑' n : ℕ, ((B n).toContinuousLinearMap.adjoint ∘L
      (B n).toContinuousLinearMap).operatorTrace.re := by
  rw [norm_operatorHardySpace_sq]
  refine tsum_congr fun n ↦ ?_
  let A : H →L[ℂ] H := (B n).toContinuousLinearMap
  change A.hilbertSchmidtNorm ^ 2 = (A.adjoint ∘L A).operatorTrace.re
  rw [ContinuousLinearMap.operatorTrace_adjoint_comp,
    ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
  norm_cast

/-- Pointwise disk evaluation `B(z) = ∑_{n=0}^∞ z^n B_n ∈ L^2(H)` on `OperatorHardySpace H`. -/
def evalOperatorHardy (B : OperatorHardySpace H) (z : unitDisk) :
    TauCeti.HilbertSchmidtOp ℂ H H := evalVectorHardy B z

/-- Definitional unfolding of `evalOperatorHardy`. -/
theorem evalOperatorHardy_def (B : OperatorHardySpace H) (z : unitDisk) :
    evalOperatorHardy B z = ∑' n : ℕ, ((z : ℂ) ^ n) • B n := by rfl

/-- Hilbert–Schmidt norm convergence `HasSum (fun n ↦ z^n • B_n) (evalOperatorHardy B z)`. -/
theorem hasSum_evalOperatorHardy (B : OperatorHardySpace H) (z : unitDisk) :
    HasSum (fun n : ℕ ↦ ((z : ℂ) ^ n) • B n) (evalOperatorHardy B z) :=
  hasSum_evalVectorHardy B z

/-! #### Completed Hilbert tensor-product realizations (`ℋ ⊗̂ ℋ^*` and Hardy tensor spaces) -/

private noncomputable def algTensorDualToHS :
    (H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H) →ₗ[ℂ] TauCeti.HilbertSchmidtOp ℂ H H :=
  TensorProduct.lift
    { toFun u :=
        { toFun φ := TauCeti.HilbertSchmidtOp.rankOne
            ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ H).symm φ) u
          map_add' φ₁ φ₂ := by rw [map_add, TauCeti.HilbertSchmidtOp.rankOne_add_left]
          map_smul' c φ := by
            rw [map_smulₛₗ, TauCeti.HilbertSchmidtOp.rankOne_smul_left,
              RingHomCompTriple.comp_apply, RingHom.id_apply] }
      map_add' u₁ u₂ := by ext φ x; simp [TauCeti.HilbertSchmidtOp.rankOne_add_right]
      map_smul' c u := by ext φ x; simp [TauCeti.HilbertSchmidtOp.rankOne_smul_right] }

private theorem algTensorDualToHS_tmul (u : H) (φ : ContinuousLinearMap.HilbertDual ℂ H) :
    algTensorDualToHS (u ⊗ₜ[ℂ] φ) = TauCeti.HilbertSchmidtOp.rankOne
        ((ContinuousLinearMap.HilbertDual.toDualEquiv ℂ H).symm φ) u := rfl

private theorem inner_algTensorDualToHS (t₁ t₂ : H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H) :
    ⟪algTensorDualToHS t₁, algTensorDualToHS t₂⟫_ℂ = ⟪t₁, t₂⟫_ℂ := by
  induction t₁ with
  | tmul u₁ φ₁ =>
    induction t₂ with
    | tmul u₂ φ₂ =>
      rw [algTensorDualToHS_tmul, algTensorDualToHS_tmul,
        TauCeti.HilbertSchmidtOp.inner_rankOne, TensorProduct.inner_tmul,
        ContinuousLinearMap.HilbertDual.toDualEquiv_symm_apply,
        ContinuousLinearMap.HilbertDual.toDualEquiv_symm_apply,
        ← ContinuousLinearMap.HilbertDual.inner_def, mul_comm]
    | add x y hx hy => rw [map_add, inner_add_right, inner_add_right, hx, hy]
  | add x y hx hy => rw [map_add, inner_add_left, inner_add_left, hx, hy]

private noncomputable def tensorDualToHSIsometry :
    Completion (H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H) →ₗᵢ[ℂ]
      TauCeti.HilbertSchmidtOp ℂ H H where
  toLinearMap :=
    let J := (algTensorDualToHS (H := H)).isometryOfInner inner_algTensorDualToHS
    J.toContinuousLinearMap.fromCompletion.toLinearMap
  norm_map' Ψ := by
    let J := (algTensorDualToHS (H := H)).isometryOfInner inner_algTensorDualToHS
    induction Ψ using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (continuous_norm.comp J.toContinuousLinearMap.fromCompletion.continuous) continuous_norm
    | ih x =>
      change ‖J.toContinuousLinearMap.fromCompletion
        (x : Completion (H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H))‖ =
        ‖(x : Completion (H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H))‖
      rw [ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe]; exact J.norm_map x

private theorem summable_orthogonal_nat {u : ℕ → E} (horth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℂ = 0)
    (hsq : Summable fun n : ℕ ↦ ‖u n‖ ^ 2) :
    Summable u ∧ ‖∑' n : ℕ, u n‖ ^ 2 = ∑' n : ℕ, ‖u n‖ ^ 2 := by
  have hpyth : ∀ s : Finset ℕ, ‖∑ n ∈ s, u n‖ ^ 2 = ∑ n ∈ s, ‖u n‖ ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have horth_sum : ⟪u a, ∑ n ∈ s, u n⟫_ℂ = 0 := by
        rw [inner_sum]; exact Finset.sum_eq_zero fun n hn ↦ horth (fun h ↦ ha (h ▸ hn))
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ), horth_sum,
        RCLike.re_to_complex, Complex.zero_re, mul_zero, add_zero, ih]
  have hcauchy : CauchySeq fun s : Finset ℕ ↦ ∑ n ∈ s, u n := by
    rw [cauchySeq_finset_iff_vanishing_norm]; intro ε hε
    obtain ⟨s, hs⟩ := cauchySeq_finset_iff_vanishing_norm.mp hsq.hasSum.cauchySeq (ε ^ 2)
      (sq_pos_of_pos hε)
    refine ⟨s, fun t hts ↦ ?_⟩
    have hlt := hs t hts
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hpyth t] at hlt
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  have hu : Summable u := summable_iff_cauchySeq_finset.mpr hcauchy
  exact ⟨hu, tendsto_nhds_unique ((hu.hasSum.norm.pow 2).congr hpyth) hsq.hasSum⟩

omit [CompleteSpace E] in
private def szegoTensorTerm (n : ℕ) (v : E) : Completion (SzegoRKHS ⊗[ℂ] E) :=
  ((szegoMonomialBasis n ⊗ₜ[ℂ] v : SzegoRKHS ⊗[ℂ] E) : Completion (SzegoRKHS ⊗[ℂ] E))

omit [CompleteSpace E] in
private theorem szegoTensorTerm_inner (m n : ℕ) (u v : E) :
    ⟪szegoTensorTerm m u, szegoTensorTerm n v⟫_ℂ =
      ⟪szegoMonomialBasis m, szegoMonomialBasis n⟫_ℂ * ⟪u, v⟫_ℂ := by
  unfold szegoTensorTerm; rw [Completion.inner_coe, TensorProduct.inner_tmul]

omit [CompleteSpace E] in
private theorem szegoTensorTerm_sum (f : lp (fun _ : ℕ ↦ E) 2) :
    Summable (fun n : ℕ ↦ szegoTensorTerm n (f n)) ∧ ‖∑' n : ℕ, szegoTensorTerm n (f n)‖ = ‖f‖ := by
  have hnorm : ∀ u : E, ∀ n : ℕ, ‖szegoTensorTerm n u‖ = ‖u‖ := fun u n ↦ by
    unfold szegoTensorTerm
    rw [Completion.norm_coe, TensorProduct.norm_tmul, szegoMonomialBasis.orthonormal.1 n, one_mul]
  have horth : Pairwise fun m n ↦ ⟪szegoTensorTerm m (f m), szegoTensorTerm n (f n)⟫_ℂ = 0 :=
    fun m n hmn ↦ by
      change ⟪szegoTensorTerm m (f m), szegoTensorTerm n (f n)⟫_ℂ = 0
      rw [szegoTensorTerm_inner, szegoMonomialBasis.orthonormal.2 hmn, zero_mul]
  have hsq_f := hasSum_norm_vectorHardySpace_sq f
  obtain ⟨hs, hnorm_sq⟩ := summable_orthogonal_nat horth
    (hsq_f.summable.congr fun n ↦ by rw [hnorm])
  exact ⟨hs, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hnorm_sq.trans ((tsum_congr fun n ↦ by rw [hnorm]).trans hsq_f.tsum_eq))⟩

private def completionCongrLinearIsometryEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) : Completion E₁ ≃ₗᵢ[ℂ] Completion E₂ where
  toLinearEquiv :=
    { toFun := e.toLinearIsometry.toContinuousLinearMap.completion
      invFun := e.symm.toLinearIsometry.toContinuousLinearMap.completion
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv Ψ := by
        let f := e.toLinearIsometry.toContinuousLinearMap.completion
        let g := e.symm.toLinearIsometry.toContinuousLinearMap.completion
        induction Ψ using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (g.continuous.comp f.continuous) continuous_id
        | ih x =>
          rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
          exact congrArg UniformSpace.Completion.coe' (e.symm_apply_apply x)
      right_inv Φ := by
        let f := e.toLinearIsometry.toContinuousLinearMap.completion
        let g := e.symm.toLinearIsometry.toContinuousLinearMap.completion
        induction Φ using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (f.continuous.comp g.continuous) continuous_id
        | ih y =>
          rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe]
          exact congrArg UniformSpace.Completion.coe' (e.apply_symm_apply y) }
  norm_map' Ψ := by
    let f := e.toLinearIsometry.toContinuousLinearMap.completion
    induction Ψ using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (continuous_norm.comp f.continuous) continuous_norm
    | ih x =>
      change ‖f (x : Completion E₁)‖ = ‖(x : Completion E₁)‖
      dsimp [f]
      rw [ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
      exact e.norm_map x

end VectorAndOperatorHardy

/-- **Canonical Hilbert tensor-product identification `ℋ ⊗̂ ℋ^* ≃ₗᵢ[ℂ] L^2(ℋ)`**, sending `u ⊗ φ`
to the rank-one operator `x ↦ φ(x) • u`. -/
def hilbertTensorDualEquivHS (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Completion (H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H) ≃ₗᵢ[ℂ]
      TauCeti.HilbertSchmidtOp ℂ H H := by
  classical
  refine LinearIsometryEquiv.ofSurjective (tensorDualToHSIsometry (H := H)) fun T ↦ ?_
  have hclosed := (tensorDualToHSIsometry (H := H)).isometry.isClosedEmbedding.isClosed_range
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis ℂ H
  have hsum : HasSum
      (fun i : κ ↦ (TauCeti.HilbertSchmidtOp.columnEquiv b)
        (lp.single 2 i (((TauCeti.HilbertSchmidtOp.columnEquiv b).symm T) i))) T := by
    simpa only [LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.apply_symm_apply] using
      (lp.hasSum_single ENNReal.ofNat_ne_top
        ((TauCeti.HilbertSchmidtOp.columnEquiv b).symm T)).mapL
        (TauCeti.HilbertSchmidtOp.columnEquiv b).toLinearIsometry.toContinuousLinearMap
  refine hclosed.mem_of_tendsto hsum (Filter.Eventually.of_forall fun s ↦ ?_)
  let S : Submodule ℂ (TauCeti.HilbertSchmidtOp ℂ H H) :=
    (tensorDualToHSIsometry (H := H)).toLinearMap.range
  change (∑ i ∈ s, (TauCeti.HilbertSchmidtOp.columnEquiv b)
    (lp.single 2 i (((TauCeti.HilbertSchmidtOp.columnEquiv b).symm T) i))) ∈ S
  refine S.sum_mem fun i _ ↦ ?_
  rw [TauCeti.HilbertSchmidtOp.columnEquiv_single]
  let y : H := ((TauCeti.HilbertSchmidtOp.columnEquiv b).symm T) i
  let φ := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ H (b i)
  refine ⟨((y ⊗ₜ[ℂ] φ : H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H) :
    Completion (H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H)), ?_⟩
  change ((algTensorDualToHS (H := H)).isometryOfInner
    inner_algTensorDualToHS).toContinuousLinearMap.fromCompletion _ = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  change algTensorDualToHS (y ⊗ₜ[ℂ] φ) = TauCeti.HilbertSchmidtOp.rankOne (b i) y
  rw [algTensorDualToHS_tmul, LinearIsometryEquiv.symm_apply_apply]

/-- Pure-tensor action of `hilbertTensorDualEquivHS`: `(u ⊗ φ)(x) = φ(x) • u`. -/
@[simp, grind =] theorem hilbertTensorDualEquivHS_coe_tmul_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (u : H)
    (φ : ContinuousLinearMap.HilbertDual ℂ H) (x : H) : (hilbertTensorDualEquivHS H
      ((u ⊗ₜ[ℂ] φ : H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H) :
        Completion (H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H))).toContinuousLinearMap x =
      φ.toStrongDual x • u := by
  change (((algTensorDualToHS (H := H)).isometryOfInner
    inner_algTensorDualToHS).toContinuousLinearMap.fromCompletion _).toContinuousLinearMap x = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  change (algTensorDualToHS (u ⊗ₜ[ℂ] φ)).toContinuousLinearMap x = _
  rw [algTensorDualToHS_tmul, TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ContinuousLinearMap.HilbertDual.toDualEquiv_symm_apply, InnerProductSpace.toDual_symm_apply]

private def lpNatToSzegoIsometry (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    lp (fun _ : ℕ ↦ E) 2 →ₗᵢ[ℂ] Completion (SzegoRKHS ⊗[ℂ] E) where
  toFun f := ∑' n : ℕ, szegoTensorTerm n (f n)
  map_add' f g := by
    have hadd : ∀ n : ℕ, szegoTensorTerm n ((f + g) n) =
        szegoTensorTerm n (f n) + szegoTensorTerm n (g n) := fun n ↦ by
      rw [lp.coeFn_add, Pi.add_apply]; unfold szegoTensorTerm
      rw [TensorProduct.tmul_add, Completion.coe_add]
    simp_rw [hadd]; exact (szegoTensorTerm_sum f).1.tsum_add (szegoTensorTerm_sum g).1
  map_smul' c f := by
    have hsmul : ∀ n : ℕ, szegoTensorTerm n ((c • f) n) = c • szegoTensorTerm n (f n) := fun n ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply]; unfold szegoTensorTerm
      rw [TensorProduct.tmul_smul, Completion.coe_smul]
    simp_rw [hsmul, RingHom.id_apply]; exact tsum_const_smul'' c
  norm_map' f := (szegoTensorTerm_sum f).2

/-- **Basis-free completed tensor realization `ℓ²(ℕ, E) ≃ₗᵢ[ℂ] H_2(𝔻) ⊗̂ E`**, sending `(v_n)_{n
∈ ℕ}` to `∑' n, (z^n ⊗ v_n)`. -/
def lpNatEquivCompletionSzegoTensor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : lp (fun _ : ℕ ↦ E) 2 ≃ₗᵢ[ℂ]
      Completion (KernelRKHS szegoKernel isPosDefKernel_szegoKernel ⊗[ℂ] E) :=
  LinearIsometryEquiv.ofSurjective (lpNatToSzegoIsometry E) <| by
    obtain ⟨κ, bE, -⟩ := exists_hilbertBasis ℂ E
    let bT := szegoMonomialBasis.completionTensorProduct bE
    let R := (lpNatToSzegoIsometry E).toLinearMap.range
    have hclosed : IsClosed (SetLike.coe R) :=
      (lpNatToSzegoIsometry E).isometry.isClosedEmbedding.isClosed_range
    have hle : Submodule.span ℂ (Set.range bT) ≤ R := Submodule.span_le.mpr fun _ ⟨⟨n, i⟩, hp⟩ ↦ by
      rw [← hp, HilbertBasis.completionTensorProduct_apply]
      refine ⟨lp.single 2 n (bE i), ?_⟩
      change (∑' m : ℕ, szegoTensorTerm m ((lp.single 2 n (bE i)) m)) = szegoTensorTerm n (bE i)
      rw [tsum_eq_single n]
      · rw [lp.single_apply_self]
      · intro m hmn; rw [lp.single_apply, Pi.single_eq_of_ne hmn]
        unfold szegoTensorTerm; rw [TensorProduct.tmul_zero, Completion.coe_zero]
    have htc : (Submodule.span ℂ (Set.range bT)).topologicalClosure ≤ R :=
      (Submodule.span ℂ (Set.range bT)).topologicalClosure_minimal hle hclosed
    rw [bT.dense_span] at htc
    exact fun Ψ ↦ LinearMap.range_eq_top.mp (top_unique htc) Ψ

/-- Action of `lpNatEquivCompletionSzegoTensor` on a single-mode sequence `lp.single 2 n v`. -/
@[simp, grind =] theorem lpNatEquivCompletionSzegoTensor_single {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (n : ℕ) (v : E) :
    lpNatEquivCompletionSzegoTensor E (lp.single 2 n v) = ((szegoMonomialBasis n ⊗ₜ[ℂ] v :
          KernelRKHS szegoKernel isPosDefKernel_szegoKernel ⊗[ℂ] E) :
        Completion (KernelRKHS szegoKernel isPosDefKernel_szegoKernel ⊗[ℂ] E)) := by
  change (∑' m : ℕ, szegoTensorTerm m ((lp.single 2 n v) m)) = szegoTensorTerm n v
  rw [tsum_eq_single n]
  · rw [lp.single_apply_self]
  · intro m hmn; rw [lp.single_apply, Pi.single_eq_of_ne hmn]
    unfold szegoTensorTerm; rw [TensorProduct.tmul_zero, Completion.coe_zero]

/-- **Vector-valued Hardy tensor realization (`H_2(ℋ) ≃ₗᵢ[ℂ] H_2(𝔻) ⊗̂ ℋ`)**. -/
def vectorHardyEquivSzegoTensor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : VectorHardySpace H ≃ₗᵢ[ℂ]
      Completion (KernelRKHS szegoKernel isPosDefKernel_szegoKernel ⊗[ℂ] H) :=
  lpNatEquivCompletionSzegoTensor H

/-- **Operator-valued Hardy tensor realization (`H_2(L^2(ℋ)) ≃ₗᵢ[ℂ] H_2(𝔻) ⊗̂ L^2(ℋ)`)**. -/
def operatorHardyEquivSzegoTensorHS (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : OperatorHardySpace H ≃ₗᵢ[ℂ]
      Completion (KernelRKHS szegoKernel isPosDefKernel_szegoKernel ⊗[ℂ]
        TauCeti.HilbertSchmidtOp ℂ H H) :=
  lpNatEquivCompletionSzegoTensor (TauCeti.HilbertSchmidtOp ℂ H H)

/-- **Threefold completed tensor realization (`H_2(L^2(ℋ)) ≃ₗᵢ[ℂ] H_2(𝔻) ⊗̂ (ℋ ⊗̂ ℋ^*)`)**. -/
def operatorHardyEquivTripleTensor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : OperatorHardySpace H ≃ₗᵢ[ℂ]
      Completion (KernelRKHS szegoKernel isPosDefKernel_szegoKernel ⊗[ℂ]
        Completion (H ⊗[ℂ] ContinuousLinearMap.HilbertDual ℂ H)) :=
  (operatorHardyEquivSzegoTensorHS H).trans
    (completionCongrLinearIsometryEquiv
      (TensorProduct.congrIsometry (.refl ℂ _) (hilbertTensorDualEquivHS H).symm))

/-! #### Trace-class norm and Hilbert–Schmidt duality -/

section TraceClassDuality

variable {H E F ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Extended nuclear singular-value gauge invariance under operator modulus. -/
@[simp] theorem nuclearENorm_modulus (A : E →L[ℂ] F) : A.modulus.nuclearENorm = A.nuclearENorm := by
  rw [ContinuousLinearMap.nuclearENorm_def, ContinuousLinearMap.nuclearENorm_def]
  simp_rw [A.singularValue_modulus]

/-- `A : E →L[ℂ] F` is trace-class iff its modulus `|A| = √(A† ∘L A)` is trace-class on `E`. -/
theorem modulus_mem_traceClass_iff (A : E →L[ℂ] F) :
    A.modulus ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule ↔
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule := by
  simp [TauCeti.OperatorGauge.mem_finiteSubmodule, nuclearENorm_modulus]

/-- **Trace-norm formula in `ℝ≥0∞` (`‖A‖_{L^1} = tr(|A|)`)**. -/
theorem nuclearENorm_eq_ofReal_re_operatorTrace_modulus {A : E →L[ℂ] F}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule) :
    A.nuclearENorm = ENNReal.ofReal A.modulus.operatorTrace.re := by
  rw [← nuclearENorm_modulus]
  exact ContinuousLinearMap.nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive
    A.isPositive_modulus ((modulus_mem_traceClass_iff A).mpr hA)

/-- **Real trace-norm identity (`‖A‖_{L^1} = tr(|A|)`)**. -/
theorem toReal_nuclearENorm_eq_re_operatorTrace_modulus {A : E →L[ℂ] F}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule) :
    A.nuclearENorm.toReal = A.modulus.operatorTrace.re ∧ A.modulus.operatorTrace.im = 0 := by
  have hmod_tc := (modulus_mem_traceClass_iff A).mpr hA
  have hconj : conj A.modulus.operatorTrace = A.modulus.operatorTrace := by
    have hadj := ContinuousLinearMap.operatorTrace_adjoint A.modulus
    rw [A.adjoint_modulus, RCLike.star_def] at hadj; exact hadj.symm
  let b₀ := (exists_hilbertBasis ℂ E).choose_spec.choose
  have hre_nonneg : 0 ≤ A.modulus.operatorTrace.re := by
    rw [ContinuousLinearMap.operatorTrace_def]
    change 0 ≤ Complex.reCLM (∑' i, ⟪b₀ i, A.modulus (b₀ i)⟫_ℂ)
    rw [Complex.reCLM.map_tsum
      (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hmod_tc b₀)]
    exact tsum_nonneg fun i ↦ A.isPositive_modulus.re_inner_nonneg_right (b₀ i)
  exact ⟨by rw [nuclearENorm_eq_ofReal_re_operatorTrace_modulus hA,
    ENNReal.toReal_ofReal hre_nonneg], Complex.conj_eq_iff_im.mp hconj⟩

/-- Complex scalar form `(‖A‖_{L^1} : ℂ) = tr(|A|)` for any trace-class `A : E →L[ℂ] F`. -/
theorem ofReal_toReal_nuclearENorm_eq_operatorTrace_modulus {A : E →L[ℂ] F}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule) :
    (A.nuclearENorm.toReal : ℂ) = A.modulus.operatorTrace := by
  obtain ⟨hre, him⟩ := toReal_nuclearENorm_eq_re_operatorTrace_modulus hA
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- Banach-carrier form `‖T‖ = tr(|T|).re` on the trace-class operator carrier. -/
theorem norm_traceClassCarrier_eq_re_operatorTrace_modulus
    (T : ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier) :
    ‖T‖ = T.toContinuousLinearMap.modulus.operatorTrace.re := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  exact (toReal_nuclearENorm_eq_re_operatorTrace_modulus T.mem_finiteSubmodule).1

/-- Orthonormal-basis expansion `‖A‖_{L^1} = ∑_i ⟪e_i, |A| e_i⟫` for trace-class `A : H →L[ℂ] H`. -/
theorem ofReal_toReal_nuclearENorm_eq_tsum_inner_modulus {A : H →L[ℂ] H}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ι ℂ H) :
    (A.nuclearENorm.toReal : ℂ) = ∑' i : ι, ⟪b i, A.modulus (b i)⟫_ℂ := by
  rw [ofReal_toReal_nuclearENorm_eq_operatorTrace_modulus hA,
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      ((modulus_mem_traceClass_iff A).mpr hA) b]

/-- **Trace-class / Hilbert–Schmidt equivalence (`C^* C ∈ L^1(E) ↔ C ∈ L^2(E, F)`)**. -/
theorem adjoint_comp_self_mem_traceClass_iff_isHilbertSchmidt (C : E →L[ℂ] F) : C.adjoint ∘L C ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule ↔
      C.IsHilbertSchmidt := by
  refine ⟨fun htc ↦ ?_, fun hhs ↦ hhs.adjoint.comp_mem_traceClass hhs⟩
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ E
  have hdiag := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass htc b
  have hsq : Summable fun i ↦ ‖C (b i)‖ ^ 2 := hdiag.congr fun i ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  exact (C.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr
    ((C.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr hsq)

/-- **Unconditional extended-gauge identity `‖C^* C‖_{L^1} = E_b(C)`** in `[0, ∞]`. -/
theorem nuclearENorm_adjoint_comp_self_eq_hilbertSchmidtEnergy
    (C : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) :
    (C.adjoint ∘L C).nuclearENorm = C.hilbertSchmidtEnergy b := by
  by_cases hC : C.IsHilbertSchmidt
  · have htc := (adjoint_comp_self_mem_traceClass_iff_isHilbertSchmidt C).mpr hC
    have htr : (C.adjoint ∘L C).operatorTrace = C.hilbertSchmidtInner C := by
      simp only [ContinuousLinearMap.operatorTrace_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.hilbertSchmidtInner_def]
    have hre : RCLike.re (C.hilbertSchmidtInner C) = C.hilbertSchmidtNorm ^ 2 := by
      rw [ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]; norm_cast
    rw [ContinuousLinearMap.nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive
        (ContinuousLinearMap.isPositive_adjoint_comp_self C) htc, htr, hre,
      C.ofReal_sq_hilbertSchmidtNorm b (hC.hilbertSchmidtEnergy_ne_top b)]
  · have hnot_tc := mt (adjoint_comp_self_mem_traceClass_iff_isHilbertSchmidt C).mp hC
    have htop1 : (C.adjoint ∘L C).nuclearENorm = ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hnot_tc
    have htop2 : C.hilbertSchmidtEnergy b = ∞ := by
      by_contra hne; exact hC ((C.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr hne)
    rw [htop1, htop2]

/-- **Exact trace-norm / Hilbert–Schmidt norm duality (`‖C^* C‖_{L^1} = ‖C‖_{L^2}^2`)**. -/
theorem toReal_nuclearENorm_adjoint_comp_self_eq_hilbertSchmidtNorm_sq (C : E →L[ℂ] F) :
    (C.adjoint ∘L C).nuclearENorm.toReal = C.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ E
  rw [nuclearENorm_adjoint_comp_self_eq_hilbertSchmidtEnergy C b, C.sq_hilbertSchmidtNorm b]

/-- Orthonormal-basis Parseval expansion `‖C^* C‖_{L^1} = ∑_i ‖C e_i‖^2` for Hilbert–Schmidt `C`. -/
theorem toReal_nuclearENorm_adjoint_comp_self_eq_tsum_norm_sq
    {C : E →L[ℂ] F} (hC : C.IsHilbertSchmidt) (b : HilbertBasis ι ℂ E) :
    (C.adjoint ∘L C).nuclearENorm.toReal = ∑' i : ι, ‖C (b i)‖ ^ 2 := by
  rw [toReal_nuclearENorm_adjoint_comp_self_eq_hilbertSchmidtNorm_sq, hC.tsum_norm_sq_apply b]

end TraceClassDuality

/-! #### Contraction transforms (`3 → 2 → 1`, `3 → 1`), sharp disk bounds, and counterexample -/

section ContractionTransformsAndDiskBounds

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Squared norm of `vectorSzegoKer z v`: `‖vectorSzegoKer z v‖^2 = (1 - ‖z‖^2)⁻¹ * ‖v‖^2`. -/
theorem norm_vectorSzegoKer_sq (z : unitDisk) (v : H) :
    ‖vectorSzegoKer z v‖ ^ 2 = (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ * ‖v‖ ^ 2 := by
  have h := congrArg RCLike.re (inner_vectorSzegoKer_self z z v v)
  have hzz : szegoKernel z z = (((1 - ‖(z : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [szegoKernel_apply]
    have hconj : conj (z : ℂ) * (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hconj]
    push_cast
    rfl
  rw [inner_self_eq_norm_sq] at h
  rw [h, hzz, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]

/-- **Sharp Szegő reproducing disk bound on `VectorHardySpace H`**:
`‖evalVectorHardy f z‖^2 ≤ (1 - ‖z‖^2)⁻¹ * ‖f‖^2` for all `z ∈ unitDisk`. -/
theorem norm_evalVectorHardy_sq_le (f : VectorHardySpace H) (z : unitDisk) :
    ‖evalVectorHardy f z‖ ^ 2 ≤ (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ * ‖f‖ ^ 2 := by
  let v := evalVectorHardy f z
  by_cases hv : v = 0
  · have hlt : ‖(z : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_coe_unitDisk_lt_one z, norm_nonneg (z : ℂ)]
    have hpos : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by linarith
    change ‖v‖ ^ 2 ≤ _
    rw [hv, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hcs : ‖v‖ ^ 2 ≤ ‖vectorSzegoKer z v‖ * ‖f‖ :=
      calc ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq v).symm
        _ = RCLike.re ⟪vectorSzegoKer z v, f⟫_ℂ := by rw [inner_vectorSzegoKer]
        _ ≤ ‖⟪vectorSzegoKer z v, f⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖vectorSzegoKer z v‖ * ‖f‖ := norm_inner_le_norm _ _
    have hsq : (‖v‖ ^ 2) ^ 2 ≤ ((1 - ‖(z : ℂ)‖ ^ 2)⁻¹ * ‖f‖ ^ 2) * ‖v‖ ^ 2 :=
      calc (‖v‖ ^ 2) ^ 2 ≤ (‖vectorSzegoKer z v‖ * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs 2
        _ = ‖vectorSzegoKer z v‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
        _ = ((1 - ‖(z : ℂ)‖ ^ 2)⁻¹ * ‖f‖ ^ 2) * ‖v‖ ^ 2 := by rw [norm_vectorSzegoKer_sq]; ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hv_pos

private theorem memℓp_operatorToVectorHardy (h : H) (F : OperatorHardySpace H) :
    Memℓp (fun n : ℕ ↦ (F n).toContinuousLinearMap h) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hasSum_norm_vectorHardySpace_sq F).summable.mul_left (‖h‖ ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have h1 : ‖(F n).toContinuousLinearMap h‖ ≤ ‖F n‖ * ‖h‖ :=
    ((F n).toContinuousLinearMap.le_opNorm h).trans
      (mul_le_mul_of_nonneg_right
        (TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le (F n)) (norm_nonneg h))
  calc ‖(F n).toContinuousLinearMap h‖ ^ 2 ≤ (‖F n‖ * ‖h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖h‖ ^ 2 * ‖F n‖ ^ 2 := by ring

/-- **Hardy contraction transform `3 → 2`**: evaluating an operator-valued Hardy sequence
`F = (Q_n)_{n ∈ ℕ} ∈ OperatorHardySpace H` on a vector `h ∈ H` yields the vector-valued Hardy
sequence `(Q_n h)_{n ∈ ℕ} ∈ VectorHardySpace H`. -/
def operatorToVectorHardy (h : H) : OperatorHardySpace H →L[ℂ] VectorHardySpace H :=
  LinearMap.mkContinuous
    { toFun F := ⟨fun n ↦ (F n).toContinuousLinearMap h, memℓp_operatorToVectorHardy h F⟩
      map_add' F G := lp.ext <| funext fun n ↦ by
        change ((F + G) n).toContinuousLinearMap h =
          (F n).toContinuousLinearMap h + (G n).toContinuousLinearMap h
        rw [lp.coeFn_add, Pi.add_apply]
        simp
      map_smul' c F := lp.ext <| funext fun n ↦ by
        change ((c • F) n).toContinuousLinearMap h = c • ((F n).toContinuousLinearMap h)
        rw [lp.coeFn_smul, Pi.smul_apply]
        simp }
    ‖h‖ fun F ↦ by
      let u : VectorHardySpace H :=
        ⟨fun n ↦ (F n).toContinuousLinearMap h, memℓp_operatorToVectorHardy h F⟩
      change ‖u‖ ≤ ‖h‖ * ‖F‖
      refine (sq_le_sq₀ (norm_nonneg u) (mul_nonneg (norm_nonneg h) (norm_nonneg F))).mp ?_
      rw [mul_pow]
      refine hasSum_le (fun n ↦ ?_) (hasSum_norm_vectorHardySpace_sq u)
        ((hasSum_norm_vectorHardySpace_sq F).mul_left (‖h‖ ^ 2))
      have h1 : ‖(F n).toContinuousLinearMap h‖ ≤ ‖F n‖ * ‖h‖ :=
        ((F n).toContinuousLinearMap.le_opNorm h).trans
          (mul_le_mul_of_nonneg_right
            (TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le (F n)) (norm_nonneg h))
      calc ‖u n‖ ^ 2 = ‖(F n).toContinuousLinearMap h‖ ^ 2 := rfl
        _ ≤ (‖F n‖ * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖h‖ ^ 2 * ‖F n‖ ^ 2 := by ring

/-- Entrywise formula `(operatorToVectorHardy h F) n = Q_n h`. -/
@[simp, grind =] theorem operatorToVectorHardy_apply (h : H) (F : OperatorHardySpace H) (n : ℕ) :
    operatorToVectorHardy h F n = (F n).toContinuousLinearMap h := by rfl

/-- Operator-norm bound `‖operatorToVectorHardy h‖ ≤ ‖h‖`. -/
theorem norm_operatorToVectorHardy_le (h : H) : ‖operatorToVectorHardy h‖ ≤ ‖h‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg h) _

/-- Parseval squared-norm formula `‖operatorToVectorHardy h F‖^2 = ∑' n, ‖Q_n h‖^2`. -/
theorem norm_operatorToVectorHardy_sq (h : H) (F : OperatorHardySpace H) :
    ‖operatorToVectorHardy h F‖ ^ 2 = ∑' n : ℕ, ‖(F n).toContinuousLinearMap h‖ ^ 2 :=
  norm_vectorHardySpace_sq (operatorToVectorHardy h F)

/-- **Pointwise compatibility of `3 → 2` on `unitDisk`**: evaluating `operatorToVectorHardy h F` at
`z ∈ unitDisk` recovers `F(z) h`. -/
theorem evalVectorHardy_operatorToVectorHardy (h : H) (F : OperatorHardySpace H) (z : unitDisk) :
    evalVectorHardy (operatorToVectorHardy h F) z =
      (evalOperatorHardy F z).toContinuousLinearMap h := by
  let evH : TauCeti.HilbertSchmidtOp ℂ H H →L[ℂ] H :=
    (ContinuousLinearMap.apply ℂ H h).comp
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H H))
  have hevH : ∀ T, evH T = T.toContinuousLinearMap h := fun T ↦ by
    simp [evH, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
  have h1 := hasSum_evalVectorHardy (operatorToVectorHardy h F) z
  have h2 := evH.hasSum (hasSum_evalOperatorHardy F z)
  rw [hevH] at h2
  exact h1.unique (h2.congr_fun fun n ↦ by rw [map_smul, hevH, operatorToVectorHardy_apply])

omit [CompleteSpace H] in
private theorem memℓp_vectorToScalarHardy (u : H) (f : VectorHardySpace H) :
    Memℓp (fun n : ℕ ↦ ⟪u, f n⟫_ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hasSum_norm_vectorHardySpace_sq f).summable.mul_left (‖u‖ ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc ‖⟪u, f n⟫_ℂ‖ ^ 2 ≤ (‖u‖ * ‖f n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u (f n)) 2
    _ = ‖u‖ ^ 2 * ‖f n‖ ^ 2 := mul_pow _ _ 2

omit [CompleteSpace H] in
/-- **Hardy contraction transform `2 → 1`**: pairing `f = (h_n)_{n ∈ ℕ} ∈ VectorHardySpace H`
against `u ∈ H` yields the scalar Hardy sequence `(⟪u, h_n⟫_ℂ)_{n ∈ ℕ} ∈ ScalarHardySeq`. -/
def vectorToScalarHardy (u : H) : VectorHardySpace H →L[ℂ] ScalarHardySeq :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun n ↦ ⟪u, f n⟫_ℂ, memℓp_vectorToScalarHardy u f⟩
      map_add' f g := lp.ext <| funext fun n ↦ by
        change ⟪u, (f + g) n⟫_ℂ = ⟪u, f n⟫_ℂ + ⟪u, g n⟫_ℂ
        rw [lp.coeFn_add, Pi.add_apply, inner_add_right]
      map_smul' c f := lp.ext <| funext fun n ↦ by
        change ⟪u, (c • f) n⟫_ℂ = c • ⟪u, f n⟫_ℂ
        rw [lp.coeFn_smul, Pi.smul_apply, inner_smul_right, smul_eq_mul] }
    ‖u‖ fun f ↦ by
      let c : ScalarHardySeq := ⟨fun n ↦ ⟪u, f n⟫_ℂ, memℓp_vectorToScalarHardy u f⟩
      change ‖c‖ ≤ ‖u‖ * ‖f‖
      refine (sq_le_sq₀ (norm_nonneg c) (mul_nonneg (norm_nonneg u) (norm_nonneg f))).mp ?_
      rw [mul_pow]
      refine hasSum_le (fun n ↦ ?_) (hasSum_norm_vectorHardySpace_sq c)
        ((hasSum_norm_vectorHardySpace_sq f).mul_left (‖u‖ ^ 2))
      calc ‖c n‖ ^ 2 = ‖⟪u, f n⟫_ℂ‖ ^ 2 := rfl
        _ ≤ (‖u‖ * ‖f n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u (f n)) 2
        _ = ‖u‖ ^ 2 * ‖f n‖ ^ 2 := mul_pow _ _ 2

omit [CompleteSpace H] in
/-- Entrywise formula `(vectorToScalarHardy u f) n = ⟪u, f n⟫_ℂ`. -/
@[simp, grind =] theorem vectorToScalarHardy_apply (u : H) (f : VectorHardySpace H) (n : ℕ) :
    vectorToScalarHardy u f n = ⟪u, f n⟫_ℂ := by rfl

omit [CompleteSpace H] in
/-- Operator-norm bound `‖vectorToScalarHardy u‖ ≤ ‖u‖`. -/
theorem norm_vectorToScalarHardy_le (u : H) : ‖vectorToScalarHardy u‖ ≤ ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg u) _

/-- **Pointwise compatibility of `2 → 1` on `unitDisk`**: `(scalarHardyEquiv (vectorToScalarHardy u
f)) z = ⟪u, f(z)⟫_ℂ`. -/
theorem scalarHardyEquiv_vectorToScalarHardy_apply (u : H) (f : VectorHardySpace H)
    (z : unitDisk) :
    scalarHardyEquiv (vectorToScalarHardy u f) z = ⟪u, evalVectorHardy f z⟫_ℂ := by
  have h1 := hasSum_scalarHardyEquiv_apply (vectorToScalarHardy u f) z
  have h2 := (innerSL ℂ u).hasSum (hasSum_evalVectorHardy f z)
  rw [innerSL_apply_apply] at h2
  exact h1.unique (h2.congr_fun fun n ↦ by
    rw [vectorToScalarHardy_apply, innerSL_apply_apply, inner_smul_right, mul_comm])

/-- **Hardy composite reduction transform `3 → 1` (`3 → 2 → 1`)**: pairing
`F = (Q_n)_{n ∈ ℕ} ∈ OperatorHardySpace H` diagonally with `h ∈ H` defines
`(⟪h, Q_n h⟫_ℂ)_{n ∈ ℕ} ∈ ScalarHardySeq`. -/
def operatorToScalarHardy (h : H) : OperatorHardySpace H →L[ℂ] ScalarHardySeq :=
  (vectorToScalarHardy h).comp (operatorToVectorHardy h)

/-- Commuting factorization `3 → 1 = (2 → 1) ∘ (3 → 2)`. -/
theorem operatorToScalarHardy_eq_comp (h : H) :
    operatorToScalarHardy h = (vectorToScalarHardy h).comp (operatorToVectorHardy h) := by rfl

/-- Entrywise formula `(operatorToScalarHardy h F) n = ⟪h, Q_n h⟫_ℂ`. -/
@[simp, grind =] theorem operatorToScalarHardy_apply (h : H) (F : OperatorHardySpace H) (n : ℕ) :
    operatorToScalarHardy h F n = ⟪h, (F n).toContinuousLinearMap h⟫_ℂ := by rfl

/-- **Pointwise compatibility of `3 → 2 → 1` and `3 → 1` on `unitDisk`**: the scalar Hardy function
`scalarHardyEquiv (operatorToScalarHardy h F) ∈ H_2(𝔻)` evaluates at `z ∈ unitDisk` to
`⟪h, F(z) h⟫_ℂ`. -/
theorem scalarHardyEquiv_operatorToScalarHardy_apply (h : H) (F : OperatorHardySpace H)
    (z : unitDisk) :
    scalarHardyEquiv (operatorToScalarHardy h F) z =
      ⟪h, (evalOperatorHardy F z).toContinuousLinearMap h⟫_ℂ := by
  rw [operatorToScalarHardy_eq_comp, ContinuousLinearMap.comp_apply,
    scalarHardyEquiv_vectorToScalarHardy_apply, evalVectorHardy_operatorToVectorHardy]

/-- Power-series identity `⟪h, F(z) h⟫_ℂ = ∑_{n=0}^∞ ⟪h, Q_n h⟫_ℂ z^n` on `unitDisk`. -/
theorem hasSum_inner_evalOperatorHardy (h : H) (F : OperatorHardySpace H) (z : unitDisk) :
    HasSum (fun n : ℕ ↦ ⟪h, (F n).toContinuousLinearMap h⟫_ℂ * (z : ℂ) ^ n)
      ⟪h, (evalOperatorHardy F z).toContinuousLinearMap h⟫_ℂ := by
  rw [← scalarHardyEquiv_operatorToScalarHardy_apply]
  exact hasSum_scalarHardyEquiv_apply (operatorToScalarHardy h F) z

/-- **Sharp Cauchy–Schwarz / Szegő disk bound on `‖F(z) h‖^2`**: for `F ∈ OperatorHardySpace H`,
`h ∈ H`, and `z ∈ unitDisk`,
`‖F(z) h‖^2 ≤ (1 - ‖z‖^2)⁻¹ * ∑' n, ‖Q_n h‖^2`. -/
theorem norm_evalOperatorHardy_apply_sq_le (F : OperatorHardySpace H) (h : H) (z : unitDisk) :
    ‖(evalOperatorHardy F z).toContinuousLinearMap h‖ ^ 2 ≤
      (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ * ∑' n : ℕ, ‖(F n).toContinuousLinearMap h‖ ^ 2 := by
  rw [← evalVectorHardy_operatorToVectorHardy, ← norm_operatorToVectorHardy_sq]
  exact norm_evalVectorHardy_sq_le (operatorToVectorHardy h F) z

/-- Unconditional summability of `∑_n ‖Q_n‖ * ‖z‖^n` for `F ∈ OperatorHardySpace H` and
`z ∈ unitDisk`. -/
theorem summable_opNorm_mul_pow_unitDisk (F : OperatorHardySpace H) (z : unitDisk) :
    Summable fun n : ℕ ↦ ‖(F n).toContinuousLinearMap‖ * ‖(z : ℂ)‖ ^ n := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _)
      (pow_nonneg (norm_nonneg (z : ℂ)) n)) (fun n ↦ ?_)
    (summable_norm_zpow_smul_lp F z)
  rw [norm_smul, norm_pow, mul_comm (‖(z : ℂ)‖ ^ n) ‖F n‖]
  exact mul_le_mul_of_nonneg_right
    (TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le (F n))
    (pow_nonneg (norm_nonneg (z : ℂ)) n)

/-- **Sharp operator-norm power-series disk bound**: for `F ∈ OperatorHardySpace H`, `h ∈ H`, and
`z ∈ unitDisk`, `‖F(z) h‖ ≤ ‖h‖ * ∑' n, ‖Q_n‖ * ‖z‖^n`. -/
theorem norm_evalOperatorHardy_apply_le_tsum_opNorm (F : OperatorHardySpace H) (h : H)
    (z : unitDisk) :
    ‖(evalOperatorHardy F z).toContinuousLinearMap h‖ ≤
      ‖h‖ * ∑' n : ℕ, ‖(F n).toContinuousLinearMap‖ * ‖(z : ℂ)‖ ^ n := by
  rw [← evalVectorHardy_operatorToVectorHardy, evalVectorHardy_def]
  have hs1 := summable_norm_zpow_smul_lp (operatorToVectorHardy h F) z
  have hs2 := (summable_opNorm_mul_pow_unitDisk F z).mul_left ‖h‖
  refine (norm_tsum_le_tsum_norm hs1).trans ?_
  refine (hasSum_le (fun n ↦ ?_) hs1.hasSum hs2.hasSum).trans_eq tsum_mul_left
  rw [norm_smul, norm_pow, operatorToVectorHardy_apply]
  have hle := (F n).toContinuousLinearMap.le_opNorm h
  calc ‖(z : ℂ)‖ ^ n * ‖(F n).toContinuousLinearMap h‖
      ≤ ‖(z : ℂ)‖ ^ n * (‖(F n).toContinuousLinearMap‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg (z : ℂ)) n)
    _ = ‖h‖ * (‖(F n).toContinuousLinearMap‖ * ‖(z : ℂ)‖ ^ n) := by ring

/-- Pointwise trace-class membership `F(z)^* F(z) ∈ L^1(H)` (`nuclearENorm < ∞`) on `unitDisk`. -/
theorem evalOperatorHardy_adjoint_comp_mem_traceClass (F : OperatorHardySpace H) (z : unitDisk) :
    (evalOperatorHardy F z).toContinuousLinearMap.adjoint ∘L
        (evalOperatorHardy F z).toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  (adjoint_comp_self_mem_traceClass_iff_isHilbertSchmidt _).mpr
    (evalOperatorHardy F z).isHilbertSchmidt_toContinuousLinearMap

/-- **Sharp trace identity and disk bound for `F(z)^* F(z)`**: for `F ∈ OperatorHardySpace H` and
`z ∈ unitDisk`, `re(tr(F(z)^* F(z))) = ‖evalOperatorHardy F z‖^2 ≤ (1 - ‖z‖^2)⁻¹ * ‖F‖^2`. -/
theorem re_operatorTrace_adjoint_comp_evalOperatorHardy (F : OperatorHardySpace H) (z : unitDisk) :
    ((evalOperatorHardy F z).toContinuousLinearMap.adjoint ∘L
        (evalOperatorHardy F z).toContinuousLinearMap).operatorTrace.re =
      ‖evalOperatorHardy F z‖ ^ 2 ∧
    ‖evalOperatorHardy F z‖ ^ 2 ≤ (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ * ‖F‖ ^ 2 := by
  refine ⟨?_, norm_evalVectorHardy_sq_le F z⟩
  let A := (evalOperatorHardy F z).toContinuousLinearMap
  change (A.adjoint ∘L A).operatorTrace.re = ‖evalOperatorHardy F z‖ ^ 2
  rw [ContinuousLinearMap.operatorTrace_adjoint_comp,
    ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
    ← TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm]
  norm_cast

/-- Orthonormal-basis Parseval expansion `re(tr(F(z)^* F(z))) = ∑' k, ‖F(z) e_k‖^2`
on `unitDisk`. -/
theorem re_operatorTrace_adjoint_comp_evalOperatorHardy_eq_tsum (F : OperatorHardySpace H)
    (z : unitDisk) (b : HilbertBasis ι ℂ H) :
    ((evalOperatorHardy F z).toContinuousLinearMap.adjoint ∘L
        (evalOperatorHardy F z).toContinuousLinearMap).operatorTrace.re =
      ∑' k : ι, ‖(evalOperatorHardy F z).toContinuousLinearMap (b k)‖ ^ 2 := by
  rw [(re_operatorTrace_adjoint_comp_evalOperatorHardy F z).1,
    TauCeti.HilbertSchmidtOp.sq_norm_eq_tsum (evalOperatorHardy F z) b]

/-- **Counterexample to the pointwise Parseval and trace equalities on `unitDisk`**: on `H = ℂ`,
for `F = Q_0 + Q_1 z` with `Q_0 = Q_1 = id_ℂ`, `Q_{n ≥ 2} = 0`, `h = 1`, and `z = 1/2 ∈ unitDisk`,
`‖F(1/2) h‖^2 = re(tr(F(1/2)^* F(1/2))) = 9/4`, whereas
`∑' n, ‖Q_n h‖^2 * ‖z‖^(2n) = ∑' n, re(tr(Q_n^* Q_n)) * ‖z‖^(2n) = 5/4` and
`‖h‖^2 * ∑' n, ‖Q_n‖^2 * ‖z‖^(2n) = 5/4 < 9/4`. -/
theorem exists_operatorHardySpace_not_pointwise_parseval_and_trace :
    ∃ (F : OperatorHardySpace ℂ) (h : ℂ) (z : unitDisk),
      ‖(evalOperatorHardy F z).toContinuousLinearMap h‖ ^ 2 = 9 / 4 ∧
        (∑' n : ℕ, ‖(F n).toContinuousLinearMap h‖ ^ 2 * ‖(z : ℂ)‖ ^ (2 * n)) = 5 / 4 ∧
        ‖(evalOperatorHardy F z).toContinuousLinearMap h‖ ^ 2 ≠
          ∑' n : ℕ, ‖(F n).toContinuousLinearMap h‖ ^ 2 * ‖(z : ℂ)‖ ^ (2 * n) ∧
        ¬ (‖(evalOperatorHardy F z).toContinuousLinearMap h‖ ^ 2 ≤
          ‖h‖ ^ 2 * ∑' n : ℕ, ‖(F n).toContinuousLinearMap‖ ^ 2 * ‖(z : ℂ)‖ ^ (2 * n)) ∧
        ((evalOperatorHardy F z).toContinuousLinearMap.adjoint ∘L
            (evalOperatorHardy F z).toContinuousLinearMap).operatorTrace.re = 9 / 4 ∧
        (∑' n : ℕ, ((F n).toContinuousLinearMap.adjoint ∘L
            (F n).toContinuousLinearMap).operatorTrace.re * ‖(z : ℂ)‖ ^ (2 * n)) = 5 / 4 ∧
        ((evalOperatorHardy F z).toContinuousLinearMap.adjoint ∘L
            (evalOperatorHardy F z).toContinuousLinearMap).operatorTrace.re ≠
          ∑' n : ℕ, ((F n).toContinuousLinearMap.adjoint ∘L
            (F n).toContinuousLinearMap).operatorTrace.re * ‖(z : ℂ)‖ ^ (2 * n) := by
  let Q : TauCeti.HilbertSchmidtOp ℂ ℂ ℂ := TauCeti.HilbertSchmidtOp.rankOne (1 : ℂ) (1 : ℂ)
  let F : OperatorHardySpace ℂ := lp.single 2 0 Q + lp.single 2 1 Q
  let h₀ : ℂ := 1
  let z₀ : unitDisk := ⟨1 / 2, by rw [mem_unitDisk_iff]; norm_num⟩
  have h0clm : (0 : TauCeti.HilbertSchmidtOp ℂ ℂ ℂ).toContinuousLinearMap = 0 := by simp
  have hQ_clm : Q.toContinuousLinearMap = ContinuousLinearMap.id ℂ ℂ :=
    ContinuousLinearMap.ext fun w ↦ by
      rw [TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, RCLike.inner_apply, map_one,
        mul_one, smul_eq_mul, mul_one, ContinuousLinearMap.id_apply]
  have hQ_norm : ‖Q‖ = 1 := by rw [TauCeti.HilbertSchmidtOp.norm_rankOne]; norm_num
  have hQ_opNorm : ‖Q.toContinuousLinearMap‖ = 1 := by rw [hQ_clm, ContinuousLinearMap.norm_id]
  have hQ_tr :
      (Q.toContinuousLinearMap.adjoint ∘L Q.toContinuousLinearMap).operatorTrace.re = 1 := by
    rw [ContinuousLinearMap.operatorTrace_adjoint_comp,
      ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
      ← TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm, hQ_norm]
    norm_num
  have hF0 : F 0 = Q := by simp [F, lp.single_apply]
  have hF1 : F 1 = Q := by simp [F, lp.single_apply]
  have hF_ge2 : ∀ n ∉ Finset.range 2, F n = 0 := fun n hn ↦ by
    have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
    have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
    rw [lp.coeFn_add, Pi.add_apply, lp.single_apply, lp.single_apply,
      Pi.single_eq_of_ne hn0, Pi.single_eq_of_ne hn1, add_zero]
  have hz_norm : ‖(z₀ : ℂ)‖ = 1 / 2 := by
    change ‖(1 / 2 : ℂ)‖ = 1 / 2
    norm_num
  have heval : evalOperatorHardy F z₀ = (3 / 2 : ℂ) • Q := by
    have hsum_fin : HasSum (fun n : ℕ ↦ ((z₀ : ℂ) ^ n) • F n)
        (∑ n ∈ Finset.range 2, ((z₀ : ℂ) ^ n) • F n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hF_ge2 n hn, smul_zero]
    rw [(hasSum_evalOperatorHardy F z₀).unique hsum_fin, Finset.sum_range_succ,
      Finset.sum_range_one, hF0, hF1]
    change ((1 / 2 : ℂ) ^ 0) • Q + ((1 / 2 : ℂ) ^ 1) • Q = (3 / 2 : ℂ) • Q
    rw [← add_smul]
    congr 1
    norm_num
  have heval_apply : (evalOperatorHardy F z₀).toContinuousLinearMap h₀ = 3 / 2 := by
    have hsmul :
        ((3 / 2 : ℂ) • Q).toContinuousLinearMap = (3 / 2 : ℂ) • Q.toContinuousLinearMap := by simp
    rw [heval, hsmul, hQ_clm]
    simp [h₀]
  have hlhs_vec : ‖(evalOperatorHardy F z₀).toContinuousLinearMap h₀‖ ^ 2 = 9 / 4 := by
    rw [heval_apply]
    norm_num
  have hlhs_tr : ((evalOperatorHardy F z₀).toContinuousLinearMap.adjoint ∘L
      (evalOperatorHardy F z₀).toContinuousLinearMap).operatorTrace.re = 9 / 4 := by
    rw [(re_operatorTrace_adjoint_comp_evalOperatorHardy F z₀).1, heval, norm_smul, hQ_norm]
    norm_num
  have hrhs_vec : (∑' n : ℕ, ‖(F n).toContinuousLinearMap h₀‖ ^ 2 * ‖(z₀ : ℂ)‖ ^ (2 * n)) =
      5 / 4 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by rw [hF_ge2 n hn, h0clm]; simp]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hF0, hF1, hQ_clm, hz_norm]
    simp [h₀]
    norm_num
  have hrhs_op : (∑' n : ℕ, ‖(F n).toContinuousLinearMap‖ ^ 2 * ‖(z₀ : ℂ)‖ ^ (2 * n)) =
      5 / 4 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by rw [hF_ge2 n hn, h0clm]; simp]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hF0, hF1, hQ_opNorm, hz_norm]
    norm_num
  have hrhs_tr : (∑' n : ℕ, ((F n).toContinuousLinearMap.adjoint ∘L
      (F n).toContinuousLinearMap).operatorTrace.re * ‖(z₀ : ℂ)‖ ^ (2 * n)) = 5 / 4 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by rw [hF_ge2 n hn, h0clm]; simp]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hF0, hF1, hQ_tr, hz_norm]
    norm_num
  refine ⟨F, h₀, z₀, hlhs_vec, hrhs_vec, by linarith, ?_, hlhs_tr, hrhs_tr, by linarith⟩
  rw [hlhs_vec, hrhs_op]
  simp [h₀]
  norm_num

end ContractionTransformsAndDiskBounds

end ThreeHardyKernelsAndTraceIdeals

end Papers.arxiv_2501_11206

end
