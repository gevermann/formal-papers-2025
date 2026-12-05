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

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Papers.arxiv_2501_11206.FeatureSpaces

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Ordering of Positive-Definite Kernels, Quadratic-Form Operators, and Multipliers

Loewner ordering of positive-definite kernels, Aronszajn's bounded and contractive inclusion
theorem, sesquilinear-form and positive contraction representations of dominated kernels on
reproducing kernel Hilbert spaces and general feature spaces, the Szegő–Bergman Loewner operator
with its unbounded self-adjoint differential inverse `1 + z d/dz`, and the multiplier complement
characterization from `arXiv:2501.11206`, proved under standard Lean axioms.

## Main declarations

* `exists_clm_coe_eq_and_norm_le_iff_loewnerLe`, `aronszajn_inclusion_iff`,
  `aronszajnScaledInclusion`, `aronszajnInclusion`, `kernelLoewnerLe_iff_contractive_inclusion`:
  Aronszajn's inclusion theorem, norm bounds, and reproducing-vector adjoint formulas.
* `loewnerSesquilinearForm`, `loewnerOperator`, `existsUnique_loewnerOperator`,
  `kernel_eq_inner_posSqrt_loewnerOperator`, `loewnerIsometry`: bounded sesquilinear form on
  `\mathscr{H}_L`, unique `0 ≤ A ≤ 1` representing `K` via `A^{1/2}`, and induced linear isometry.
* `bergmanRawMonomial`, `szegoToBergmanInclusion`, `bergmanLoewnerOperator`, `bergmanInvPMap`,
  `bergmanAnalyticExtension`, `bergmanInvPMap_apply_eq_one_add_z_deriv`,
  `norm_sq_le_re_inner_bergmanInvPMap`, `isSelfAdjoint_bergmanInvPMap`,
  `forall_exists_lt_norm_bergmanInvPMap`: Szegő–Bergman diagonalization `A(z^n) = (1 + n)⁻¹ z^n`
  and unbounded self-adjoint inverse `A⁻¹ = 1 + z d/dz ≥ 1`.
* `kernelLoewnerLe_iff_exists_posSqrt_feature`, `kernelLoewnerLe_iff_exists_posSqrt_feature_inner`:
  Loewner order characterization between arbitrary Hilbert feature-space realizations.
* `IsUnitBallHInf`, `UnitBallHInf`, `multiplierComplementKernel`,
  `isPosDefKernel_multiplierComplementKernel_scalarKernel_iff`,
  `isPosDefKernel_multiplierComplementKernel_unitBallHInf_iff`,
  `exists_contractive_multiplier_coe_szegoKernel`: unit ball of `H^\infty(\mathbb{D})`, complement
  kernel `(1 - \overline{\varphi(w)}\varphi(z))K(z,w)`, and contractive multipliers.

## Source correspondence

* `\label{sec:E}` (first half):
  - Aronszajn's inclusion theorem: `exists_clm_coe_eq_and_norm_le_iff_loewnerLe`,
    `aronszajn_inclusion_iff`, `aronszajnScaledInclusion`, `aronszajnInclusion`,
    `kernelLoewnerLe_iff_contractive_inclusion`.
  - `\label{lem:f1}` (`\label{enu:t1}`, `\label{eq:t1}`–`\label{eq:t4}`):
    `loewnerSesquilinearForm`, `loewnerSesquilinearForm_reproducingVec`,
    `loewnerSesquilinearForm_sum_smul_reproducingVec`, `existsUnique_loewnerOperator`,
    `kernel_eq_inner_posSqrt_loewnerOperator`.
  - `\label{cor:f3}`: `loewnerIsometry`, `loewnerIsometry_reproducingVec`,
    `existsUnique_clm_loewnerIsometry`, `posSqrt_loewnerOperator_comp_loewnerIsometry`.
  - `\label{exa:f5}` (`\label{eq:F6}`–`\label{eq:F8}`): `bergmanRawMonomial`,
    `szegoToBergmanInclusion`, `bergmanLoewnerOperator`, `bergmanInvPMap`,
    `bergmanLoewnerOperator_bergmanRawMonomial`, `bergmanInvPMap_bergmanRawMonomial`,
    `bergmanAnalyticExtension`, `bergmanInvPMap_apply_eq_one_add_z_deriv`,
    `norm_sq_le_re_inner_bergmanInvPMap`, `isSelfAdjoint_bergmanInvPMap`,
    `forall_exists_lt_norm_bergmanInvPMap`.
  - `\label{thm:f6}`: `kernelLoewnerLe_iff_exists_posSqrt_feature`,
    `kernelLoewnerLe_iff_exists_posSqrt_feature_inner`.
  - `\label{cor:f5}`: `IsUnitBallHInf`,
    `UnitBallHInf`, `multiplierComplementKernel`,
    `isPosDefKernel_multiplierComplementKernel_scalarKernel_iff`,
    `isPosDefKernel_multiplierComplementKernel_unitBallHInf_iff`,
    `exists_contractive_multiplier_coe_szegoKernel`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Matrix
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Topology lp

namespace Papers.arxiv_2501_11206

/-! ### 1. Operator-kernel bridges and Aronszajn's inclusion theorem -/

section AronszajnInclusion

private lemma scalar_rkhs_kernel_eq_op {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] :
    RKHS.kernel H = TauCeti.positiveDefiniteKernelOperator (scalarKernel H) :=
  Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ by
    rw [show z = z • (1 : ℂ) from (mul_one z).symm, map_smul, ← scalarKernel_def,
      TauCeti.positiveDefiniteKernelOperator_apply]
    simp [smul_eq_mul, mul_comm]

private lemma rkhs_kernel_eq_op {X : Type*} (K : X → X → ℂ) (hK : IsPosDefKernel K) :
    RKHS.kernel (KernelRKHS K hK) = TauCeti.positiveDefiniteKernelOperator K :=
  scalar_rkhs_kernel_eq_op.trans (Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [scalarKernel_kernelRKHS])

private lemma posSemidef_op_iff {X : Type*} {M : X → X → ℂ} :
    (TauCeti.positiveDefiniteKernelOperator M).PosSemidef ↔ IsPosDefKernel M := by
  refine ⟨fun hpsd ↦ ?_, fun hM ↦ TauCeti.posSemidef_positiveDefiniteKernelOperator
    (isPosDefKernel_iff.mp hM)⟩
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator M).PosSemidef := ⟨hpsd⟩
  exact isPosDefKernel_iff.mpr (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq
    (H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator M)) fun x y ↦ by
      rw [RKHS.OfKernel.kernel_ofKernel]; simp).1

private lemma smul_sub_kernel_posSemidef_iff {X : Type*} {K₁ K₂ : X → X → ℂ}
    (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂) (c : ℝ) :
    (((c : ℂ) ^ 2) • RKHS.kernel (KernelRKHS K₂ hK₂) -
      RKHS.kernel (KernelRKHS K₁ hK₁)).PosSemidef ↔
      KernelLoewnerLe K₁ (((c ^ 2 : ℝ) : ℂ) • K₂) := by
  have heq : ((c : ℂ) ^ 2) • RKHS.kernel (KernelRKHS K₂ hK₂) - RKHS.kernel (KernelRKHS K₁ hK₁) =
      TauCeti.positiveDefiniteKernelOperator ((((c ^ 2 : ℝ) : ℂ) • K₂) - K₁) := by
    rw [rkhs_kernel_eq_op K₁ hK₁, rkhs_kernel_eq_op K₂ hK₂]
    exact Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun z ↦ by
      simp [TauCeti.positiveDefiniteKernelOperator_apply]; ring
  rw [heq, posSemidef_op_iff, kernelLoewnerLe_iff]

private lemma isPosDefKernel_smul_of_nonneg {X : Type*} {K : X → X → ℂ} (hK : IsPosDefKernel K)
    {r : ℝ} (hr : 0 ≤ r) : IsPosDefKernel ((r : ℂ) • K) := by
  rw [isPosDefKernel_iff_forall_fin_sum_nonneg] at hK ⊢
  intro n x c
  have hsum : (∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * (((r : ℂ) • K) (x i) (x j))) =
      (r : ℂ) * ∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * K (x i) (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]; exact mul_nonneg (RCLike.ofReal_nonneg.mpr hr) (hK n x c)

private lemma finset_sum_posDefKernel_nonneg {X : Type*} {M : X → X → ℂ} (hM : IsPosDefKernel M)
    (s : Finset X) (c : X → ℂ) : (0 : ℂ) ≤ ∑ a ∈ s, ∑ b ∈ s, conj (c a) * c b * M a b := by
  classical
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ((isPosDefKernel_iff_forall_fin_sum_nonneg.mp hM) s.card
    (fun i ↦ (e i : X)) (fun i ↦ c (e i))).trans_eq ?_
  calc ∑ i : Fin s.card, ∑ j : Fin s.card, conj (c (e i)) * c (e j) * M (e i) (e j)
      = ∑ a : s, ∑ b : s, conj (c a) * c b * M a b :=
        Fintype.sum_equiv e _ _ fun _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ a ∈ s, ∑ b ∈ s, conj (c a) * c b * M a b := by
        rw [Finset.univ_eq_attach]
        refine (Finset.sum_attach s fun a ↦ ∑ b ∈ s.attach, conj (c a) * c b * M a b).trans ?_
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_attach s fun b ↦ conj (c a) * c b * M a b

private lemma norm_le_of_finset_kernel_le {X : Type*} {K₁ K₂ : X → X → ℂ}
    (hle : IsPosDefKernel (K₂ - K₁)) (s : Finset X) (c : X → ℂ) {n₁ n₂ : ℝ}
    (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂)
    (hsq₁ : Complex.ofReal (n₁ ^ 2) = ∑ a ∈ s, ∑ b ∈ s, conj (c a) * c b * K₁ a b)
    (hsq₂ : Complex.ofReal (n₂ ^ 2) = ∑ a ∈ s, ∑ b ∈ s, conj (c a) * c b * K₂ a b) :
    n₁ ≤ 1 * n₂ := by
  have hnonneg := finset_sum_posDefKernel_nonneg hle s c
  have hsub : (∑ a ∈ s, ∑ b ∈ s, conj (c a) * c b * (K₂ - K₁) a b) =
      Complex.ofReal (n₂ ^ 2 - n₁ ^ 2) := by
    rw [Complex.ofReal_sub, hsq₂, hsq₁, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Pi.sub_apply, Pi.sub_apply]; ring
  rw [hsub] at hnonneg
  have hre : 0 ≤ n₂ ^ 2 - n₁ ^ 2 := by
    simpa only [Complex.ofReal_re] using (Complex.nonneg_iff.mp hnonneg).1
  rw [one_mul]; exact (sq_le_sq₀ h₁ h₂).mp (sub_nonneg.mp hre)

private lemma fin_sum_sub_nonneg_of_sq_le {X : Type*} {K₁ K₂ : X → X → ℂ} {n : ℕ}
    (x : Fin n → X) (c : Fin n → ℂ) {n₁ n₂ : ℝ} (hle : n₁ ^ 2 ≤ n₂ ^ 2)
    (hsq₁ : Complex.ofReal (n₁ ^ 2) = ∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * K₁ (x i) (x j))
    (hsq₂ : Complex.ofReal (n₂ ^ 2) = ∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * K₂ (x i) (x j)) :
    (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * (K₂ - K₁) (x i) (x j) := by
  have hdiff : (∑ i : Fin n, ∑ j : Fin n, conj (c i) * c j * (K₂ - K₁) (x i) (x j)) =
      Complex.ofReal (n₂ ^ 2 - n₁ ^ 2) := by
    rw [Complex.ofReal_sub, hsq₂, hsq₁, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, Pi.sub_apply]; ring
  rw [hdiff]
  exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re, sub_nonneg]; exact hle,
    (Complex.ofReal_im (n₂ ^ 2 - n₁ ^ 2)).symm⟩

private lemma adjoint_comp_le_one_of_norm_apply_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} (hT : ∀ v : E, ‖T v‖ ≤ ‖v‖) : T.adjoint ∘L T ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.one (R := E →L[ℂ] E)).sub
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
    inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) (hT v) 2

section InclusionTheorems

variable {X : Type*} {K₁ K₂ : X → X → ℂ}

/-- **Quantitative Aronszajn bounded inclusion equivalence**: for `c ≥ 0`, there exists a bounded
linear inclusion `T : KernelRKHS K₁ hK₁ →L[ℂ] KernelRKHS K₂ hK₂` preserving evaluation with
`‖T‖ ≤ c` if and only if `K₁ ≤ c² K₂` in the Loewner order. -/
theorem exists_clm_coe_eq_and_norm_le_iff_loewnerLe (hK₁ : IsPosDefKernel K₁)
    (hK₂ : IsPosDefKernel K₂) {c : ℝ} (hc : 0 ≤ c) :
    (∃ T : KernelRKHS K₁ hK₁ →L[ℂ] KernelRKHS K₂ hK₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ c) ↔
      KernelLoewnerLe K₁ (((c ^ 2 : ℝ) : ℂ) • K₂) :=
  (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef hc).trans
    (smul_sub_kernel_posSemidef_iff hK₁ hK₂ c)

/-- **Aronszajn's inclusion theorem**: `\mathscr{H}_{K₁}` is setwise (hence boundedly) contained
in `\mathscr{H}_{K₂}` if and only if `K₁ ≤ c² K₂` for some `c > 0`. -/
theorem aronszajn_inclusion_iff (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂) :
    (∀ f₁ : KernelRKHS K₁ hK₁, ∃ f₂ : KernelRKHS K₂ hK₂, ∀ x, f₂ x = f₁ x) ↔
      ∃ c : ℝ, 0 < c ∧ KernelLoewnerLe K₁ (((c ^ 2 : ℝ) : ℂ) • K₂) := by
  have hfun : (∀ f₁ : KernelRKHS K₁ hK₁, ∃ f₂ : KernelRKHS K₂ hK₂, ∀ x, f₂ x = f₁ x) ↔
      (∀ f₁ : KernelRKHS K₁ hK₁, ∃ f₂ : KernelRKHS K₂ hK₂, ⇑f₂ = ⇑f₁) :=
    forall_congr' fun _ ↦ exists_congr fun _ ↦ funext_iff.symm
  rw [hfun, RKHS.forall_exists_coe_eq_iff_exists_posSemidef]
  refine ⟨fun ⟨c₀, hc₀, hpsd⟩ ↦ ?_, fun ⟨c, hc, hle⟩ ↦
    ⟨c, hc.le, (smul_sub_kernel_posSemidef_iff hK₁ hK₂ c).mpr hle⟩⟩
  have hle₀ := (smul_sub_kernel_posSemidef_iff hK₁ hK₂ c₀).mp hpsd
  let c : ℝ := max c₀ 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right c₀ 1)
  have hc_sq : c₀ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc₀ (le_max_left c₀ 1) 2
  refine ⟨c, hc_pos, kernelLoewnerLe_iff.mpr ?_⟩
  have hsplit : (((c ^ 2 : ℝ) : ℂ) • K₂) - K₁ =
      (((c ^ 2 - c₀ ^ 2 : ℝ) : ℂ) • K₂) + ((((c₀ ^ 2 : ℝ) : ℂ) • K₂) - K₁) := by
    ext x y; push_cast; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit]
  exact (isPosDefKernel_smul_of_nonneg hK₂ (sub_nonneg.mpr hc_sq)).add (kernelLoewnerLe_iff.mp hle₀)

/-- Bounded operator form of Aronszajn's inclusion theorem with `c > 0`. -/
theorem exists_clm_coe_eq_iff_exists_loewnerLe (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂) :
    (∃ T : KernelRKHS K₁ hK₁ →L[ℂ] KernelRKHS K₂ hK₂, ∀ f₁ x, T f₁ x = f₁ x) ↔
      ∃ c : ℝ, 0 < c ∧ KernelLoewnerLe K₁ (((c ^ 2 : ℝ) : ℂ) • K₂) := by
  rw [← aronszajn_inclusion_iff hK₁ hK₂]
  refine ⟨fun ⟨T, hT⟩ f₁ ↦ ⟨T f₁, hT f₁⟩, fun hinc ↦ ?_⟩
  obtain ⟨c, hc, hle⟩ := (aronszajn_inclusion_iff hK₁ hK₂).mp hinc
  obtain ⟨T, hT, _⟩ := (exists_clm_coe_eq_and_norm_le_iff_loewnerLe hK₁ hK₂ hc.le).mpr hle
  exact ⟨T, hT⟩

/-- Canonical scaled bounded inclusion `KernelRKHS K₁ hK₁ →L[ℂ] KernelRKHS K₂ hK₂`. -/
def aronszajnScaledInclusion (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂) {c : ℝ}
    (hc : 0 ≤ c) (hle : KernelLoewnerLe K₁ (((c ^ 2 : ℝ) : ℂ) • K₂)) :
    KernelRKHS K₁ hK₁ →L[ℂ] KernelRKHS K₂ hK₂ :=
  ((exists_clm_coe_eq_and_norm_le_iff_loewnerLe hK₁ hK₂ hc).mpr hle).choose

/-- `aronszajnScaledInclusion` preserves pointwise evaluation. -/
@[simp, grind =] theorem aronszajnScaledInclusion_apply_eval (hK₁ : IsPosDefKernel K₁)
    (hK₂ : IsPosDefKernel K₂) {c : ℝ} (hc : 0 ≤ c)
    (hle : KernelLoewnerLe K₁ (((c ^ 2 : ℝ) : ℂ) • K₂)) (f : KernelRKHS K₁ hK₁) (x : X) :
    aronszajnScaledInclusion hK₁ hK₂ hc hle f x = f x :=
  ((exists_clm_coe_eq_and_norm_le_iff_loewnerLe hK₁ hK₂ hc).mpr hle).choose_spec.1 f x

/-- Operator-norm bound `‖aronszajnScaledInclusion ...‖ ≤ c`. -/
theorem norm_aronszajnScaledInclusion_le (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂)
    {c : ℝ} (hc : 0 ≤ c) (hle : KernelLoewnerLe K₁ (((c ^ 2 : ℝ) : ℂ) • K₂)) :
    ‖aronszajnScaledInclusion hK₁ hK₂ hc hle‖ ≤ c :=
  ((exists_clm_coe_eq_and_norm_le_iff_loewnerLe hK₁ hK₂ hc).mpr hle).choose_spec.2

/-- Quantitative norm bound `‖f‖_{\mathscr{H}_{K₂}} ≤ c ‖f‖_{\mathscr{H}_{K₁}}` for `K₁ ≤ c² K₂`. -/
theorem norm_aronszajnScaledInclusion_apply_le (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂)
    {c : ℝ} (hc : 0 ≤ c) (hle : KernelLoewnerLe K₁ (((c ^ 2 : ℝ) : ℂ) • K₂))
    (f : KernelRKHS K₁ hK₁) : ‖aronszajnScaledInclusion hK₁ hK₂ hc hle f‖ ≤ c * ‖f‖ :=
  ((aronszajnScaledInclusion hK₁ hK₂ hc hle).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_aronszajnScaledInclusion_le hK₁ hK₂ hc hle) (norm_nonneg f))

/-- Adjoint action of `aronszajnScaledInclusion` on `reproducingVec K₂ hK₂ x`. -/
@[simp, grind =] theorem adjoint_aronszajnScaledInclusion_reproducingVec (hK₁ : IsPosDefKernel K₁)
    (hK₂ : IsPosDefKernel K₂) {c : ℝ} (hc : 0 ≤ c)
    (hle : KernelLoewnerLe K₁ (((c ^ 2 : ℝ) : ℂ) • K₂)) (x : X) :
    (aronszajnScaledInclusion hK₁ hK₂ hc hle).adjoint (reproducingVec K₂ hK₂ x) =
      reproducingVec K₁ hK₁ x :=
  ext_inner_right ℂ fun f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingVec,
      aronszajnScaledInclusion_apply_eval, inner_reproducingVec]

/-- Canonical contractive inclusion `KernelRKHS K₁ hK₁ →L[ℂ] KernelRKHS K₂ hK₂` for `K₁ ≤ K₂`. -/
def aronszajnInclusion (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂)
    (hle : KernelLoewnerLe K₁ K₂) : KernelRKHS K₁ hK₁ →L[ℂ] KernelRKHS K₂ hK₂ :=
  aronszajnScaledInclusion hK₁ hK₂ zero_le_one (by simpa using hle)

/-- Definitional unfolding of `aronszajnInclusion`. -/
theorem aronszajnInclusion_def (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂)
    (hle : KernelLoewnerLe K₁ K₂) :
    aronszajnInclusion hK₁ hK₂ hle =
      aronszajnScaledInclusion hK₁ hK₂ zero_le_one (by simpa using hle) := by rfl

/-- `aronszajnInclusion` preserves pointwise evaluation. -/
@[simp, grind =] theorem aronszajnInclusion_apply_eval (hK₁ : IsPosDefKernel K₁)
    (hK₂ : IsPosDefKernel K₂) (hle : KernelLoewnerLe K₁ K₂) (f : KernelRKHS K₁ hK₁) (x : X) :
    aronszajnInclusion hK₁ hK₂ hle f x = f x :=
  aronszajnScaledInclusion_apply_eval hK₁ hK₂ zero_le_one _ f x

/-- `aronszajnInclusion` is injective. -/
theorem injective_aronszajnInclusion (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂)
    (hle : KernelLoewnerLe K₁ K₂) : Function.Injective (aronszajnInclusion hK₁ hK₂ hle) :=
  fun _ _ hfg ↦ RKHS.ext fun x ↦ by
    simpa only [aronszajnInclusion_apply_eval] using congrArg (fun u ↦ u x) hfg

/-- `aronszajnInclusion` is a contraction (`‖aronszajnInclusion ...‖ ≤ 1`). -/
theorem norm_aronszajnInclusion_le (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂)
    (hle : KernelLoewnerLe K₁ K₂) : ‖aronszajnInclusion hK₁ hK₂ hle‖ ≤ 1 :=
  norm_aronszajnScaledInclusion_le hK₁ hK₂ zero_le_one _

/-- Pointwise norm contraction `‖aronszajnInclusion hK₁ hK₂ hle f‖ ≤ ‖f‖`. -/
theorem norm_aronszajnInclusion_apply_le (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂)
    (hle : KernelLoewnerLe K₁ K₂) (f : KernelRKHS K₁ hK₁) :
    ‖aronszajnInclusion hK₁ hK₂ hle f‖ ≤ ‖f‖ := by
  rw [aronszajnInclusion_def]
  simpa only [one_mul] using norm_aronszajnScaledInclusion_apply_le hK₁ hK₂ zero_le_one _ f

/-- Adjoint action of `aronszajnInclusion` on `reproducingVec K₂ hK₂ x`. -/
@[simp, grind =] theorem adjoint_aronszajnInclusion_reproducingVec (hK₁ : IsPosDefKernel K₁)
    (hK₂ : IsPosDefKernel K₂) (hle : KernelLoewnerLe K₁ K₂) (x : X) :
    (aronszajnInclusion hK₁ hK₂ hle).adjoint (reproducingVec K₂ hK₂ x) = reproducingVec K₁ hK₁ x :=
  adjoint_aronszajnScaledInclusion_reproducingVec hK₁ hK₂ zero_le_one _ x

/-- Uniqueness of `aronszajnInclusion` as an evaluation-preserving continuous linear map. -/
theorem aronszajnInclusion_unique (hK₁ : IsPosDefKernel K₁) (hK₂ : IsPosDefKernel K₂)
    (hle : KernelLoewnerLe K₁ K₂) {T : KernelRKHS K₁ hK₁ →L[ℂ] KernelRKHS K₂ hK₂}
    (hT : ∀ f x, T f x = f x) : T = aronszajnInclusion hK₁ hK₂ hle :=
  RKHS.clm_coe_eq_unique hT (aronszajnInclusion_apply_eval hK₁ hK₂ hle)

/-- **Contractive containment equivalence**: `K₁ ≤ K₂` iff `KernelRKHS K₁ hK₁` embeds contractively
into `KernelRKHS K₂ hK₂` preserving evaluation. -/
theorem kernelLoewnerLe_iff_contractive_inclusion (hK₁ : IsPosDefKernel K₁)
    (hK₂ : IsPosDefKernel K₂) :
    KernelLoewnerLe K₁ K₂ ↔
      ∃ T : KernelRKHS K₁ hK₁ →L[ℂ] KernelRKHS K₂ hK₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ 1 := by
  simpa using (exists_clm_coe_eq_and_norm_le_iff_loewnerLe hK₁ hK₂ zero_le_one).symm

end InclusionTheorems

end AronszajnInclusion

/-! ### 2. Sesquilinear form, Loewner operator, and square-root isometry -/

section LoewnerOperatorAndIsometry

variable {X : Type*} {K L : X → X → ℂ}

/-- Bounded sesquilinear form `Φ` on `KernelRKHS L hL` (conjugate-linear in the first slot, linear
in the second) associated to `K ≤ L` via `Φ(f, g) = ⟪j† f, j† g⟫_{\mathscr{H}_K}`. -/
def loewnerSesquilinearForm (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) : KernelRKHS L hL →L⋆[ℂ] KernelRKHS L hL →L[ℂ] ℂ :=
  (aronszajnInclusion hK hL hle ∘L (aronszajnInclusion hK hL hle).adjoint).toSesqForm

/-- Definitional unfolding of `loewnerSesquilinearForm`. -/
theorem loewnerSesquilinearForm_def (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) :
    loewnerSesquilinearForm hK hL hle =
      (aronszajnInclusion hK hL hle ∘L (aronszajnInclusion hK hL hle).adjoint).toSesqForm := by rfl

/-- Evaluation of `loewnerSesquilinearForm` via `(aronszajnInclusion hK hL hle).adjoint`. -/
theorem loewnerSesquilinearForm_apply (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) (f g : KernelRKHS L hL) :
    loewnerSesquilinearForm hK hL hle f g =
      ⟪(aronszajnInclusion hK hL hle).adjoint f, (aronszajnInclusion hK hL hle).adjoint g⟫_ℂ := by
  change ⟪f, aronszajnInclusion hK hL hle ((aronszajnInclusion hK hL hle).adjoint g)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- Sesquilinear norm bound `‖loewnerSesquilinearForm hK hL hle f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_loewnerSesquilinearForm_apply_le (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) (f g : KernelRKHS L hL) :
    ‖loewnerSesquilinearForm hK hL hle f g‖ ≤ ‖f‖ * ‖g‖ := by
  let j := aronszajnInclusion hK hL hle
  have hj_adj : ∀ u, ‖j.adjoint u‖ ≤ ‖u‖ := fun u ↦ by
    have hn : ‖j.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_aronszajnInclusion_le hK hL hle
    simpa only [one_mul] using (j.adjoint.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg u))
  rw [loewnerSesquilinearForm_apply]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (hj_adj f) (hj_adj g) (norm_nonneg _) (norm_nonneg _))

/-- Operator-norm bound `‖loewnerSesquilinearForm hK hL hle‖ ≤ 1`. -/
theorem norm_loewnerSesquilinearForm_le (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) : ‖loewnerSesquilinearForm hK hL hle‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun g ↦
      norm_loewnerSesquilinearForm_apply_le hK hL hle f g

/-- Reproducing-vector identity `Φ(L_x, L_y) = K(x, y)`. -/
@[simp, grind =] theorem loewnerSesquilinearForm_reproducingVec (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hle : KernelLoewnerLe K L) (x y : X) :
    loewnerSesquilinearForm hK hL hle (reproducingVec L hL x) (reproducingVec L hL y) = K x y := by
  rw [loewnerSesquilinearForm_apply, adjoint_aronszajnInclusion_reproducingVec,
    adjoint_aronszajnInclusion_reproducingVec, inner_reproducingVec_self]

/-- Finite `Finset` linear-combination expansion of `loewnerSesquilinearForm` on `L_0`. -/
theorem loewnerSesquilinearForm_finset_sum_reproducingVec {ι₁ ι₂ : Type*}
    (hK : IsPosDefKernel K) (hL : IsPosDefKernel L) (hle : KernelLoewnerLe K L)
    (s : Finset ι₁) (t : Finset ι₂) (c : ι₁ → ℂ) (d : ι₂ → ℂ) (x : ι₁ → X) (y : ι₂ → X) :
    loewnerSesquilinearForm hK hL hle
        (∑ i ∈ s, c i • reproducingVec L hL (x i)) (∑ j ∈ t, d j • reproducingVec L hL (y j)) =
      ∑ i ∈ s, ∑ j ∈ t, conj (c i) * d j * K (x i) (y j) := by
  rw [loewnerSesquilinearForm_apply, map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
    adjoint_aronszajnInclusion_reproducingVec, adjoint_aronszajnInclusion_reproducingVec,
    inner_reproducingVec_self, mul_assoc]

/-- Finite `Fin m × Fin n` linear-combination formula for `loewnerSesquilinearForm` on `L_0`. -/
theorem loewnerSesquilinearForm_sum_smul_reproducingVec (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hle : KernelLoewnerLe K L) {m n : ℕ}
    (c : Fin m → ℂ) (d : Fin n → ℂ) (x : Fin m → X) (y : Fin n → X) :
    loewnerSesquilinearForm hK hL hle (∑ i : Fin m, c i • reproducingVec L hL (x i))
        (∑ j : Fin n, d j • reproducingVec L hL (y j)) =
      ∑ i : Fin m, ∑ j : Fin n, conj (c i) * d j * K (x i) (y j) :=
  loewnerSesquilinearForm_finset_sum_reproducingVec hK hL hle Finset.univ Finset.univ c d x y

private lemma clm_eq_of_eq_on_reproducingVec {E : Type*} [SeminormedAddCommGroup E]
    [Module ℂ E] [T2Space E]
    (hL : IsPosDefKernel L) {T₁ T₂ : KernelRKHS L hL →L[ℂ] E}
    (h : ∀ x : X, T₁ (reproducingVec L hL x) = T₂ (reproducingVec L hL x)) : T₁ = T₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hmem : f ∈ closure (Submodule.span ℂ (Set.range (reproducingVec L hL)) : Set _) := by
    change f ∈ (Submodule.span ℂ (Set.range (reproducingVec L hL))).topologicalClosure
    rw [dense_span_reproducingVec L hL]; trivial
  refine (isClosed_eq T₁.continuous T₂.continuous).closure_subset_iff.mpr (fun u hu ↦ ?_) hmem
  induction hu using Submodule.span_induction with
  | mem _ hw => obtain ⟨x, rfl⟩ := hw; exact h x
  | zero => simp
  | add _ _ _ _ h₁ h₂ => change T₁ _ = T₂ _; rw [map_add, map_add, h₁, h₂]
  | smul r _ _ h₁ => change T₁ _ = T₂ _; rw [map_smul, map_smul, h₁]

/-- **Existence and uniqueness of the bounded sesquilinear extension**: `loewnerSesquilinearForm`
is the unique bounded sesquilinear form `Φ` on `KernelRKHS L hL` with `Φ(L_x, L_y) = K(x, y)`. -/
theorem existsUnique_sesquilinearForm_reproducingVec_eq (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hle : KernelLoewnerLe K L) :
    ∃! Φ : KernelRKHS L hL →L⋆[ℂ] KernelRKHS L hL →L[ℂ] ℂ,
      ∀ x y : X, Φ (reproducingVec L hL x) (reproducingVec L hL y) = K x y := by
  refine ⟨loewnerSesquilinearForm hK hL hle, loewnerSesquilinearForm_reproducingVec hK hL hle,
    fun Ψ hΨ ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hL_x : ∀ x : X,
      Ψ (reproducingVec L hL x) = loewnerSesquilinearForm hK hL hle (reproducingVec L hL x) :=
    fun x ↦ clm_eq_of_eq_on_reproducingVec hL fun y ↦
      (hΨ x y).trans (loewnerSesquilinearForm_reproducingVec hK hL hle x y).symm
  have hmem : f ∈ closure (Submodule.span ℂ (Set.range (reproducingVec L hL)) : Set _) := by
    change f ∈ (Submodule.span ℂ (Set.range (reproducingVec L hL))).topologicalClosure
    rw [dense_span_reproducingVec L hL]; trivial
  exact (isClosed_eq Ψ.continuous
    (loewnerSesquilinearForm hK hL hle).continuous).closure_subset_iff.mpr (fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem _ hw => obtain ⟨x, rfl⟩ := hw; exact hL_x x
    | zero => simp
    | add _ _ _ _ h₁ h₂ => change Ψ _ = _; rw [map_add, map_add, h₁, h₂]
    | smul r _ _ h₁ => change Ψ _ = _; rw [map_smulₛₗ, map_smulₛₗ, h₁]) hmem

/-- Canonical bounded positive operator `A = j ∘L j†` on `KernelRKHS L hL` for `K ≤ L`. -/
def loewnerOperator (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) : KernelRKHS L hL →L[ℂ] KernelRKHS L hL :=
  aronszajnInclusion hK hL hle ∘L (aronszajnInclusion hK hL hle).adjoint

/-- Definitional unfolding of `loewnerOperator`. -/
theorem loewnerOperator_def (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) :
    loewnerOperator hK hL hle =
      aronszajnInclusion hK hL hle ∘L (aronszajnInclusion hK hL hle).adjoint := by rfl

/-- `loewnerOperator hK hL hle` is a positive operator on `KernelRKHS L hL`. -/
theorem isPositive_loewnerOperator (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) : (loewnerOperator hK hL hle).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint (aronszajnInclusion hK hL hle)

/-- `0 ≤ loewnerOperator hK hL hle` in the operator Loewner order. -/
theorem loewnerOperator_nonneg (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) : 0 ≤ loewnerOperator hK hL hle :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_loewnerOperator hK hL hle)

/-- `loewnerOperator hK hL hle` is self-adjoint. -/
theorem isSelfAdjoint_loewnerOperator (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) : IsSelfAdjoint (loewnerOperator hK hL hle) :=
  (isPositive_loewnerOperator hK hL hle).isSelfAdjoint

/-- `loewnerOperator hK hL hle ≤ 1` in the operator Loewner order. -/
theorem loewnerOperator_le_one (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) : loewnerOperator hK hL hle ≤ 1 := by
  let j := aronszajnInclusion hK hL hle
  have heq : loewnerOperator hK hL hle = j.adjoint.adjoint ∘L j.adjoint := by
    rw [ContinuousLinearMap.adjoint_adjoint]; rfl
  rw [heq]
  refine adjoint_comp_le_one_of_norm_apply_le fun f ↦ ?_
  have hn : ‖j.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_aronszajnInclusion_le hK hL hle
  simpa only [one_mul] using (j.adjoint.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg f))

/-- `loewnerOperator hK hL hle` is a bounded contraction (`‖loewnerOperator ...‖ ≤ 1`). -/
theorem norm_loewnerOperator_le (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) : ‖loewnerOperator hK hL hle‖ ≤ 1 := by
  refine (isPositive_loewnerOperator hK hL hle).opNorm_le_of_re_inner_le zero_le_one fun f ↦ ?_
  have hsub :=
    (ContinuousLinearMap.le_def.mp (loewnerOperator_le_one hK hL hle)).re_inner_nonneg_left f
  simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq] at hsub
  linarith

/-- Pointwise action of `loewnerOperator` on reproducing vectors. -/
@[simp, grind =] theorem loewnerOperator_reproducingVec_eval (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hle : KernelLoewnerLe K L) (x y : X) :
    loewnerOperator hK hL hle (reproducingVec L hL x) y = K y x := by
  rw [loewnerOperator_def, ContinuousLinearMap.comp_apply,
    adjoint_aronszajnInclusion_reproducingVec, aronszajnInclusion_apply_eval, reproducingVec_apply]

/-- Square-root representation `Φ(f, g) = ⟪A^{1/2} f, A^{1/2} g⟫_{\mathscr{H}_L}`. -/
theorem loewnerSesquilinearForm_eq_inner_posSqrt (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) (f g : KernelRKHS L hL) :
    loewnerSesquilinearForm hK hL hle f g =
      ⟪(loewnerOperator hK hL hle).posSqrt f, (loewnerOperator hK hL hle).posSqrt g⟫_ℂ := by
  let A := loewnerOperator hK hL hle
  rw [(ContinuousLinearMap.isPositive_posSqrt A).inner_left_eq_inner_right,
    ContinuousLinearMap.posSqrt_posSqrt_apply (loewnerOperator_nonneg hK hL hle)]
  rfl

/-- **Existence and uniqueness of the positive contraction `A`** representing
`loewnerSesquilinearForm` via `Φ(f, g) = ⟪A^{1/2} f, A^{1/2} g⟫_{\mathscr{H}_L}`. -/
theorem existsUnique_loewnerOperator (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) :
    ∃! A : KernelRKHS L hL →L[ℂ] KernelRKHS L hL, A.IsPositive ∧ A ≤ 1 ∧ ∀ f g : KernelRKHS L hL,
      loewnerSesquilinearForm hK hL hle f g = ⟪A.posSqrt f, A.posSqrt g⟫_ℂ := by
  refine ⟨loewnerOperator hK hL hle, ⟨isPositive_loewnerOperator hK hL hle,
    loewnerOperator_le_one hK hL hle, loewnerSesquilinearForm_eq_inner_posSqrt hK hL hle⟩, ?_⟩
  rintro A ⟨hA_pos, _, hA_form⟩
  have hA0 : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr hA_pos
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  calc ⟪f, A g⟫_ℂ
      = ⟪f, A.posSqrt (A.posSqrt g)⟫_ℂ := by rw [ContinuousLinearMap.posSqrt_posSqrt_apply hA0]
    _ = ⟪A.posSqrt f, A.posSqrt g⟫_ℂ :=
        ((ContinuousLinearMap.isPositive_posSqrt A).inner_left_eq_inner_right f _).symm
    _ = loewnerSesquilinearForm hK hL hle f g := (hA_form f g).symm
    _ = ⟪f, loewnerOperator hK hL hle g⟫_ℂ := rfl

/-- **Kernel square-root representation**: `K x y = ⟪A^{1/2} L_x, A^{1/2} L_y⟫_{\mathscr{H}_L}`. -/
theorem kernel_eq_inner_posSqrt_loewnerOperator (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) (x y : X) :
    K x y = ⟪(loewnerOperator hK hL hle).posSqrt (reproducingVec L hL x),
      (loewnerOperator hK hL hle).posSqrt (reproducingVec L hL y)⟫_ℂ :=
  (loewnerSesquilinearForm_reproducingVec hK hL hle x y).symm.trans
    (loewnerSesquilinearForm_eq_inner_posSqrt hK hL hle _ _)

/-- `x ↦ (loewnerOperator hK hL hle).posSqrt (reproducingVec L hL x)` is a feature map for `K`. -/
theorem isFeatureMap_posSqrt_loewnerOperator (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) :
    IsFeatureMap K (fun x ↦ (loewnerOperator hK hL hle).posSqrt (reproducingVec L hL x)) :=
  isFeatureMap_iff.mpr (kernel_eq_inner_posSqrt_loewnerOperator hK hL hle)

private lemma denseRange_linearCombination_reproducingVec' (hK : IsPosDefKernel K) :
    DenseRange (Finsupp.linearCombination ℂ (reproducingVec K hK)) := by
  change Dense ((Finsupp.linearCombination ℂ (reproducingVec K hK)).range : Set (KernelRKHS K hK))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Finsupp.range_linearCombination]
  exact dense_span_reproducingVec K hK

/-- **Square-root linear isometry** `KernelRKHS K hK →ₗᵢ[ℂ] KernelRKHS L hL` uniquely extending
`K_x ↦ A^{1/2} L_x` for `K ≤ L`. -/
def loewnerIsometry (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) : KernelRKHS K hK →ₗᵢ[ℂ] KernelRKHS L hL := by
  let canonical := Finsupp.linearCombination ℂ (reproducingVec K hK)
  let target := Finsupp.linearCombination ℂ
    (fun x ↦ (loewnerOperator hK hL hle).posSqrt (reproducingVec L hL x))
  have hdense : DenseRange canonical := denseRange_linearCombination_reproducingVec' hK
  have hnorm : ∀ c : X →₀ ℂ, ‖target c‖ = ‖canonical c‖ := fun c ↦
    c.norm_linearCombination_eq_of_inner_eq fun x y ↦
      (kernel_eq_inner_posSqrt_loewnerOperator hK hL hle x y).symm.trans
        (inner_reproducingVec_self K hK x y).symm
  have hbound : ∃ C : ℝ, ∀ c : X →₀ ℂ, ‖target c‖ ≤ C * ‖canonical c‖ :=
    ⟨1, fun c ↦ by simp [hnorm c]⟩
  exact LinearIsometry.mk (target.extendOfNorm canonical).toLinearMap fun g ↦
    hdense.induction_on g (isClosed_eq (target.extendOfNorm canonical).continuous.norm
      continuous_norm) fun c ↦
      (congrArg norm (LinearMap.extendOfNorm_eq hdense hbound c)).trans (hnorm c)

/-- `loewnerIsometry` maps `reproducingVec K hK x` to `A^{1/2} (reproducingVec L hL x)`. -/
@[simp, grind =] theorem loewnerIsometry_reproducingVec (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hle : KernelLoewnerLe K L) (x : X) :
    loewnerIsometry hK hL hle (reproducingVec K hK x) =
      (loewnerOperator hK hL hle).posSqrt (reproducingVec L hL x) := by
  let canonical := Finsupp.linearCombination ℂ (reproducingVec K hK)
  let target := Finsupp.linearCombination ℂ
    (fun x ↦ (loewnerOperator hK hL hle).posSqrt (reproducingVec L hL x))
  have hdense : DenseRange canonical := denseRange_linearCombination_reproducingVec' hK
  have hbound : ∃ C : ℝ, ∀ c : X →₀ ℂ, ‖target c‖ ≤ C * ‖canonical c‖ :=
    ⟨1, fun c ↦ by
      simpa only [one_mul] using (c.norm_linearCombination_eq_of_inner_eq fun a b ↦
        (kernel_eq_inner_posSqrt_loewnerOperator hK hL hle a b).symm.trans
          (inner_reproducingVec_self K hK a b).symm).le⟩
  simpa only [loewnerIsometry, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, canonical,
    target, Finsupp.linearCombination_single, one_smul] using
    LinearMap.extendOfNorm_eq hdense hbound (Finsupp.single x 1)

/-- Uniqueness of `loewnerIsometry` among continuous linear maps sending `K_x ↦ A^{1/2} L_x`. -/
theorem existsUnique_clm_loewnerIsometry (hK : IsPosDefKernel K) (hL : IsPosDefKernel L)
    (hle : KernelLoewnerLe K L) :
    ∃! U : KernelRKHS K hK →L[ℂ] KernelRKHS L hL,
      ∀ x : X, U (reproducingVec K hK x) =
        (loewnerOperator hK hL hle).posSqrt (reproducingVec L hL x) :=
  ⟨(loewnerIsometry hK hL hle).toContinuousLinearMap,
    fun x ↦ loewnerIsometry_reproducingVec hK hL hle x,
    fun U hU ↦ clm_eq_of_eq_on_reproducingVec hK (T₁ := U) fun x ↦
      (hU x).trans (loewnerIsometry_reproducingVec hK hL hle x).symm⟩

/-- Polar factorization `A^{1/2} ∘ loewnerIsometry = aronszajnInclusion`. -/
theorem posSqrt_loewnerOperator_comp_loewnerIsometry (hK : IsPosDefKernel K)
    (hL : IsPosDefKernel L) (hle : KernelLoewnerLe K L) :
    (loewnerOperator hK hL hle).posSqrt ∘L (loewnerIsometry hK hL hle).toContinuousLinearMap =
      aronszajnInclusion hK hL hle :=
  clm_eq_of_eq_on_reproducingVec hK fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      loewnerIsometry_reproducingVec,
      ContinuousLinearMap.posSqrt_posSqrt_apply (loewnerOperator_nonneg hK hL hle),
      loewnerOperator_def, ContinuousLinearMap.comp_apply,
      adjoint_aronszajnInclusion_reproducingVec]

end LoewnerOperatorAndIsometry

/-! ### 3. Szegő–Bergman Loewner operator and unbounded differential inverse -/

section SzegoBergmanExample

private abbrev BergmanH := KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel

private lemma one_add_nat_ne_zero (n : ℕ) : ((1 + (n : ℝ)) : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : (1 + (n : ℝ)) ≠ 0)

private lemma inv_sqrt_mul_self_one_add_nat (n : ℕ) :
    ((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℂ) * ((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℂ) =
      ((1 + (n : ℝ))⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

/-- Contractive inclusion `j : \mathscr{H}_K →L[ℂ] \mathscr{H}_L` from Szegő into Bergman RKHS. -/
abbrev szegoToBergmanInclusion :
    KernelRKHS szegoKernel isPosDefKernel_szegoKernel →L[ℂ]
      KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel :=
  aronszajnInclusion isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
    szegoKernel_le_bergmanKernel

/-- Definitional unfolding of `szegoToBergmanInclusion`. -/
theorem szegoToBergmanInclusion_def : szegoToBergmanInclusion =
    aronszajnInclusion isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
      szegoKernel_le_bergmanKernel := by rfl

/-- Positive contraction `A = j ∘L j†` on the Bergman RKHS representing the Szegő kernel. -/
abbrev bergmanLoewnerOperator :
    KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel →L[ℂ]
      KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel :=
  loewnerOperator isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
    szegoKernel_le_bergmanKernel

/-- Definitional unfolding of `bergmanLoewnerOperator`. -/
theorem bergmanLoewnerOperator_def : bergmanLoewnerOperator =
    loewnerOperator isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
      szegoKernel_le_bergmanKernel := by rfl

/-- Factorization `bergmanLoewnerOperator = szegoToBergmanInclusion ∘L szegoToBergmanInclusion†`. -/
theorem bergmanLoewnerOperator_eq_comp_adjoint :
    bergmanLoewnerOperator = szegoToBergmanInclusion ∘L szegoToBergmanInclusion.adjoint :=
  loewnerOperator_def isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
    szegoKernel_le_bergmanKernel

/-- Unnormalized monomial `z ↦ z^n` as an element of the Bergman RKHS on `unitDisk`. -/
def bergmanRawMonomial (n : ℕ) : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel :=
  ((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℂ) • bergmanMonomialBasis n

/-- Definitional unfolding of `bergmanRawMonomial`. -/
theorem bergmanRawMonomial_def (n : ℕ) :
    bergmanRawMonomial n = ((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℂ) • bergmanMonomialBasis n := by rfl

/-- Pointwise evaluation `bergmanRawMonomial n z = (z : ℂ) ^ n`. -/
@[simp, grind =] theorem bergmanRawMonomial_apply (n : ℕ) (z : unitDisk) :
    bergmanRawMonomial n z = (z : ℂ) ^ n := by
  have hsqrt_ne : (Real.sqrt (1 + (n : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [bergmanRawMonomial_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    bergmanMonomialBasis_apply, show (n : ℝ) + 1 = 1 + (n : ℝ) by ring, ← mul_assoc,
    inv_mul_cancel₀ hsqrt_ne, one_mul]

/-- Exact Bergman norm `‖bergmanRawMonomial n‖ = 1 / √(1 + n)`. -/
theorem norm_bergmanRawMonomial (n : ℕ) : ‖bergmanRawMonomial n‖ = 1 / Real.sqrt (1 + (n : ℝ)) := by
  rw [bergmanRawMonomial_def, norm_smul, bergmanMonomialBasis.orthonormal.1 n, mul_one, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]

/-- Unit Szegő norm `‖szegoMonomialBasis n‖ = 1` and comparison with `‖bergmanRawMonomial n‖`. -/
theorem norm_szegoMonomialBasis_and_bergmanRawMonomial (n : ℕ) :
    ‖szegoMonomialBasis n‖ = 1 ∧ ‖bergmanRawMonomial n‖ ≤ ‖szegoMonomialBasis n‖ := by
  refine ⟨szegoMonomialBasis.orthonormal.1 n, ?_⟩
  rw [szegoMonomialBasis.orthonormal.1 n, norm_bergmanRawMonomial]
  exact div_le_one_of_le₀
    (Real.le_sqrt_of_sq_le (by linarith : (1 : ℝ) ^ 2 ≤ 1 + (n : ℝ))) (Real.sqrt_nonneg _)

/-- `szegoToBergmanInclusion` maps `szegoMonomialBasis n` to `bergmanRawMonomial n`. -/
@[simp] theorem szegoToBergmanInclusion_szegoMonomialBasis (n : ℕ) :
    szegoToBergmanInclusion (szegoMonomialBasis n) = bergmanRawMonomial n :=
  RKHS.ext fun z ↦ by
    rw [aronszajnInclusion_apply_eval, szegoMonomialBasis_apply, bergmanRawMonomial_apply]

/-- Adjoint of `szegoToBergmanInclusion` on the orthonormal basis `bergmanMonomialBasis n`. -/
theorem adjoint_szegoToBergmanInclusion_bergmanMonomialBasis (n : ℕ) :
    szegoToBergmanInclusion.adjoint (bergmanMonomialBasis n) =
      ((Real.sqrt (1 + (n : ℝ)))⁻¹ : ℂ) • szegoMonomialBasis n := by
  refine szegoMonomialBasis.repr.injective (lp.ext (funext fun m ↦ ?_))
  rw [szegoMonomialBasis.repr_apply_apply, szegoMonomialBasis.repr_apply_apply,
    ContinuousLinearMap.adjoint_inner_right, szegoToBergmanInclusion_szegoMonomialBasis,
    bergmanRawMonomial_def, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp bergmanMonomialBasis.orthonormal m n,
    orthonormal_iff_ite.mp szegoMonomialBasis.orthonormal m n]
  split_ifs with hmn
  · subst hmn; simp
  · simp

/-- Adjoint formula `j†(z^n) = (1 + n)⁻¹ z^n` from the Bergman RKHS into the Szegő RKHS. -/
theorem adjoint_szegoToBergmanInclusion_bergmanRawMonomial (n : ℕ) :
    szegoToBergmanInclusion.adjoint (bergmanRawMonomial n) =
      ((1 + (n : ℝ))⁻¹ : ℂ) • szegoMonomialBasis n := by
  rw [bergmanRawMonomial_def, map_smul, adjoint_szegoToBergmanInclusion_bergmanMonomialBasis,
    smul_smul, inv_sqrt_mul_self_one_add_nat]

/-- Eigenvalue action `A(e_n) = (1 + n)⁻¹ e_n` on `bergmanMonomialBasis n`. -/
@[simp] theorem bergmanLoewnerOperator_bergmanMonomialBasis (n : ℕ) :
    bergmanLoewnerOperator (bergmanMonomialBasis n) =
      ((1 + (n : ℝ))⁻¹ : ℂ) • bergmanMonomialBasis n := by
  rw [bergmanLoewnerOperator_eq_comp_adjoint, ContinuousLinearMap.comp_apply,
    adjoint_szegoToBergmanInclusion_bergmanMonomialBasis, map_smul,
    szegoToBergmanInclusion_szegoMonomialBasis, bergmanRawMonomial_def, smul_smul,
    inv_sqrt_mul_self_one_add_nat]

/-- Eigenvalue action `A(z^n) = (1 + n)⁻¹ z^n` on `bergmanRawMonomial n`. -/
@[simp] theorem bergmanLoewnerOperator_bergmanRawMonomial (n : ℕ) :
    bergmanLoewnerOperator (bergmanRawMonomial n) =
      ((1 + (n : ℝ))⁻¹ : ℂ) • bergmanRawMonomial n := by
  rw [bergmanRawMonomial_def, map_smul, bergmanLoewnerOperator_bergmanMonomialBasis, smul_comm]

/-- Szegő kernel representation `K(z, w) = ⟪A^{1/2} L_z, A^{1/2} L_w⟫_{\mathscr{H}_L}`. -/
theorem szegoKernel_eq_inner_posSqrt_bergmanLoewnerOperator (z w : unitDisk) :
    szegoKernel z w =
      ⟪bergmanLoewnerOperator.posSqrt (reproducingVec bergmanKernel isPosDefKernel_bergmanKernel z),
        bergmanLoewnerOperator.posSqrt
          (reproducingVec bergmanKernel isPosDefKernel_bergmanKernel w)⟫_ℂ :=
  kernel_eq_inner_posSqrt_loewnerOperator isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
    szegoKernel_le_bergmanKernel z w

/-- Diagonal Fourier-Bergman coefficient identity for `bergmanLoewnerOperator`. -/
theorem inner_bergmanMonomialBasis_bergmanLoewnerOperator (n : ℕ)
    (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) :
    ⟪bergmanMonomialBasis n, bergmanLoewnerOperator f⟫_ℂ =
      ((1 + (n : ℝ))⁻¹ : ℂ) * ⟪bergmanMonomialBasis n, f⟫_ℂ := by
  rw [← (isPositive_loewnerOperator isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
    szegoKernel_le_bergmanKernel).inner_left_eq_inner_right,
    bergmanLoewnerOperator_bergmanMonomialBasis, inner_smul_left]; simp

/-- `bergmanLoewnerOperator` is injective on the Bergman RKHS. -/
theorem injective_bergmanLoewnerOperator : Function.Injective bergmanLoewnerOperator := by
  intro f g hfg
  refine bergmanMonomialBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [bergmanMonomialBasis.repr_apply_apply, bergmanMonomialBasis.repr_apply_apply]
  have heq : ⟪bergmanMonomialBasis n, bergmanLoewnerOperator f⟫_ℂ =
      ⟪bergmanMonomialBasis n, bergmanLoewnerOperator g⟫_ℂ := congrArg _ hfg
  rw [inner_bergmanMonomialBasis_bergmanLoewnerOperator,
    inner_bergmanMonomialBasis_bergmanLoewnerOperator] at heq
  exact mul_left_cancel₀ (inv_ne_zero (one_add_nat_ne_zero n)) heq

/-- Densely defined unbounded inverse `A⁻¹ = 1 + z d/dz` of `bergmanLoewnerOperator`. -/
def bergmanInvPMap :
    KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel →ₗ.[ℂ]
      KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel where
  domain := LinearMap.range bergmanLoewnerOperator.toLinearMap
  toFun := (LinearEquiv.ofInjective bergmanLoewnerOperator.toLinearMap
    injective_bergmanLoewnerOperator).symm.toLinearMap

/-- The domain of `bergmanInvPMap` is `LinearMap.range bergmanLoewnerOperator.toLinearMap`. -/
theorem bergmanInvPMap_domain_eq_range :
    bergmanInvPMap.domain = LinearMap.range bergmanLoewnerOperator.toLinearMap := by rfl

/-- Every image `bergmanLoewnerOperator g` belongs to `bergmanInvPMap.domain`. -/
theorem bergmanLoewnerOperator_mem_bergmanInvPMap_domain
    (g : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) :
    bergmanLoewnerOperator g ∈ bergmanInvPMap.domain := by
  rw [bergmanInvPMap_domain_eq_range]; exact ⟨g, rfl⟩

/-- Right-inverse identity `A (bergmanInvPMap f) = f` for `f : bergmanInvPMap.domain`. -/
@[simp] theorem bergmanLoewnerOperator_bergmanInvPMap (f : bergmanInvPMap.domain) :
    bergmanLoewnerOperator (bergmanInvPMap f) = f.1 :=
  congrArg Subtype.val ((LinearEquiv.ofInjective bergmanLoewnerOperator.toLinearMap
    injective_bergmanLoewnerOperator).apply_symm_apply f)

/-- Left-inverse identity `bergmanInvPMap ⟨A g, _⟩ = g` on the Bergman RKHS. -/
@[simp] theorem bergmanInvPMap_bergmanLoewnerOperator
    (g : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) :
    bergmanInvPMap ⟨bergmanLoewnerOperator g, bergmanLoewnerOperator_mem_bergmanInvPMap_domain g⟩ =
      g :=
  injective_bergmanLoewnerOperator (bergmanLoewnerOperator_bergmanInvPMap _)

/-- Coefficient formula `⟪e_n, A⁻¹ f⟫ = (1 + n) ⟪e_n, f⟫` for `f : bergmanInvPMap.domain`. -/
theorem inner_bergmanMonomialBasis_bergmanInvPMap (n : ℕ) (f : bergmanInvPMap.domain) :
    ⟪bergmanMonomialBasis n, bergmanInvPMap f⟫_ℂ =
      ((1 + (n : ℝ)) : ℂ) * ⟪bergmanMonomialBasis n, f.1⟫_ℂ := by
  rw [← bergmanLoewnerOperator_bergmanInvPMap f,
    inner_bergmanMonomialBasis_bergmanLoewnerOperator, ← mul_assoc,
    mul_inv_cancel₀ (one_add_nat_ne_zero n), one_mul]

/-- Weighted `ℓ²` characterization of `bergmanInvPMap.domain`. -/
theorem mem_bergmanInvPMap_domain_iff_memℓp
    {f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel} :
    f ∈ bergmanInvPMap.domain ↔
      Memℓp (fun n : ℕ ↦ ((1 + (n : ℝ)) : ℂ) * ⟪bergmanMonomialBasis n, f⟫_ℂ) 2 := by
  rw [bergmanInvPMap_domain_eq_range]
  constructor
  · rintro ⟨g, rfl⟩
    have heq : (fun n : ℕ ↦ ((1 + (n : ℝ)) : ℂ) *
        ⟪bergmanMonomialBasis n, bergmanLoewnerOperator.toLinearMap g⟫_ℂ) =
        (bergmanMonomialBasis.repr g : ℕ → ℂ) := funext fun n ↦ by
      rw [bergmanMonomialBasis.repr_apply_apply,
        show bergmanLoewnerOperator.toLinearMap g = bergmanLoewnerOperator g from rfl,
        inner_bergmanMonomialBasis_bergmanLoewnerOperator, ← mul_assoc,
        mul_inv_cancel₀ (one_add_nat_ne_zero n), one_mul]
    rw [heq]; exact lp.memℓp _
  · intro hm
    let g := bergmanMonomialBasis.repr.symm
      ⟨fun n ↦ ((1 + (n : ℝ)) : ℂ) * ⟪bergmanMonomialBasis n, f⟫_ℂ, hm⟩
    refine ⟨g, bergmanMonomialBasis.repr.injective (lp.ext (funext fun n ↦ ?_))⟩
    rw [bergmanMonomialBasis.repr_apply_apply,
      show bergmanLoewnerOperator.toLinearMap g = bergmanLoewnerOperator g from rfl,
      inner_bergmanMonomialBasis_bergmanLoewnerOperator, ← bergmanMonomialBasis.repr_apply_apply]
    simp only [g, LinearIsometryEquiv.apply_symm_apply]
    rw [← mul_assoc, inv_mul_cancel₀ (one_add_nat_ne_zero n), one_mul,
      bergmanMonomialBasis.repr_apply_apply]

/-- Squared-norm `Summable` characterization of `bergmanInvPMap.domain`. -/
theorem mem_bergmanInvPMap_domain_iff_summable
    {f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel} :
    f ∈ bergmanInvPMap.domain ↔
      Summable fun n : ℕ ↦ (1 + (n : ℝ)) ^ 2 * ‖⟪bergmanMonomialBasis n, f⟫_ℂ‖ ^ 2 := by
  rw [mem_bergmanInvPMap_domain_iff_memℓp, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine summable_congr fun n ↦ ?_
  have hn : ‖((1 + (n : ℝ)) : ℂ)‖ = 1 + (n : ℝ) := by
    rw [show ((1 + (n : ℝ)) : ℂ) = Complex.ofReal (1 + (n : ℝ)) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, hn, mul_pow]

/-- Every basis vector `bergmanMonomialBasis n` belongs to `bergmanInvPMap.domain`. -/
theorem bergmanMonomialBasis_mem_bergmanInvPMap_domain (n : ℕ) :
    bergmanMonomialBasis n ∈ bergmanInvPMap.domain := by
  rw [bergmanInvPMap_domain_eq_range]
  refine ⟨((1 + (n : ℝ)) : ℂ) • bergmanMonomialBasis n, ?_⟩
  change bergmanLoewnerOperator (((1 + (n : ℝ)) : ℂ) • bergmanMonomialBasis n) = _
  rw [map_smul, bergmanLoewnerOperator_bergmanMonomialBasis, smul_smul,
    mul_inv_cancel₀ (one_add_nat_ne_zero n), one_smul]

/-- Eigenvalue action `A⁻¹(e_n) = (1 + n) e_n` on `bergmanMonomialBasis n`. -/
@[simp] theorem bergmanInvPMap_bergmanMonomialBasis (n : ℕ) :
    bergmanInvPMap ⟨bergmanMonomialBasis n, bergmanMonomialBasis_mem_bergmanInvPMap_domain n⟩ =
      ((1 + (n : ℝ)) : ℂ) • bergmanMonomialBasis n := by
  apply injective_bergmanLoewnerOperator
  rw [bergmanLoewnerOperator_bergmanInvPMap, map_smul,
    bergmanLoewnerOperator_bergmanMonomialBasis, smul_smul,
    mul_inv_cancel₀ (one_add_nat_ne_zero n), one_smul]

/-- Every unnormalized monomial `bergmanRawMonomial n` belongs to `bergmanInvPMap.domain`. -/
theorem bergmanRawMonomial_mem_bergmanInvPMap_domain (n : ℕ) :
    bergmanRawMonomial n ∈ bergmanInvPMap.domain :=
  bergmanInvPMap.domain.smul_mem _ (bergmanMonomialBasis_mem_bergmanInvPMap_domain n)

/-- Eigenvalue action `A⁻¹(z^n) = (1 + n) z^n` on `bergmanRawMonomial n`. -/
@[simp] theorem bergmanInvPMap_bergmanRawMonomial (n : ℕ) :
    bergmanInvPMap ⟨bergmanRawMonomial n, bergmanRawMonomial_mem_bergmanInvPMap_domain n⟩ =
      ((1 + (n : ℝ)) : ℂ) • bergmanRawMonomial n := by
  apply injective_bergmanLoewnerOperator
  rw [bergmanLoewnerOperator_bergmanInvPMap, map_smul,
    bergmanLoewnerOperator_bergmanRawMonomial, smul_smul,
    mul_inv_cancel₀ (one_add_nat_ne_zero n), one_smul]

/-- `bergmanInvPMap` is densely defined (`bergmanInvPMap.domain.topologicalClosure = ⊤`). -/
theorem dense_bergmanInvPMap_domain : bergmanInvPMap.domain.topologicalClosure = ⊤ := by
  have hsub : Submodule.span ℂ (Set.range bergmanMonomialBasis) ≤ bergmanInvPMap.domain :=
    Submodule.span_le.mpr fun _ ⟨n, hn⟩ ↦ hn ▸ bergmanMonomialBasis_mem_bergmanInvPMap_domain n
  exact top_unique (bergmanMonomialBasis.dense_span.symm ▸ Submodule.topologicalClosure_mono hsub)

/-- Canonical analytic power-series extension `w ↦ ∑' n, (⟪e_n, f⟫ √(n + 1)) w^n` of an element
`f` of the Bergman RKHS to `ℂ` (holomorphic on `Metric.ball (0 : ℂ) 1`). -/
def bergmanAnalyticExtension
    (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) (w : ℂ) : ℂ :=
  ∑' n : ℕ, (⟪bergmanMonomialBasis n, f⟫_ℂ * (Real.sqrt (n + 1) : ℂ)) * w ^ n

/-- Definitional unfolding of `bergmanAnalyticExtension`. -/
theorem bergmanAnalyticExtension_def (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel)
    (w : ℂ) : bergmanAnalyticExtension f w =
      ∑' n : ℕ, (⟪bergmanMonomialBasis n, f⟫_ℂ * (Real.sqrt (n + 1) : ℂ)) * w ^ n := by rfl

private lemma summable_bergmanAnalyticExtension_norm (f : BergmanH) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖⟪bergmanMonomialBasis n, f⟫_ℂ * (Real.sqrt (n + 1) : ℂ)‖ * r ^ n := by
  have hgeom : Summable fun n : ℕ ↦ ‖f‖ * (((n + 1 : ℕ) : ℝ) * r ^ n) :=
    (((hasSum_choose_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])).summable).congr
      fun n ↦ by rw [Nat.choose_one_right]).mul_left ‖f‖
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  have hc : ‖⟪bergmanMonomialBasis n, f⟫_ℂ‖ ≤ ‖f‖ := by
    rw [← bergmanMonomialBasis.repr_apply_apply]
    exact (lp.norm_apply_le_norm (by norm_num) (bergmanMonomialBasis.repr f) n).trans_eq
      (bergmanMonomialBasis.repr.norm_map f)
  have hsqrt : Real.sqrt (n + 1) ≤ (n + 1 : ℕ) :=
    (Real.sqrt_le_sqrt (by
      have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      push_cast; nlinarith : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by positivity))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖⟪bergmanMonomialBasis n, f⟫_ℂ‖ * Real.sqrt (n + 1) * r ^ n
      ≤ ‖f‖ * (n + 1 : ℕ) * r ^ n := by gcongr
    _ = ‖f‖ * (((n + 1 : ℕ) : ℝ) * r ^ n) := by ring

/-- `bergmanAnalyticExtension f` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_bergmanAnalyticExtension
    (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) :
    AnalyticOnNhd ℂ (bergmanAnalyticExtension f) (Metric.ball (0 : ℂ) 1) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ
    (fun n : ℕ ↦ ⟪bergmanMonomialBasis n, f⟫_ℂ * (Real.sqrt (n + 1) : ℂ))
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    by_contra! hlt
    have htop : p.radius ≠ ⊤ := ne_top_of_lt hlt
    have hr_lt : p.radius.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr hlt
    let r : ℝ≥0 := ⟨(p.radius.toReal + 1) / 2, by positivity⟩
    have hr1 : (r : ℝ) < 1 := by change (p.radius.toReal + 1) / 2 < 1; linarith
    have hle_r : (r : ℝ≥0∞) ≤ p.radius :=
      p.le_radius_of_summable_norm ((summable_bergmanAnalyticExtension_norm f r.coe_nonneg
        hr1).congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_norm])
    have hr_ge : (r : ℝ) ≤ p.radius.toReal :=
      (ENNReal.toReal_le_toReal ENNReal.coe_ne_top htop).mpr hle_r
    change (p.radius.toReal + 1) / 2 ≤ p.radius.toReal at hr_ge; linarith
  have hfp : HasFPowerSeriesOnBall (bergmanAnalyticExtension f) p 0 1 := by
    have h := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
    have hsum : p.sum = bergmanAnalyticExtension f := funext fun w ↦
      tsum_congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rwa [hsum] at h
  intro w hw; exact hfp.analyticAt_of_mem (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hw)

/-- `bergmanAnalyticExtension f` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_bergmanAnalyticExtension
    (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) :
    DifferentiableOn ℂ (bergmanAnalyticExtension f) (Metric.ball (0 : ℂ) 1) :=
  (analyticOnNhd_bergmanAnalyticExtension f).differentiableOn

/-- `bergmanAnalyticExtension f` agrees with `f` at every point of `unitDisk`. -/
@[simp, grind =] theorem bergmanAnalyticExtension_coe
    (f : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel) (z : unitDisk) :
    bergmanAnalyticExtension f (z : ℂ) = f z := by
  have hf_sum : HasSum (fun n : ℕ ↦ ⟪bergmanMonomialBasis n, f⟫_ℂ • bergmanMonomialBasis n) f := by
    simpa only [bergmanMonomialBasis.repr_apply_apply] using bergmanMonomialBasis.hasSum_repr f
  have hev := (RKHS.eval BergmanH z).hasSum hf_sum
  refine ((hev.congr_fun fun n ↦ ?_).tsum_eq).trans (RKHS.eval_apply _ _)
  rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, bergmanMonomialBasis_apply,
    mul_assoc]

/-- **Differential formula `A⁻¹ = 1 + z d/dz`**: `(bergmanInvPMap f) z = F z + z * deriv F z`
for `F = bergmanAnalyticExtension f.1`. -/
theorem bergmanInvPMap_apply_eq_one_add_z_deriv (f : bergmanInvPMap.domain) (z : unitDisk) :
    (bergmanInvPMap f) z = bergmanAnalyticExtension f.1 (z : ℂ) +
      (z : ℂ) * deriv (bergmanAnalyticExtension f.1) (z : ℂ) := by
  let c : ℕ → ℂ := fun n ↦ ⟪bergmanMonomialBasis n, f.1⟫_ℂ * (Real.sqrt (n + 1) : ℂ)
  let r : ℝ := (‖(z : ℂ)‖ + 1) / 2
  have hz_lt : ‖(z : ℂ)‖ < 1 := norm_coe_unitDisk_lt_one z
  have hr_pos : 0 < r := by positivity
  have hz_r : ‖(z : ℂ)‖ < r := by dsimp [r]; linarith
  have hr_one : r < 1 := by dsimp [r]; linarith
  let g : ℕ → ℂ → ℂ := fun n w ↦ c n * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n w ↦ c n * ((n : ℂ) * w ^ (n - 1))
  let u : ℕ → ℝ := fun n ↦ ‖c n‖ * ((n : ℝ) * r ^ (n - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hinv_sum := (summable_nat_add_iff 1).mpr
      (summable_bergmanAnalyticExtension_norm (bergmanInvPMap f) hr_pos.le hr_one)
    have hr_bound : Summable fun k : ℕ ↦
        ‖⟪bergmanMonomialBasis (k + 1), bergmanInvPMap f⟫_ℂ *
          (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ)‖ * r ^ k :=
      (hinv_sum.mul_left r⁻¹).congr fun k ↦ by
        calc r⁻¹ * (‖⟪bergmanMonomialBasis (k + 1), bergmanInvPMap f⟫_ℂ *
                (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ)‖ * r ^ (k + 1))
            = (r⁻¹ * r) * (‖⟪bergmanMonomialBasis (k + 1), bergmanInvPMap f⟫_ℂ *
                (Real.sqrt ((k + 1 : ℕ) + 1) : ℂ)‖ * r ^ k) := by rw [pow_succ']; ring
          _ = _ := by rw [inv_mul_cancel₀ hr_pos.ne', one_mul]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hr_bound
    have hcoeff_le : ((k + 1 : ℕ) : ℝ) * ‖⟪bergmanMonomialBasis (k + 1), f.1⟫_ℂ‖ ≤
        ‖⟪bergmanMonomialBasis (k + 1), bergmanInvPMap f⟫_ℂ‖ := by
      have hn_norm : ‖((1 + ((k + 1 : ℕ) : ℝ)) : ℂ)‖ = 1 + ((k + 1 : ℕ) : ℝ) := by
        rw [show ((1 + ((k + 1 : ℕ) : ℝ)) : ℂ) = Complex.ofReal (1 + ((k + 1 : ℕ) : ℝ)) by
          push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [inner_bergmanMonomialBasis_bergmanInvPMap, norm_mul, hn_norm]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    dsimp only [u, c]
    rw [Nat.add_sub_cancel, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖⟪bergmanMonomialBasis (k + 1), f.1⟫_ℂ‖ * Real.sqrt ((k + 1 : ℕ) + 1) *
          (((k + 1 : ℕ) : ℝ) * r ^ k)
        = (((k + 1 : ℕ) * ‖⟪bergmanMonomialBasis (k + 1), f.1⟫_ℂ‖) *
            Real.sqrt ((k + 1 : ℕ) + 1)) * r ^ k := by ring
      _ ≤ _ := by gcongr
  have hderiv : HasDerivAt (bergmanAnalyticExtension f.1) (∑' n : ℕ, g' n (z : ℂ)) (z : ℂ) := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball 0 r) (y₀ := 0) hu Metric.isOpen_ball
      (convex_ball 0 r).isPreconnected (fun n w _ ↦ (hasDerivAt_pow n w).const_mul (c n))
      (fun n w hw ↦ ?_) (Metric.mem_ball_self hr_pos) ?_ (by simpa using hz_r)
    · have hw_le : ‖w‖ ≤ r := le_of_lt (by simpa using hw)
      dsimp only [g', u]; rw [norm_mul (c n), norm_mul (n : ℂ), Complex.norm_natCast, norm_pow]
      gcongr
    · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        change c n * (0 : ℂ) ^ n = 0; rw [zero_pow (Finset.notMem_singleton.mp hn), mul_zero]
  have hs1 : Summable fun n : ℕ ↦ g n (z : ℂ) :=
    ((summable_bergmanAnalyticExtension_norm f.1 (norm_nonneg _) hz_lt).congr fun n ↦ by
      rw [← norm_pow, ← norm_mul]).of_norm
  have hs2 : Summable fun n : ℕ ↦ g' n (z : ℂ) :=
    Summable.of_norm_bounded hu fun n ↦ by
      have hzr : ‖(z : ℂ)‖ ≤ r := hz_r.le
      dsimp only [g', u]; rw [norm_mul (c n), norm_mul (n : ℂ), Complex.norm_natCast, norm_pow]
      gcongr
  have hinv_eval : (bergmanInvPMap f) z =
      ∑' n : ℕ, (((1 + (n : ℝ)) : ℂ) * c n) * (z : ℂ) ^ n := by
    rw [← bergmanAnalyticExtension_coe (bergmanInvPMap f) z, bergmanAnalyticExtension_def]
    exact tsum_congr fun n ↦ by rw [inner_bergmanMonomialBasis_bergmanInvPMap]; dsimp only [c]; ring
  rw [hinv_eval, hderiv.deriv, bergmanAnalyticExtension_def, ← tsum_mul_left,
    ← hs1.tsum_add (hs2.mul_left (z : ℂ))]
  refine tsum_congr fun n ↦ ?_
  rcases n with _ | k
  · simp [g, g', c]
  · dsimp only [g, g', c]
    rw [Nat.add_sub_cancel, show (z : ℂ) ^ (k + 1) = (z : ℂ) * (z : ℂ) ^ k from pow_succ' _ _]
    push_cast; ring

/-- Existential analytic-extension formulation of `(A⁻¹ f)(z) = F(z) + z F'(z)` on `unitDisk`. -/
theorem exists_analyticOnNhd_bergmanInvPMap_eq_one_add_z_deriv (f : bergmanInvPMap.domain) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) ∧ (∀ w : unitDisk, F (w : ℂ) = f.1 w) ∧
      ∀ z : unitDisk, (bergmanInvPMap f) z = F (z : ℂ) + (z : ℂ) * deriv F (z : ℂ) :=
  ⟨bergmanAnalyticExtension f.1, analyticOnNhd_bergmanAnalyticExtension f.1,
    bergmanAnalyticExtension_coe f.1, bergmanInvPMap_apply_eq_one_add_z_deriv f⟩

/-- Quadratic form of `bergmanInvPMap` equals `‖szegoToBergmanInclusion† (bergmanInvPMap f)‖²`. -/
theorem inner_bergmanInvPMap_eq_norm_adjoint_sq (f : bergmanInvPMap.domain) :
    ⟪f.1, bergmanInvPMap f⟫_ℂ =
      Complex.ofReal (‖szegoToBergmanInclusion.adjoint (bergmanInvPMap f)‖ ^ 2) := by
  conv_lhs =>
    rw [← bergmanLoewnerOperator_bergmanInvPMap f, bergmanLoewnerOperator_eq_comp_adjoint,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ 2).symm

/-- Imaginary part of `⟪f, A⁻¹ f⟫` vanishes (`bergmanInvPMap` has real quadratic form). -/
theorem im_inner_bergmanInvPMap_eq_zero (f : bergmanInvPMap.domain) :
    (⟪f.1, bergmanInvPMap f⟫_ℂ).im = 0 := by
  rw [inner_bergmanInvPMap_eq_norm_adjoint_sq, Complex.ofReal_im]

/-- Coercivity lower bound `A⁻¹ ≥ 1`: `‖f‖² ≤ re ⟪f, A⁻¹ f⟫` for `f : bergmanInvPMap.domain`. -/
theorem norm_sq_le_re_inner_bergmanInvPMap (f : bergmanInvPMap.domain) :
    ‖f.1‖ ^ 2 ≤ (⟪f.1, bergmanInvPMap f⟫_ℂ).re := by
  rw [inner_bergmanInvPMap_eq_norm_adjoint_sq, Complex.ofReal_re]
  have hle : ‖f.1‖ ≤ ‖szegoToBergmanInclusion.adjoint (bergmanInvPMap f)‖ := by
    conv_lhs => rw [← bergmanLoewnerOperator_bergmanInvPMap f,
      bergmanLoewnerOperator_eq_comp_adjoint, ContinuousLinearMap.comp_apply]
    exact norm_aronszajnInclusion_apply_le isPosDefKernel_szegoKernel
      isPosDefKernel_bergmanKernel szegoKernel_le_bergmanKernel _
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- `ComplexOrder` form of `A⁻¹ ≥ 1`: `Complex.ofReal (‖f‖²) ≤ ⟪f, A⁻¹ f⟫`. -/
theorem norm_sq_le_inner_bergmanInvPMap (f : bergmanInvPMap.domain) :
    Complex.ofReal (‖f.1‖ ^ 2) ≤ ⟪f.1, bergmanInvPMap f⟫_ℂ :=
  Complex.le_def.mpr ⟨by rw [Complex.ofReal_re]; exact norm_sq_le_re_inner_bergmanInvPMap f,
    by rw [Complex.ofReal_im, im_inner_bergmanInvPMap_eq_zero]⟩

/-- `bergmanInvPMap` is an unbounded self-adjoint operator (`bergmanInvPMap† = bergmanInvPMap`). -/
theorem isSelfAdjoint_bergmanInvPMap : IsSelfAdjoint bergmanInvPMap := by
  have hdense : Dense (bergmanInvPMap.domain : Set BergmanH) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact dense_bergmanInvPMap_domain
  have hsymm : bergmanInvPMap.IsFormalAdjoint bergmanInvPMap := fun x y ↦ by
    conv_rhs => rw [← bergmanLoewnerOperator_bergmanInvPMap x]
    conv_lhs => rw [← bergmanLoewnerOperator_bergmanInvPMap y]
    exact ((isPositive_loewnerOperator isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
      szegoKernel_le_bergmanKernel).inner_left_eq_inner_right (bergmanInvPMap x)
      (bergmanInvPMap y)).symm
  have hle := hsymm.le_adjoint hdense
  rw [LinearPMap.isSelfAdjoint_def]
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun u hy' ↦ ?_)).symm
  let x₀ := bergmanInvPMap.adjoint ⟨u, hy'⟩
  rw [bergmanInvPMap_domain_eq_range]
  refine ⟨x₀, ext_inner_right ℂ fun g ↦ ?_⟩
  change ⟪bergmanLoewnerOperator x₀, g⟫_ℂ = ⟪u, g⟫_ℂ
  rw [(isPositive_loewnerOperator isPosDefKernel_szegoKernel isPosDefKernel_bergmanKernel
    szegoKernel_le_bergmanKernel).inner_left_eq_inner_right]
  simpa only [bergmanInvPMap_bergmanLoewnerOperator] using
    LinearPMap.adjoint_isFormalAdjoint hdense ⟨u, hy'⟩
      ⟨bergmanLoewnerOperator g, bergmanLoewnerOperator_mem_bergmanInvPMap_domain g⟩

/-- `bergmanInvPMap` is unbounded: for every `C : ℝ`, there exists `f : bergmanInvPMap.domain`
with `C * ‖f.1‖ < ‖bergmanInvPMap f‖`. -/
theorem forall_exists_lt_norm_bergmanInvPMap (C : ℝ) :
    ∃ f : bergmanInvPMap.domain, C * ‖f.1‖ < ‖bergmanInvPMap f‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨⟨bergmanMonomialBasis n, bergmanMonomialBasis_mem_bergmanInvPMap_domain n⟩, ?_⟩
  have hn_norm : ‖((1 + (n : ℝ)) : ℂ)‖ = 1 + (n : ℝ) := by
    rw [show ((1 + (n : ℝ)) : ℂ) = Complex.ofReal (1 + (n : ℝ)) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [bergmanInvPMap_bergmanMonomialBasis, norm_smul, bergmanMonomialBasis.orthonormal.1 n,
    mul_one, mul_one, hn_norm]; linarith

end SzegoBergmanExample

/-! ### 4. Feature-space Loewner operator theorem -/

section FeatureLoewnerTheorem

/-- **Feature-space Loewner operator theorem**: for feature maps `φ : X → KSpace` and
`ψ : X → LSpace` into complete complex Hilbert spaces realizing `K` and `L`, `K ≤ L` iff there
exists `B : LSpace →L[ℂ] LSpace` with `B.IsPositive`, `B ≤ 1`, and
`K x y = ⟪B.posSqrt (ψ x), B.posSqrt (ψ y)⟫_ℂ` for all `x, y : X`. -/
theorem kernelLoewnerLe_iff_exists_posSqrt_feature {X KSpace LSpace : Type*}
    [NormedAddCommGroup KSpace] [InnerProductSpace ℂ KSpace] [CompleteSpace KSpace]
    [NormedAddCommGroup LSpace] [InnerProductSpace ℂ LSpace] [CompleteSpace LSpace]
    {K L : X → X → ℂ} {φ : X → KSpace} {ψ : X → LSpace}
    (hφ : IsFeatureMap K φ) (hψ : IsFeatureMap L ψ) :
    KernelLoewnerLe K L ↔
      ∃ B : LSpace →L[ℂ] LSpace,
        B.IsPositive ∧ B ≤ 1 ∧ ∀ x y : X, K x y = ⟪B.posSqrt (ψ x), B.posSqrt (ψ y)⟫_ℂ := by
  constructor
  · intro hle
    let M₀ : Submodule ℂ LSpace := Submodule.span ℂ (Set.range ψ)
    let S : Submodule ℂ LSpace := M₀.topologicalClosure
    have : CompleteSpace S := (Submodule.isClosed_topologicalClosure M₀).completeSpace_coe
    let ψ₀ : X → S := fun x ↦
      ⟨ψ x, Submodule.le_topologicalClosure M₀ (Submodule.subset_span ⟨x, rfl⟩)⟩
    let E_ψ : (X →₀ ℂ) →ₗ[ℂ] S := Finsupp.linearCombination ℂ ψ₀
    let E_φ : (X →₀ ℂ) →ₗ[ℂ] KSpace := Finsupp.linearCombination ℂ φ
    have hcoe_Eψ : ∀ c : X →₀ ℂ, (E_ψ c : LSpace) = Finsupp.linearCombination ℂ ψ c := fun c ↦ by
      simp [E_ψ, ψ₀, Finsupp.linearCombination_apply, Finsupp.sum]
    have hdense : DenseRange E_ψ := fun u ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨v, hv, hvu⟩ := Metric.mem_closure_iff.mp (u.2 : (u : LSpace) ∈ closure _) ε hε
      change v ∈ Submodule.span ℂ (Set.range ψ) at hv
      rw [← Finsupp.range_linearCombination] at hv
      obtain ⟨c, rfl⟩ := hv
      exact ⟨E_ψ c, ⟨c, rfl⟩, by rwa [Subtype.dist_eq, hcoe_Eψ c]⟩
    have hbound : ∀ c : X →₀ ℂ, ‖E_φ c‖ ≤ 1 * ‖E_ψ c‖ := fun c ↦
      norm_le_of_finset_kernel_le (kernelLoewnerLe_iff.mp hle) c.support c
        (norm_nonneg _) (norm_nonneg _)
        (by simpa only [E_φ, Finsupp.linearCombination_apply, Finsupp.sum] using
          hφ.norm_sum_smul_sq c.support c (fun a ↦ a))
        (by
          rw [show ‖E_ψ c‖ = ‖(E_ψ c : LSpace)‖ from rfl, hcoe_Eψ c]
          simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
            hψ.norm_sum_smul_sq c.support c (fun a ↦ a))
    let T₀ : S →L[ℂ] KSpace := E_φ.extendOfNorm E_ψ
    have hT₀_norm : ‖T₀‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hbound
    have hT₀_ψ : ∀ x : X, T₀ (ψ₀ x) = φ x := fun x ↦ by
      simpa [T₀, E_φ, E_ψ] using
        LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ (Finsupp.single x 1)
    let T : LSpace →L[ℂ] KSpace := T₀ ∘L S.orthogonalProjectionOnto
    have hT_norm_apply : ∀ v : LSpace, ‖T v‖ ≤ ‖v‖ := fun v ↦
      (T₀.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hT₀_norm (norm_nonneg _)).trans
        (by rw [one_mul]; exact S.norm_starProjection_apply_le v))
    have hT_ψ : ∀ x : X, T (ψ x) = φ x := fun x ↦ by
      have horth : S.orthogonalProjectionOnto (ψ x) = ψ₀ x :=
        Subtype.ext (S.starProjection_eq_self_iff.mpr (ψ₀ x).2)
      rw [ContinuousLinearMap.comp_apply, horth, hT₀_ψ x]
    let B : LSpace →L[ℂ] LSpace := T.adjoint ∘L T
    have hB_pos : B.IsPositive := ContinuousLinearMap.isPositive_adjoint_comp_self T
    refine ⟨B, hB_pos, adjoint_comp_le_one_of_norm_apply_le hT_norm_apply, fun x y ↦ ?_⟩
    rw [(ContinuousLinearMap.isPositive_posSqrt B).inner_left_eq_inner_right,
      ContinuousLinearMap.posSqrt_posSqrt_apply
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB_pos),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hT_ψ x, hT_ψ y,
      isFeatureMap_iff.mp hφ x y]
  · rintro ⟨B, hB_pos, hB_le, hB_ker⟩
    rw [kernelLoewnerLe_iff, isPosDefKernel_iff_forall_fin_sum_nonneg]
    intro n x c
    let u : LSpace := ∑ i : Fin n, c i • ψ (x i)
    have hB_feat : IsFeatureMap K (fun a ↦ B.posSqrt (ψ a)) := isFeatureMap_iff.mpr hB_ker
    have hsq_le : ‖B.posSqrt u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [ContinuousLinearMap.norm_posSqrt_apply_sq
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB_pos)]
      have hsub := (ContinuousLinearMap.le_def.mp hB_le).re_inner_nonneg_left u
      simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
        inner_self_eq_norm_sq] at hsub
      linarith
    exact fin_sum_sub_nonneg_of_sq_le x c hsq_le
      (by rw [map_sum]; simp_rw [map_smul]; exact hB_feat.norm_sum_smul_sq Finset.univ c x)
      (hψ.norm_sum_smul_sq Finset.univ c x)

/-- Feature-space Loewner theorem recording both `K(x, y) = ⟪φ x, φ y⟫` and
`⟪φ x, φ y⟫ = ⟪B^{1/2} ψ x, B^{1/2} ψ y⟫`. -/
theorem kernelLoewnerLe_iff_exists_posSqrt_feature_inner {X KSpace LSpace : Type*}
    [NormedAddCommGroup KSpace] [InnerProductSpace ℂ KSpace] [CompleteSpace KSpace]
    [NormedAddCommGroup LSpace] [InnerProductSpace ℂ LSpace] [CompleteSpace LSpace]
    {K L : X → X → ℂ} {φ : X → KSpace} {ψ : X → LSpace}
    (hφ : IsFeatureMap K φ) (hψ : IsFeatureMap L ψ) :
    KernelLoewnerLe K L ↔
      ∃ B : LSpace →L[ℂ] LSpace, B.IsPositive ∧ B ≤ 1 ∧
        ∀ x y : X, K x y = ⟪φ x, φ y⟫_ℂ ∧ ⟪φ x, φ y⟫_ℂ = ⟪B.posSqrt (ψ x), B.posSqrt (ψ y)⟫_ℂ := by
  rw [kernelLoewnerLe_iff_exists_posSqrt_feature hφ hψ]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x y ↦
      ⟨fun h ↦ ⟨isFeatureMap_iff.mp hφ x y, (isFeatureMap_iff.mp hφ x y).symm.trans h⟩,
        fun ⟨h1, h2⟩ ↦ h1.trans h2⟩

end FeatureLoewnerTheorem

/-! ### 5. Contractive multipliers and the unit ball of `H^\infty(\mathbb{D})` -/

section Multipliers

/-- Closed unit-ball predicate `(H^\infty)_1` on `unitDisk`: holomorphic on `Metric.ball (0 : ℂ) 1`
and uniformly bounded by `1`. -/
def IsUnitBallHInf (φ : unitDisk → ℂ) : Prop :=
  DifferentiableOn ℂ (Function.extend Subtype.val φ 0) (Metric.ball (0 : ℂ) 1) ∧
    ∀ z : unitDisk, ‖φ z‖ ≤ 1

/-- Definitional unfolding of `IsUnitBallHInf`. -/
theorem isUnitBallHInf_def (φ : unitDisk → ℂ) : IsUnitBallHInf φ =
    (DifferentiableOn ℂ (Function.extend Subtype.val φ 0) (Metric.ball (0 : ℂ) 1) ∧
      ∀ z : unitDisk, ‖φ z‖ ≤ 1) := by rfl

/-- Unfolding equivalence for `IsUnitBallHInf`. -/
@[simp, grind =] theorem isUnitBallHInf_iff {φ : unitDisk → ℂ} :
    IsUnitBallHInf φ ↔
      DifferentiableOn ℂ (Function.extend Subtype.val φ 0) (Metric.ball (0 : ℂ) 1) ∧
        ∀ z : unitDisk, ‖φ z‖ ≤ 1 := by rfl

/-- Ambient-extension characterization of `IsUnitBallHInf`. -/
theorem isUnitBallHInf_iff_exists_differentiableOn {φ : unitDisk → ℂ} :
    IsUnitBallHInf φ ↔
      (∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
        ∀ z : unitDisk, F (z : ℂ) = φ z) ∧ ∀ z : unitDisk, ‖φ z‖ ≤ 1 := by
  rw [isUnitBallHInf_iff]
  refine and_congr_left fun _ ↦ ⟨fun hd ↦ ⟨Function.extend Subtype.val φ 0, hd,
    fun z ↦ Subtype.val_injective.extend_apply φ 0 z⟩, fun ⟨F, hF, hFz⟩ ↦
      hF.congr fun w hw ↦ ?_⟩
  let z : unitDisk := ⟨w, mem_unitDisk_iff.mpr (by simpa using hw)⟩
  change Function.extend Subtype.val φ 0 (z : ℂ) = F (z : ℂ)
  rw [Subtype.val_injective.extend_apply φ 0 z, hFz z]

/-- Closed unit ball `(H^\infty)_1 = {φ : unitDisk → ℂ | IsUnitBallHInf φ}`. -/
def UnitBallHInf : Set (unitDisk → ℂ) := {φ | IsUnitBallHInf φ}

/-- Definitional unfolding of `UnitBallHInf`. -/
theorem unitBallHInf_def : UnitBallHInf = {φ | IsUnitBallHInf φ} := by rfl

/-- Membership in `UnitBallHInf` is equivalent to `IsUnitBallHInf`. -/
@[simp, grind =] theorem mem_unitBallHInf_iff {φ : unitDisk → ℂ} :
    φ ∈ UnitBallHInf ↔ IsUnitBallHInf φ := by rfl

/-- Multiplier complement kernel `K^*(z, w) = (1 - \overline{φ(w)} φ(z)) K(z, w)`. -/
def multiplierComplementKernel {X : Type*} (φ : X → ℂ) (K : X → X → ℂ) (z w : X) : ℂ :=
  (1 - conj (φ w) * φ z) * K z w

/-- Definitional unfolding of `multiplierComplementKernel`. -/
theorem multiplierComplementKernel_def {X : Type*} (φ : X → ℂ) (K : X → X → ℂ) (z w : X) :
    multiplierComplementKernel φ K z w = (1 - conj (φ w) * φ z) * K z w := by rfl

/-- Evaluation formula for `multiplierComplementKernel`. -/
@[simp, grind =] theorem multiplierComplementKernel_apply {X : Type*} (φ : X → ℂ) (K : X → X → ℂ)
    (z w : X) : multiplierComplementKernel φ K z w = (1 - conj (φ w) * φ z) * K z w := by rfl

/-- Positivity of `multiplierComplementKernel φ K` is equivalent to the Loewner bound
`(\overline{φ(w)} φ(z)) K(z, w) ≤ K(z, w)`. -/
theorem isPosDefKernel_multiplierComplementKernel_iff_kernelLoewnerLe {X : Type*} (φ : X → ℂ)
    (K : X → X → ℂ) :
    IsPosDefKernel (multiplierComplementKernel φ K) ↔
      KernelLoewnerLe (fun z w ↦ conj (φ w) * φ z * K z w) K := by
  rw [kernelLoewnerLe_iff]
  exact iff_of_eq (congrArg IsPosDefKernel (funext fun z ↦ funext fun w ↦ by
    rw [multiplierComplementKernel_apply, Pi.sub_apply, Pi.sub_apply]; ring))

section GeneralScalarRKHS

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H X ℂ]

private lemma denseRange_linearCombination_scalarKerFun :
    DenseRange (Finsupp.linearCombination ℂ (scalarKerFun H)) := by
  change Dense ((Finsupp.linearCombination ℂ (scalarKerFun H)).range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Finsupp.range_linearCombination]
  exact dense_span_scalarKerFun H

/-- **Bounded operator multiplier characterization**: `multiplierComplementKernel φ
(scalarKernel H)` is positive definite iff multiplication by `φ` defines a unique contractive
`M : H →L[ℂ] H`. -/
theorem isPosDefKernel_multiplierComplementKernel_iff_existsUnique_clm (φ : X → ℂ) :
    IsPosDefKernel (multiplierComplementKernel φ (scalarKernel H)) ↔
      ∃! M : H →L[ℂ] H, ‖M‖ ≤ 1 ∧ ∀ (h : H) (z : X), M h z = φ z * h z := by
  rw [isPosDefKernel_multiplierComplementKernel_iff_kernelLoewnerLe, kernelLoewnerLe_iff]
  constructor
  · intro hpsd
    let E : (X →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (scalarKerFun H)
    let S₀ : (X →₀ ℂ) →ₗ[ℂ] H :=
      Finsupp.linearCombination ℂ (fun z : X ↦ conj (φ z) • scalarKerFun H z)
    have hdense : DenseRange E := denseRange_linearCombination_scalarKerFun
    have hbound : ∀ c : X →₀ ℂ, ‖S₀ c‖ ≤ 1 * ‖E c‖ := fun c ↦
      norm_le_of_finset_kernel_le hpsd c.support c (norm_nonneg _) (norm_nonneg _)
        (by
          have hsum_eq : S₀ c = ∑ z ∈ c.support, (c z * conj (φ z)) • scalarKerFun H z := by
            simp only [S₀, Finsupp.linearCombination_apply, Finsupp.sum, smul_smul]
          rw [hsum_eq, norm_sum_smul_scalarKerFun_sq (H := H) c.support
            (fun z ↦ c z * conj (φ z)) (fun z ↦ z)]
          exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by
            simp only [map_mul, Complex.conj_conj]; ring)
        (by simpa only [E, Finsupp.linearCombination_apply, Finsupp.sum] using
          norm_sum_smul_scalarKerFun_sq (H := H) c.support c (fun z ↦ z))
    let S : H →L[ℂ] H := S₀.extendOfNorm E
    have hS_norm : ‖S‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hbound
    have hS_ker : ∀ z : X, S (scalarKerFun H z) = conj (φ z) • scalarKerFun H z := fun z ↦ by
      simpa [S, S₀, E] using LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ (Finsupp.single z 1)
    have hM_eval : ∀ (h : H) (z : X), S.adjoint h z = φ z * h z := fun h z ↦ by
      rw [← inner_scalarKerFun z (S.adjoint h), ContinuousLinearMap.adjoint_inner_right,
        hS_ker z, inner_smul_left, Complex.conj_conj, inner_scalarKerFun]
    have hM_norm : ‖S.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
    exact ⟨S.adjoint, ⟨hM_norm, hM_eval⟩, fun M' ⟨_, hM'_eval⟩ ↦ by ext h z; rw [hM'_eval, hM_eval]⟩
  · rintro ⟨M, ⟨hM_norm, hM_eval⟩, _⟩
    have hadj_ker : ∀ z : X, M.adjoint (scalarKerFun H z) = conj (φ z) • scalarKerFun H z :=
      fun z ↦ ext_inner_right ℂ fun h ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, inner_scalarKerFun, hM_eval,
          inner_smul_left, Complex.conj_conj, inner_scalarKerFun]
    have hadj_norm : ‖M.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
    rw [isPosDefKernel_iff_forall_fin_sum_nonneg]
    intro n z c
    let u : H := ∑ i : Fin n, c i • scalarKerFun H (z i)
    have hle : ‖M.adjoint u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa only [one_mul] using (M.adjoint.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hadj_norm (norm_nonneg u))
    exact fin_sum_sub_nonneg_of_sq_le z c hle
      (by
        have hMu_eq : M.adjoint u = ∑ i : Fin n, (c i * conj (φ (z i))) • scalarKerFun H (z i) := by
          simp only [u, map_sum, map_smul, hadj_ker, smul_smul]
        rw [hMu_eq, norm_sum_smul_scalarKerFun_sq (H := H) Finset.univ
          (fun i ↦ c i * conj (φ (z i))) z]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [map_mul, Complex.conj_conj]; ring)
      (norm_sum_smul_scalarKerFun_sq (H := H) Finset.univ c z)

/-- Existential CLM form of the contractive multiplier characterization on `H`. -/
theorem isPosDefKernel_multiplierComplementKernel_iff_exists_clm (φ : X → ℂ) :
    IsPosDefKernel (multiplierComplementKernel φ (scalarKernel H)) ↔
      ∃ M : H →L[ℂ] H, ‖M‖ ≤ 1 ∧ ∀ (h : H) (z : X), M h z = φ z * h z := by
  rw [isPosDefKernel_multiplierComplementKernel_iff_existsUnique_clm]
  exact ⟨fun ⟨M, hM, _⟩ ↦ ⟨M, hM⟩, fun ⟨M, hM⟩ ↦
    ⟨M, hM, fun M' hM' ↦ by ext h z; rw [hM'.2, hM.2]⟩⟩

/-- **General contractive multiplier characterization**: `multiplierComplementKernel φ
(scalarKernel H)` is positive definite iff multiplication by `φ` contracts norms on `H`. -/
theorem isPosDefKernel_multiplierComplementKernel_scalarKernel_iff (φ : X → ℂ) :
    IsPosDefKernel (multiplierComplementKernel φ (scalarKernel H)) ↔
      ∀ h : H, ∃ g : H, (∀ z, g z = φ z * h z) ∧ ‖g‖ ≤ ‖h‖ := by
  rw [isPosDefKernel_multiplierComplementKernel_iff_exists_clm]
  refine ⟨fun ⟨M, hM_norm, hM_eval⟩ h ↦ ⟨M h, hM_eval h, ?_⟩, fun hmult ↦ ?_⟩
  · simpa only [one_mul] using (M.le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg h))
  · choose m hm_eval hm_norm using hmult
    let M_lin : H →ₗ[ℂ] H :=
      { toFun := m
        map_add' := fun u v ↦ RKHS.ext fun z ↦ by
          rw [hm_eval (u + v) z, RKHS.coe_add, Pi.add_apply, RKHS.coe_add, Pi.add_apply,
            hm_eval u z, hm_eval v z, mul_add]
        map_smul' := fun r u ↦ RKHS.ext fun z ↦ by
          rw [hm_eval (r • u) z, RingHom.id_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
            RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hm_eval u z, mul_left_comm] }
    let M : H →L[ℂ] H := M_lin.mkContinuous 1 fun h ↦ by
      change ‖m h‖ ≤ 1 * ‖h‖; simpa only [one_mul] using hm_norm h
    exact ⟨M, LinearMap.mkContinuous_norm_le M_lin zero_le_one _, fun h z ↦ hm_eval h z⟩

end GeneralScalarRKHS

/-- Contractive multiplier characterization on `KernelRKHS K hK` over an arbitrary set `X`. -/
theorem isPosDefKernel_multiplierComplementKernel_kernelRKHS_iff {X : Type*} {K : X → X → ℂ}
    (hK : IsPosDefKernel K) (φ : X → ℂ) : IsPosDefKernel (multiplierComplementKernel φ K) ↔
      ∀ h : KernelRKHS K hK, ∃ g : KernelRKHS K hK, (∀ z, g z = φ z * h z) ∧ ‖g‖ ≤ ‖h‖ := by
  have heq : multiplierComplementKernel φ (scalarKernel (KernelRKHS K hK)) =
      multiplierComplementKernel φ K := by ext z w; simp [scalarKernel_kernelRKHS]
  rw [← heq]; exact isPosDefKernel_multiplierComplementKernel_scalarKernel_iff (H := _) φ

/-- **Contractive multipliers on `\mathbb{D}`**: for a positive-definite kernel `K` on `unitDisk`
and `φ : UnitBallHInf`, `(1 - \overline{φ(w)} φ(z)) K(z, w)` is positive definite iff `φ` is a
contractive multiplier on `KernelRKHS K hK`. -/
theorem isPosDefKernel_multiplierComplementKernel_unitBallHInf_iff
    {K : unitDisk → unitDisk → ℂ} (hK : IsPosDefKernel K) (φ : UnitBallHInf) :
    IsPosDefKernel (multiplierComplementKernel (φ : unitDisk → ℂ) K) ↔
      ∀ h : KernelRKHS K hK,
        ∃ g : KernelRKHS K hK, (∀ z, g z = (φ : unitDisk → ℂ) z * h z) ∧ ‖g‖ ≤ ‖h‖ :=
  isPosDefKernel_multiplierComplementKernel_kernelRKHS_iff hK (φ : unitDisk → ℂ)

/-- Bounded-operator form of the contractive multiplier characterization for `φ : UnitBallHInf`. -/
theorem isPosDefKernel_multiplierComplementKernel_unitBallHInf_iff_exists_clm
    {K : unitDisk → unitDisk → ℂ} (hK : IsPosDefKernel K) (φ : UnitBallHInf) :
    IsPosDefKernel (multiplierComplementKernel (φ : unitDisk → ℂ) K) ↔
      ∃ M : KernelRKHS K hK →L[ℂ] KernelRKHS K hK,
        ‖M‖ ≤ 1 ∧ ∀ (h : KernelRKHS K hK) (z : unitDisk), M h z = (φ : unitDisk → ℂ) z * h z := by
  have heq : multiplierComplementKernel (φ : unitDisk → ℂ) (scalarKernel (KernelRKHS K hK)) =
      multiplierComplementKernel (φ : unitDisk → ℂ) K := by ext z w; simp [scalarKernel_kernelRKHS]
  rw [← heq]
  exact isPosDefKernel_multiplierComplementKernel_iff_exists_clm
    (H := KernelRKHS K hK) (φ : unitDisk → ℂ)

/-- Necessity of `IsUnitBallHInf` on the Szegő RKHS: every contractive multiplier `φ` on
`KernelRKHS szegoKernel isPosDefKernel_szegoKernel` belongs to `(H^\infty)_1`. -/
theorem isUnitBallHInf_of_isPosDefKernel_multiplierComplementKernel_szego (φ : unitDisk → ℂ)
    (hpsd : IsPosDefKernel (multiplierComplementKernel φ szegoKernel)) : IsUnitBallHInf φ := by
  rw [isUnitBallHInf_iff_exists_differentiableOn]
  obtain ⟨g, hg_eval, _⟩ :=
    (isPosDefKernel_multiplierComplementKernel_kernelRKHS_iff isPosDefKernel_szegoKernel φ).mp
      hpsd (szegoMonomialBasis 0)
  have hg_phi : ∀ z : unitDisk, g z = φ z := fun z ↦ by
    simpa [szegoMonomialBasis_apply] using hg_eval z
  let gj := szegoToBergmanInclusion g
  refine ⟨⟨bergmanAnalyticExtension gj, differentiableOn_bergmanAnalyticExtension gj, fun z ↦ ?_⟩,
    fun z ↦ ?_⟩
  · rw [bergmanAnalyticExtension_coe, aronszajnInclusion_apply_eval, hg_phi]
  · have hdiag := hpsd.re_diag_nonneg z
    have hKzz : szegoKernel z z = Complex.ofReal ((1 - ‖(z : ℂ)‖ ^ 2)⁻¹) := by
      rw [szegoKernel_apply, Complex.conj_mul']; simp
    have hpos : 0 < (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ :=
      inv_pos.mpr (sub_pos.mpr (by nlinarith [norm_coe_unitDisk_lt_one z, norm_nonneg (z : ℂ)]))
    have hre : (multiplierComplementKernel φ szegoKernel z z).re =
        (1 - ‖φ z‖ ^ 2) * (1 - ‖(z : ℂ)‖ ^ 2)⁻¹ := by
      have h1 : (1 : ℂ) - conj (φ z) * φ z = Complex.ofReal (1 - ‖φ z‖ ^ 2) := by
        rw [Complex.conj_mul']; simp
      rw [multiplierComplementKernel_apply, hKzz, h1, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre] at hdiag
    have h1 : 0 ≤ 1 - ‖φ z‖ ^ 2 := nonneg_of_mul_nonneg_left hdiag hpos
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

/-- The coordinate function `z ↦ (z : ℂ)` on `unitDisk` belongs to `UnitBallHInf`. -/
theorem isUnitBallHInf_coe : IsUnitBallHInf (fun z : unitDisk ↦ (z : ℂ)) :=
  isUnitBallHInf_iff_exists_differentiableOn.mpr
    ⟨⟨id, differentiableOn_id, fun _ ↦ rfl⟩, fun z ↦ (norm_coe_unitDisk_lt_one z).le⟩

/-- On the Szegő kernel, the complement of `φ(z) = z` equals `constOneKernel unitDisk`. -/
theorem multiplierComplementKernel_coe_szegoKernel :
    multiplierComplementKernel (fun z : unitDisk ↦ (z : ℂ)) szegoKernel =
      constOneKernel unitDisk := by
  ext z w
  rw [multiplierComplementKernel_apply, szegoKernel_apply, constOneKernel_apply,
    mul_inv_cancel₀ (one_sub_conj_mul_ne_zero_unitDisk z w)]

/-- On the Bergman kernel, the complement of `φ(z) = z` equals `szegoKernel`. -/
theorem multiplierComplementKernel_coe_bergmanKernel :
    multiplierComplementKernel (fun z : unitDisk ↦ (z : ℂ)) bergmanKernel = szegoKernel := by
  ext z w
  have hne := one_sub_conj_mul_ne_zero_unitDisk z w
  rw [multiplierComplementKernel_apply, bergmanKernel_apply, szegoKernel_apply, sq, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Non-vacuity witness on the Szegő RKHS: `φ(z) = z` lies in `UnitBallHInf`, has positive-definite
complement kernel `constOneKernel unitDisk`, and induces a contractive multiplier operator. -/
theorem exists_contractive_multiplier_coe_szegoKernel :
    IsPosDefKernel (multiplierComplementKernel (fun z : unitDisk ↦ (z : ℂ)) szegoKernel) ∧
      ∃ M : KernelRKHS szegoKernel isPosDefKernel_szegoKernel →L[ℂ]
          KernelRKHS szegoKernel isPosDefKernel_szegoKernel,
        ‖M‖ ≤ 1 ∧ ∀ h z, M h z = (z : ℂ) * h z := by
  have hpsd :
      IsPosDefKernel (multiplierComplementKernel (fun z : unitDisk ↦ (z : ℂ)) szegoKernel) := by
    rw [multiplierComplementKernel_coe_szegoKernel]; exact isPosDefKernel_constOneKernel unitDisk
  exact ⟨hpsd, (isPosDefKernel_multiplierComplementKernel_unitBallHInf_iff_exists_clm
    isPosDefKernel_szegoKernel ⟨_, isUnitBallHInf_coe⟩).mp hpsd⟩

/-- Non-vacuity witness on the Bergman RKHS: `φ(z) = z` lies in `UnitBallHInf`, has
positive-definite complement kernel `szegoKernel`, and induces a contractive multiplier operator. -/
theorem exists_contractive_multiplier_coe_bergmanKernel :
    IsPosDefKernel (multiplierComplementKernel (fun z : unitDisk ↦ (z : ℂ)) bergmanKernel) ∧
      ∃ M : KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel →L[ℂ]
          KernelRKHS bergmanKernel isPosDefKernel_bergmanKernel,
        ‖M‖ ≤ 1 ∧ ∀ h z, M h z = (z : ℂ) * h z := by
  have hpsd :
      IsPosDefKernel (multiplierComplementKernel (fun z : unitDisk ↦ (z : ℂ)) bergmanKernel) := by
    rw [multiplierComplementKernel_coe_bergmanKernel]; exact isPosDefKernel_szegoKernel
  exact ⟨hpsd, (isPosDefKernel_multiplierComplementKernel_unitBallHInf_iff_exists_clm
    isPosDefKernel_bergmanKernel ⟨_, isUnitBallHInf_coe⟩).mp hpsd⟩

end Multipliers

end Papers.arxiv_2501_11206

end
