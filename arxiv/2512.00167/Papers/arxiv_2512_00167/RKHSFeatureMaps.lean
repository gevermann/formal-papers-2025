module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Residual-Weighted
   Decomposition of Positive Operators", arXiv:2512.00167, https://arxiv.org/abs/2512.00167v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Topology.Instances.Nat
public import Papers.arxiv_2512_00167.ExhaustionCriteria

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Iterative RKHS Kernel Feature Maps and Dimensionality Counterexamples

This module formalizes iterative feature-map decompositions for scalar reproducing kernel Hilbert
spaces (`RKHS 𝕜 H Ω 𝕜`) under standard Lean axioms (`\label{subsec:3-2}`, Example 3.12), together
with finite-dimensional and infinite-dimensional witnesses.

## Main declarations

- **General scalar RKHS feature maps**: `continuous_kerFun_one_of_continuous_kernel`,
  `topologicalClosure_span_kerFun_of_denseRange`, `rkhsNormalizedSection`,
  `rkhsNormalizedSection_def`, `norm_rkhsNormalizedSection`, `rkhsFeatureMap`, `rkhsFeatureMap_def`,
  `rkhsFeatureMap_apply`, `inner_rkhsFeatureMap_eq_kernel`, `hasSum_rkhs_kernel_residualVec`,
  `rkhs_kernel_eq_tsum_residualVec`, `rkhs_feature_decomposition_of_exhaustion`,
  `rkhs_feature_decomposition_of_weak_greedy_finiteDimensional`,
  `opNorm_residualSeq_one_eq_one_of_infiniteDimensional`,
  `not_tendsto_residualSeq_one_norm_zero_of_infiniteDimensional`.
- **Canonical RKHS witnesses**: `exists_rkhs_weak_greedy_not_norm_tendsto_and_not_sphere_dense`,
  `exists_finiteDimensional_rkhs_weak_greedy_witness`.
-/

public section

namespace Papers.arxiv_2512_00167

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace lp ComplexOrder

/-! ### 1. General scalar RKHS feature maps and operator-norm obstruction -/

section GeneralRKHS

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma one_nonneg_clm : (0 : H →L[𝕜] H) ≤ 1 :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
private lemma inner_one_left_scalar (z : 𝕜) : ⟪(1 : 𝕜), z⟫_𝕜 = z := by simp [RCLike.inner_apply]

omit [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] in
private lemma inner_one_right_scalar (z : 𝕜) : ⟪z, (1 : 𝕜)⟫_𝕜 = star z := by
  simp [RCLike.inner_apply, RCLike.star_def]

/-- If the reproducing kernel of a scalar RKHS `H` on a topological space `Ω` is jointly
continuous, then the kernel section map `ω ↦ RKHS.kerFun H ω 1` is norm-continuous. -/
theorem continuous_kerFun_one_of_continuous_kernel [TopologicalSpace Ω] [RKHS 𝕜 H Ω 𝕜]
    (hK : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2)) :
    Continuous (fun ω : Ω ↦ RKHS.kerFun H ω 1) :=
  (ContinuousLinearMap.apply 𝕜 H 1).continuous.comp
    ((RKHS.continuous_kernel_iff_continuous_kerFun H).mp hK)

/-- If the reproducing kernel of a scalar RKHS `H` on a topological space `Ω` is jointly continuous
and `x : ι → Ω` has dense range, then `{RKHS.kerFun H (x i) 1}` spans a dense subspace of `H`. -/
theorem topologicalClosure_span_kerFun_of_denseRange {ι : Type*} [TopologicalSpace Ω]
    [RKHS 𝕜 H Ω 𝕜] {x : ι → Ω}
    (hK : Continuous (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2))
    (hdense : DenseRange x) :
    (Submodule.span 𝕜 (Set.range fun i ↦ RKHS.kerFun H (x i) 1)).topologicalClosure = ⊤ := by
  refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_)
  have hzero_sample : ∀ i : ι, f (x i) = 0 := fun i ↦ by
    have hmem : RKHS.kerFun H (x i) 1 ∈
        (Submodule.span 𝕜 (Set.range fun j ↦ RKHS.kerFun H (x j) 1)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
    simpa only [RKHS.kerFun_inner, inner_one_left_scalar] using
      Submodule.inner_right_of_mem_orthogonal hmem hf
  have hfun_eq : (f : Ω → 𝕜) = fun _ ↦ 0 :=
    hdense.equalizer (RKHS.continuous_of_continuous_kernel hK f) continuous_const
      (funext hzero_sample)
  exact RKHS.ext fun ω ↦ by simp [congr_fun hfun_eq ω]

variable (H) in
/-- Normalized scalar reproducing kernel section `k_ω / ‖k_ω‖` at `ω : Ω` in an `RKHS 𝕜 H Ω 𝕜`
(evaluating to `0` when `RKHS.kerFun H ω 1 = 0`). -/
noncomputable def rkhsNormalizedSection [RKHS 𝕜 H Ω 𝕜] (ω : Ω) : H :=
  (‖RKHS.kerFun H ω 1‖⁻¹ : 𝕜) • RKHS.kerFun H ω 1

variable (H) in
/-- Definitional expansion of `rkhsNormalizedSection`. -/
theorem rkhsNormalizedSection_def [RKHS 𝕜 H Ω 𝕜] (ω : Ω) :
    rkhsNormalizedSection H ω = (‖RKHS.kerFun H ω 1‖⁻¹ : 𝕜) • RKHS.kerFun H ω 1 := by
  unfold rkhsNormalizedSection; rfl

/-- Whenever `RKHS.kerFun H ω 1 ≠ 0`, `rkhsNormalizedSection H ω` is a unit vector in `H`. -/
theorem norm_rkhsNormalizedSection [RKHS 𝕜 H Ω 𝕜] {ω : Ω} (hω : RKHS.kerFun H ω 1 ≠ 0) :
    ‖rkhsNormalizedSection H ω‖ = 1 := by
  rw [rkhsNormalizedSection_def, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hω)]

variable (H) in
/-- Iterative `ℓ²(ℕ, 𝕜)` feature map `ψ(ω) = T(k_ω)` of a scalar `RKHS 𝕜 H Ω 𝕜` induced by the
residual analysis operator at `R₀ = 1` along `u : ℕ → H`. -/
noncomputable def rkhsFeatureMap [RKHS 𝕜 H Ω 𝕜] (u : ℕ → H) (ω : Ω) : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  residualAnalysisCLM (1 : H →L[𝕜] H) u (RKHS.kerFun H ω 1)

variable (H) in
/-- Definitional expansion of `rkhsFeatureMap`. -/
theorem rkhsFeatureMap_def [RKHS 𝕜 H Ω 𝕜] (u : ℕ → H) (ω : Ω) :
    rkhsFeatureMap H u ω = residualAnalysisCLM (1 : H →L[𝕜] H) u (RKHS.kerFun H ω 1) := by
  unfold rkhsFeatureMap; rfl

/-- Coordinate evaluation of the RKHS feature map: for unit vectors `u n`, the `n`-th coordinate of
`rkhsFeatureMap H u ω` is `star (residualVec 1 u n ω)`. -/
@[simp, grind =]
theorem rkhsFeatureMap_apply [RKHS 𝕜 H Ω 𝕜] {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (ω : Ω) (n : ℕ) :
    (rkhsFeatureMap H u ω : ℕ → 𝕜) n = star (residualVec (1 : H →L[𝕜] H) u n ω) := by
  rw [rkhsFeatureMap_def, residualAnalysisCLM_apply (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu,
    RKHS.inner_kerFun, inner_one_right_scalar]

/-- Under SOT exhaustion `residualLimit 1 u = 0`, the `ℓ²` inner product of `rkhsFeatureMap`
recovers the scalar reproducing kernel: `⟪ψ(ω₁), ψ(ω₂)⟫_𝕜 = RKHS.kernel H ω₁ ω₂ 1`. -/
theorem inner_rkhsFeatureMap_eq_kernel [RKHS 𝕜 H Ω 𝕜] {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) (ω₁ ω₂ : Ω) :
    ⟪rkhsFeatureMap H u ω₁, rkhsFeatureMap H u ω₂⟫_𝕜 = RKHS.kernel H ω₁ ω₂ 1 := by
  rw [rkhsFeatureMap_def, rkhsFeatureMap_def,
    ← (residualAnalysisCLM (1 : H →L[𝕜] H) u).adjoint_inner_right,
    ← ContinuousLinearMap.comp_apply, ← residualFrameCLM_def,
    residualFrameCLM_one_eq_one hu hexh, one_apply_eq_self,
    RKHS.kerFun_inner, inner_one_left_scalar, RKHS.kerFun_apply]

/-- Under SOT exhaustion `residualLimit 1 u = 0`, the pointwise feature products
`E_n(ω₁) * star (E_n(ω₂))` sum unconditionally to `RKHS.kernel H ω₁ ω₂ 1`. -/
theorem hasSum_rkhs_kernel_residualVec [RKHS 𝕜 H Ω 𝕜] {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) (ω₁ ω₂ : Ω) :
    HasSum
      (fun n ↦ residualVec (1 : H →L[𝕜] H) u n ω₁ * star (residualVec (1 : H →L[𝕜] H) u n ω₂))
      (RKHS.kernel H ω₁ ω₂ 1) := by
  have hpol := hasSum_inner_mul_inner_residualVec (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu
    (RKHS.kerFun H ω₁ 1) (RKHS.kerFun H ω₂ 1)
  rw [hexh, sub_zero, one_apply_eq_self, RKHS.kerFun_inner,
    inner_one_left_scalar, RKHS.kerFun_apply] at hpol
  refine hpol.congr_fun fun n ↦ ?_
  rw [RKHS.kerFun_inner, inner_one_left_scalar, RKHS.inner_kerFun, inner_one_right_scalar]

/-- Pointwise `tsum` kernel expansion `K(ω₁, ω₂) = ∑' n, E_n(ω₁) * star (E_n(ω₂))` under SOT
exhaustion `residualLimit 1 u = 0`. -/
theorem rkhs_kernel_eq_tsum_residualVec [RKHS 𝕜 H Ω 𝕜] {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) (ω₁ ω₂ : Ω) :
    RKHS.kernel H ω₁ ω₂ 1 =
      ∑' n, residualVec (1 : H →L[𝕜] H) u n ω₁ * star (residualVec (1 : H →L[𝕜] H) u n ω₂) :=
  (hasSum_rkhs_kernel_residualVec hu hexh ω₁ ω₂).tsum_eq.symm

/-- General SOT-exhaustion RKHS feature decomposition: for any scalar `RKHS 𝕜 H Ω 𝕜` and any unit
sequence `u : ℕ → H` satisfying `residualLimit 1 u = 0`, `(E_n)_{n ≥ 0}` is a Parseval frame for
`H`, `rkhsFeatureMap H u` satisfies `⟪ψ(ω₁), ψ(ω₂)⟫_𝕜 = K(ω₁, ω₂)`, and
`K(ω₁, ω₂) = ∑' n, E_n(ω₁) * star (E_n(ω₂))` pointwise. -/
theorem rkhs_feature_decomposition_of_exhaustion [RKHS 𝕜 H Ω 𝕜] {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) :
    InnerProductSpace.IsParsevalFrame 𝕜 (residualVec (1 : H →L[𝕜] H) u) ∧
      (∀ ω₁ ω₂ : Ω,
        ⟪rkhsFeatureMap H u ω₁, rkhsFeatureMap H u ω₂⟫_𝕜 = RKHS.kernel H ω₁ ω₂ 1) ∧
      (∀ ω₁ ω₂ : Ω,
        HasSum
          (fun n ↦ residualVec (1 : H →L[𝕜] H) u n ω₁ * star (residualVec (1 : H →L[𝕜] H) u n ω₂))
          (RKHS.kernel H ω₁ ω₂ 1) ∧
        RKHS.kernel H ω₁ ω₂ 1 =
          ∑' n, residualVec (1 : H →L[𝕜] H) u n ω₁ * star (residualVec (1 : H →L[𝕜] H) u n ω₂)) :=
  ⟨isParsevalFrame_residualVec_of_one hu hexh,
    inner_rkhsFeatureMap_eq_kernel hu hexh,
    fun ω₁ ω₂ ↦ ⟨hasSum_rkhs_kernel_residualVec hu hexh ω₁ ω₂,
      rkhs_kernel_eq_tsum_residualVec hu hexh ω₁ ω₂⟩⟩

/-- Finite-dimensional weak-greedy RKHS feature decomposition: on a finite-dimensional scalar
`RKHS 𝕜 H Ω 𝕜`, `(1 : H →L[𝕜] H)` is trace-class, so normalized kernel sections `u_n` at sample
points `x_n` satisfying the weak-greedy bound with `c ∈ (0, 1]` yield operator-norm convergence
`R_n → 0`, `R_∞ = 0`, a Parseval frame `(E_n)_{n ≥ 0}`, and the pointwise kernel series. -/
theorem rkhs_feature_decomposition_of_weak_greedy_finiteDimensional
    [FiniteDimensional 𝕜 H] [RKHS 𝕜 H Ω 𝕜]
    {x : ℕ → Ω} {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hker : ∀ n, RKHS.kerFun H (x n) 1 ≠ 0)
    (hgreedy : ∀ n,
      c * ‖residualSeq (1 : H →L[𝕜] H) (fun k ↦ rkhsNormalizedSection H (x k)) n‖ ≤
        RCLike.re ⟪rkhsNormalizedSection H (x n),
          residualSeq (1 : H →L[𝕜] H) (fun k ↦ rkhsNormalizedSection H (x k)) n
            (rkhsNormalizedSection H (x n))⟫_𝕜) :
    let u : ℕ → H := fun n ↦ rkhsNormalizedSection H (x n)
    Tendsto (residualSeq (1 : H →L[𝕜] H) u) atTop (𝓝 0) ∧
      residualLimit (1 : H →L[𝕜] H) u = 0 ∧
      InnerProductSpace.IsParsevalFrame 𝕜 (residualVec (1 : H →L[𝕜] H) u) ∧
      (∀ ω₁ ω₂ : Ω,
        ⟪rkhsFeatureMap H u ω₁, rkhsFeatureMap H u ω₂⟫_𝕜 = RKHS.kernel H ω₁ ω₂ 1) ∧
      (∀ ω₁ ω₂ : Ω,
        HasSum
          (fun n ↦ residualVec (1 : H →L[𝕜] H) u n ω₁ * star (residualVec (1 : H →L[𝕜] H) u n ω₂))
          (RKHS.kernel H ω₁ ω₂ 1)) := by
  intro u
  have hu : ∀ n, ‖u n‖ = 1 := fun n ↦ norm_rkhsNormalizedSection (hker n)
  have htr := one_mem_traceClass_of_finiteDimensional (𝕜 := 𝕜) (H := H)
  have hnorm := tendsto_residualSeq_norm_zero_of_weak_greedy
    (one_nonneg_clm (𝕜 := 𝕜) (H := H)) htr hu hc hgreedy
  have hexh := residualLimit_eq_zero_of_weak_greedy
    (one_nonneg_clm (𝕜 := 𝕜) (H := H)) htr hu hc hgreedy
  have hdec := rkhs_feature_decomposition_of_exhaustion hu hexh
  exact ⟨hnorm, hexh, hdec.1, hdec.2.1, fun ω₁ ω₂ ↦ (hdec.2.2 ω₁ ω₂).1⟩

/-- Infinite-dimensional operator-norm obstruction at `R₀ = 1`: if `H` is not finite-dimensional
over `𝕜`, then for every unit-vector sequence `u : ℕ → H` and every step `n : ℕ`,
`‖residualSeq (1 : H →L[𝕜] H) u n‖ = 1`. -/
theorem opNorm_residualSeq_one_eq_one_of_infiniteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 H) {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1) (n : ℕ) :
    ‖residualSeq (1 : H →L[𝕜] H) u n‖ = 1 := by
  have h1_le : ‖(1 : H →L[𝕜] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hle : ‖residualSeq (1 : H →L[𝕜] H) u n‖ ≤ 1 := by
    have hanti := antitone_norm_residualSeq (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu (Nat.zero_le n)
    dsimp only at hanti
    rw [residualSeq_zero] at hanti
    exact hanti.trans h1_le
  refine le_antisymm hle ?_
  let S : Submodule 𝕜 H :=
    Submodule.span 𝕜 (residualVec (1 : H →L[𝕜] H) u '' (Finset.range n : Set ℕ))
  have hS_fd : FiniteDimensional 𝕜 S :=
    FiniteDimensional.span_of_finite 𝕜 ((Finset.finite_toSet _).image _)
  have : CompleteSpace S := S.isClosed_of_finiteDimensional.completeSpace_coe
  have hS_orth_ne : Sᗮ ≠ ⊥ := fun hbot ↦ by
    have htop : S = ⊤ := by rw [← S.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
    have htop_fd : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 H) := htop ▸ hS_fd
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := H)))
  obtain ⟨z, hz_mem, hz_ne⟩ := (Submodule.ne_bot_iff Sᗮ).mp hS_orth_ne
  let w : H := (‖z‖⁻¹ : 𝕜) • z
  have hw_mem : w ∈ Sᗮ := Submodule.smul_mem Sᗮ _ hz_mem
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  have hdiff0 : ((1 : H →L[𝕜] H) - residualSeq (1 : H →L[𝕜] H) u n) w = 0 := by
    rw [sub_residualSeq_eq_sum_rankOne (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu n, sum_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_mem : residualVec (1 : H →L[𝕜] H) u k ∈ S :=
      Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩
    rw [InnerProductSpace.rankOne_apply,
      Submodule.inner_right_of_mem_orthogonal hk_mem hw_mem, zero_smul]
  have hRn_w : residualSeq (1 : H →L[𝕜] H) u n w = w := by
    rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hdiff0; exact hdiff0.symm
  calc (1 : ℝ) = ‖w‖ := hw_norm.symm
    _ = ‖residualSeq (1 : H →L[𝕜] H) u n w‖ := by rw [hRn_w]
    _ ≤ ‖residualSeq (1 : H →L[𝕜] H) u n‖ * ‖w‖ := (residualSeq (1 : H →L[𝕜] H) u n).le_opNorm w
    _ = ‖residualSeq (1 : H →L[𝕜] H) u n‖ := by rw [hw_norm, mul_one]

/-- On an infinite-dimensional Hilbert space `H`, `residualSeq (1 : H →L[𝕜] H) u` never converges
to `0` in operator norm along any sequence of unit vectors. -/
theorem not_tendsto_residualSeq_one_norm_zero_of_infiniteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 H) {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1) :
    ¬ Tendsto (residualSeq (1 : H →L[𝕜] H) u) atTop (𝓝 0) := by
  intro hlim
  have hnorm : Tendsto (fun n ↦ ‖residualSeq (1 : H →L[𝕜] H) u n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hlim
  simp_rw [opNorm_residualSeq_one_eq_one_of_infiniteDimensional hinf hu] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end GeneralRKHS

/-! ### 2. Canonical RKHS counterexample and finite-dimensional RKHS witness -/

section L2NatRKHSCounterexample

private def L2NatRKHS : Type := ULift.{0, 0} (lp (fun _ : ℕ ↦ ℂ) 2)

private def L2NatRKHS.mk (x : lp (fun _ : ℕ ↦ ℂ) 2) : L2NatRKHS := ULift.up x

private def L2NatRKHS.ofLp (x : L2NatRKHS) : lp (fun _ : ℕ ↦ ℂ) 2 := ULift.down x

@[simp] private lemma ofLp_mk (x : lp (fun _ : ℕ ↦ ℂ) 2) : (L2NatRKHS.mk x).ofLp = x := rfl

private lemma l2NatRKHS_mk_eq {x y : lp (fun _ : ℕ ↦ ℂ) 2} (h : x = y) :
    L2NatRKHS.mk x = L2NatRKHS.mk y := congrArg L2NatRKHS.mk h

private lemma l2NatRKHS_eta (x : L2NatRKHS) : L2NatRKHS.mk x.ofLp = x := rfl

private noncomputable instance instNormedAddCommGroupL2NatRKHS : NormedAddCommGroup L2NatRKHS where
  zero := L2NatRKHS.mk 0
  add x y := L2NatRKHS.mk (x.ofLp + y.ofLp)
  neg x := L2NatRKHS.mk (-x.ofLp)
  sub x y := L2NatRKHS.mk (x.ofLp - y.ofLp)
  nsmul n x := L2NatRKHS.mk (n • x.ofLp)
  zsmul z x := L2NatRKHS.mk (z • x.ofLp)
  norm x := ‖x.ofLp‖
  dist x y := dist x.ofLp y.ofLp
  add_assoc _ _ _ := l2NatRKHS_mk_eq (add_assoc _ _ _)
  zero_add _ := l2NatRKHS_mk_eq (zero_add _)
  add_zero _ := l2NatRKHS_mk_eq (add_zero _)
  nsmul_zero _ := l2NatRKHS_mk_eq (zero_smul _ _)
  nsmul_succ n x := l2NatRKHS_mk_eq (succ_nsmul x.ofLp n)
  sub_eq_add_neg _ _ := l2NatRKHS_mk_eq (sub_eq_add_neg _ _)
  zsmul_zero' _ := l2NatRKHS_mk_eq (zero_smul _ _)
  zsmul_succ' n x := l2NatRKHS_mk_eq (SubNegMonoid.zsmul_succ' n x.ofLp)
  zsmul_neg' n x := l2NatRKHS_mk_eq (SubNegMonoid.zsmul_neg' n x.ofLp)
  neg_add_cancel _ := l2NatRKHS_mk_eq (neg_add_cancel _)
  add_comm _ _ := l2NatRKHS_mk_eq (add_comm _ _)
  dist_self x := dist_self x.ofLp
  dist_comm x y := dist_comm x.ofLp y.ofLp
  dist_triangle x y z := dist_triangle x.ofLp y.ofLp z.ofLp
  dist_eq x y := SeminormedAddGroup.dist_eq x.ofLp y.ofLp
  eq_of_dist_eq_zero {x y} h := by
    rw [← l2NatRKHS_eta x, ← l2NatRKHS_eta y]; exact l2NatRKHS_mk_eq (eq_of_dist_eq_zero h)

private noncomputable instance instInnerProductSpaceL2NatRKHS : InnerProductSpace ℂ L2NatRKHS where
  smul c x := L2NatRKHS.mk (c • x.ofLp)
  inner x y := ⟪x.ofLp, y.ofLp⟫_ℂ
  one_smul _ := l2NatRKHS_mk_eq (one_smul _ _)
  mul_smul _ _ _ := l2NatRKHS_mk_eq (mul_smul _ _ _)
  smul_zero _ := l2NatRKHS_mk_eq (smul_zero _)
  smul_add _ _ _ := l2NatRKHS_mk_eq (smul_add _ _ _)
  add_smul _ _ _ := l2NatRKHS_mk_eq (add_smul _ _ _)
  zero_smul _ := l2NatRKHS_mk_eq (zero_smul _ _)
  norm_smul_le c x := (norm_smul c x.ofLp).le
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.ofLp
  conj_inner_symm x y := inner_conj_symm x.ofLp y.ofLp
  add_left x y z := inner_add_left x.ofLp y.ofLp z.ofLp
  smul_left x y c := inner_smul_left x.ofLp y.ofLp c

private lemma l2NatRKHS_ext {x y : L2NatRKHS}
    (h : ∀ k : ℕ, (x.ofLp : ℕ → ℂ) k = (y.ofLp : ℕ → ℂ) k) : x = y := by
  rw [← l2NatRKHS_eta x, ← l2NatRKHS_eta y]; exact l2NatRKHS_mk_eq (lp.ext (funext h))

private instance instCompleteSpaceL2NatRKHS : CompleteSpace L2NatRKHS :=
  ((Isometry.of_dist_eq (f := L2NatRKHS.ofLp) fun _ _ ↦ rfl).isUniformInducing.completeSpace_congr
    fun x ↦ ⟨L2NatRKHS.mk x, rfl⟩).mpr inferInstance

private noncomputable def l2NatBasisVec (n : ℕ) : L2NatRKHS :=
  L2NatRKHS.mk (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1)

private lemma norm_l2NatBasisVec (n : ℕ) : ‖l2NatBasisVec n‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1‖ = 1; simp

private lemma inner_l2NatBasisVec_left (n : ℕ) (x : L2NatRKHS) :
    ⟪l2NatBasisVec n, x⟫_ℂ = (x.ofLp : ℕ → ℂ) n := by
  change ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, x.ofLp⟫_ℂ = (x.ofLp : ℕ → ℂ) n
  simp [lp.inner_single_left]

private noncomputable instance instRKHSL2NatRKHS : RKHS ℂ L2NatRKHS ℕ ℂ where
  coeCLM := ContinuousLinearMap.pi fun n ↦ innerSL ℂ (l2NatBasisVec n)
  coeCLM_injective := fun x y hxy ↦ l2NatRKHS_ext fun n ↦ by
    simpa only [ContinuousLinearMap.pi_apply, innerSL_apply_apply, inner_l2NatBasisVec_left]
      using congr_fun hxy n

private lemma kerFun_l2NatRKHS_one (n : ℕ) :
    RKHS.kerFun L2NatRKHS n (1 : ℂ) = l2NatBasisVec n := by
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [RKHS.kerFun_inner, inner_one_left_scalar]
  change (ContinuousLinearMap.pi (fun k ↦ innerSL ℂ (l2NatBasisVec k)) x) n = ⟪l2NatBasisVec n, x⟫_ℂ
  rw [ContinuousLinearMap.pi_apply, innerSL_apply_apply]

private lemma rkhsNormalizedSection_l2NatRKHS (n : ℕ) :
    rkhsNormalizedSection L2NatRKHS n = l2NatBasisVec n := by
  rw [rkhsNormalizedSection_def, kerFun_l2NatRKHS_one, norm_l2NatBasisVec]; simp

private lemma not_finiteDimensional_l2NatRKHS : ¬ FiniteDimensional ℂ L2NatRKHS := by
  intro _
  have horth : Orthonormal ℂ l2NatBasisVec := ⟨norm_l2NatBasisVec, fun i j hij ↦ by
    change ⟪l2NatBasisVec i, l2NatBasisVec j⟫_ℂ = 0
    rw [inner_l2NatBasisVec_left, l2NatBasisVec, ofLp_mk, lp.single_apply,
      Pi.single_eq_of_ne hij]⟩
  have : Finite ℕ := LinearIndependent.finite horth.linearIndependent
  exact not_finite ℕ

private noncomputable def tailIndicatorSeq (N : ℕ) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun k ↦ if N ≤ k then 1 else 0,
    memℓp_infty ⟨1, by rintro _ ⟨k, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩

private noncomputable def tailProjCLM (N : ℕ) : L2NatRKHS →L[ℂ] L2NatRKHS where
  toFun x := L2NatRKHS.mk (lp.diagonalCLM (p := 2) (tailIndicatorSeq N) x.ofLp)
  map_add' x y := l2NatRKHS_mk_eq (map_add _ x.ofLp y.ofLp)
  map_smul' c x := l2NatRKHS_mk_eq (map_smul _ c x.ofLp)
  cont := (Isometry.of_dist_eq (f := fun y : lp (fun _ : ℕ ↦ ℂ) 2 ↦ L2NatRKHS.mk y)
    fun _ _ ↦ rfl).continuous.comp ((lp.diagonalCLM (p := 2) (tailIndicatorSeq N)).continuous.comp
      (Isometry.of_dist_eq (f := L2NatRKHS.ofLp) fun _ _ ↦ rfl).continuous)

private lemma tailProjCLM_ofLp_apply (N : ℕ) (x : L2NatRKHS) (k : ℕ) :
    ((tailProjCLM N x).ofLp : ℕ → ℂ) k = if N ≤ k then (x.ofLp : ℕ → ℂ) k else 0 := by
  change (lp.diagonalCLM (p := 2) (tailIndicatorSeq N) x.ofLp : ℕ → ℂ) k = _
  rw [lp.diagonalCLM_apply]
  change (if N ≤ k then (1 : ℂ) else 0) * (x.ofLp : ℕ → ℂ) k = _
  split_ifs <;> simp

private lemma isStarProjection_tailProjCLM (N : ℕ) : IsStarProjection (tailProjCLM N) := by
  refine ⟨ContinuousLinearMap.ext fun x ↦ l2NatRKHS_ext fun k ↦ ?_, ?_⟩
  · change ((tailProjCLM N (tailProjCLM N x)).ofLp : ℕ → ℂ) k =
      ((tailProjCLM N x).ofLp : ℕ → ℂ) k
    rw [tailProjCLM_ofLp_apply, tailProjCLM_ofLp_apply]; split_ifs <;> rfl
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(tailProjCLM N x).ofLp, y.ofLp⟫_ℂ = ⟪x.ofLp, (tailProjCLM N y).ofLp⟫_ℂ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, tailProjCLM_ofLp_apply, tailProjCLM_ofLp_apply]
    split_ifs <;> simp

private lemma tailProjCLM_basis_self (N : ℕ) :
    tailProjCLM N (l2NatBasisVec N) = l2NatBasisVec N := by
  refine l2NatRKHS_ext fun k ↦ ?_
  rw [tailProjCLM_ofLp_apply]; simp only [l2NatBasisVec, ofLp_mk, lp.single_apply]
  split_ifs with hNk
  · rfl
  · exact (Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℂ) (by omega : k ≠ N) (1 : ℂ)).symm

private lemma residualSeq_l2NatRKHS_eq_tailProj (N : ℕ) :
    residualSeq (1 : L2NatRKHS →L[ℂ] L2NatRKHS) l2NatBasisVec N = tailProjCLM N := by
  induction N with
  | zero =>
    refine ContinuousLinearMap.ext fun x ↦ l2NatRKHS_ext fun k ↦ ?_
    rw [residualSeq_zero, one_apply_eq_self, tailProjCLM_ofLp_apply]; simp
  | succ N ih =>
    have hP := isStarProjection_tailProjCLM N
    have hposN : (0 : L2NatRKHS →L[ℂ] L2NatRKHS) ≤ tailProjCLM N :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.IsPositive.of_isStarProjection hP)
    rw [residualSeq_succ, ih, residualUpdate_eq_sub_rankOne hposN,
      ContinuousLinearMap.posSqrt_of_isStarProjection hP, tailProjCLM_basis_self N]
    refine ContinuousLinearMap.ext fun x ↦ l2NatRKHS_ext fun k ↦ ?_
    change ((tailProjCLM N x - ⟪l2NatBasisVec N, x⟫_ℂ • l2NatBasisVec N).ofLp : ℕ → ℂ) k =
      ((tailProjCLM (N + 1) x).ofLp : ℕ → ℂ) k
    have hsub : ((tailProjCLM N x - ⟪l2NatBasisVec N, x⟫_ℂ • l2NatBasisVec N).ofLp : ℕ → ℂ) k =
        ((tailProjCLM N x).ofLp : ℕ → ℂ) k -
          ⟪l2NatBasisVec N, x⟫_ℂ * ((l2NatBasisVec N).ofLp : ℕ → ℂ) k := rfl
    rw [hsub, inner_l2NatBasisVec_left, tailProjCLM_ofLp_apply, tailProjCLM_ofLp_apply]
    simp only [l2NatBasisVec, ofLp_mk, lp.single_apply]
    by_cases hkN : k = N
    · subst hkN; simp
    · rw [Pi.single_eq_of_ne hkN]; simp [(by omega : N ≤ k ↔ N + 1 ≤ k)]

private lemma residualVec_l2NatRKHS_eq_basis (n : ℕ) :
    residualVec (1 : L2NatRKHS →L[ℂ] L2NatRKHS) l2NatBasisVec n = l2NatBasisVec n := by
  rw [residualVec_def, residualSeq_l2NatRKHS_eq_tailProj n,
    ContinuousLinearMap.posSqrt_of_isStarProjection
    (isStarProjection_tailProjCLM n), tailProjCLM_basis_self n]

/-- Explicit infinite-dimensional RKHS witness over `ℕ` (separable discrete metric topology):
for dense `x : ℕ → ℕ`, normalized kernel sections `u_n` satisfy the weak-greedy bound (`c = 1`),
yet `{u_n}` is not dense in the unit sphere and `‖residualSeq 1 u n‖ = 1` for all `n`, while
SOT exhaustion `residualLimit 1 u = 0` and the Parseval frame property hold. -/
theorem exists_rkhs_weak_greedy_not_norm_tendsto_and_not_sphere_dense :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : RKHS ℂ H ℕ ℂ) (x : ℕ → ℕ),
      let u : ℕ → H := fun n ↦ rkhsNormalizedSection H (x n)
      ¬ FiniteDimensional ℂ H ∧ TopologicalSpace.SeparableSpace ℕ ∧ DenseRange x ∧
      Continuous (fun p : ℕ × ℕ ↦ RKHS.kernel H p.1 p.2) ∧
      (∀ n, RKHS.kerFun H (x n) 1 ≠ 0) ∧ (∀ n, ‖u n‖ = 1) ∧
      (∀ n, 1 * ‖residualSeq (1 : H →L[ℂ] H) u n‖ ≤
        Complex.re ⟪u n, residualSeq (1 : H →L[ℂ] H) u n (u n)⟫_ℂ) ∧
      ¬ (Metric.sphere (0 : H) 1 ⊆ closure (Set.range u)) ∧
      (∀ n, ‖residualSeq (1 : H →L[ℂ] H) u n‖ = 1) ∧
      ¬ Tendsto (residualSeq (1 : H →L[ℂ] H) u) atTop (𝓝 0) ∧
      residualLimit (1 : H →L[ℂ] H) u = 0 ∧
      InnerProductSpace.IsParsevalFrame ℂ (residualVec (1 : H →L[ℂ] H) u) := by
  refine ⟨L2NatRKHS, inferInstance, inferInstance, inferInstance, inferInstance, id,
    not_finiteDimensional_l2NatRKHS, inferInstance, denseRange_id, continuous_of_discreteTopology,
    ?_⟩
  have hu_eq : (fun n ↦ rkhsNormalizedSection L2NatRKHS (id n)) = l2NatBasisVec :=
    funext rkhsNormalizedSection_l2NatRKHS
  have hker_ne : ∀ n, RKHS.kerFun L2NatRKHS (id n) (1 : ℂ) ≠ 0 := fun n ↦ by
    rw [id_eq, kerFun_l2NatRKHS_one]
    exact norm_ne_zero_iff.mp (by rw [norm_l2NatBasisVec]; exact one_ne_zero)
  have hu_norm : ∀ n, ‖l2NatBasisVec n‖ = 1 := norm_l2NatBasisVec
  let R := residualSeq (1 : L2NatRKHS →L[ℂ] L2NatRKHS) l2NatBasisVec
  have hop_norm : ∀ n, ‖R n‖ = 1 :=
    opNorm_residualSeq_one_eq_one_of_infiniteDimensional not_finiteDimensional_l2NatRKHS hu_norm
  have hnot_norm : ¬ Tendsto R atTop (𝓝 0) :=
    not_tendsto_residualSeq_one_norm_zero_of_infiniteDimensional
      not_finiteDimensional_l2NatRKHS hu_norm
  have hgreedy : ∀ n, 1 * ‖R n‖ ≤ Complex.re ⟪l2NatBasisVec n, R n (l2NatBasisVec n)⟫_ℂ :=
    fun n ↦ by
    rw [hop_norm n, mul_one]
    have hre : RCLike.re ⟪l2NatBasisVec n, R n (l2NatBasisVec n)⟫_ℂ = 1 := by
      rw [← norm_residualVec_sq (one_nonneg_clm (𝕜 := ℂ) (H := L2NatRKHS)) hu_norm n,
        residualVec_l2NatRKHS_eq_basis n, norm_l2NatBasisVec n, one_pow]
    exact hre.ge
  have hnot_sphere : ¬ (Metric.sphere (0 : L2NatRKHS) 1 ⊆ closure (Set.range l2NatBasisVec)) := by
    intro hsub
    let v₀ : L2NatRKHS := Complex.I • l2NatBasisVec 0
    have hv₀_sphere : v₀ ∈ Metric.sphere (0 : L2NatRKHS) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_I, norm_l2NatBasisVec, one_mul]
    obtain ⟨_, ⟨n, rfl⟩, hmem_ball⟩ :=
      Metric.mem_closure_iff.mp (hsub hv₀_sphere) (1 / 2) (by positivity)
    rw [dist_eq_norm] at hmem_ball
    have him : ((v₀ - l2NatBasisVec n).ofLp : ℕ → ℂ) 0 =
        Complex.I - if 0 = n then 1 else 0 := by
      rw [← inner_l2NatBasisVec_left, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, norm_l2NatBasisVec, RCLike.ofReal_one, one_pow, mul_one,
        inner_l2NatBasisVec_left, l2NatBasisVec, ofLp_mk, lp.single_apply, Pi.single_apply]
    have him_eq : (((v₀ - l2NatBasisVec n).ofLp : ℕ → ℂ) 0).im = 1 := by
      rw [him]; split_ifs <;> simp
    have hcoord_le : 1 ≤ ‖v₀ - l2NatBasisVec n‖ := by
      calc (1 : ℝ) = |(((v₀ - l2NatBasisVec n).ofLp : ℕ → ℂ) 0).im| := by rw [him_eq, abs_one]
        _ ≤ ‖((v₀ - l2NatBasisVec n).ofLp : ℕ → ℂ) 0‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(v₀ - l2NatBasisVec n).ofLp‖ := lp.norm_apply_le_norm (by norm_num) _ 0
        _ = ‖v₀ - l2NatBasisVec n‖ := rfl
    linarith
  have hexh : residualLimit (1 : L2NatRKHS →L[ℂ] L2NatRKHS) l2NatBasisVec = 0 := by
    refine ((complete_exhaustion_re_tsum_tfae
      (one_nonneg_clm (𝕜 := ℂ) (H := L2NatRKHS)) hu_norm).out 1 2).mpr fun y ↦ ?_
    simp_rw [residualVec_l2NatRKHS_eq_basis, inner_l2NatBasisVec_left]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hlp := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) y.ofLp
    rw [h2] at hlp; simp only [Real.rpow_two] at hlp
    rw [← hlp, one_apply_eq_self]
    exact @InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ y
  have hparseval : InnerProductSpace.IsParsevalFrame ℂ
      (residualVec (1 : L2NatRKHS →L[ℂ] L2NatRKHS) l2NatBasisVec) :=
    isParsevalFrame_residualVec_of_one hu_norm hexh
  refine ⟨hker_ne, ?_⟩
  dsimp only
  rw [hu_eq]
  simp_rw [id_eq, rkhsNormalizedSection_l2NatRKHS]
  exact ⟨hu_norm, hgreedy, hnot_sphere, hop_norm, hnot_norm, hexh, hparseval⟩

/-- Non-vacuity witness on a 2-dimensional complex RKHS `H₀` over `ℕ`, inhabiting all
hypotheses and conclusions of `rkhs_feature_decomposition_of_weak_greedy_finiteDimensional`. -/
theorem exists_finiteDimensional_rkhs_weak_greedy_witness :
    ∃ (H₀ : Type) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℂ H₀)
      (_ : CompleteSpace H₀) (_ : FiniteDimensional ℂ H₀) (_ : RKHS ℂ H₀ ℕ ℂ)
      (x : ℕ → ℕ) (c : ℝ),
      let u : ℕ → H₀ := fun n ↦ rkhsNormalizedSection H₀ (x n)
      Module.finrank ℂ H₀ = 2 ∧ c ∈ Set.Ioc (0 : ℝ) 1 ∧
      Continuous (fun p : ℕ × ℕ ↦ RKHS.kernel H₀ p.1 p.2) ∧
      (∀ n, RKHS.kerFun H₀ (x n) 1 ≠ 0) ∧ (∀ n, ‖u n‖ = 1) ∧
      (∀ n, c * ‖residualSeq (1 : H₀ →L[ℂ] H₀) u n‖ ≤
        Complex.re ⟪u n, residualSeq (1 : H₀ →L[ℂ] H₀) u n (u n)⟫_ℂ) ∧
      Tendsto (residualSeq (1 : H₀ →L[ℂ] H₀) u) atTop (𝓝 0) ∧
      residualLimit (1 : H₀ →L[ℂ] H₀) u = 0 ∧
      InnerProductSpace.IsParsevalFrame ℂ (residualVec (1 : H₀ →L[ℂ] H₀) u) ∧
      (∀ ω₁ ω₂ : ℕ,
        ⟪rkhsFeatureMap H₀ u ω₁, rkhsFeatureMap H₀ u ω₂⟫_ℂ = RKHS.kernel H₀ ω₁ ω₂ 1) ∧
      (∀ ω₁ ω₂ : ℕ,
        HasSum (fun n ↦ residualVec (1 : H₀ →L[ℂ] H₀) u n ω₁ *
          star (residualVec (1 : H₀ →L[ℂ] H₀) u n ω₂)) (RKHS.kernel H₀ ω₁ ω₂ 1)) := by
  let H₀ : Submodule ℂ L2NatRKHS := Submodule.span ℂ {l2NatBasisVec 0, l2NatBasisVec 1}
  have hfd : FiniteDimensional ℂ H₀ := FiniteDimensional.span_of_finite ℂ (by simp)
  have hcomp : CompleteSpace H₀ := H₀.isClosed_of_finiteDimensional.completeSpace_coe
  let b₀ : H₀ := ⟨l2NatBasisVec 0, Submodule.subset_span (by simp)⟩
  let b₁ : H₀ := ⟨l2NatBasisVec 1, Submodule.subset_span (by simp)⟩
  have hb₀_norm : ‖b₀‖ = 1 := norm_l2NatBasisVec 0
  have hb₁_norm : ‖b₁‖ = 1 := norm_l2NatBasisVec 1
  have hb₀₁ : ⟪b₀, b₁⟫_ℂ = 0 := by
    change ⟪l2NatBasisVec 0, l2NatBasisVec 1⟫_ℂ = 0
    rw [inner_l2NatBasisVec_left, l2NatBasisVec, ofLp_mk, lp.single_apply,
      Pi.single_eq_of_ne (by decide)]
  have horth : Orthonormal ℂ ![b₀, b₁] := ⟨fun i ↦ by fin_cases i <;> simp [hb₀_norm, hb₁_norm],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [inner_eq_zero_symm.mp hb₀₁]⟩
  have hspan : Submodule.span ℂ (Set.range ![b₀, b₁]) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp y.2
    rw [show y = a • b₀ + b • b₁ from Subtype.ext hab.symm]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hfinrank : Module.finrank ℂ H₀ = 2 := by
    have h := finrank_span_eq_card horth.linearIndependent
    rw [hspan, finrank_top] at h; simpa using h
  let x : ℕ → ℕ := fun n ↦ n % 2
  have hker_eq : ∀ n, RKHS.kerFun H₀ (x n) (1 : ℂ) = if n % 2 = 0 then b₀ else b₁ := fun n ↦ by
    rw [RKHS.kerFun_submodule H₀ (x n), ContinuousLinearMap.comp_apply]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp only [x, h0, ↓reduceIte, kerFun_l2NatRKHS_one]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self b₀
    · simp only [x, h1, Nat.one_ne_zero, ↓reduceIte, kerFun_l2NatRKHS_one]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self b₁
  have hker_norm : ∀ n, ‖RKHS.kerFun H₀ (x n) (1 : ℂ)‖ = 1 := fun n ↦ by
    rw [hker_eq n]; split_ifs <;> simp [hb₀_norm, hb₁_norm]
  have hker_ne : ∀ n, RKHS.kerFun H₀ (x n) (1 : ℂ) ≠ 0 := fun n ↦
    norm_ne_zero_iff.mp (by rw [hker_norm n]; exact one_ne_zero)
  let u₀ : ℕ → H₀ := fun n ↦ if n % 2 = 0 then b₀ else b₁
  have hu_eq : (fun n ↦ rkhsNormalizedSection H₀ (x n)) = u₀ := by
    ext n; rw [rkhsNormalizedSection_def, hker_norm n, hker_eq n]; simp [u₀]
  have h1_eq : (1 : H₀ →L[ℂ] H₀) =
      InnerProductSpace.rankOne ℂ b₀ b₀ + InnerProductSpace.rankOne ℂ b₁ b₁ := by
    ext z
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp z.2
    have hz : z = a • b₀ + b • b₁ := Subtype.ext hab.symm
    have ha : ⟪b₀, z⟫_ℂ = a := by
      rw [hz, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hb₀_norm, hb₀₁]; simp
    have hb : ⟪b₁, z⟫_ℂ = b := by
      rw [hz, inner_add_right, inner_smul_right, inner_smul_right, inner_eq_zero_symm.mp hb₀₁,
        inner_self_eq_norm_sq_to_K, hb₁_norm]; simp
    rw [one_apply_eq_self, add_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, ha, hb, ← hz]
  have hb₀_inner : ⟪b₀, b₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hb₀_norm]; simp
  have hb₁_inner : ⟪b₁, b₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hb₁_norm]; simp
  let R := residualSeq (1 : H₀ →L[ℂ] H₀) u₀
  have hR1 : R 1 = InnerProductSpace.rankOne ℂ b₁ b₁ := by
    rw [show R 1 = residualSeq 1 u₀ 1 from rfl, residualSeq_succ, residualSeq_zero,
      show u₀ 0 = b₀ from rfl,
      residualUpdate_eq_sub_rankOne (one_nonneg_clm (𝕜 := ℂ) (H := H₀)) b₀,
      ContinuousLinearMap.posSqrt_one, one_apply_eq_self, h1_eq, add_sub_cancel_left]
  have hR2 : R 2 = 0 := by
    have hP₁ := InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) hb₁_norm
    have hpos₁ : (0 : H₀ →L[ℂ] H₀) ≤ InnerProductSpace.rankOne ℂ b₁ b₁ :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.IsPositive.of_isStarProjection hP₁)
    rw [show R 2 = residualSeq 1 u₀ 2 from rfl, residualSeq_succ, ← show R 1 = residualSeq 1 u₀ 1
      from rfl, hR1, show u₀ 1 = b₁ from rfl, residualUpdate_eq_sub_rankOne hpos₁ b₁,
      ContinuousLinearMap.posSqrt_of_isStarProjection hP₁, InnerProductSpace.rankOne_apply,
      hb₁_inner, one_smul, sub_self]
  have hu₀_norm : ∀ n, ‖u₀ n‖ = 1 := fun n ↦ by
    dsimp [u₀]; split_ifs <;> [exact hb₀_norm; exact hb₁_norm]
  have h1_le : ‖R 0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [show R 0 = (1 : H₀ →L[ℂ] H₀) from residualSeq_zero 1 u₀, one_apply_eq_self, one_mul]
  have hgreedy₀ : ∀ n, (1 : ℝ) * ‖R n‖ ≤ RCLike.re ⟪u₀ n, R n (u₀ n)⟫_ℂ := fun n ↦ by
    rcases n with _ | _ | n
    · rw [one_mul]; refine h1_le.trans ?_
      rw [show R 0 = 1 from residualSeq_zero 1 u₀, show u₀ 0 = b₀ from rfl, one_apply_eq_self,
        hb₀_inner, RCLike.one_re]
    · have hR1_le : ‖R 1‖ ≤ 1 :=
        (antitone_norm_residualSeq (one_nonneg_clm (𝕜 := ℂ) (H := H₀))
          hu₀_norm (by decide : 0 ≤ 1)).trans h1_le
      rw [one_mul]; refine hR1_le.trans ?_
      rw [hR1, show u₀ 1 = b₁ from rfl, InnerProductSpace.rankOne_apply, hb₁_inner, one_smul,
        hb₁_inner, RCLike.one_re]
    · have h0 : R (n + 1 + 1) = 0 :=
        (residualSeq_eq_zero_of_eq_zero hR2 (n + 1 + 1) (by omega)).1
      rw [h0]; simp
  have hu_eq_pt : ∀ n, rkhsNormalizedSection H₀ (x n) = u₀ n := fun n ↦ congr_fun hu_eq n
  have hgreedy : ∀ n,
      (1 : ℝ) * ‖residualSeq (1 : H₀ →L[ℂ] H₀) (fun k ↦ rkhsNormalizedSection H₀ (x k)) n‖ ≤
        RCLike.re ⟪rkhsNormalizedSection H₀ (x n),
          residualSeq (1 : H₀ →L[ℂ] H₀) (fun k ↦ rkhsNormalizedSection H₀ (x k)) n
            (rkhsNormalizedSection H₀ (x n))⟫_ℂ := by
    rw [hu_eq]; simp_rw [hu_eq_pt]; exact hgreedy₀
  have hc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hdec := rkhs_feature_decomposition_of_weak_greedy_finiteDimensional
    (H := H₀) hc hker_ne hgreedy
  exact ⟨H₀, inferInstance, inferInstance, hcomp, hfd, inferInstance, x, 1,
    hfinrank, hc, continuous_of_discreteTopology, hker_ne,
    fun n ↦ norm_rkhsNormalizedSection (hker_ne n), hgreedy,
    hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2⟩

end L2NatRKHSCounterexample

end Papers.arxiv_2512_00167
