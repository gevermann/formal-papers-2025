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

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2512_00167.ResidualDynamics

/-!
# Analysis and Frame Operators, Complete Exhaustion, and Constructive Parsevalization

This module formalizes the frame-theoretic characterization of complete exhaustion for the
iterated residual-weighted rank-one decomposition of bounded positive operators on a Hilbert space
and constructive Parsevalization when initialized at the identity operator under standard Lean
axioms. All operator and frame results are proved over an arbitrary `RCLike` scalar field `𝕜`
(`ℝ` or `ℂ`).

## Main declarations

- **Analysis and frame operators**: `isBesselFamily_residualVec`,
  `residualAnalysisCLM`, `residualAnalysisCLM_eq_analysisCLM`, `residualAnalysisCLM_eq_zero_of_not`,
  `residualAnalysisCLM_def`, `residualAnalysisCLM_apply`, `norm_residualAnalysisCLM_apply_sq`,
  `norm_residualAnalysisCLM_apply_sq_eq_re_inner`, `norm_residualAnalysisCLM_sq_le`,
  `residualFrameCLM`, `residualFrameCLM_def`, `residualFrameCLM_eq_frameCLM`,
  `residualFrameCLM_eq_sub_residualLimit`, `norm_residualAnalysisCLM_sq`,
  `tendsto_sum_rankOne_residualFrameCLM_sot`, `hasSum_rankOne_residualFrameCLM_apply`,
  `hasSum_smul_residualFrameCLM_apply`.
- **Complete exhaustion and closed-range completeness**:
  `initialRangeClosure`, `initialRangeClosure_def`, `initialRangeClosure_eq_ker_orthogonal`,
  `residualSpanClosure`, `residualSpanClosure_def`, `residualVec_mem_residualSpanClosure`,
  `residualSpanClosure_le_initialRangeClosure`, `complete_exhaustion_tfae`,
  `complete_exhaustion_tsum_tfae`, `complete_exhaustion_re_tsum_tfae`,
  `residualSpanClosure_eq_initialRangeClosure_of_residualLimit_eq_zero`,
  `residualFrameCLM_eq_init_of_residualLimit_eq_zero`.
- **Constructive Parsevalization at `R₀ = 1`** (Remark 3.11):
  `isParsevalFrame_residualVec_of_one`, `isParsevalFrame_residualVec_one_iff`,
  `residualFrameCLM_one_eq_one`, `tendsto_sum_rankOne_residualVec_one_sot`,
  `hasSum_rankOne_residualVec_one_apply`, `tendsto_sum_smul_residualVec_one`,
  `hasSum_smul_residualVec_one`.
-/

public section

namespace Papers.arxiv_2512_00167

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace lp ComplexOrder

/-! ### 1. Analysis and frame operators of residual vectors -/

section AnalysisAndFrame

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma eq_zero_of_isPositive_of_forall_re_inner_eq_zero {T : H →L[𝕜] H}
    (hT : T.IsPositive) (hzero : ∀ x : H, RCLike.re ⟪x, T x⟫_𝕜 = 0) : T = 0 := by
  refine norm_le_zero_iff.mp (hT.opNorm_le_of_re_inner_le le_rfl fun y ↦ ?_)
  rw [hT.inner_left_eq_inner_right y y, hzero y, zero_mul]

/-- For `0 ≤ R₀` and unit vectors `u n`, the extracted residual vectors `E_n = R_n^{1/2} u_n` form
a Bessel family over `𝕜` with Bessel bound `‖R₀ - residualLimit R₀ u‖`. -/
theorem isBesselFamily_residualVec {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    InnerProductSpace.IsBesselFamily 𝕜 (residualVec R₀ u) ‖R₀ - residualLimit R₀ u‖ := by
  rw [InnerProductSpace.isBesselFamily_iff]
  refine ⟨norm_nonneg _, fun x ↦ ⟨summable_norm_inner_residualVec_sq hR₀ hu x, ?_⟩⟩
  rw [← re_inner_sub_residualLimit_eq_tsum hR₀ hu x]
  calc
    RCLike.re ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜
        ≤ ‖x‖ * ‖(R₀ - residualLimit R₀ u) x‖ := re_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖R₀ - residualLimit R₀ u‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((R₀ - residualLimit R₀ u).le_opNorm x) (norm_nonneg x)
    _ = ‖R₀ - residualLimit R₀ u‖ * ‖x‖ ^ 2 := by ring

/-- Bounded linear analysis operator `T : H →L[𝕜] ℓ²(ℕ, 𝕜)` associated with the residual vectors
`E_n = R_n^{1/2} u_n`, mapping `x ↦ (⟪E_n, x⟫_𝕜)_{n ≥ 0}` when `0 ≤ R₀` and each `u n` is a unit
vector (defaulting to `0` outside that domain). -/
noncomputable def residualAnalysisCLM (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    H →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 := by
  classical
  exact if h : 0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1 then (isBesselFamily_residualVec h.1 h.2).analysisCLM else 0

/-- Under `0 ≤ R₀` and unit vectors `u n`, `residualAnalysisCLM R₀ u` coincides with the Bessel
analysis operator `(isBesselFamily_residualVec hR₀ hu).analysisCLM`. -/
theorem residualAnalysisCLM_eq_analysisCLM {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    residualAnalysisCLM R₀ u = (isBesselFamily_residualVec hR₀ hu).analysisCLM := by
  classical
  have h : 0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1 := ⟨hR₀, hu⟩
  unfold residualAnalysisCLM
  rw [dite_eq_left h]

/-- Outside the domain `0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1`, `residualAnalysisCLM R₀ u` defaults to `0`. -/
theorem residualAnalysisCLM_eq_zero_of_not {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (h : ¬ (0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1)) :
    residualAnalysisCLM R₀ u = 0 := by
  classical
  unfold residualAnalysisCLM
  rw [dite_eq_right h]

/-- Full case-split characterization of `residualAnalysisCLM`. -/
theorem residualAnalysisCLM_def (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    (∀ h : 0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1,
      residualAnalysisCLM R₀ u = (isBesselFamily_residualVec h.1 h.2).analysisCLM) ∧
    (¬ (0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1) → residualAnalysisCLM R₀ u = 0) :=
  ⟨fun h ↦ residualAnalysisCLM_eq_analysisCLM h.1 h.2, residualAnalysisCLM_eq_zero_of_not⟩

/-- Coordinate evaluation of the residual analysis operator: for `0 ≤ R₀` and unit vectors `u n`,
`(residualAnalysisCLM R₀ u x) n = ⟪residualVec R₀ u n, x⟫_𝕜`. -/
@[simp, grind =]
theorem residualAnalysisCLM_apply {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) (n : ℕ) :
    (residualAnalysisCLM R₀ u x : ℕ → 𝕜) n = ⟪residualVec R₀ u n, x⟫_𝕜 := by
  rw [residualAnalysisCLM_eq_analysisCLM hR₀ hu,
    InnerProductSpace.IsBesselFamily.analysisCLM_apply]

/-- For `0 ≤ R₀` and unit vectors `u n`, the squared `ℓ²` norm of `residualAnalysisCLM R₀ u x`
equals `∑' n, ‖⟪E_n, x⟫_𝕜‖²`. -/
theorem norm_residualAnalysisCLM_apply_sq {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    ‖residualAnalysisCLM R₀ u x‖ ^ 2 = ∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 := by
  rw [residualAnalysisCLM_eq_analysisCLM hR₀ hu]
  exact (isBesselFamily_residualVec hR₀ hu).norm_analysisCLM_apply_sq x

/-- For `0 ≤ R₀` and unit vectors `u n`, `‖residualAnalysisCLM R₀ u x‖²` equals the defect
quadratic form `RCLike.re ⟪x, (R₀ - R_∞) x⟫_𝕜`. -/
theorem norm_residualAnalysisCLM_apply_sq_eq_re_inner {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    ‖residualAnalysisCLM R₀ u x‖ ^ 2 = RCLike.re ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜 := by
  rw [norm_residualAnalysisCLM_apply_sq hR₀ hu x, ← re_inner_sub_residualLimit_eq_tsum hR₀ hu x]

/-- Unconditional squared operator-norm bound `‖residualAnalysisCLM R₀ u‖² ≤ ‖R₀ - R_∞‖`. -/
theorem norm_residualAnalysisCLM_sq_le (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    ‖residualAnalysisCLM R₀ u‖ ^ 2 ≤ ‖R₀ - residualLimit R₀ u‖ := by
  classical
  by_cases h : 0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1
  · rw [residualAnalysisCLM_eq_analysisCLM h.1 h.2]
    have hle := (isBesselFamily_residualVec h.1 h.2).norm_analysisCLM_le
    calc
      ‖(isBesselFamily_residualVec h.1 h.2).analysisCLM‖ ^ 2
          ≤ (√‖R₀ - residualLimit R₀ u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖R₀ - residualLimit R₀ u‖ := Real.sq_sqrt (norm_nonneg _)
  · rw [residualAnalysisCLM_eq_zero_of_not h, norm_zero, sq, zero_mul]
    exact norm_nonneg _

/-- Bounded linear frame operator `S := T† ∘L T : H →L[𝕜] H` of the residual vector sequence. -/
noncomputable def residualFrameCLM (R₀ : H →L[𝕜] H) (u : ℕ → H) : H →L[𝕜] H :=
  (residualAnalysisCLM R₀ u).adjoint ∘L residualAnalysisCLM R₀ u

/-- Definitional expansion of `residualFrameCLM`. -/
theorem residualFrameCLM_def (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    residualFrameCLM R₀ u = (residualAnalysisCLM R₀ u).adjoint ∘L residualAnalysisCLM R₀ u := by
  rfl

/-- Under `0 ≤ R₀` and unit vectors `u n`, `residualFrameCLM R₀ u` coincides with the Bessel frame
operator `(isBesselFamily_residualVec hR₀ hu).frameCLM`. -/
theorem residualFrameCLM_eq_frameCLM {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    residualFrameCLM R₀ u = (isBesselFamily_residualVec hR₀ hu).frameCLM := by
  rw [residualFrameCLM_def, residualAnalysisCLM_eq_analysisCLM hR₀ hu,
    InnerProductSpace.IsBesselFamily.frameCLM_def,
    InnerProductSpace.IsBesselFamily.synthesisCLM_def]

/-- For `0 ≤ R₀` and unit vectors `u n`, the residual frame operator `S = T† ∘L T` equals the
defect operator `R₀ - residualLimit R₀ u`. -/
theorem residualFrameCLM_eq_sub_residualLimit {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    residualFrameCLM R₀ u = R₀ - residualLimit R₀ u := by
  rw [residualFrameCLM_eq_frameCLM hR₀ hu]
  set hb := isBesselFamily_residualVec hR₀ hu
  have hSpos : hb.frameCLM.IsPositive := hb.isPositive_frameCLM
  have hDpos : (R₀ - residualLimit R₀ u).IsPositive :=
    ContinuousLinearMap.le_def.mp (residualLimit_le_init hR₀ hu)
  have hre : ∀ x : H, RCLike.re ⟪hb.frameCLM x, x⟫_𝕜 =
      RCLike.re ⟪(R₀ - residualLimit R₀ u) x, x⟫_𝕜 := fun x ↦ by
    rw [hb.re_inner_frameCLM_self x, ← re_inner_sub_residualLimit_eq_tsum hR₀ hu x,
      hDpos.inner_left_eq_inner_right x x]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.le_def.mpr ⟨hDpos.isSymmetric.sub hSpos.isSymmetric, fun x ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪(R₀ - residualLimit R₀ u - hb.frameCLM) x, x⟫_𝕜
    simp [inner_sub_left, hre x]
  · refine ContinuousLinearMap.le_def.mpr ⟨hSpos.isSymmetric.sub hDpos.isSymmetric, fun x ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪(hb.frameCLM - (R₀ - residualLimit R₀ u)) x, x⟫_𝕜
    simp [inner_sub_left, hre x]

/-- Exact squared operator-norm identity: for `0 ≤ R₀` and unit vectors `u n`,
`‖residualAnalysisCLM R₀ u‖² = ‖R₀ - residualLimit R₀ u‖`. -/
theorem norm_residualAnalysisCLM_sq {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    ‖residualAnalysisCLM R₀ u‖ ^ 2 = ‖R₀ - residualLimit R₀ u‖ := by
  rw [← residualFrameCLM_eq_sub_residualLimit hR₀ hu, residualFrameCLM_def,
    ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-- Strong operator convergence of the rank-one partial sums `∑_{n < N} |E_n⟩⟨E_n|` to the residual
frame operator `residualFrameCLM R₀ u`. -/
theorem tendsto_sum_rankOne_residualFrameCLM_sot {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    Tendsto (fun N ↦ (∑ n ∈ Finset.range N,
      InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n)) x)
      atTop (𝓝 (residualFrameCLM R₀ u x)) := by
  rw [residualFrameCLM_eq_sub_residualLimit hR₀ hu]
  exact tendsto_sum_rankOne_residualVec_sot hR₀ hu x

/-- Unconditional strong operator summability of `|E_n⟩⟨E_n| x` to `residualFrameCLM R₀ u x`. -/
theorem hasSum_rankOne_residualFrameCLM_apply {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    HasSum (fun n ↦ InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n) x)
      (residualFrameCLM R₀ u x) := by
  rw [residualFrameCLM_eq_sub_residualLimit hR₀ hu]
  exact hasSum_rankOne_residualVec_apply hR₀ hu x

/-- Unconditional norm-convergent synthesis `∑_{n ≥ 0} ⟪E_n, x⟫_𝕜 • E_n = residualFrameCLM R₀ u x`.
-/
theorem hasSum_smul_residualFrameCLM_apply {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    HasSum (fun n ↦ ⟪residualVec R₀ u n, x⟫_𝕜 • residualVec R₀ u n)
      (residualFrameCLM R₀ u x) := by
  simpa only [InnerProductSpace.rankOne_apply] using
    hasSum_rankOne_residualFrameCLM_apply hR₀ hu x

end AnalysisAndFrame

/-! ### 2. Complete exhaustion and closed-range completeness -/

section CompleteExhaustion

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Closed range `𝒦 := \overline{\mathrm{ran}}(R₀^{1/2})` of the positive square root of `R₀`. -/
noncomputable def initialRangeClosure (R₀ : H →L[𝕜] H) : Submodule 𝕜 H :=
  R₀.posSqrt.range.topologicalClosure

/-- Definitional expansion of `initialRangeClosure`. -/
theorem initialRangeClosure_def (R₀ : H →L[𝕜] H) :
    initialRangeClosure R₀ = R₀.posSqrt.range.topologicalClosure := by
  rfl

/-- For `0 ≤ R₀`, `initialRangeClosure R₀` equals `(ker R₀)ᗮ`. -/
theorem initialRangeClosure_eq_ker_orthogonal {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) :
    initialRangeClosure R₀ = R₀.kerᗮ :=
  R₀.topologicalClosure_range_posSqrt hR₀

/-- Closed linear span `ℰ := \overline{\mathrm{span}}\{E_n : n ≥ 0\}` of the residual vectors. -/
noncomputable def residualSpanClosure (R₀ : H →L[𝕜] H) (u : ℕ → H) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 (Set.range (residualVec R₀ u))).topologicalClosure

/-- Definitional expansion of `residualSpanClosure`. -/
theorem residualSpanClosure_def (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    residualSpanClosure R₀ u =
      (Submodule.span 𝕜 (Set.range (residualVec R₀ u))).topologicalClosure := by
  rfl

/-- Every residual vector `E_n` belongs to `residualSpanClosure R₀ u`. -/
theorem residualVec_mem_residualSpanClosure (R₀ : H →L[𝕜] H) (u : ℕ → H) (n : ℕ) :
    residualVec R₀ u n ∈ residualSpanClosure R₀ u :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- For `0 ≤ R₀` and unit vectors `u n`, `residualSpanClosure R₀ u ≤ initialRangeClosure R₀`. -/
theorem residualSpanClosure_le_initialRangeClosure {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    residualSpanClosure R₀ u ≤ initialRangeClosure R₀ := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact residualVec_mem_ker_orthogonal hR₀ hu n

private lemma apply_eq_zero_of_mem_initialRangeClosure_orthogonal {R₀ : H →L[𝕜] H}
    (hR₀ : 0 ≤ R₀) {y : H} (hy : y ∈ (initialRangeClosure R₀)ᗮ) :
    R₀ y = 0 := by
  have hy_mem : R₀ y ∈ initialRangeClosure R₀ := by
    rw [initialRangeClosure_def, ← R₀.posSqrt_posSqrt_apply hR₀ y]
    exact Submodule.le_topologicalClosure _ ⟨R₀.posSqrt y, rfl⟩
  have hinner : ⟪R₀ y, y⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal hy_mem hy
  have hsq : ‖R₀.posSqrt y‖ ^ 2 = 0 := by rw [R₀.norm_posSqrt_apply_sq hR₀ y, hinner, map_zero]
  rw [← R₀.posSqrt_posSqrt_apply hR₀ y, norm_eq_zero.mp (sq_eq_zero_iff.mp hsq), map_zero]

private lemma residualSpanClosure_eq_initialRangeClosure_of_forall_hasSum
    {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (hsum : ∀ x : H,
      HasSum (fun n ↦ ((‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) ⟪x, R₀ x⟫_𝕜) :
    residualSpanClosure R₀ u = initialRangeClosure R₀ := by
  refine le_antisymm (residualSpanClosure_le_initialRangeClosure hR₀ hu) ?_
  have : CompleteSpace (residualSpanClosure R₀ u) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have horth : (residualSpanClosure R₀ u)ᗮ ≤ R₀.ker := by
    intro y hy
    have hinner0 : ∀ n, ⟪residualVec R₀ u n, y⟫_𝕜 = 0 := fun n ↦
      Submodule.inner_right_of_mem_orthogonal (residualVec_mem_residualSpanClosure R₀ u n) hy
    have hyR0 : ⟪y, R₀ y⟫_𝕜 = 0 := by
      have hs := hsum y
      simp only [hinner0, norm_zero, sq, mul_zero, RCLike.ofReal_zero] at hs
      exact (hasSum_zero.unique hs).symm
    have hsq : ‖R₀.posSqrt y‖ ^ 2 = 0 := by
      rw [R₀.norm_posSqrt_apply_sq hR₀ y,
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hR₀).inner_left_eq_inner_right y y,
        hyR0, map_zero]
    rw [← R₀.ker_posSqrt hR₀, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  calc
    initialRangeClosure R₀ = R₀.kerᗮ := initialRangeClosure_eq_ker_orthogonal hR₀
    _ ≤ (residualSpanClosure R₀ u)ᗮᗮ := Submodule.orthogonal_le horth
    _ = residualSpanClosure R₀ u := Submodule.orthogonal_orthogonal (residualSpanClosure R₀ u)

/-- Characterization of complete exhaustion (`residualLimit R₀ u = 0`) in terms of the global
Parseval-type energy series and closed-range completeness in `initialRangeClosure R₀`:
1. `residualLimit R₀ u = 0`;
2. `∀ x : H, HasSum (fun n ↦ ((‖⟪E_n, x⟫_𝕜‖² : ℝ) : 𝕜)) ⟪x, R₀ x⟫_𝕜`;
3. `residualSpanClosure R₀ u = initialRangeClosure R₀` and the energy series holds for every
   `x ∈ initialRangeClosure R₀`. -/
theorem complete_exhaustion_tfae {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    List.TFAE [
      residualLimit R₀ u = 0,
      ∀ x : H, HasSum (fun n ↦ ((‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) ⟪x, R₀ x⟫_𝕜,
      residualSpanClosure R₀ u = initialRangeClosure R₀ ∧
        ∀ x ∈ initialRangeClosure R₀,
          HasSum (fun n ↦ ((‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) ⟪x, R₀ x⟫_𝕜] := by
  tfae_have 1 → 2 := fun h0 x ↦ by
    simpa only [h0, sub_zero] using hasSum_inner_residualVec_sq_toK hR₀ hu x
  tfae_have 2 → 3 := fun h2 ↦
    ⟨residualSpanClosure_eq_initialRangeClosure_of_forall_hasSum hR₀ hu h2, fun x _ ↦ h2 x⟩
  tfae_have 3 → 1 := by
    rintro ⟨-, hKsum⟩
    have : CompleteSpace (initialRangeClosure R₀) :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hR₀_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hR₀
    have h2 : ∀ x : H,
        HasSum (fun n ↦ ((‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) ⟪x, R₀ x⟫_𝕜 := by
      intro x
      set x₁ : H := ((initialRangeClosure R₀).starProjection x : H)
      set x₀ : H := ((initialRangeClosure R₀)ᗮ.starProjection x : H)
      have hx_split : x = x₁ + x₀ :=
        ((initialRangeClosure R₀).starProjection_add_starProjection_orthogonal x).symm
      have hx₁_mem : x₁ ∈ initialRangeClosure R₀ :=
        (initialRangeClosure R₀).starProjection_apply_mem x
      have hx₀_mem : x₀ ∈ (initialRangeClosure R₀)ᗮ :=
        (initialRangeClosure R₀)ᗮ.starProjection_apply_mem x
      have hR₀_x₀ : R₀ x₀ = 0 := apply_eq_zero_of_mem_initialRangeClosure_orthogonal hR₀ hx₀_mem
      have hinner_R₀ : ⟪x, R₀ x⟫_𝕜 = ⟪x₁, R₀ x₁⟫_𝕜 := by
        have hx₀_R₀x₁ : ⟪x₀, R₀ x₁⟫_𝕜 = 0 := by
          rw [← hR₀_pos.inner_left_eq_inner_right x₀ x₁, hR₀_x₀, inner_zero_left]
        rw [hx_split, map_add, hR₀_x₀, add_zero, inner_add_left, hx₀_R₀x₁, add_zero]
      have hinner_E : ∀ n, ⟪residualVec R₀ u n, x⟫_𝕜 = ⟪residualVec R₀ u n, x₁⟫_𝕜 := fun n ↦ by
        have hEn_x₀ : ⟪residualVec R₀ u n, x₀⟫_𝕜 = 0 :=
          Submodule.inner_right_of_mem_orthogonal (residualVec_mem_ker_orthogonal hR₀ hu n) hx₀_mem
        rw [hx_split, inner_add_right, hEn_x₀, add_zero]
      rw [hinner_R₀]
      simp_rw [hinner_E]
      exact hKsum x₁ hx₁_mem
    refine eq_zero_of_isPositive_of_forall_re_inner_eq_zero (isPositive_residualLimit R₀ u)
      fun x ↦ ?_
    have heq : ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜 = ⟪x, R₀ x⟫_𝕜 :=
      (hasSum_inner_residualVec_sq_toK hR₀ hu x).unique (h2 x)
    rw [sub_apply, inner_sub_right, sub_eq_self] at heq
    rw [heq, map_zero]
  tfae_finish

/-- `tsum` formulation (valued in `𝕜`) of the complete-exhaustion characterization; every `tsum` is
unconditionally convergent by `summable_norm_inner_residualVec_sq`. -/
theorem complete_exhaustion_tsum_tfae {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    List.TFAE [
      residualLimit R₀ u = 0,
      ∀ x : H, ((∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) = ⟪x, R₀ x⟫_𝕜,
      residualSpanClosure R₀ u = initialRangeClosure R₀ ∧
        ∀ x ∈ initialRangeClosure R₀,
          ((∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) = ⟪x, R₀ x⟫_𝕜] := by
  have hiff : ∀ x : H,
      HasSum (fun n ↦ ((‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) ⟪x, R₀ x⟫_𝕜 ↔
        ((∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) = ⟪x, R₀ x⟫_𝕜 := fun x ↦ by
    have hsumK : HasSum (fun n ↦ ((‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜))
        ((∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) :=
      (summable_norm_inner_residualVec_sq hR₀ hu x).hasSum.mapL
        RCLike.ofRealLI.toContinuousLinearMap
    exact ⟨fun h ↦ hsumK.unique h, fun h ↦ h ▸ hsumK⟩
  have ht := complete_exhaustion_tfae hR₀ hu
  tfae_have 1 ↔ 2 := (ht.out 1 2).trans (forall_congr' hiff)
  tfae_have 2 ↔ 3 := (forall_congr' hiff).symm.trans
    ((ht.out 2 3).trans (and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ hiff x))
  tfae_finish

/-- Real-part `tsum` formulation of the complete-exhaustion characterization. -/
theorem complete_exhaustion_re_tsum_tfae {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    List.TFAE [
      residualLimit R₀ u = 0,
      ∀ x : H, (∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2) = RCLike.re ⟪x, R₀ x⟫_𝕜,
      residualSpanClosure R₀ u = initialRangeClosure R₀ ∧
        ∀ x ∈ initialRangeClosure R₀,
          (∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2) = RCLike.re ⟪x, R₀ x⟫_𝕜] := by
  have hR₀_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hR₀
  have hiff : ∀ x : H,
      ((∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) = ⟪x, R₀ x⟫_𝕜 ↔
        (∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2) = RCLike.re ⟪x, R₀ x⟫_𝕜 := fun x ↦ by
    have hself : ⟪x, R₀ x⟫_𝕜 = ((RCLike.re ⟪x, R₀ x⟫_𝕜 : ℝ) : 𝕜) := by
      simpa only [ContinuousLinearMap.coe_coe] using
        (hR₀_pos.isSymmetric.coe_re_inner_self_apply x).symm
    conv_lhs => rw [hself, RCLike.ofReal_inj]
  have ht := complete_exhaustion_tsum_tfae hR₀ hu
  tfae_have 1 ↔ 2 := (ht.out 1 2).trans (forall_congr' hiff)
  tfae_have 2 ↔ 3 := (forall_congr' hiff).symm.trans
    ((ht.out 2 3).trans (and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ hiff x))
  tfae_finish

/-- Under complete exhaustion (`residualLimit R₀ u = 0`), the residual vectors are complete in
`initialRangeClosure R₀`: `residualSpanClosure R₀ u = initialRangeClosure R₀`. -/
theorem residualSpanClosure_eq_initialRangeClosure_of_residualLimit_eq_zero
    {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit R₀ u = 0) :
    residualSpanClosure R₀ u = initialRangeClosure R₀ :=
  residualSpanClosure_eq_initialRangeClosure_of_forall_hasSum hR₀ hu fun x ↦ by
    simpa only [hexh, sub_zero] using hasSum_inner_residualVec_sq_toK hR₀ hu x

/-- Under complete exhaustion (`residualLimit R₀ u = 0`), the frame operator of `(E_n)_{n ≥ 0}`
coincides with `R₀`. -/
theorem residualFrameCLM_eq_init_of_residualLimit_eq_zero
    {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit R₀ u = 0) :
    residualFrameCLM R₀ u = R₀ := by
  rw [residualFrameCLM_eq_sub_residualLimit hR₀ hu, hexh, sub_zero]

end CompleteExhaustion

/-! ### 3. Constructive Parsevalization at `R₀ = 1` -/

section ConstructiveParsevalization

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma one_nonneg_clm : (0 : H →L[𝕜] H) ≤ 1 :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one

/-- When initialized at `R₀ = 1` along unit vectors `u n` with `residualLimit 1 u = 0`, the
extracted residual vectors `E_n = R_n^{1/2} u_n` form a Parseval frame for `H`. -/
theorem isParsevalFrame_residualVec_of_one {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) :
    InnerProductSpace.IsParsevalFrame 𝕜 (residualVec (1 : H →L[𝕜] H) u) := by
  rw [InnerProductSpace.isParsevalFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨zero_lt_one, le_rfl,
    fun x ↦ ⟨summable_norm_inner_residualVec_sq (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu x, ?_⟩⟩
  have htsum : (∑' n, ‖⟪residualVec (1 : H →L[𝕜] H) u n, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [← re_inner_sub_residualLimit_eq_tsum (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu x, hexh,
      sub_zero, one_apply_eq_self, ← InnerProductSpace.norm_sq_eq_re_inner]
  rw [htsum, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- For unit vectors `u n`, `residualVec 1 u` is a Parseval frame for `H` if and only if
`residualLimit 1 u = 0`. -/
theorem isParsevalFrame_residualVec_one_iff {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1) :
    InnerProductSpace.IsParsevalFrame 𝕜 (residualVec (1 : H →L[𝕜] H) u) ↔
      residualLimit (1 : H →L[𝕜] H) u = 0 := by
  refine ⟨fun hp ↦ ?_, isParsevalFrame_residualVec_of_one hu⟩
  rw [InnerProductSpace.isParsevalFrame_iff, InnerProductSpace.isHilbertFrame_iff] at hp
  have hiff : residualLimit (1 : H →L[𝕜] H) u = 0 ↔
      ∀ x : H, (∑' n, ‖⟪residualVec (1 : H →L[𝕜] H) u n, x⟫_𝕜‖ ^ 2) =
        RCLike.re ⟪x, (1 : H →L[𝕜] H) x⟫_𝕜 :=
    (complete_exhaustion_re_tsum_tfae (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu).out 1 2
  refine hiff.mpr fun x ↦ ?_
  have hb := hp.2.2 x
  rw [one_apply_eq_self, ← InnerProductSpace.norm_sq_eq_re_inner]
  linarith [hb.2.1, hb.2.2]

/-- Under `residualLimit 1 u = 0`, the residual frame operator at `R₀ = 1` is the identity `1`. -/
theorem residualFrameCLM_one_eq_one {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) :
    residualFrameCLM (1 : H →L[𝕜] H) u = 1 :=
  residualFrameCLM_eq_init_of_residualLimit_eq_zero (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu hexh

/-- Strong operator decomposition of the identity `1 = ∑_{n ≥ 0} |E_n⟩⟨E_n|` when `R₀ = 1` and
`residualLimit 1 u = 0`. -/
theorem tendsto_sum_rankOne_residualVec_one_sot {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) (x : H) :
    Tendsto (fun N ↦ (∑ n ∈ Finset.range N,
      InnerProductSpace.rankOne 𝕜 (residualVec (1 : H →L[𝕜] H) u n)
        (residualVec (1 : H →L[𝕜] H) u n)) x)
      atTop (𝓝 x) := by
  simpa only [hexh, sub_zero, one_apply_eq_self] using
    tendsto_sum_rankOne_residualVec_sot (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu x

/-- Unconditional strong operator `HasSum` decomposition of the identity when `R₀ = 1` and
`residualLimit 1 u = 0`. -/
theorem hasSum_rankOne_residualVec_one_apply {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) (x : H) :
    HasSum (fun n ↦ InnerProductSpace.rankOne 𝕜 (residualVec (1 : H →L[𝕜] H) u n)
      (residualVec (1 : H →L[𝕜] H) u n) x) x := by
  simpa only [hexh, sub_zero, one_apply_eq_self] using
    hasSum_rankOne_residualVec_apply (one_nonneg_clm (𝕜 := 𝕜) (H := H)) hu x

/-- Norm-convergent Parseval reconstruction `x = lim_{N → ∞} ∑_{n < N} ⟪E_n, x⟫_𝕜 • E_n` when
`R₀ = 1` and `residualLimit 1 u = 0`. -/
theorem tendsto_sum_smul_residualVec_one {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) (x : H) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      ⟪residualVec (1 : H →L[𝕜] H) u n, x⟫_𝕜 • residualVec (1 : H →L[𝕜] H) u n)
      atTop (𝓝 x) := by
  simpa only [sum_apply, InnerProductSpace.rankOne_apply] using
    tendsto_sum_rankOne_residualVec_one_sot hu hexh x

/-- Unconditional norm-convergent reconstruction `HasSum (fun n ↦ ⟪E_n, x⟫_𝕜 • E_n) x` when
`R₀ = 1` and `residualLimit 1 u = 0`. -/
theorem hasSum_smul_residualVec_one {u : ℕ → H}
    (hu : ∀ n, ‖u n‖ = 1) (hexh : residualLimit (1 : H →L[𝕜] H) u = 0) (x : H) :
    HasSum (fun n ↦ ⟪residualVec (1 : H →L[𝕜] H) u n, x⟫_𝕜 • residualVec (1 : H →L[𝕜] H) u n) x :=
  by
  simpa only [InnerProductSpace.rankOne_apply] using
    hasSum_rankOne_residualVec_one_apply hu hexh x

end ConstructiveParsevalization

end Papers.arxiv_2512_00167
