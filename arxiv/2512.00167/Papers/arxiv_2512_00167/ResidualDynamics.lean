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

public import PaperLib.Analysis.PositiveTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2512_00167.ResidualUpdate

import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Canonical Dynamic Decomposition and Trace-Class Energy Identity

This module builds on `Papers.arxiv_2512_00167.ResidualUpdate` (and re-exports all update,
iteration, and strong-limit declarations from that module) to formalize the telescoping rank-one
series, trace-class scalar energy identity, inductive
uniqueness and canonical dynamic decomposition, and unit-norm sharpness and
`ℓ²(ℕ, ℂ)` exhaustion/partial-exhaustion witnesses under
standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00167

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace lp ComplexOrder

section PreHilbertHelpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma inner_self_eq_ofReal_re_of_isPositive {T : H →L[𝕜] H} (hT : T.IsPositive) (x : H) :
    ⟪x, T x⟫_𝕜 = ((RCLike.re ⟪x, T x⟫_𝕜 : ℝ) : 𝕜) :=
  (hT.isSymmetric.coe_re_inner_self_apply x).symm

private lemma inner_rankOne_self_apply (v x : H) :
    ⟪x, InnerProductSpace.rankOne 𝕜 v v x⟫_𝕜 = ((‖⟪v, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm x v, RCLike.mul_conj]
  norm_cast

end PreHilbertHelpers

section TelescopingAndEnergy

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Finite telescoping identity: for `0 ≤ R₀`, unit vectors `u n`, and any `N : ℕ`,
`R₀ - R_N = ∑ n ∈ Finset.range N, |E_n⟩⟨E_n|`. -/
theorem sub_residualSeq_eq_sum_rankOne {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (N : ℕ) :
    R₀ - residualSeq R₀ u N =
      ∑ n ∈ Finset.range N,
        InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc
      R₀ - residualSeq R₀ u (N + 1)
          = (R₀ - residualSeq R₀ u N) + (residualSeq R₀ u N - residualSeq R₀ u (N + 1)) := by abel
      _ = (∑ n ∈ Finset.range N,
            InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n)) +
          InnerProductSpace.rankOne 𝕜 (residualVec R₀ u N) (residualVec R₀ u N) := by
            rw [ih, residualSeq_sub_succ hR₀ hu N]
      _ = ∑ n ∈ Finset.range (N + 1),
            InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n) :=
            (Finset.sum_range_succ _ N).symm

private lemma re_inner_sub_residualSeq_eq_sum {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (N : ℕ) (x : H) :
    RCLike.re ⟪x, (R₀ - residualSeq R₀ u N) x⟫_𝕜 =
      ∑ n ∈ Finset.range N, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 := by
  rw [sub_residualSeq_eq_sum_rankOne hR₀ hu N, sum_apply, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_rankOne_self_apply, RCLike.ofReal_re]

/-- Exact real quadratic-form energy series: for `0 ≤ R₀`, unit vectors `u n`, and any `x : H`,
`‖⟪E_n, x⟫_𝕜‖²` sums to `RCLike.re ⟪x, (R₀ - R_∞) x⟫_𝕜`. -/
theorem hasSum_norm_inner_residualVec_sq {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    HasSum (fun n ↦ ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2)
      (RCLike.re ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).mpr ?_
  have hlim : Tendsto (fun N ↦ RCLike.re ⟪x, (R₀ - residualSeq R₀ u N) x⟫_𝕜) atTop
      (𝓝 (RCLike.re ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜)) := by
    simp only [sub_apply, inner_sub_right, map_sub]
    exact tendsto_const_nhds.sub (tendsto_re_inner_residualSeq hR₀ hu x)
  exact hlim.congr (fun N ↦ re_inner_sub_residualSeq_eq_sum hR₀ hu N x)

/-- `𝕜`-valued form of the quadratic-form energy series: `((‖⟪E_n, x⟫_𝕜‖² : ℝ) : 𝕜)` sums to
`⟪x, (R₀ - R_∞) x⟫_𝕜` over any `RCLike 𝕜`. -/
theorem hasSum_inner_residualVec_sq_toK {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    HasSum (fun n ↦ ((‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜))
      ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜 := by
  have hsub_pos : (R₀ - residualLimit R₀ u).IsPositive :=
    ContinuousLinearMap.le_def.mp (residualLimit_le_init hR₀ hu)
  rw [inner_self_eq_ofReal_re_of_isPositive hsub_pos x]
  exact (hasSum_norm_inner_residualVec_sq hR₀ hu x).mapL RCLike.ofRealLI.toContinuousLinearMap

/-- Summability of `n ↦ ‖⟪E_n, x⟫_𝕜‖²` for every `x : H`. -/
theorem summable_norm_inner_residualVec_sq {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    Summable (fun n ↦ ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2) :=
  (hasSum_norm_inner_residualVec_sq hR₀ hu x).summable

/-- Absolute summability of `n ↦ ‖⟪E_n, x⟫_𝕜‖²` for every `x : H`. -/
theorem summable_abs_norm_inner_residualVec_sq {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    Summable (fun n ↦ |‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2|) :=
  (summable_norm_inner_residualVec_sq hR₀ hu x).abs

/-- `tsum` form of the real quadratic-form energy identity:
`RCLike.re ⟪x, (R₀ - R_∞) x⟫_𝕜 = ∑' n, ‖⟪E_n, x⟫_𝕜‖²`. -/
theorem re_inner_sub_residualLimit_eq_tsum {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    RCLike.re ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜 = ∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 :=
  (hasSum_norm_inner_residualVec_sq hR₀ hu x).tsum_eq.symm

/-- `𝕜`-valued `tsum` form of the quadratic-form energy identity:
`⟪x, (R₀ - R_∞) x⟫_𝕜 = ((∑' n, ‖⟪E_n, x⟫_𝕜‖² : ℝ) : 𝕜)`. -/
theorem inner_sub_residualLimit_eq_tsum {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜 =
      ((∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  have hsub_pos : (R₀ - residualLimit R₀ u).IsPositive :=
    ContinuousLinearMap.le_def.mp (residualLimit_le_init hR₀ hu)
  rw [inner_self_eq_ofReal_re_of_isPositive hsub_pos x, re_inner_sub_residualLimit_eq_tsum hR₀ hu x]

/-- Strong operator convergence along `Finset.range N` of the rank-one partial sums to
`R₀ - R_∞`. -/
theorem tendsto_sum_rankOne_residualVec_sot {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    Tendsto (fun N ↦ (∑ n ∈ Finset.range N,
      InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n)) x)
      atTop (𝓝 ((R₀ - residualLimit R₀ u) x)) := by
  have hlim : Tendsto (fun N ↦ (R₀ - residualSeq R₀ u N) x) atTop
      (𝓝 ((R₀ - residualLimit R₀ u) x)) := by
    simpa only [sub_apply] using tendsto_const_nhds.sub (tendsto_residualSeq_sot hR₀ hu x)
  exact hlim.congr fun N ↦ congr($(sub_residualSeq_eq_sum_rankOne hR₀ hu N) x)

/-- Unconditional strong operator summability of `|E_n⟩⟨E_n|` to `R₀ - R_∞`: for every `x : H`,
`HasSum (fun n ↦ |E_n⟩⟨E_n| x) ((R₀ - R_∞) x)`. -/
theorem hasSum_rankOne_residualVec_apply {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    HasSum (fun n ↦ InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n) x)
      ((R₀ - residualLimit R₀ u) x) := by
  let A : ℕ → H →L[𝕜] H := fun n ↦
    InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n)
  have hA_pos : ∀ n, 0 ≤ A n := fun n ↦
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (InnerProductSpace.isPositive_rankOne_self (residualVec R₀ u n))
  have hB_sa : IsSelfAdjoint (R₀ - residualLimit R₀ u) :=
    (ContinuousLinearMap.le_def.mp (residualLimit_le_init hR₀ hu)).isSelfAdjoint
  have hbdd : ∀ s : Finset ℕ, ∑ n ∈ s, A n ≤ R₀ - residualLimit R₀ u := fun s ↦ by
    let N : ℕ := s.sup id + 1
    have hsub : s ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    calc
      ∑ n ∈ s, A n ≤ ∑ n ∈ Finset.range N, A n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hA_pos n
      _ = R₀ - residualSeq R₀ u N := (sub_residualSeq_eq_sum_rankOne hR₀ hu N).symm
      _ ≤ R₀ - residualLimit R₀ u := sub_le_sub_left (residualLimit_le_residualSeq hR₀ hu N) R₀
  obtain ⟨S, -, -, hS_sum⟩ :=
    ContinuousLinearMap.exists_hasSum_of_nonneg_finset_sum_le hB_sa hA_pos hbdd
  have hS_nat : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, A n) x) atTop (𝓝 (S x)) := by
    simpa only [sum_apply] using (hS_sum x).tendsto_sum_nat
  have hS_eq : S x = (R₀ - residualLimit R₀ u) x :=
    tendsto_nhds_unique hS_nat (tendsto_sum_rankOne_residualVec_sot hR₀ hu x)
  exact hS_eq ▸ hS_sum x

/-- Polarized inner-product expansion: for `0 ≤ R₀`, unit vectors `u n`, and all `x, y : H`,
`⟪x, E_n⟫_𝕜 * ⟪E_n, y⟫_𝕜` sums unconditionally to `⟪x, (R₀ - R_∞) y⟫_𝕜`. -/
theorem hasSum_inner_mul_inner_residualVec {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (x y : H) :
    HasSum (fun n ↦ ⟪x, residualVec R₀ u n⟫_𝕜 * ⟪residualVec R₀ u n, y⟫_𝕜)
      ⟪x, (R₀ - residualLimit R₀ u) y⟫_𝕜 := by
  refine ((hasSum_rankOne_residualVec_apply hR₀ hu y).mapL (innerSL 𝕜 x)).congr_fun fun n ↦ ?_
  simp only [innerSL_apply_apply, InnerProductSpace.inner_right_rankOne_apply]

end TelescopingAndEnergy

section TraceClassEnergy

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- If `0 ≤ R₀` is trace-class and each `u n` is a unit vector, every iterate `R_n` belongs to the
trace-class ideal. -/
theorem residualSeq_mem_traceClass {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (n : ℕ) :
    residualSeq R₀ u n ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
  ContinuousLinearMap.mem_traceClass_of_nonneg_of_le
    (residualSeq_nonneg hR₀ hu n) (residualSeq_le_init hR₀ hu n) htr

/-- If `0 ≤ R₀` is trace-class and each `u n` is a unit vector, the strong limit `R_∞` belongs to
the trace-class ideal. -/
theorem residualLimit_mem_traceClass {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    residualLimit R₀ u ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
  ContinuousLinearMap.mem_traceClass_of_nonneg_of_le
    (residualLimit_nonneg R₀ u) (residualLimit_le_init hR₀ hu) htr

/-- If `0 ≤ R₀` is trace-class and each `u n` is a unit vector, the defect operator `R₀ - R_∞`
belongs to the trace-class ideal. -/
theorem sub_residualLimit_mem_traceClass {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    R₀ - residualLimit R₀ u ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
  Submodule.sub_mem _ htr (residualLimit_mem_traceClass hR₀ hu htr)

private lemma operatorTrace_sub_of_mem_traceClass {A B : H →L[𝕜] H}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hB : B ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (A - B).operatorTrace = A.operatorTrace - B.operatorTrace := by
  have hadd := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (Submodule.sub_mem _ hA hB)
    hB
  rw [sub_add_cancel] at hadd
  exact eq_sub_of_add_eq hadd.symm

private lemma re_operatorTrace_sub_residualSeq_eq_sum {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (N : ℕ) :
    RCLike.re (R₀ - residualSeq R₀ u N).operatorTrace =
      ∑ n ∈ Finset.range N, ‖residualVec R₀ u n‖ ^ 2 := by
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hdiag : ∀ n : ℕ,
      (InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n)
        (residualVec R₀ u n)).HasSummableDiagonalTrace b₀ := fun n ↦
    ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (ContinuousLinearMap.rankOne_mem_traceClass _ _) b₀
  rw [sub_residualSeq_eq_sum_rankOne hR₀ hu N,
    ContinuousLinearMap.operatorTrace_finset_sum (fun n _ ↦ hdiag n), map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

/-- Trace-class scalar energy series (real part): for positive trace-class `R₀` and unit vectors
`u n`, `‖E_n‖²` sums to `RCLike.re (R₀ - R_∞).operatorTrace`. -/
theorem hasSum_norm_residualVec_sq_re_operatorTrace {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    HasSum (fun n ↦ ‖residualVec R₀ u n‖ ^ 2)
      (RCLike.re (R₀ - residualLimit R₀ u).operatorTrace) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).mpr ?_
  have hlim_seq : Tendsto (fun N ↦ RCLike.re (residualSeq R₀ u N).operatorTrace) atTop
      (𝓝 (RCLike.re (residualLimit R₀ u).operatorTrace)) :=
    ContinuousLinearMap.tendsto_re_operatorTrace_of_antitone_sot
      (antitone_residualSeq hR₀ hu) (residualSeq_nonneg hR₀ hu) (by simpa using htr)
      (tendsto_residualSeq_sot hR₀ hu)
  have hsub_inf : RCLike.re (R₀ - residualLimit R₀ u).operatorTrace =
      RCLike.re R₀.operatorTrace - RCLike.re (residualLimit R₀ u).operatorTrace := by
    rw [operatorTrace_sub_of_mem_traceClass htr (residualLimit_mem_traceClass hR₀ hu htr), map_sub]
  have hlim_diff : Tendsto (fun N ↦ RCLike.re (R₀ - residualSeq R₀ u N).operatorTrace) atTop
      (𝓝 (RCLike.re (R₀ - residualLimit R₀ u).operatorTrace)) := by
    rw [hsub_inf]
    refine (tendsto_const_nhds.sub hlim_seq).congr fun N ↦ ?_
    rw [operatorTrace_sub_of_mem_traceClass htr (residualSeq_mem_traceClass hR₀ hu htr N), map_sub]
  exact hlim_diff.congr (fun N ↦ re_operatorTrace_sub_residualSeq_eq_sum hR₀ hu N)

/-- `𝕜`-valued form of the trace-class scalar energy series: `((‖E_n‖² : ℝ) : 𝕜)` sums to
`(R₀ - R_∞).operatorTrace`. -/
theorem hasSum_norm_residualVec_sq_operatorTrace {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    HasSum (fun n ↦ ((‖residualVec R₀ u n‖ ^ 2 : ℝ) : 𝕜))
      (R₀ - residualLimit R₀ u).operatorTrace := by
  have hpos : (R₀ - residualLimit R₀ u).IsPositive :=
    ContinuousLinearMap.le_def.mp (residualLimit_le_init hR₀ hu)
  rw [hpos.operatorTrace_eq_ofReal_re]
  exact (hasSum_norm_residualVec_sq_re_operatorTrace hR₀ hu htr).mapL
    RCLike.ofRealLI.toContinuousLinearMap

/-- Summability of `n ↦ ‖E_n‖²` when `0 ≤ R₀` is trace-class and each `u n` is a unit vector. -/
theorem summable_norm_residualVec_sq {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    Summable (fun n ↦ ‖residualVec R₀ u n‖ ^ 2) :=
  (hasSum_norm_residualVec_sq_re_operatorTrace hR₀ hu htr).summable

/-- Absolute summability of `n ↦ ‖E_n‖²` when `0 ≤ R₀` is trace-class and each `u n` is a unit
vector. -/
theorem summable_abs_norm_residualVec_sq {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    Summable (fun n ↦ |‖residualVec R₀ u n‖ ^ 2|) :=
  (summable_norm_residualVec_sq hR₀ hu htr).abs

/-- Real-part trace defect identity: `RCLike.re (R₀ - R_∞).operatorTrace = ∑' n, ‖E_n‖²`. -/
theorem re_operatorTrace_sub_residualLimit_eq_tsum {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    RCLike.re (R₀ - residualLimit R₀ u).operatorTrace = ∑' n, ‖residualVec R₀ u n‖ ^ 2 :=
  (hasSum_norm_residualVec_sq_re_operatorTrace hR₀ hu htr).tsum_eq.symm

/-- Scalar trace defect identity: `(R₀ - R_∞).operatorTrace = ((∑' n, ‖E_n‖² : ℝ) : 𝕜)`. -/
theorem operatorTrace_sub_residualLimit_eq_tsum {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (R₀ - residualLimit R₀ u).operatorTrace = ((∑' n, ‖residualVec R₀ u n‖ ^ 2 : ℝ) : 𝕜) := by
  have hpos : (R₀ - residualLimit R₀ u).IsPositive :=
    ContinuousLinearMap.le_def.mp (residualLimit_le_init hR₀ hu)
  rw [hpos.operatorTrace_eq_ofReal_re, re_operatorTrace_sub_residualLimit_eq_tsum hR₀ hu htr]

/-- Trace energy upper bound: `∑' n, ‖E_n‖² ≤ RCLike.re R₀.operatorTrace`. -/
theorem tsum_norm_residualVec_sq_le_re_operatorTrace {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (∑' n, ‖residualVec R₀ u n‖ ^ 2) ≤ RCLike.re R₀.operatorTrace := by
  rw [← re_operatorTrace_sub_residualLimit_eq_tsum hR₀ hu htr,
    operatorTrace_sub_of_mem_traceClass htr (residualLimit_mem_traceClass hR₀ hu htr), map_sub]
  linarith [(isPositive_residualLimit R₀ u).re_operatorTrace_nonneg]

end TraceClassEnergy

section CanonicalDecomposition

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Inductive uniqueness of the residual operators, positive square roots, residual vectors, and
rank-one terms determined by `R₀` and `u`. -/
theorem eq_residualSeq_and_residualVec_of_posSqrt_step
    {R₀ : H →L[𝕜] H} {u : ℕ → H} {R' S : ℕ → H →L[𝕜] H} {E' : ℕ → H}
    (hR'0 : R' 0 = R₀)
    (hS_pos : ∀ n, 0 ≤ S n)
    (hS_sq : ∀ n, S n ∘L S n = R' n)
    (hE' : ∀ n, E' n = S n (u n))
    (hstep : ∀ n, R' (n + 1) = S n ∘L (1 - InnerProductSpace.rankOne 𝕜 (u n) (u n)) ∘L S n) :
    ∀ n, R' n = residualSeq R₀ u n ∧
      S n = (residualSeq R₀ u n).posSqrt ∧
      E' n = residualVec R₀ u n ∧
      InnerProductSpace.rankOne 𝕜 (E' n) (E' n) =
        InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n) := by
  have hR'_nonneg : ∀ n, 0 ≤ R' n := fun n ↦ by
    rw [← hS_sq n, ContinuousLinearMap.nonneg_iff_isPositive]
    have hsa : ContinuousLinearMap.adjoint (S n) = S n :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (hS_pos n)).isSelfAdjoint.adjoint_eq
    simpa only [hsa] using ContinuousLinearMap.isPositive_adjoint_comp_self (S n)
  have hS_eq : ∀ n, S n = (R' n).posSqrt := fun n ↦
    ((R' n).eq_posSqrt_iff (hR'_nonneg n)).mpr ⟨hS_pos n, hS_sq n⟩
  have hR'_eq : ∀ n, R' n = residualSeq R₀ u n := fun n ↦ by
    induction n with
    | zero => rw [residualSeq_zero]; exact hR'0
    | succ n ih => rw [hstep n, hS_eq n, ih, ← residualUpdate_def, ← residualSeq_succ]
  intro n
  have hn := hR'_eq n
  have hSn : S n = (residualSeq R₀ u n).posSqrt := by rw [hS_eq n, hn]
  have hEn : E' n = residualVec R₀ u n := by rw [hE' n, hSn, residualVec_def]
  exact ⟨hn, hSn, hEn, by rw [hEn]⟩

/-- Canonical dynamic decomposition of a positive operator `R₀` along a sequence of unit vectors
`u : ℕ → H`:
1. `R_n ↓ R_∞` in the Loewner order (`IsGLB`) and `R_n → R_∞` in the strong operator topology;
2. `⟪x, (R₀ - R_∞) x⟫_𝕜 = ∑' n, ‖⟪E_n, x⟫_𝕜‖²` with convergent series for every `x : H`;
3. `R₀ - R_∞ = ∑' n, |E_n⟩⟨E_n|` in the strong operator topology;
4. the operators `R_n`, square roots `R_n^{1/2}`, vectors `E_n`, and rank-one terms `|E_n⟩⟨E_n|`
   are uniquely determined by `R₀` and `u`. -/
theorem canonical_dynamic_decomposition {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    (Antitone (residualSeq R₀ u) ∧
      (∀ n, residualLimit R₀ u ≤ residualSeq R₀ u n) ∧
      IsGLB (Set.range (residualSeq R₀ u)) (residualLimit R₀ u) ∧
      ∀ x : H, Tendsto (fun n ↦ residualSeq R₀ u n x) atTop (𝓝 (residualLimit R₀ u x))) ∧
    (∀ x : H, HasSum (fun n ↦ ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2)
        (RCLike.re ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜) ∧
      ⟪x, (R₀ - residualLimit R₀ u) x⟫_𝕜 =
        ((∑' n, ‖⟪residualVec R₀ u n, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) ∧
    (∀ x : H, HasSum
      (fun n ↦ InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n) x)
      ((R₀ - residualLimit R₀ u) x)) ∧
    (∀ (R' S : ℕ → H →L[𝕜] H) (E' : ℕ → H),
      R' 0 = R₀ → (∀ n, 0 ≤ S n) → (∀ n, S n ∘L S n = R' n) →
      (∀ n, E' n = S n (u n)) →
      (∀ n, R' (n + 1) = S n ∘L (1 - InnerProductSpace.rankOne 𝕜 (u n) (u n)) ∘L S n) →
      ∀ n, R' n = residualSeq R₀ u n ∧
        S n = (residualSeq R₀ u n).posSqrt ∧
        E' n = residualVec R₀ u n ∧
        InnerProductSpace.rankOne 𝕜 (E' n) (E' n) =
          InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n)) :=
  ⟨⟨antitone_residualSeq hR₀ hu, residualLimit_le_residualSeq hR₀ hu,
      isGLB_residualLimit hR₀ hu, tendsto_residualSeq_sot hR₀ hu⟩,
    fun x ↦ ⟨hasSum_norm_inner_residualVec_sq hR₀ hu x, inner_sub_residualLimit_eq_tsum hR₀ hu x⟩,
    hasSum_rankOne_residualVec_apply hR₀ hu,
    fun _ _ _ h0 hSp hSsq hE hst ↦
      eq_residualSeq_and_residualVec_of_posSqrt_step h0 hSp hSsq hE hst⟩

/-- Trace-class addendum to the canonical dynamic decomposition: when `0 ≤ R₀` is trace-class and
each `u n` is a unit vector, `(R₀ - R_∞).operatorTrace = ∑' n, ‖E_n‖²` with convergent scalar
energy series. -/
theorem canonical_dynamic_decomposition_trace {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    HasSum (fun n ↦ ‖residualVec R₀ u n‖ ^ 2)
        (RCLike.re (R₀ - residualLimit R₀ u).operatorTrace) ∧
      (R₀ - residualLimit R₀ u).operatorTrace = ((∑' n, ‖residualVec R₀ u n‖ ^ 2 : ℝ) : 𝕜) :=
  ⟨hasSum_norm_residualVec_sq_re_operatorTrace hR₀ hu htr,
    operatorTrace_sub_residualLimit_eq_tsum hR₀ hu htr⟩

end CanonicalDecomposition

section InfiniteDimensionalWitness

/-- Sharpness of the unit-norm hypothesis `‖u‖ = 1`: on `EuclideanSpace ℂ (Fin 2)` there exist a
positive operator `R` and a vector `u` with `1 < ‖u‖` such that `residualUpdate u R` is not
positive in the Loewner order. -/
theorem exists_not_nonneg_residualUpdate_of_norm_gt_one :
    ∃ (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (u : EuclideanSpace ℂ (Fin 2)),
      0 ≤ R ∧ 1 < ‖u‖ ∧ ¬ 0 ≤ residualUpdate u R := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let u : EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hu_norm : ‖u‖ = 2 := by simp [u, norm_smul, he₀]
  refine ⟨1, u, ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one,
    by linarith, fun hpos ↦ ?_⟩
  have hre : 0 ≤ RCLike.re ⟪u, residualUpdate u (1 : _ →L[ℂ] _) u⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).re_inner_nonneg_right u
  rw [residualUpdate_eq_sub_rankOne
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one) u,
    ContinuousLinearMap.posSqrt_one] at hre
  simp only [sub_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply, inner_sub_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm] at hre
  norm_num at hre

private theorem geomHalfNNSeq_antitone : Antitone (fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ n) :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) h

private noncomputable def geomDiagCoeff (p : ℕ → Prop) [DecidablePred p] : ℓ^∞(ℕ, ℂ) :=
  ⟨fun k ↦ if p k then (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) else 0, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (by norm_num)
    · simp⟩⟩

private noncomputable def geomDiagSqrtCoeff (p : ℕ → Prop) [DecidablePred p] : ℓ^∞(ℕ, ℂ) :=
  ⟨fun k ↦ if p k then (Real.sqrt ((2⁻¹ : ℝ) ^ k) : ℂ) else 0, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (pow_le_one₀ (by positivity) (by norm_num))
    · simp⟩⟩

private noncomputable def geomDiagOp (p : ℕ → Prop) [DecidablePred p] :
    ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
  lp.diagonalCLM (p := 2) (geomDiagCoeff p)

private lemma geomDiagOp_nonneg (p : ℕ → Prop) [DecidablePred p] : 0 ≤ geomDiagOp p := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, geomDiagOp, lp.isPositive_diagonalCLM_iff]
  intro k
  change 0 ≤ if p k then (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) else 0
  split_ifs <;> [exact_mod_cast (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k); rfl]

private lemma posSqrt_geomDiagOp (p : ℕ → Prop) [DecidablePred p] :
    (geomDiagOp p).posSqrt = lp.diagonalCLM (p := 2) (geomDiagSqrtCoeff p) := by
  refine (((geomDiagOp p).eq_posSqrt_iff (geomDiagOp_nonneg p)).mpr ⟨?_, ?_⟩).symm
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, lp.isPositive_diagonalCLM_iff]
    intro k
    change 0 ≤ if p k then (Real.sqrt ((2⁻¹ : ℝ) ^ k) : ℂ) else 0
    split_ifs <;> [exact_mod_cast Real.sqrt_nonneg _; rfl]
  · ext x k
    simp only [ContinuousLinearMap.comp_apply, lp.diagonalCLM_apply, geomDiagOp,
      geomDiagCoeff, geomDiagSqrtCoeff]
    change (if p k then (Real.sqrt ((2⁻¹ : ℝ) ^ k) : ℂ) else 0) *
        ((if p k then (Real.sqrt ((2⁻¹ : ℝ) ^ k) : ℂ) else 0) * x k) =
      (if p k then (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) else 0) * x k
    split_ifs
    · rw [← mul_assoc]
      norm_cast
      rw [Real.mul_self_sqrt (by positivity)]
    · simp

private lemma residualUpdate_geomDiagOp_basis (p : ℕ → Prop) [DecidablePred p] (m : ℕ)
    (hm : p m) :
    (geomDiagOp p).posSqrt (lp.single 2 m (1 : ℂ)) =
      (Real.sqrt ((2⁻¹ : ℝ) ^ m) : ℂ) • lp.single 2 m (1 : ℂ) ∧
    residualUpdate (lp.single 2 m (1 : ℂ)) (geomDiagOp p) =
      geomDiagOp (fun k ↦ p k ∧ k ≠ m) := by
  have hsqrt_em : (geomDiagOp p).posSqrt (lp.single 2 m (1 : ℂ)) =
      (Real.sqrt ((2⁻¹ : ℝ) ^ m) : ℂ) • lp.single 2 m (1 : ℂ) := by
    rw [posSqrt_geomDiagOp, lp.diagonalCLM_single]
    have hcoeff : geomDiagSqrtCoeff p m = (Real.sqrt ((2⁻¹ : ℝ) ^ m) : ℂ) := by
      change (if p m then (Real.sqrt ((2⁻¹ : ℝ) ^ m) : ℂ) else 0) = _
      simp [hm]
    rw [hcoeff, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
  refine ⟨hsqrt_em, ?_⟩
  rw [residualUpdate_eq_sub_rankOne (geomDiagOp_nonneg p), hsqrt_em]
  ext x k
  simp only [sub_apply, InnerProductSpace.rankOne_apply, inner_smul_left, lp.inner_single_left,
    RCLike.inner_apply, map_one, mul_one, Complex.conj_ofReal, geomDiagOp, lp.diagonalCLM_apply,
    geomDiagCoeff, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, Pi.single_apply]
  change (if p k then (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) else 0) * x k -
      (Real.sqrt ((2⁻¹ : ℝ) ^ m) : ℂ) * x m *
        ((Real.sqrt ((2⁻¹ : ℝ) ^ m) : ℂ) * if k = m then 1 else 0) =
    (if p k ∧ k ≠ m then (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) else 0) * x k
  by_cases hkm : k = m
  · subst hkm
    simp only [hm, ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_one, zero_mul]
    have hsq : (Real.sqrt ((2⁻¹ : ℝ) ^ k) : ℂ) * (Real.sqrt ((2⁻¹ : ℝ) ^ k) : ℂ) =
        (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (by positivity)
    rw [mul_right_comm, hsq, sub_self]
  · simp [hkm]

private lemma norm_geomDiagOp_le_of_vanish_below (p : ℕ → Prop) [DecidablePred p] (M : ℕ)
    (hvan : ∀ k < M, ¬ p k) : ‖geomDiagOp p‖ ≤ (2⁻¹ : ℝ) ^ M := by
  rw [geomDiagOp, lp.norm_diagonalCLM]
  refine lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_
  change ‖if p k then (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) else 0‖ ≤ (2⁻¹ : ℝ) ^ M
  split_ifs with hpk
  · have hMk : M ≤ k := not_lt.mp fun hlt ↦ hvan k hlt hpk
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hMk
  · simp only [norm_zero]
    positivity

/-- Concrete infinite-dimensional witness on `ℓ²(ℕ, ℂ)` exhibiting both complete exhaustion and
nontrivial residual limit on the geometric diagonal trace-class positive operator
`D (e_n) = 2⁻ⁿ • e_n`:
- under the full standard basis `u_n = e_n`, `residualLimit D u = 0` and
  `∑' n, ‖residualVec D u n‖² = 2 = RCLike.re D.operatorTrace`;
- under the even-index basis subsequence `v_n = e_{2n}`, `residualLimit D v ≠ 0` and
  `0 < RCLike.re (residualLimit D v).operatorTrace < RCLike.re D.operatorTrace`. -/
theorem exists_lp_diagonal_exhaustion_and_partial_witness :
    ∃ (D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) (u v : ℕ → ℓ^2(ℕ, ℂ)),
      0 ≤ D ∧
      D ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      (∀ n, ‖u n‖ = 1) ∧ (∀ n, ‖v n‖ = 1) ∧
      residualLimit D u = 0 ∧ (∑' n, ‖residualVec D u n‖ ^ 2) = 2 ∧
      RCLike.re D.operatorTrace = 2 ∧ residualLimit D v ≠ 0 ∧
      0 < RCLike.re (residualLimit D v).operatorTrace ∧
      RCLike.re (residualLimit D v).operatorTrace < RCLike.re D.operatorTrace := by
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ geomHalfNNSeq_antitone
  let D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let e : ℕ → ℓ^2(ℕ, ℂ) := fun n ↦ lp.single 2 n (1 : ℂ)
  let v : ℕ → ℓ^2(ℕ, ℂ) := fun n ↦ e (2 * n)
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by simp [e]
  have hv_norm : ∀ n, ‖v n‖ = 1 := fun n ↦ he_norm (2 * n)
  have hD_eq_geom : D = geomDiagOp (fun _ ↦ True) := by
    ext x k
    simp [D, d, geomDiagOp, geomDiagCoeff]
  have hD_pos : 0 ≤ D := hD_eq_geom ▸ geomDiagOp_nonneg (fun _ ↦ True)
  have hsing (n : ℕ) : D.singularValue n = (2⁻¹ : ℝ≥0) ^ n :=
    lp.singularValue_diagonalCLM_ofAntitone geomHalfNNSeq_antitone n
  have hgeom_nn : Summable fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ n :=
    NNReal.summable_coe.mp (by
      push_cast
      exact summable_geometric_of_lt_one (by positivity) (by norm_num))
  have hD_tc : D ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
    rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]
    exact hgeom_nn.congr fun n ↦ (hsing n).symm
  -- Part (a): Full basis `e`
  have hseq_full : ∀ N : ℕ, residualSeq D e N = geomDiagOp (fun k ↦ N ≤ k) := fun N ↦ by
    induction N with
    | zero =>
      rw [residualSeq_zero, hD_eq_geom]
      ext x k
      simp [geomDiagOp, geomDiagCoeff]
    | succ N ih =>
      rw [residualSeq_succ, ih, (residualUpdate_geomDiagOp_basis (fun k ↦ N ≤ k) N le_rfl).2]
      ext x k
      simp only [geomDiagOp, lp.diagonalCLM_apply, geomDiagCoeff,
        show (N ≤ k ∧ k ≠ N) ↔ N + 1 ≤ k by omega]
  have hvec_full : ∀ n : ℕ, ‖residualVec D e n‖ ^ 2 = (2⁻¹ : ℝ) ^ n := fun n ↦ by
    rw [residualVec_def, hseq_full n,
      (residualUpdate_geomDiagOp_basis (fun k ↦ n ≤ k) n le_rfl).1,
      norm_smul, he_norm n, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hlim_full_sot : ∀ x : ℓ^2(ℕ, ℂ),
      Tendsto (fun N ↦ residualSeq D e N x) atTop (𝓝 ((0 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) x)) :=
    fun x ↦ by
      simp only [zero_apply]
      refine squeeze_zero_norm (a := fun N ↦ (2⁻¹ : ℝ) ^ N * ‖x‖) (fun N ↦ ?_) ?_
      · rw [hseq_full N]
        exact (geomDiagOp (fun k ↦ N ≤ k)).le_of_opNorm_le
          (norm_geomDiagOp_le_of_vanish_below _ N (fun k hk hle ↦ by omega)) x
      · simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const ‖x‖
  have hRinf_full : residualLimit D e = 0 :=
    (eq_residualLimit_of_tendsto_sot hD_pos he_norm hlim_full_sot).symm
  have htsum_full : (∑' n, ‖residualVec D e n‖ ^ 2) = 2 := by
    simp_rw [hvec_full]
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have hD_tr_re : RCLike.re D.operatorTrace = 2 := by
    have htr_eq := re_operatorTrace_sub_residualLimit_eq_tsum hD_pos he_norm hD_tc
    rwa [hRinf_full, sub_zero, htsum_full] at htr_eq
  -- Part (b): Even-index basis `v n = e (2 * n)`
  have hseq_even : ∀ N : ℕ,
      residualSeq D v N = geomDiagOp (fun k ↦ ∀ m < N, k ≠ 2 * m) := fun N ↦ by
    induction N with
    | zero =>
      rw [residualSeq_zero, hD_eq_geom]
      ext x k
      simp [geomDiagOp, geomDiagCoeff]
    | succ N ih =>
      have hmem : ∀ m < N, 2 * N ≠ 2 * m := by omega
      rw [residualSeq_succ, ih,
        (residualUpdate_geomDiagOp_basis (fun k ↦ ∀ m < N, k ≠ 2 * m) (2 * N) hmem).2]
      ext x k
      have hiff : ((∀ m < N, k ≠ 2 * m) ∧ k ≠ 2 * N) ↔ ∀ m < N + 1, k ≠ 2 * m := by
        simp only [Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]
      simp only [geomDiagOp, lp.diagonalCLM_apply, geomDiagCoeff, hiff]
  let Dodd : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := geomDiagOp (fun k ↦ k % 2 = 1)
  have hdiff_even : ∀ N : ℕ,
      residualSeq D v N - Dodd = geomDiagOp (fun k ↦ k % 2 = 0 ∧ 2 * N ≤ k) := fun N ↦ by
    rw [hseq_even N]
    ext x k
    simp only [Dodd, geomDiagOp, sub_apply, lp.diagonalCLM_apply, geomDiagCoeff, lp.coeFn_sub,
      Pi.sub_apply]
    change (if ∀ m < N, k ≠ 2 * m then (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) else 0) * x k -
        (if k % 2 = 1 then (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) else 0) * x k =
      (if k % 2 = 0 ∧ 2 * N ≤ k then (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) else 0) * x k
    split_ifs with h1 h2 h3
    · exact absurd h2 (by omega)
    · ring
    · ring
    · exact absurd (h1 (k / 2) (by omega)) (by omega)
    · exact absurd ‹k % 2 = 1› (by omega)
    · exact absurd (fun m _ ↦ by omega) h1
    · exact absurd (fun m hm ↦ by omega) h1
    · ring
  have hlim_even_sot : ∀ x : ℓ^2(ℕ, ℂ),
      Tendsto (fun N ↦ residualSeq D v N x) atTop (𝓝 (Dodd x)) := fun x ↦ by
    have hdiff : Tendsto (fun N ↦ (residualSeq D v N - Dodd) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N ↦ (2⁻¹ : ℝ) ^ N * ‖x‖) (fun N ↦ ?_) ?_
      · rw [hdiff_even N]
        have hle2N : ‖geomDiagOp (fun k ↦ k % 2 = 0 ∧ 2 * N ≤ k)‖ ≤ (2⁻¹ : ℝ) ^ (2 * N) :=
          norm_geomDiagOp_le_of_vanish_below _ (2 * N) (fun k hk ⟨_, h2⟩ ↦ by omega)
        exact (geomDiagOp _).le_of_opNorm_le
          (hle2N.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))) x
      · simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const ‖x‖
    simpa only [sub_apply, zero_add, sub_add_cancel] using
      hdiff.add (tendsto_const_nhds (x := Dodd x))
  have hRinf_even : residualLimit D v = Dodd :=
    (eq_residualLimit_of_tendsto_sot hD_pos hv_norm hlim_even_sot).symm
  have hRinf_even_ne : residualLimit D v ≠ 0 := by
    rw [hRinf_even]
    intro h0
    have h1 := congr($h0 (e 1))
    simp only [Dodd, geomDiagOp, e, lp.diagonalCLM_single, zero_apply] at h1
    have h1' := congr(($h1 : ℕ → ℂ) 1)
    simp only [geomDiagCoeff, lp.single_apply, Pi.single_eq_same, lp.coeFn_zero, Pi.zero_apply]
      at h1'
    change (if (1 : ℕ) % 2 = 1 then (((2⁻¹ : ℝ) ^ (1 : ℕ) : ℝ) : ℂ) else 0) * 1 = 0 at h1'
    norm_num at h1'
  have hRinf_even_tr_pos : 0 < RCLike.re (residualLimit D v).operatorTrace :=
    ((isPositive_residualLimit D v).re_operatorTrace_pos_iff
      (residualLimit_mem_traceClass hD_pos hv_norm hD_tc)).mpr hRinf_even_ne
  have hvec_even0 : ‖residualVec D v 0‖ ^ 2 = 1 := by
    rw [residualVec_def, residualSeq_zero, hD_eq_geom]
    change ‖(geomDiagOp (fun _ ↦ True)).posSqrt (e 0)‖ ^ 2 = 1
    rw [(residualUpdate_geomDiagOp_basis (fun _ ↦ True) 0 trivial).1, pow_zero, Real.sqrt_one,
      Complex.ofReal_one, one_smul, he_norm 0, one_pow]
  have htsum_even_pos : 0 < ∑' n, ‖residualVec D v n‖ ^ 2 :=
    lt_of_lt_of_le (by linarith [hvec_even0])
      ((summable_norm_residualVec_sq hD_pos hv_norm hD_tc).le_tsum 0 (fun _ _ ↦ sq_nonneg _))
  have hRinf_even_tr_lt : RCLike.re (residualLimit D v).operatorTrace <
      RCLike.re D.operatorTrace := by
    have htr_sub := re_operatorTrace_sub_residualLimit_eq_tsum hD_pos hv_norm hD_tc
    rw [operatorTrace_sub_of_mem_traceClass hD_tc
      (residualLimit_mem_traceClass hD_pos hv_norm hD_tc), map_sub] at htr_sub
    linarith
  exact ⟨D, e, v, hD_pos, hD_tc, he_norm, hv_norm, hRinf_full, htsum_full, hD_tr_re,
    hRinf_even_ne, hRinf_even_tr_pos, hRinf_even_tr_lt⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2512_00167
