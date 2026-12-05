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

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Residual-Weighted Rank-One Update and Monotone Iteration

This module formalizes the multiplicative residual-weighted rank-one update
`Φ_u(R) = R^{1/2} (1 - |u⟩⟨u|) R^{1/2}` on bounded positive operators on a Hilbert space and
establishes its positive-cone invariance, Loewner monotonicity, rank-one step structure, and
strong operator convergence to a unique limiting positive operator `R_∞` under standard Lean
axioms.

## Main declarations

- **Residual-weighted rank-one update** (`\label{sec:2}`, Remark 2.2):
  - `Papers.arxiv_2512_00167.residualUpdate`, `Papers.arxiv_2512_00167.residualUpdate_def`,
    `Papers.arxiv_2512_00167.residualUpdate_zero_right`,
    `Papers.arxiv_2512_00167.residualUpdate_zero_left`,
    `Papers.arxiv_2512_00167.isSelfAdjoint_residualUpdate`.
  - `Papers.arxiv_2512_00167.residualUpdate_eq_sub_rankOne`,
    `Papers.arxiv_2512_00167.sub_residualUpdate_eq_rankOne`,
    `Papers.arxiv_2512_00167.inner_residualUpdate_self`,
    `Papers.arxiv_2512_00167.re_inner_residualUpdate_self`.
  - `Papers.arxiv_2512_00167.range_sub_residualUpdate_eq_span`,
    `Papers.arxiv_2512_00167.range_sub_residualUpdate_le_range_posSqrt`,
    `Papers.arxiv_2512_00167.finiteDimensional_range_sub_residualUpdate`,
    `Papers.arxiv_2512_00167.finrank_range_sub_residualUpdate_le_one`,
    `Papers.arxiv_2512_00167.posSqrt_apply_ne_zero_iff_notMem_ker`,
    `Papers.arxiv_2512_00167.finrank_range_sub_residualUpdate_eq_one_of_notMem_ker`,
    `Papers.arxiv_2512_00167.finrank_range_sub_residualUpdate_eq_one_iff`.
  - `Papers.arxiv_2512_00167.residualUpdate_nonneg`,
    `Papers.arxiv_2512_00167.isPositive_residualUpdate`,
    `Papers.arxiv_2512_00167.residualUpdate_le_self`,
    `Papers.arxiv_2512_00167.residualUpdate_nonneg_and_le`.
- **Iterated residual dynamics and strong operator limit** (`\label{sec:3}`, `\eqref{eq:3-1}`):
  - `Papers.arxiv_2512_00167.residualSeq`, `Papers.arxiv_2512_00167.residualVec`,
    `Papers.arxiv_2512_00167.residualSeq_zero`, `Papers.arxiv_2512_00167.residualSeq_succ`,
    `Papers.arxiv_2512_00167.residualSeq_def`, `Papers.arxiv_2512_00167.residualVec_def`,
    `Papers.arxiv_2512_00167.residualVec_zero`,
    `Papers.arxiv_2512_00167.residualSeq_zero_left`,
    `Papers.arxiv_2512_00167.residualVec_zero_left`,
    `Papers.arxiv_2512_00167.residualSeq_eq_zero_of_eq_zero`,
    `Papers.arxiv_2512_00167.residualSeq_nonneg`,
    `Papers.arxiv_2512_00167.isPositive_residualSeq`,
    `Papers.arxiv_2512_00167.residualSeq_sub_succ`,
    `Papers.arxiv_2512_00167.residualSeq_succ_eq_sub_rankOne`,
    `Papers.arxiv_2512_00167.norm_residualVec_sq`,
    `Papers.arxiv_2512_00167.inner_residualSeq_unit_eq_norm_residualVec_sq`,
    `Papers.arxiv_2512_00167.residualVec_mem_range_posSqrt`,
    `Papers.arxiv_2512_00167.antitone_residualSeq`,
    `Papers.arxiv_2512_00167.residualSeq_le_init`,
    `Papers.arxiv_2512_00167.antitone_norm_residualSeq`,
    `Papers.arxiv_2512_00167.ker_init_le_ker_residualSeq`,
    `Papers.arxiv_2512_00167.topologicalClosure_range_posSqrt_residualSeq_le`,
    `Papers.arxiv_2512_00167.residualVec_mem_ker_orthogonal`.
  - `Papers.arxiv_2512_00167.residualLimit`,
    `Papers.arxiv_2512_00167.residualLimit_nonneg`,
    `Papers.arxiv_2512_00167.isPositive_residualLimit`,
    `Papers.arxiv_2512_00167.residualLimit_le_residualSeq`,
    `Papers.arxiv_2512_00167.residualLimit_le_init`,
    `Papers.arxiv_2512_00167.tendsto_residualSeq_sot`,
    `Papers.arxiv_2512_00167.residualLimit_zero_left`,
    `Papers.arxiv_2512_00167.isGLB_residualLimit`,
    `Papers.arxiv_2512_00167.tendsto_inner_residualSeq`,
    `Papers.arxiv_2512_00167.tendsto_re_inner_residualSeq`,
    `Papers.arxiv_2512_00167.eq_residualLimit_of_nonneg_of_tendsto_inner`,
    `Papers.arxiv_2512_00167.eq_residualLimit_of_tendsto_sot`,
    `Papers.arxiv_2512_00167.existsUnique_pos_limit_residualSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00167

open Filter Topology
open scoped InnerProductSpace ComplexOrder

section PreHilbertHelpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma inner_self_eq_ofReal_re_of_isPositive {T : H →L[𝕜] H} (hT : T.IsPositive) (x : H) :
    ⟪x, T x⟫_𝕜 = ((RCLike.re ⟪x, T x⟫_𝕜 : ℝ) : 𝕜) :=
  (hT.isSymmetric.coe_re_inner_self_apply x).symm

private lemma range_rankOne_self_eq_span (v : H) :
    (InnerProductSpace.rankOne 𝕜 v v).range = Submodule.span 𝕜 {v} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · rw [Submodule.span_singleton_le_iff_mem]
    rcases eq_or_ne v 0 with rfl | hv
    · exact ⟨0, by simp⟩
    · refine ⟨((‖v‖ ^ 2 : ℝ) : 𝕜)⁻¹ • v, ?_⟩
      have hne : ((‖v‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
        exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
      simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      have hsq : ((‖v‖ : 𝕜) ^ 2) = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by norm_cast
      rw [hsq, inv_mul_cancel₀ hne, one_smul]

private lemma opNorm_le_of_nonneg_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  refine (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).opNorm_le_of_re_inner_le
    (norm_nonneg B) fun y ↦ ?_
  have hsub : 0 ≤ RCLike.re ⟪(B - A) y, y⟫_𝕜 :=
    (ContinuousLinearMap.le_def.mp hAB).re_inner_nonneg_left y
  simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg] at hsub
  calc
    RCLike.re ⟪A y, y⟫_𝕜 ≤ RCLike.re ⟪B y, y⟫_𝕜 := hsub
    _ ≤ ‖B y‖ * ‖y‖ := re_inner_le_norm (B y) y
    _ ≤ (‖B‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg y)
    _ = ‖B‖ * ‖y‖ ^ 2 := by ring

end PreHilbertHelpers

section ResidualUpdate

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma posSqrt_comp_rankOne_comp_posSqrt (R : H →L[𝕜] H) (u : H) :
    R.posSqrt ∘L InnerProductSpace.rankOne 𝕜 u u ∘L R.posSqrt =
      InnerProductSpace.rankOne 𝕜 (R.posSqrt u) (R.posSqrt u) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul]
  rw [(R.isPositive_posSqrt).inner_left_eq_inner_right u x]

/-- The residual-weighted rank-one update `Φ_u(R) = R^{1/2} (1 - |u⟩⟨u|) R^{1/2}` of a bounded
operator `R` on a Hilbert space `H` along a vector `u : H`. -/
noncomputable def residualUpdate (u : H) (R : H →L[𝕜] H) : H →L[𝕜] H :=
  R.posSqrt ∘L (1 - InnerProductSpace.rankOne 𝕜 u u) ∘L R.posSqrt

/-- Definitional expansion of `residualUpdate`. -/
theorem residualUpdate_def (u : H) (R : H →L[𝕜] H) :
    residualUpdate u R = R.posSqrt ∘L (1 - InnerProductSpace.rankOne 𝕜 u u) ∘L R.posSqrt := by
  rfl

@[simp, grind =]
theorem residualUpdate_zero_right (u : H) :
    residualUpdate u (0 : H →L[𝕜] H) = 0 := by
  simp [residualUpdate_def]

@[simp, grind =]
theorem residualUpdate_zero_left {R : H →L[𝕜] H} (hR : 0 ≤ R) :
    residualUpdate (0 : H) R = R := by
  have hid : (1 - InnerProductSpace.rankOne 𝕜 (0 : H) (0 : H)) = 1 := by simp
  rw [residualUpdate_def, hid]
  have h1 : (1 : H →L[𝕜] H) ∘L R.posSqrt = R.posSqrt := by ext x; simp
  rw [h1, R.posSqrt_comp_posSqrt hR]

/-- For every `u : H` and `R : H →L[𝕜] H`, `residualUpdate u R` is self-adjoint. -/
theorem isSelfAdjoint_residualUpdate (u : H) (R : H →L[𝕜] H) :
    IsSelfAdjoint (residualUpdate u R) := by
  have hsaP : IsSelfAdjoint (InnerProductSpace.rankOne 𝕜 u u) :=
    (InnerProductSpace.isPositive_rankOne_self u).isSelfAdjoint
  have hsaQ : IsSelfAdjoint (1 - InnerProductSpace.rankOne 𝕜 u u) :=
    (IsSelfAdjoint.one (R := H →L[𝕜] H)).sub hsaP
  have hconj := hsaQ.conj_adjoint R.posSqrt
  simpa only [residualUpdate_def, ContinuousLinearMap.comp_assoc, R.adjoint_posSqrt] using hconj

/-- For a positive operator `R`, `residualUpdate u R` equals `R` minus the rank-one positive
operator `|R^{1/2} u⟩⟨R^{1/2} u|`. -/
theorem residualUpdate_eq_sub_rankOne {R : H →L[𝕜] H} (hR : 0 ≤ R) (u : H) :
    residualUpdate u R = R - InnerProductSpace.rankOne 𝕜 (R.posSqrt u) (R.posSqrt u) := by
  rw [residualUpdate_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  have h1 : R.posSqrt ∘L (1 : H →L[𝕜] H) ∘L R.posSqrt = R := by
    have hid : (1 : H →L[𝕜] H) ∘L R.posSqrt = R.posSqrt := by ext x; simp
    rw [hid, R.posSqrt_comp_posSqrt hR]
  rw [h1, posSqrt_comp_rankOne_comp_posSqrt]

/-- For a positive operator `R`, the single-step defect `R - residualUpdate u R` is the rank-one
operator `|R^{1/2} u⟩⟨R^{1/2} u|`. -/
theorem sub_residualUpdate_eq_rankOne {R : H →L[𝕜] H} (hR : 0 ≤ R) (u : H) :
    R - residualUpdate u R = InnerProductSpace.rankOne 𝕜 (R.posSqrt u) (R.posSqrt u) := by
  rw [residualUpdate_eq_sub_rankOne hR u, sub_sub_cancel]

/-- For a positive operator `R` and a unit vector `u`, the scalar quadratic form `⟪x, Φ_u(R) x⟫_𝕜`
equals `‖(1 - |u⟩⟨u|) R^{1/2} x‖²` cast into `𝕜`. -/
theorem inner_residualUpdate_self {R : H →L[𝕜] H} {u : H} (hR : 0 ≤ R) (hu : ‖u‖ = 1) (x : H) :
    ⟪x, residualUpdate u R x⟫_𝕜 =
      ((‖(1 - InnerProductSpace.rankOne 𝕜 u u) (R.posSqrt x)‖ ^ 2 : ℝ) : 𝕜) := by
  set Q : H →L[𝕜] H := 1 - InnerProductSpace.rankOne 𝕜 u u
  have hQ : IsStarProjection Q := (InnerProductSpace.isStarProjection_rankOne_self hu).one_sub
  have hQpos : Q.IsPositive := ContinuousLinearMap.IsPositive.of_isStarProjection hQ
  have hQidem : Q (Q (R.posSqrt x)) = Q (R.posSqrt x) := congr($(hQ.isIdempotentElem.eq) _)
  have hR_inner : ⟪x, R x⟫_𝕜 = ⟪R.posSqrt x, R.posSqrt x⟫_𝕜 := by
    conv_lhs => rw [← R.posSqrt_posSqrt_apply hR x]
    exact ((R.isPositive_posSqrt).inner_left_eq_inner_right _ _).symm
  calc
    ⟪x, residualUpdate u R x⟫_𝕜
        = ⟪x, R x⟫_𝕜 - ⟪x, InnerProductSpace.rankOne 𝕜 (R.posSqrt u) (R.posSqrt u) x⟫_𝕜 := by
          rw [residualUpdate_eq_sub_rankOne hR u, sub_apply, inner_sub_right]
    _ = ⟪R.posSqrt x, R.posSqrt x⟫_𝕜 -
          ⟪R.posSqrt x, InnerProductSpace.rankOne 𝕜 u u (R.posSqrt x)⟫_𝕜 := by
          rw [hR_inner, InnerProductSpace.inner_right_rankOne_apply,
            InnerProductSpace.inner_right_rankOne_apply,
            (R.isPositive_posSqrt).inner_left_eq_inner_right x u,
            (R.isPositive_posSqrt).inner_left_eq_inner_right u x]
    _ = ⟪R.posSqrt x, Q (R.posSqrt x)⟫_𝕜 := by
          simp only [Q, sub_apply, one_apply_eq_self, inner_sub_right]
    _ = ⟪R.posSqrt x, Q (Q (R.posSqrt x))⟫_𝕜 := by rw [hQidem]
    _ = ⟪Q (R.posSqrt x), Q (R.posSqrt x)⟫_𝕜 :=
          (hQpos.inner_left_eq_inner_right _ _).symm
    _ = ((‖Q (R.posSqrt x)‖ ^ 2 : ℝ) : 𝕜) := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast

/-- Real-part form of the compression identity: for a positive operator `R` and a unit vector `u`,
`RCLike.re ⟪x, Φ_u(R) x⟫_𝕜 = ‖(1 - |u⟩⟨u|) R^{1/2} x‖²`. -/
theorem re_inner_residualUpdate_self {R : H →L[𝕜] H} {u : H} (hR : 0 ≤ R) (hu : ‖u‖ = 1)
    (x : H) :
    RCLike.re ⟪x, residualUpdate u R x⟫_𝕜 =
      ‖(1 - InnerProductSpace.rankOne 𝕜 u u) (R.posSqrt x)‖ ^ 2 := by
  rw [inner_residualUpdate_self hR hu x, RCLike.ofReal_re]

/-- For a positive operator `R`, the range of `R - residualUpdate u R` is the `𝕜`-span of
`R^{1/2} u`. -/
theorem range_sub_residualUpdate_eq_span {R : H →L[𝕜] H} (hR : 0 ≤ R) (u : H) :
    (R - residualUpdate u R).range = Submodule.span 𝕜 {R.posSqrt u} := by
  rw [sub_residualUpdate_eq_rankOne hR u, range_rankOne_self_eq_span]

/-- For a positive operator `R`, `R - residualUpdate u R` maps into the range of `R^{1/2}`. -/
theorem range_sub_residualUpdate_le_range_posSqrt {R : H →L[𝕜] H} (hR : 0 ≤ R) (u : H) :
    (R - residualUpdate u R).range ≤ R.posSqrt.range := by
  rw [range_sub_residualUpdate_eq_span hR u, Submodule.span_singleton_le_iff_mem]
  exact ⟨u, rfl⟩

/-- For a positive operator `R`, the range of `R - residualUpdate u R` is finite-dimensional over
`𝕜` (ensuring `Module.finrank` measures its true dimension even when `H` is infinite-dimensional).
-/
theorem finiteDimensional_range_sub_residualUpdate {R : H →L[𝕜] H} (hR : 0 ≤ R) (u : H) :
    FiniteDimensional 𝕜 (R - residualUpdate u R).range := by
  rw [range_sub_residualUpdate_eq_span hR u]
  infer_instance

/-- For a positive operator `R`, `R - residualUpdate u R` has rank at most `1`. -/
theorem finrank_range_sub_residualUpdate_le_one {R : H →L[𝕜] H} (hR : 0 ≤ R) (u : H) :
    Module.finrank 𝕜 (R - residualUpdate u R).range ≤ 1 := by
  rw [range_sub_residualUpdate_eq_span hR u]
  rcases eq_or_ne (R.posSqrt u) 0 with h0 | hne
  · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
    exact Nat.zero_le 1
  · exact (finrank_span_singleton hne).le

/-- For a positive operator `R`, `R^{1/2} u ≠ 0` if and only if `u ∉ ker R`. -/
theorem posSqrt_apply_ne_zero_iff_notMem_ker {R : H →L[𝕜] H} (hR : 0 ≤ R) {u : H} :
    R.posSqrt u ≠ 0 ↔ u ∉ R.ker := by
  rw [← R.ker_posSqrt hR, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- If `0 ≤ R` and `u ∉ ker R`, removing the residual direction produces an exact rank-one step
`Module.finrank 𝕜 (R - residualUpdate u R).range = 1`. -/
theorem finrank_range_sub_residualUpdate_eq_one_of_notMem_ker {R : H →L[𝕜] H} {u : H}
    (hR : 0 ≤ R) (hu : u ∉ R.ker) :
    Module.finrank 𝕜 (R - residualUpdate u R).range = 1 := by
  rw [range_sub_residualUpdate_eq_span hR u]
  exact finrank_span_singleton ((posSqrt_apply_ne_zero_iff_notMem_ker hR).mpr hu)

/-- For `0 ≤ R`, `R - residualUpdate u R` has rank `1` if and only if `u ∉ ker R`. -/
theorem finrank_range_sub_residualUpdate_eq_one_iff {R : H →L[𝕜] H} {u : H} (hR : 0 ≤ R) :
    Module.finrank 𝕜 (R - residualUpdate u R).range = 1 ↔ u ∉ R.ker := by
  refine ⟨fun h hu ↦ ?_, finrank_range_sub_residualUpdate_eq_one_of_notMem_ker hR⟩
  have h0 : R.posSqrt u = 0 := by
    simpa only [← R.ker_posSqrt hR, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using hu
  rw [range_sub_residualUpdate_eq_span hR u, h0, Submodule.span_singleton_eq_bot.mpr rfl,
    finrank_bot] at h
  exact zero_ne_one h

/-- For any positive operator `R` (`0 ≤ R`) and any unit vector `u` (`‖u‖ = 1`),
`residualUpdate u R` is nonnegative in the Loewner order. -/
theorem residualUpdate_nonneg {R : H →L[𝕜] H} {u : H} (hR : 0 ≤ R) (hu : ‖u‖ = 1) :
    0 ≤ residualUpdate u R := by
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨isSelfAdjoint_residualUpdate u R, fun x ↦ ?_⟩)
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm,
    re_inner_residualUpdate_self hR hu x]
  exact sq_nonneg _

/-- `IsPositive` form of `residualUpdate_nonneg`: if `R` is positive and `u` is a unit vector,
then `residualUpdate u R` is positive. -/
theorem isPositive_residualUpdate {R : H →L[𝕜] H} {u : H} (hR : R.IsPositive) (hu : ‖u‖ = 1) :
    (residualUpdate u R).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp
    (residualUpdate_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hR) hu)

/-- For any positive operator `R` and any vector `u : H`, `residualUpdate u R ≤ R` in the Loewner
order. -/
theorem residualUpdate_le_self {R : H →L[𝕜] H} (hR : 0 ≤ R) (u : H) :
    residualUpdate u R ≤ R := by
  rw [ContinuousLinearMap.le_def, sub_residualUpdate_eq_rankOne hR u]
  exact InnerProductSpace.isPositive_rankOne_self (R.posSqrt u)

/-- For any positive operator `R` (`0 ≤ R`) and any unit vector `u` (`‖u‖ = 1`), the residual
update remains in the positive cone and satisfies `0 ≤ residualUpdate u R ≤ R`. -/
theorem residualUpdate_nonneg_and_le {R : H →L[𝕜] H} {u : H} (hR : 0 ≤ R) (hu : ‖u‖ = 1) :
    0 ≤ residualUpdate u R ∧ residualUpdate u R ≤ R :=
  ⟨residualUpdate_nonneg hR hu, residualUpdate_le_self hR u⟩

end ResidualUpdate

section IterationAndLimit

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The residual-weighted operator sequence `(R_n)_{n ≥ 0}` generated from an initial operator
`R₀` and an update sequence `u : ℕ → H` by `R_0 = R₀` and `R_{n+1} = Φ_{u_n}(R_n)`. -/
noncomputable def residualSeq (R₀ : H →L[𝕜] H) (u : ℕ → H) : ℕ → H →L[𝕜] H
  | 0 => R₀
  | n + 1 => residualUpdate (u n) (residualSeq R₀ u n)

@[simp, grind =]
theorem residualSeq_zero (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    residualSeq R₀ u 0 = R₀ := by
  rfl

@[simp, grind =]
theorem residualSeq_succ (R₀ : H →L[𝕜] H) (u : ℕ → H) (n : ℕ) :
    residualSeq R₀ u (n + 1) = residualUpdate (u n) (residualSeq R₀ u n) := by
  rfl

/-- Characterization of `residualSeq` by its initial value and one-step recurrence. -/
theorem residualSeq_def (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    residualSeq R₀ u 0 = R₀ ∧
      ∀ n, residualSeq R₀ u (n + 1) = residualUpdate (u n) (residualSeq R₀ u n) :=
  ⟨by rfl, fun _ ↦ by rfl⟩

/-- The `n`-th extracted residual vector `E_n = R_n^{1/2} u_n`. -/
noncomputable def residualVec (R₀ : H →L[𝕜] H) (u : ℕ → H) (n : ℕ) : H :=
  (residualSeq R₀ u n).posSqrt (u n)

/-- Definitional expansion of `residualVec`. -/
theorem residualVec_def (R₀ : H →L[𝕜] H) (u : ℕ → H) (n : ℕ) :
    residualVec R₀ u n = (residualSeq R₀ u n).posSqrt (u n) := by
  rfl

@[simp, grind =]
theorem residualVec_zero (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    residualVec R₀ u 0 = R₀.posSqrt (u 0) := by
  rfl

@[simp, grind =]
theorem residualSeq_zero_left (u : ℕ → H) (n : ℕ) :
    residualSeq (0 : H →L[𝕜] H) u n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp, grind =]
theorem residualVec_zero_left (u : ℕ → H) (n : ℕ) :
    residualVec (0 : H →L[𝕜] H) u n = 0 := by
  simp [residualVec_def]

/-- Stationarity of the residual iteration: if `R_n = 0` for some `n`, then `R_k = 0`,
`Φ_{u_k}(R_k) = 0`, and `E_k = 0` for every `k ≥ n`. -/
theorem residualSeq_eq_zero_of_eq_zero {R₀ : H →L[𝕜] H} {u : ℕ → H} {n : ℕ}
    (hn : residualSeq R₀ u n = 0) :
    ∀ k ≥ n, residualSeq R₀ u k = 0 ∧
      residualUpdate (u k) (residualSeq R₀ u k) = 0 ∧
      residualVec R₀ u k = 0 := by
  have hseq : ∀ k ≥ n, residualSeq R₀ u k = 0 := by
    refine Nat.le_induction hn fun k _ ih ↦ ?_
    rw [residualSeq_succ, ih, residualUpdate_zero_right]
  intro k hk
  have hk0 := hseq k hk
  exact ⟨hk0, by simp [hk0], by simp [residualVec_def, hk0]⟩

/-- For `0 ≤ R₀` and unit vectors `u n`, every iterate `residualSeq R₀ u n` is nonnegative in the
Loewner order. -/
theorem residualSeq_nonneg {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (n : ℕ) : 0 ≤ residualSeq R₀ u n := by
  induction n with
  | zero => exact hR₀
  | succ n ih => exact residualUpdate_nonneg ih (hu n)

/-- `IsPositive` form of `residualSeq_nonneg`. -/
theorem isPositive_residualSeq {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (n : ℕ) : (residualSeq R₀ u n).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (residualSeq_nonneg hR₀ hu n)

/-- For `0 ≤ R₀` and unit vectors `u n`, each consecutive difference `R_n - R_{n+1}` equals the
rank-one positive operator `|E_n⟩⟨E_n|`. -/
theorem residualSeq_sub_succ {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (n : ℕ) :
    residualSeq R₀ u n - residualSeq R₀ u (n + 1) =
      InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n) :=
  sub_residualUpdate_eq_rankOne (residualSeq_nonneg hR₀ hu n) (u n)

/-- Additive recurrence form `R_{n+1} = R_n - |E_n⟩⟨E_n|` for `0 ≤ R₀` and unit vectors `u n`. -/
theorem residualSeq_succ_eq_sub_rankOne {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) (n : ℕ) :
    residualSeq R₀ u (n + 1) =
      residualSeq R₀ u n - InnerProductSpace.rankOne 𝕜 (residualVec R₀ u n) (residualVec R₀ u n) :=
  residualUpdate_eq_sub_rankOne (residualSeq_nonneg hR₀ hu n) (u n)

/-- Squared norm of the `n`-th residual vector: `‖E_n‖² = RCLike.re ⟪u_n, R_n u_n⟫_𝕜`. -/
theorem norm_residualVec_sq {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (n : ℕ) :
    ‖residualVec R₀ u n‖ ^ 2 = RCLike.re ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜 := by
  rw [residualVec_def, (residualSeq R₀ u n).norm_posSqrt_apply_sq (residualSeq_nonneg hR₀ hu n),
    inner_re_symm]

/-- Scalar quadratic-form evaluation `⟪u_n, R_n u_n⟫_𝕜 = (‖E_n‖² : 𝕜)`. -/
theorem inner_residualSeq_unit_eq_norm_residualVec_sq {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (n : ℕ) :
    ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜 = ((‖residualVec R₀ u n‖ ^ 2 : ℝ) : 𝕜) := by
  rw [inner_self_eq_ofReal_re_of_isPositive (isPositive_residualSeq hR₀ hu n),
    norm_residualVec_sq hR₀ hu n]

/-- Every residual vector `E_n` lies in the range of `R_n^{1/2}`. -/
theorem residualVec_mem_range_posSqrt (R₀ : H →L[𝕜] H) (u : ℕ → H) (n : ℕ) :
    residualVec R₀ u n ∈ (residualSeq R₀ u n).posSqrt.range :=
  ⟨u n, rfl⟩

/-- For `0 ≤ R₀` and unit vectors `u n`, the sequence `(R_n)_{n ≥ 0}` is antitone in the Loewner
order. -/
theorem antitone_residualSeq {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    Antitone (residualSeq R₀ u) :=
  antitone_nat_of_succ_le fun n ↦ residualUpdate_le_self (residualSeq_nonneg hR₀ hu n) (u n)

/-- For `0 ≤ R₀` and unit vectors `u n`, every iterate satisfies `R_n ≤ R₀` in the Loewner order.
-/
theorem residualSeq_le_init {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (n : ℕ) : residualSeq R₀ u n ≤ R₀ :=
  (antitone_residualSeq hR₀ hu (Nat.zero_le n)).trans_eq (residualSeq_zero R₀ u)

/-- For `0 ≤ R₀` and unit vectors `u n`, the operator norms `‖R_n‖` are antitone in `n`. -/
theorem antitone_norm_residualSeq {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) :
    Antitone (fun n ↦ ‖residualSeq R₀ u n‖) :=
  fun _ n hmn ↦ opNorm_le_of_nonneg_of_le (residualSeq_nonneg hR₀ hu n)
    (antitone_residualSeq hR₀ hu hmn)

private lemma ker_le_ker_of_nonneg_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    B.ker ≤ A.ker := by
  intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  rw [← A.ker_posSqrt hA, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hsub : 0 ≤ RCLike.re ⟪(B - A) x, x⟫_𝕜 :=
    (ContinuousLinearMap.le_def.mp hAB).re_inner_nonneg_left x
  simp only [sub_apply, hx, zero_sub, inner_neg_left, map_neg, Left.nonneg_neg_iff] at hsub
  have hsq : ‖A.posSqrt x‖ ^ 2 = 0 :=
    le_antisymm ((A.norm_posSqrt_apply_sq hA x).trans_le hsub) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- For `0 ≤ R₀` and unit vectors `u n`, `ker R₀ ≤ ker R_n` for every `n`. -/
theorem ker_init_le_ker_residualSeq {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) (n : ℕ) :
    R₀.ker ≤ (residualSeq R₀ u n).ker :=
  ker_le_ker_of_nonneg_of_le (residualSeq_nonneg hR₀ hu n) (residualSeq_le_init hR₀ hu n)

/-- For `0 ≤ R₀` and unit vectors `u n`, the closed range of `R_n^{1/2}` is contained in the closed
range of `R₀^{1/2}`. -/
theorem topologicalClosure_range_posSqrt_residualSeq_le {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (n : ℕ) :
    (residualSeq R₀ u n).posSqrt.range.topologicalClosure ≤
      R₀.posSqrt.range.topologicalClosure := by
  rw [(residualSeq R₀ u n).topologicalClosure_range_posSqrt (residualSeq_nonneg hR₀ hu n),
    R₀.topologicalClosure_range_posSqrt hR₀]
  exact Submodule.orthogonal_le (ker_init_le_ker_residualSeq hR₀ hu n)

/-- For `0 ≤ R₀` and unit vectors `u n`, every extracted residual vector `E_n` belongs to the
closed range of `R₀^{1/2}` (equivalently, `(ker R₀)ᗮ`). -/
theorem residualVec_mem_ker_orthogonal {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) (n : ℕ) :
    residualVec R₀ u n ∈ R₀.posSqrt.range.topologicalClosure :=
  topologicalClosure_range_posSqrt_residualSeq_le hR₀ hu n
    (Submodule.le_topologicalClosure _ (residualVec_mem_range_posSqrt R₀ u n))

/-- The canonical strong operator limit `R_∞` of the residual sequence `(R_n)_{n ≥ 0}` when
`0 ≤ R₀` and each `u n` is a unit vector (defaulting to `0` outside that domain). -/
noncomputable def residualLimit (R₀ : H →L[𝕜] H) (u : ℕ → H) : H →L[𝕜] H := by
  classical
  exact if h : 0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1 then
    (ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (H →L[𝕜] H))
      (antitone_residualSeq h.1 h.2) (residualSeq_nonneg h.1 h.2)).choose
  else 0

private theorem residualLimit_spec {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) :
    IsSelfAdjoint (residualLimit R₀ u) ∧
      (∀ x : H, Tendsto (fun n ↦ residualSeq R₀ u n x) atTop (𝓝 (residualLimit R₀ u x))) ∧
      (∀ n : ℕ, residualLimit R₀ u ≤ residualSeq R₀ u n) ∧
      0 ≤ residualLimit R₀ u := by
  classical
  have h : 0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1 := ⟨hR₀, hu⟩
  unfold residualLimit
  rw [dite_eq_left h]
  exact (ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero (H →L[𝕜] H))
    (antitone_residualSeq h.1 h.2) (residualSeq_nonneg h.1 h.2)).choose_spec

/-- `residualLimit R₀ u` is unconditionally nonnegative in the Loewner order. -/
theorem residualLimit_nonneg (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    0 ≤ residualLimit R₀ u := by
  classical
  by_cases h : 0 ≤ R₀ ∧ ∀ n, ‖u n‖ = 1
  · exact (residualLimit_spec h.1 h.2).2.2.2
  · unfold residualLimit
    rw [dite_eq_right h]

/-- `IsPositive` form of `residualLimit_nonneg`. -/
theorem isPositive_residualLimit (R₀ : H →L[𝕜] H) (u : ℕ → H) :
    (residualLimit R₀ u).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (residualLimit_nonneg R₀ u)

/-- For `0 ≤ R₀` and unit vectors `u n`, `residualLimit R₀ u ≤ R_n` for every `n`. -/
theorem residualLimit_le_residualSeq {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) (n : ℕ) :
    residualLimit R₀ u ≤ residualSeq R₀ u n :=
  (residualLimit_spec hR₀ hu).2.2.1 n

/-- For `0 ≤ R₀` and unit vectors `u n`, `residualLimit R₀ u ≤ R₀` in the Loewner order. -/
theorem residualLimit_le_init {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) :
    residualLimit R₀ u ≤ R₀ :=
  residualLimit_le_residualSeq hR₀ hu 0

/-- For `0 ≤ R₀` and unit vectors `u n`, `residualSeq R₀ u n` converges to `residualLimit R₀ u` in
the strong operator topology. -/
theorem tendsto_residualSeq_sot {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    Tendsto (fun n ↦ residualSeq R₀ u n x) atTop (𝓝 (residualLimit R₀ u x)) :=
  (residualLimit_spec hR₀ hu).2.1 x

@[simp, grind =]
theorem residualLimit_zero_left (u : ℕ → H) :
    residualLimit (0 : H →L[𝕜] H) u = 0 := by
  classical
  by_cases h : (0 : H →L[𝕜] H) ≤ 0 ∧ ∀ n, ‖u n‖ = 1
  · ext x
    have hlim := tendsto_residualSeq_sot h.1 h.2 x
    simp only [residualSeq_zero_left, zero_apply] at hlim ⊢
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · unfold residualLimit
    rw [dite_eq_right h]

/-- For `0 ≤ R₀` and unit vectors `u n`, `residualLimit R₀ u` is the greatest lower bound of the
range of `residualSeq R₀ u` in the Loewner order. -/
theorem isGLB_residualLimit {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    IsGLB (Set.range (residualSeq R₀ u)) (residualLimit R₀ u) := by
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact residualLimit_le_residualSeq hR₀ hu n
  · exact ContinuousLinearMap.le_of_tendsto_pointwise
      (Eventually.of_forall fun n ↦ hB ⟨n, rfl⟩)
      (fun _ ↦ tendsto_const_nhds)
      (tendsto_residualSeq_sot hR₀ hu)

/-- For `0 ≤ R₀` and unit vectors `u n`, the quadratic forms `⟪x, R_n x⟫_𝕜` converge to
`⟪x, R_∞ x⟫_𝕜` for every `x : H`. -/
theorem tendsto_inner_residualSeq {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    Tendsto (fun n ↦ ⟪x, residualSeq R₀ u n x⟫_𝕜) atTop (𝓝 ⟪x, residualLimit R₀ u x⟫_𝕜) :=
  tendsto_const_nhds.inner (tendsto_residualSeq_sot hR₀ hu x)

/-- Real-part quadratic-form convergence `RCLike.re ⟪x, R_n x⟫_𝕜 → RCLike.re ⟪x, R_∞ x⟫_𝕜`. -/
theorem tendsto_re_inner_residualSeq {R₀ : H →L[𝕜] H} {u : ℕ → H} (hR₀ : 0 ≤ R₀)
    (hu : ∀ n, ‖u n‖ = 1) (x : H) :
    Tendsto (fun n ↦ RCLike.re ⟪x, residualSeq R₀ u n x⟫_𝕜) atTop
      (𝓝 (RCLike.re ⟪x, residualLimit R₀ u x⟫_𝕜)) :=
  (RCLike.reCLM.continuous.tendsto _).comp (tendsto_inner_residualSeq hR₀ hu x)

/-- Uniqueness of the positive operator determined by quadratic-form convergence of `R_n`. -/
theorem eq_residualLimit_of_nonneg_of_tendsto_inner {R₀ L : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) (hL : 0 ≤ L)
    (hlim : ∀ x : H, Tendsto (fun n ↦ ⟪x, residualSeq R₀ u n x⟫_𝕜) atTop (𝓝 ⟪x, L x⟫_𝕜)) :
    L = residualLimit R₀ u := by
  have hLpos : L.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hL
  have hRinf := isPositive_residualLimit R₀ u
  have heq_re : ∀ x : H, RCLike.re ⟪L x, x⟫_𝕜 = RCLike.re ⟪residualLimit R₀ u x, x⟫_𝕜 := fun x ↦ by
    have h1 : ⟪x, L x⟫_𝕜 = ⟪x, residualLimit R₀ u x⟫_𝕜 :=
      tendsto_nhds_unique (hlim x) (tendsto_inner_residualSeq hR₀ hu x)
    rw [hLpos.inner_left_eq_inner_right x x, hRinf.inner_left_eq_inner_right x x, h1]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.le_def.mpr ⟨hRinf.isSymmetric.sub hLpos.isSymmetric, fun x ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪(residualLimit R₀ u - L) x, x⟫_𝕜
    simp [inner_sub_left, heq_re x]
  · refine ContinuousLinearMap.le_def.mpr ⟨hLpos.isSymmetric.sub hRinf.isSymmetric, fun x ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪(L - residualLimit R₀ u) x, x⟫_𝕜
    simp [inner_sub_left, heq_re x]

/-- Uniqueness of the limit operator under strong operator convergence of `R_n`. -/
theorem eq_residualLimit_of_tendsto_sot {R₀ L : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1)
    (hlim : ∀ x : H, Tendsto (fun n ↦ residualSeq R₀ u n x) atTop (𝓝 (L x))) :
    L = residualLimit R₀ u :=
  ContinuousLinearMap.ext fun x ↦
    tendsto_nhds_unique (hlim x) (tendsto_residualSeq_sot hR₀ hu x)

/-- Existence and uniqueness of the positive strong operator limit `R_∞` of the residual sequence
`(R_n)_{n ≥ 0}` for `0 ≤ R₀` and unit vectors `u n`. -/
theorem existsUnique_pos_limit_residualSeq {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀) (hu : ∀ n, ‖u n‖ = 1) :
    ∃! R_inf : H →L[𝕜] H, 0 ≤ R_inf ∧
      (∀ x : H, Tendsto (fun n ↦ ⟪x, residualSeq R₀ u n x⟫_𝕜) atTop (𝓝 ⟪x, R_inf x⟫_𝕜)) ∧
      (∀ x : H, Tendsto (fun n ↦ residualSeq R₀ u n x) atTop (𝓝 (R_inf x))) := by
  refine ⟨residualLimit R₀ u,
    ⟨residualLimit_nonneg R₀ u, tendsto_inner_residualSeq hR₀ hu, tendsto_residualSeq_sot hR₀ hu⟩,
    fun L ⟨hL0, hLi, _⟩ ↦ eq_residualLimit_of_nonneg_of_tendsto_inner hR₀ hu hL0 hLi⟩

end IterationAndLimit

end Papers.arxiv_2512_00167
