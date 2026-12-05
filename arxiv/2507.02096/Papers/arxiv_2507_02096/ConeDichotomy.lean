module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.ConeConjugation
public import Papers.arxiv_2507_02096.DichotomyEstimate
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Projective Cone Conjugation, Dichotomy Estimate, and Operator Invertibility

Invertibility criterion for bounded self-adjoint operators on a complex Hilbert space that are
bounded below, together with re-exports of `ConeConjugation` and `DichotomyEstimate`, supporting
Section 4.1 of Ammari, Barandun, Thalhammer, and Uhlmann, *Competing
edge and bulk localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`).

## Main declarations

- `isUnit_of_isSelfAdjoint_of_forall_le_norm`: any bounded self-adjoint operator $A$ on a complex
  Hilbert space satisfying $c \|x\| \le \|Ax\|$ for some $c > 0$ is invertible (`IsUnit A`).
- Re-exported from `ConeConjugation`: `sinkFixedPoint_same_connectedComponent_iff`,
  `exists_conj_pos_sl_of_sink_connected`.
- Re-exported from `DichotomyEstimate`: `vecNorm1`, `matNorm1`, `sl2_inv_explicit`,
  `biInfinite_dichotomy_tsum_uniform`, `biInfinite_dichotomy_tsum`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2507_02096

/-- A bounded self-adjoint Hilbert-space operator bounded below away from zero is invertible. -/
lemma isUnit_of_isSelfAdjoint_of_forall_le_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : H, c * ‖x‖ ≤ ‖A x‖) :
    IsUnit A := by
  have hker : LinearMap.ker A.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hAx : A x = 0 := hx
    have h0 : c * ‖x‖ ≤ 0 := by simpa [hAx] using hbound x
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x))
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) A := by
    refine A.antilipschitz_of_bound fun x ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
    calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖A x‖ := mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr hc.le)
  have hclosed : IsClosed (LinearMap.range A.toLinearMap : Set H) :=
    hanti.isClosed_range A.uniformContinuous
  have horth : (LinearMap.range A.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hadj : ContinuousLinearMap.adjoint A = A := ContinuousLinearMap.isSelfAdjoint_iff'.mp hA
    have hinner : ⟪A (A y), y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ y).mp hy (A (A y)) ⟨A y, rfl⟩
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_self_eq_zero] at hinner
    have hy_ker : y ∈ LinearMap.ker A.toLinearMap := hinner
    rwa [hker, Submodule.mem_bot] at hy_ker
  have hrange : LinearMap.range A.toLinearMap = ⊤ := by
    have hcl_eq : (LinearMap.range A.toLinearMap).topologicalClosure =
        LinearMap.range A.toLinearMap :=
      SetLike.ext' hclosed.closure_eq
    rw [← hcl_eq, ← Submodule.orthogonal_orthogonal_eq_closure, horth,
      Submodule.bot_orthogonal_eq_top]
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective A hker hrange
  refine ⟨⟨A, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · ext x; exact e.apply_symm_apply x
  · ext x; exact e.symm_apply_apply x

end Papers.arxiv_2507_02096
