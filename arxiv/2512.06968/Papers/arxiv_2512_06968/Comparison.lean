module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Alternating Weighted Residual
   Flows and the Non-Commutative Gap", arXiv:2512.06968, https://arxiv.org/abs/2512.06968v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveOperator.Shorted
public import Papers.arxiv_2512_06968.Flow

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Comparison of the Alternating Weighted Residual Limit and the Shorted Operator

This module formalizes the intrinsic comparison theory between the strong-operator-topology limit
`altWRLimit P_A P_B R₀` of the alternating weighted-residual iteration and the
Anderson–Duffin–Trapp shorted operator `R₀.shorted (P_A.ker ⊓ P_B.ker)` on a Hilbert space `H`
over `RCLike 𝕜`:

1. **Square-root Douglas factorization**: `sqrt_factor_of_le`, endomorphism contraction lifting
   `exists_endomorphism_posSqrt_factor_of_le`, and the limit square-root range inclusion and
   contraction factorization `altWRLimit_posSqrt_factor`.
2. **Factorized comparison and vanishing of the shorted operator**: unique intrinsic
   representation `existsUnique_intrinsicOp_eq_of_le`, intrinsic projection form
   `shorted_inf_ker_eq_intrinsicOp_starProjection`, Loewner dominance `altWRLimit_le_shorted` via
   `intrinsicPull_altWRLimit_le_starProjection`, saturation equivalence
   `altWRLimit_eq_shorted_iff_intrinsicPull_eq_starProjection`, vanishing criteria
   `shorted_inf_ker_eq_zero_tfae` and `altWRLimit_eq_zero_of_shorted_eq_zero`, and a concrete
   two-dimensional counterexample `exists_altWRLimit_eq_zero_and_shorted_ne_zero` showing that
   `altWRLimit P_A P_B R₀ = 0` does not imply `R₀.shorted (P_A.ker ⊓ P_B.ker) = 0`.
3. **Intrinsic residual dynamics**: the pullback map `intrinsicResidual R₀ P` and alternating
   contraction sequence `intrinsicAltWRSeq R₀ P_A P_B`, Loewner monotonicity, fixed points below
   the shorted-subspace projector, and strong-operator-topology convergence
   `tendsto_intrinsicAltWRSeq_intrinsicPull_altWRLimit` to
   `R₀.intrinsicPull (altWRLimit P_A P_B R₀)`.
4. **Gap localization, kernel/support comparison, and the commuting regime**: the intrinsic gap
   operator `altWRGap R₀ P_A P_B`, kernel inclusion `shorted_ker_le_altWRLimit_ker`, support
   projection dominance `altWRLimit_supportProj_le_shorted_supportProj`, and exact two-step
   stabilization `altWRLimit_eq_shorted_of_commute` when `R₀`, `P_A`, and `P_B` commute.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_06968.sqrt_factor_of_le`
* `Papers.arxiv_2512_06968.altWRLimit_posSqrt_factor`
* `Papers.arxiv_2512_06968.existsUnique_intrinsicOp_eq_of_le`
* `Papers.arxiv_2512_06968.shorted_inf_ker_eq_intrinsicOp_starProjection`
* `Papers.arxiv_2512_06968.intrinsicPull_altWRLimit_le_starProjection`
* `Papers.arxiv_2512_06968.altWRLimit_le_shorted`
* `Papers.arxiv_2512_06968.altWRLimit_eq_shorted_iff_intrinsicPull_eq_starProjection`
* `Papers.arxiv_2512_06968.shorted_inf_ker_eq_zero_tfae`
* `Papers.arxiv_2512_06968.intrinsicResidual`
* `Papers.arxiv_2512_06968.intrinsicAltWRSeq`
* `Papers.arxiv_2512_06968.tendsto_intrinsicAltWRSeq_intrinsicPull_altWRLimit`
* `Papers.arxiv_2512_06968.altWRGap`
* `Papers.arxiv_2512_06968.shorted_ker_le_altWRLimit_ker`
* `Papers.arxiv_2512_06968.altWRLimit_supportProj_le_shorted_supportProj`
* `Papers.arxiv_2512_06968.altWRLimit_eq_shorted_of_commute`

## Source correspondence

`iwr.tex` (arXiv:2512.06968v1), Section 5:
* `lem:5-2`, `cor:f-3`, Remark 5.3: `sqrt_factor_of_le`,
  `exists_endomorphism_posSqrt_factor_of_le`, `altWRLimit_posSqrt_factor`.
* `prop:f-4` (`enu:5-4-1`–`enu:5-4-4`): `mem_shortedSubspace_inf_ker_iff`,
  `existsUnique_intrinsicOp_eq_of_le`, `isGreatest_shorted_inf_ker`,
  `shorted_inf_ker_eq_intrinsicOp_starProjection`, `altWRLimit_eq_intrinsicOp_pullback`,
  `intrinsicPull_altWRLimit_le_starProjection`, `altWRLimit_le_shorted`,
  `altWRLimit_eq_shorted_iff_intrinsicPull_eq_starProjection`.
* Unlabelled Corollary (`enu:5-5-1`–`enu:5-5-3`): `shorted_inf_ker_eq_zero_tfae`,
  `altWRLimit_eq_zero_of_shorted_eq_zero`, `exists_altWRLimit_eq_zero_and_shorted_ne_zero`.
* Proposition on intrinsic residual maps (`enu:5-6-1`–`enu:5-6-2`): `intrinsicResidual`,
  `intrinsicOp_intrinsicResidual`, `intrinsicResidual_nonneg`, `intrinsicResidual_le_self`,
  `intrinsicResidual_eq_self_of_le_starProjection`, `intrinsicAltWRSeq`,
  `tendsto_intrinsicAltWRSeq_intrinsicPull_altWRLimit`.
* `prop:5-7` (Gap localization): `altWRGap`, `altWRGap_nonneg`, `range_altWRGap_le`,
  `shorted_sub_altWRLimit_eq_intrinsicOp_altWRGap`, `shorted_eq_altWRLimit_iff_altWRGap_eq_zero`.
* `cor:5-8` (Kernel and support comparison): `shorted_ker_le_altWRLimit_ker`,
  `altWRLimit_supportProj_le_shorted_supportProj`.
* `prop:5-9` (Commuting case): `altWRSeq_one_of_commute`, `altWRSeq_eq_of_two_le_of_commute`,
  `one_sub_comp_one_sub_eq_starProjection_inf_ker_of_commute`,
  `altWRLimit_eq_shorted_of_commute`, `intrinsicPull_altWRLimit_eq_starProjection_of_commute`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06968

open Filter Topology
open scoped InnerProductSpace InnerProduct

section SqrtFactorization

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Square-root Douglas factorization**: for positive operators `0 ≤ A ≤ B`, the canonical
operator `A.sqrtFactor B : B.sqrtRangeClosure →L[𝕜] A.sqrtRangeClosure` is a contraction
satisfying `A^{1/2} = X B^{1/2}` on `H`, and consequently `ran(A^{1/2}) ≤ ran(B^{1/2})`. -/
theorem sqrt_factor_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ‖A.sqrtFactor B‖ ≤ 1 ∧
      A.sqrtRangeClosure.subtypeL ∘L A.sqrtFactor B ∘L
          B.sqrtRangeClosure.orthogonalProjectionOnto ∘L B.posSqrt = A.posSqrt ∧
      A.posSqrt.range ≤ B.posSqrt.range :=
  ⟨ContinuousLinearMap.norm_sqrtFactor_le_one hA hAB,
    ContinuousLinearMap.subtypeL_comp_sqrtFactor_comp_orthogonalProjectionOnto_comp_posSqrt
      hA hAB,
    ContinuousLinearMap.range_posSqrt_le_of_nonneg_of_le hA hAB⟩

/-- Endomorphism form of Douglas square-root factorization on `B.sqrtRangeClosure`: for
`0 ≤ A ≤ B`, `A.sqrtRangeClosure ≤ B.sqrtRangeClosure` and there is a contraction
`X : B.sqrtRangeClosure →L[𝕜] B.sqrtRangeClosure` with `A^{1/2} = X B^{1/2}` and
`X† ∘L X = B.intrinsicPull A`. -/
theorem exists_endomorphism_posSqrt_factor_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    A.sqrtRangeClosure ≤ B.sqrtRangeClosure ∧
      ∃ X : B.sqrtRangeClosure →L[𝕜] B.sqrtRangeClosure,
        ‖X‖ ≤ 1 ∧
          B.sqrtRangeClosure.subtypeL ∘L X ∘L
              B.sqrtRangeClosure.orthogonalProjectionOnto ∘L B.posSqrt = A.posSqrt ∧
          X† ∘L X = B.intrinsicPull A := by
  have hle : A.sqrtRangeClosure ≤ B.sqrtRangeClosure :=
    ContinuousLinearMap.sqrtRangeClosure_le_of_nonneg_of_le hA hAB
  let ι : A.sqrtRangeClosure →L[𝕜] B.sqrtRangeClosure :=
    B.sqrtRangeClosure.orthogonalProjectionOnto ∘L A.sqrtRangeClosure.subtypeL
  have hι_coe : ∀ u : A.sqrtRangeClosure, ((ι u : B.sqrtRangeClosure) : H) = (u : H) := fun u ↦ by
    change B.sqrtRangeClosure.starProjection (u : H) = (u : H)
    exact Submodule.starProjection_eq_self_iff.mpr (hle u.2)
  have hι_norm : ‖ι‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul, ← Submodule.norm_coe, hι_coe u, Submodule.norm_coe]
  have hι_iso : ι† ∘L ι = 1 := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right 𝕜 fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      one_apply_eq_self, Submodule.coe_inner, hι_coe u, hι_coe v, Submodule.coe_inner]
  refine ⟨hle, ι ∘L A.sqrtFactor B, ?_, ?_, ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      ‖ι‖ * ‖A.sqrtFactor B‖ ≤ 1 * 1 :=
        mul_le_mul hι_norm (ContinuousLinearMap.norm_sqrtFactor_le_one hA hAB) (norm_nonneg _)
          zero_le_one
      _ = 1 := mul_one 1
  · ext x
    have hfac := DFunLike.congr_fun
      (ContinuousLinearMap.subtypeL_comp_sqrtFactor_comp_orthogonalProjectionOnto_comp_posSqrt
        hA hAB) x
    simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hι_coe] using hfac
  · calc
      (ι ∘L A.sqrtFactor B)† ∘L (ι ∘L A.sqrtFactor B)
        = (A.sqrtFactor B)† ∘L (ι† ∘L ι) ∘L A.sqrtFactor B := by
            simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
      _ = (A.sqrtFactor B)† ∘L A.sqrtFactor B := by
            rw [hι_iso, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = B.intrinsicPull A := (B.intrinsicPull_def A).symm

/-- **Square-root range inclusion and contraction factorization for `altWRLimit`**: for orthogonal
projections `P_A, P_B` and `0 ≤ R₀`, `ran(R_∞^{1/2}) ≤ ran(R₀^{1/2}) ≤ R₀.sqrtRangeClosure` and
there exists a contraction `X` on `R₀.sqrtRangeClosure` such that `R_∞^{1/2} = X R₀^{1/2}`. -/
theorem altWRLimit_posSqrt_factor {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    (altWRLimit P_A P_B R₀).posSqrt.range ≤ R₀.posSqrt.range ∧
      R₀.posSqrt.range ≤ R₀.sqrtRangeClosure ∧
      ∃ X : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure,
        ‖X‖ ≤ 1 ∧
          R₀.sqrtRangeClosure.subtypeL ∘L X ∘L
              R₀.sqrtRangeClosure.orthogonalProjectionOnto ∘L R₀.posSqrt =
            (altWRLimit P_A P_B R₀).posSqrt := by
  have hlim_nn := altWRLimit_nonneg hA hB hR₀
  have hlim_le := altWRLimit_le_init hA hB hR₀
  obtain ⟨-, X, hX_norm, hX_fac, -⟩ := exists_endomorphism_posSqrt_factor_of_le hlim_nn hlim_le
  refine ⟨ContinuousLinearMap.range_posSqrt_le_of_nonneg_of_le hlim_nn hlim_le, ?_,
    X, hX_norm, hX_fac⟩
  rw [R₀.sqrtRangeClosure_def]
  exact Submodule.le_topologicalClosure _

end SqrtFactorization

section FactorizedComparison

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isClosed_inf_ker (P_A P_B : H →L[𝕜] H) :
    IsClosed ((P_A.ker ⊓ P_B.ker : Submodule 𝕜 H) : Set H) :=
  P_A.isClosed_ker.inter P_B.isClosed_ker

/-- Membership in the intrinsic shorted subspace `R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)`: since
`P_A.ker ⊓ P_B.ker` is closed, `u` lies in `M` if and only if
`R₀.posSqrt u ∈ P_A.ker ⊓ P_B.ker`. -/
theorem mem_shortedSubspace_inf_ker_iff (R₀ P_A P_B : H →L[𝕜] H) (u : R₀.sqrtRangeClosure) :
    u ∈ R₀.shortedSubspace (P_A.ker ⊓ P_B.ker) ↔ R₀.posSqrt u ∈ P_A.ker ⊓ P_B.ker :=
  R₀.mem_shortedSubspace_iff (isClosed_inf_ker P_A P_B)

/-- **Unique intrinsic contraction representation**: for every `R` with `0 ≤ R ≤ R₀`, there exists
a unique positive contraction `T` on `R₀.sqrtRangeClosure` satisfying `R₀.intrinsicOp T = R`. -/
theorem existsUnique_intrinsicOp_eq_of_le {R₀ R : H →L[𝕜] H} (hR : 0 ≤ R) (hRR₀ : R ≤ R₀) :
    ∃! T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure,
      0 ≤ T ∧ ‖T‖ ≤ 1 ∧ R₀.intrinsicOp T = R :=
  ContinuousLinearMap.existsUnique_intrinsicOp_eq hR hRR₀

/-- Extremal characterization of the shorted operator `R₀.shorted (P_A.ker ⊓ P_B.ker)` as the
greatest positive operator below `R₀` with range in `P_A.ker ⊓ P_B.ker`. -/
theorem isGreatest_shorted_inf_ker {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) (P_A P_B : H →L[𝕜] H) :
    IsGreatest {R : H →L[𝕜] H | 0 ≤ R ∧ R ≤ R₀ ∧ R.range ≤ P_A.ker ⊓ P_B.ker}
      (R₀.shorted (P_A.ker ⊓ P_B.ker)) :=
  R₀.isGreatest_shorted hR₀ (isClosed_inf_ker P_A P_B)

/-- **Intrinsic projection form of the shorted operator**: `R₀.shorted (P_A.ker ⊓ P_B.ker)` equals
`R₀.intrinsicOp P_M` where `P_M` is the orthogonal projection onto
`R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)`. -/
theorem shorted_inf_ker_eq_intrinsicOp_starProjection (R₀ P_A P_B : H →L[𝕜] H) :
    R₀.shorted (P_A.ker ⊓ P_B.ker) =
      R₀.intrinsicOp (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection :=
  R₀.shorted_def (P_A.ker ⊓ P_B.ker)

/-- Intrinsic factorization of `altWRLimit P_A P_B R₀` as `R₀.intrinsicOp T_∞` where
`T_∞ := R₀.intrinsicPull (altWRLimit P_A P_B R₀)`. -/
theorem altWRLimit_eq_intrinsicOp_pullback {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    altWRLimit P_A P_B R₀ = R₀.intrinsicOp (R₀.intrinsicPull (altWRLimit P_A P_B R₀)) :=
  (R₀.intrinsicOp_intrinsicPull (altWRLimit_nonneg hA hB hR₀)
    (altWRLimit_le_init hA hB hR₀)).symm

/-- **Dominance of `altWRLimit` by the shorted operator**: for orthogonal projections `P_A, P_B`
and `0 ≤ R₀`, `altWRLimit P_A P_B R₀ ≤ R₀.shorted (P_A.ker ⊓ P_B.ker)`. -/
theorem altWRLimit_le_shorted {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    altWRLimit P_A P_B R₀ ≤ R₀.shorted (P_A.ker ⊓ P_B.ker) :=
  R₀.le_shorted_of_le_of_range_le (isClosed_inf_ker P_A P_B) (altWRLimit_nonneg hA hB hR₀)
    (altWRLimit_le_init hA hB hR₀) (range_altWRLimit_le_inf_ker hA hB hR₀)

/-- **Intrinsic contraction bound**: the intrinsic pullback `T_∞` of `altWRLimit P_A P_B R₀`
satisfies `0 ≤ T_∞ ≤ P_M` on `R₀.sqrtRangeClosure`. -/
theorem intrinsicPull_altWRLimit_le_starProjection {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    R₀.intrinsicPull (altWRLimit P_A P_B R₀) ≤
      (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection := by
  rw [← R₀.intrinsicOp_le_intrinsicOp_iff, ← altWRLimit_eq_intrinsicOp_pullback hA hB hR₀,
    ← shorted_inf_ker_eq_intrinsicOp_starProjection]
  exact altWRLimit_le_shorted hA hB hR₀

/-- **Saturation equivalence**: `altWRLimit P_A P_B R₀` equals the shorted operator
`R₀.shorted (P_A.ker ⊓ P_B.ker)` if and only if its intrinsic pullback saturates the shorted
subspace projector `P_M`. -/
theorem altWRLimit_eq_shorted_iff_intrinsicPull_eq_starProjection {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    altWRLimit P_A P_B R₀ = R₀.shorted (P_A.ker ⊓ P_B.ker) ↔
      R₀.intrinsicPull (altWRLimit P_A P_B R₀) =
        (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection := by
  conv_lhs =>
    rw [altWRLimit_eq_intrinsicOp_pullback hA hB hR₀,
      shorted_inf_ker_eq_intrinsicOp_starProjection]
  exact R₀.intrinsicOp_inj

/-- **Vanishing of the shorted operator**: for `0 ≤ R₀` and `K := P_A.ker ⊓ P_B.ker`, the
following are equivalent: `R₀.shorted K = 0`, `R₀.shortedSubspace K = ⊥`,
`(R₀.shortedSubspace K).starProjection = 0`, no nonzero `u : R₀.sqrtRangeClosure` satisfies
`R₀.posSqrt u ∈ K`, and every positive operator below `R₀` with range in `K` vanishes. -/
theorem shorted_inf_ker_eq_zero_tfae {R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) (P_A P_B : H →L[𝕜] H) :
    [ R₀.shorted (P_A.ker ⊓ P_B.ker) = 0,
      R₀.shortedSubspace (P_A.ker ⊓ P_B.ker) = ⊥,
      (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection = 0,
      ∀ u : R₀.sqrtRangeClosure, R₀.posSqrt u ∈ P_A.ker ⊓ P_B.ker → u = 0,
      ∀ R : H →L[𝕜] H, 0 ≤ R → R ≤ R₀ → R.range ≤ P_A.ker ⊓ P_B.ker → R = 0 ].TFAE := by
  have hK := isClosed_inf_ker P_A P_B
  have htfae := R₀.shorted_eq_zero_tfae hK
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 1 ↔ 3 := htfae.out 1 3
  tfae_have 1 ↔ 4 := htfae.out 1 4
  tfae_have 1 → 5 := fun h R hR0 hRR₀ hR_range ↦
    le_antisymm (h ▸ R₀.le_shorted_of_le_of_range_le hK hR0 hRR₀ hR_range) hR0
  tfae_have 5 → 1 := fun h ↦
    h (R₀.shorted (P_A.ker ⊓ P_B.ker)) (R₀.shorted_nonneg _) (R₀.shorted_le_self hR₀ _)
      (R₀.range_shorted_le hK)
  tfae_finish

/-- If the shorted operator `R₀.shorted (P_A.ker ⊓ P_B.ker)` vanishes, then the alternating
weighted-residual limit `altWRLimit P_A P_B R₀` also vanishes. -/
theorem altWRLimit_eq_zero_of_shorted_eq_zero {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀)
    (hS : R₀.shorted (P_A.ker ⊓ P_B.ker) = 0) :
    altWRLimit P_A P_B R₀ = 0 :=
  le_antisymm (hS ▸ altWRLimit_le_shorted hA hB hR₀) (altWRLimit_nonneg hA hB hR₀)

private noncomputable def finTwoVec (i : Fin 2) : EuclideanSpace 𝕜 (Fin 2) :=
  EuclideanSpace.single i 1

private lemma finTwoVec_inner_self (i : Fin 2) :
    ⟪finTwoVec (𝕜 := 𝕜) i, finTwoVec i⟫_𝕜 = 1 := by
  have hnorm : ‖finTwoVec (𝕜 := 𝕜) i‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin 2)).1 i
  simp [inner_self_eq_norm_sq_to_K, hnorm]

private lemma finTwoVec_inner_ne {i j : Fin 2} (hij : i ≠ j) :
    ⟪finTwoVec (𝕜 := 𝕜) i, finTwoVec j⟫_𝕜 = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin 2)).2 hij

private lemma finTwo_eq_basis (x : EuclideanSpace 𝕜 (Fin 2)) :
    x = x 0 • finTwoVec 0 + x 1 • finTwoVec 1 := by
  ext i
  fin_cases i <;> simp [finTwoVec]

private lemma finTwo_op_ext {A B : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)}
    (h0 : A (finTwoVec 0) = B (finTwoVec 0)) (h1 : A (finTwoVec 1) = B (finTwoVec 1)) :
    A = B := by
  ext x i
  have hx := finTwo_eq_basis (𝕜 := 𝕜) x
  conv_lhs => rw [hx, map_add, map_smul, map_smul, h0, h1]
  conv_rhs => rw [hx, map_add, map_smul, map_smul]

/-- Failure of the converse to `altWRLimit_eq_zero_of_shorted_eq_zero`: there exist orthogonal
projections `P_A, P_B` and a positive operator `R₀` on `EuclideanSpace 𝕜 (Fin 2)` such that
`altWRLimit P_A P_B R₀ = 0` while `R₀.shorted (P_A.ker ⊓ P_B.ker) ≠ 0`. -/
theorem exists_altWRLimit_eq_zero_and_shorted_ne_zero :
    ∃ P_A P_B R₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      IsStarProjection P_A ∧ IsStarProjection P_B ∧ 0 ≤ R₀ ∧
        altWRLimit P_A P_B R₀ = 0 ∧ R₀.shorted (P_A.ker ⊓ P_B.ker) ≠ 0 := by
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := finTwoVec 0
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := finTwoVec 1
  have h00 : ⟪e₀, e₀⟫_𝕜 = 1 := finTwoVec_inner_self 0
  have h11 : ⟪e₁, e₁⟫_𝕜 = 1 := finTwoVec_inner_self 1
  have h01 : ⟪e₀, e₁⟫_𝕜 = 0 := finTwoVec_inner_ne (by decide)
  have h10 : ⟪e₁, e₀⟫_𝕜 = 0 := finTwoVec_inner_ne (by decide)
  let P_A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := 0
  let P_B : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    InnerProductSpace.rankOne 𝕜 e₁ e₁
  let w : EuclideanSpace 𝕜 (Fin 2) := e₀ + e₁
  let W : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    InnerProductSpace.rankOne 𝕜 w w
  let A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := 1 + W
  let R₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := A ∘L A
  have hPA : IsStarProjection P_A :=
    ⟨IsIdempotentElem.zero,
      IsSelfAdjoint.zero (EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))⟩
  have hPB_idem : IsIdempotentElem P_B := by
    change P_B ∘L P_B = P_B
    ext x
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, h11, mul_one]
  have hPB_sa : IsSelfAdjoint P_B :=
    (InnerProductSpace.isPositive_rankOne_self e₁).isSelfAdjoint
  have hPB : IsStarProjection P_B := ⟨hPB_idem, hPB_sa⟩
  have h1_nn : 0 ≤ (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hW_nn : 0 ≤ W :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self w)
  have hA_nn : 0 ≤ A := add_nonneg h1_nn hW_nn
  have hA_sa : IsSelfAdjoint A :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_nn).isSelfAdjoint
  have hR₀_nn : 0 ≤ R₀ := by
    rw [show R₀ = A† ∘L A by rw [hA_sa.adjoint_eq], ContinuousLinearMap.nonneg_iff_isPositive]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self A
  have hR₀_sqrt : R₀.posSqrt = A :=
    ((ContinuousLinearMap.eq_posSqrt_iff hR₀_nn).mpr ⟨hA_nn, rfl⟩).symm
  have hww : ⟪w, w⟫_𝕜 = 2 := by
    dsimp only [w]
    rw [inner_add_left, inner_add_right, inner_add_right, h00, h01, h10, h11, add_zero, zero_add,
      one_add_one_eq_two]
  have hwe0 : ⟪w, e₀⟫_𝕜 = 1 := by
    dsimp only [w]
    rw [inner_add_left, h00, h10, add_zero]
  have hwe1 : ⟪w, e₁⟫_𝕜 = 1 := by
    dsimp only [w]
    rw [inner_add_left, h01, h11, zero_add]
  have hA_inv : ∀ u, A (u - (3 : 𝕜)⁻¹ • W u) = u := fun u ↦ by
    have h3 : (3 : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    have hWWu : W (W u) = (2 : 𝕜) • W u := by
      dsimp only [W]
      rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right, hww,
        mul_comm, ← smul_smul]
    dsimp only [A]
    rw [add_apply, one_apply_eq_self, map_sub, map_smul, hWWu]
    calc
      u - (3 : 𝕜)⁻¹ • W u + (W u - (3 : 𝕜)⁻¹ • (2 : 𝕜) • W u)
        = u + ((1 : 𝕜) - (3 : 𝕜)⁻¹ - (3 : 𝕜)⁻¹ * 2) • W u := by module
      _ = u := by
          have hc : (1 : 𝕜) - (3 : 𝕜)⁻¹ - (3 : 𝕜)⁻¹ * 2 = 0 := by field_simp [h3]; ring
          rw [hc, zero_smul, add_zero]
  have hS_ne : R₀.shorted (P_A.ker ⊓ P_B.ker) ≠ 0 := by
    intro hS0
    have hall := ((shorted_inf_ker_eq_zero_tfae hR₀_nn P_A P_B).out 1 4).mp hS0
    let v : EuclideanSpace 𝕜 (Fin 2) := e₀ - (3 : 𝕜)⁻¹ • W e₀
    have hAv : A v = e₀ := hA_inv e₀
    let y : EuclideanSpace 𝕜 (Fin 2) := v - (3 : 𝕜)⁻¹ • W v
    have hAy : A y = v := hA_inv v
    have hv_mem : v ∈ R₀.sqrtRangeClosure := by
      rw [R₀.sqrtRangeClosure_def]
      refine Submodule.le_topologicalClosure _ ⟨y, ?_⟩
      simpa only [ContinuousLinearMap.coe_coe, hR₀_sqrt] using hAy
    have he0_ker : e₀ ∈ P_A.ker ⊓ P_B.ker := by
      refine ⟨by simp [P_A], ?_⟩
      change P_B e₀ = 0
      simp [P_B, InnerProductSpace.rankOne_apply, h10]
    have hu0 : (⟨v, hv_mem⟩ : R₀.sqrtRangeClosure) = 0 := by
      apply hall ⟨v, hv_mem⟩
      simpa only [hR₀_sqrt, hAv] using he0_ker
    have hv0 : v = 0 := congrArg Subtype.val hu0
    have he0_zero : e₀ = 0 := by rw [← hAv, hv0, map_zero]
    have h1_zero : (1 : 𝕜) = 0 := by simpa [he0_zero] using h00.symm
    exact one_ne_zero h1_zero
  have hlim_zero : altWRLimit P_A P_B R₀ = 0 := by
    set L := altWRLimit P_A P_B R₀
    have hL_nn : 0 ≤ L := altWRLimit_nonneg hPA hPB hR₀_nn
    have hL_sa : IsSelfAdjoint L := isSelfAdjoint_altWRLimit hPA hPB hR₀_nn
    have hL_le_R1 : L ≤ altWRSeq P_A P_B R₀ 1 := altWRLimit_le_altWRSeq hPA hPB hR₀_nn 1
    have hL_range : L.range ≤ P_A.ker ⊓ P_B.ker := range_altWRLimit_le_inf_ker hPA hPB hR₀_nn
    have hLe1 : L e₁ = 0 := by
      apply ext_inner_right 𝕜
      intro x
      rw [inner_zero_left]
      conv_lhs => rw [← hL_sa.adjoint_eq]
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hLx_ker : P_B (L x) = 0 := (hL_range ⟨x, rfl⟩).2
      have h := congrArg (fun u ↦ ⟪e₁, u⟫_𝕜) hLx_ker
      dsimp only [P_B] at h
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, h11, mul_one, inner_zero_right] at h
      exact h
    let z : EuclideanSpace 𝕜 (Fin 2) := e₀ - (2 : 𝕜) • e₁
    have hR1_z : altWRSeq P_A P_B R₀ 1 z = 0 := by
      rw [altWRSeq_even_succ P_A P_B R₀ Even.zero, altWRSeq_zero, weightedResidual_apply,
        hR₀_sqrt]
      have hAz : A z = -(3 : 𝕜) • e₁ := by
        dsimp only [A, W, z]
        rw [add_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply, inner_sub_right,
          inner_smul_right, hwe0, hwe1, mul_one]
        dsimp only [w]
        module
      have h1PB_e1 : (1 - P_B) e₁ = 0 := by
        dsimp only [P_B]
        rw [sub_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply, h11, one_smul,
          sub_self]
      rw [hAz, map_smul, h1PB_e1, smul_zero, map_zero]
    have hLz : L z = 0 :=
      ContinuousLinearMap.ker_le_ker_of_nonneg_of_le hL_nn hL_le_R1 hR1_z
    have hLe0 : L e₀ = 0 := by
      have heq : e₀ = z + (2 : 𝕜) • e₁ := by simp [z]
      rw [heq, map_add, map_smul, hLz, hLe1, smul_zero, add_zero]
    exact finTwo_op_ext (by simpa using hLe0) (by simpa using hLe1)
  exact ⟨P_A, P_B, R₀, hPA, hPB, hR₀_nn, hlim_zero, hS_ne⟩

end FactorizedComparison

section IntrinsicResidualMaps

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The **intrinsic weighted residual map** `Ψ_P(T)` on `R₀.sqrtRangeClosure`, defined by pulling
back `weightedResidual P (R₀.intrinsicOp T)` along `R₀.intrinsicPull`. -/
noncomputable def intrinsicResidual (R₀ P : H →L[𝕜] H)
    (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) :
    R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure :=
  R₀.intrinsicPull (weightedResidual P (R₀.intrinsicOp T))

/-- Definitional unfolding of `intrinsicResidual`. -/
theorem intrinsicResidual_def (R₀ P : H →L[𝕜] H)
    (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) :
    intrinsicResidual R₀ P T = R₀.intrinsicPull (weightedResidual P (R₀.intrinsicOp T)) := by
  rfl

/-- Pointwise evaluation of `intrinsicResidual`. -/
@[simp, grind =]
theorem intrinsicResidual_apply (R₀ P : H →L[𝕜] H)
    (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) (u : R₀.sqrtRangeClosure) :
    intrinsicResidual R₀ P T u = R₀.intrinsicPull (weightedResidual P (R₀.intrinsicOp T)) u := by
  rfl

/-- Every `intrinsicResidual R₀ P T` is nonnegative in the Loewner order on
`R₀.sqrtRangeClosure`. -/
theorem intrinsicResidual_nonneg (R₀ P : H →L[𝕜] H)
    (T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure) :
    0 ≤ intrinsicResidual R₀ P T :=
  R₀.intrinsicPull_nonneg _

/-- **Defining intertwining relation for `intrinsicResidual`**: when `0 ≤ R₀`, `P` is an
orthogonal projection, and `0 ≤ T ≤ 1`, `R₀.intrinsicOp (intrinsicResidual R₀ P T)` equals
`weightedResidual P (R₀.intrinsicOp T)`. -/
theorem intrinsicOp_intrinsicResidual {R₀ P : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) (hP : IsStarProjection P)
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    R₀.intrinsicOp (intrinsicResidual R₀ P T) = weightedResidual P (R₀.intrinsicOp T) := by
  have hR_nn : 0 ≤ R₀.intrinsicOp T := R₀.intrinsicOp_nonneg hT0
  have hR_le : R₀.intrinsicOp T ≤ R₀ := R₀.intrinsicOp_le_self hR₀ hT1
  exact R₀.intrinsicOp_intrinsicPull (weightedResidual_nonneg hP _)
    ((weightedResidual_le_self hP hR_nn).trans hR_le)

/-- Uniqueness characterization of `intrinsicResidual`: for `0 ≤ R₀`, orthogonal projection `P`,
and `0 ≤ T ≤ 1`, an operator `S` on `R₀.sqrtRangeClosure` equals `intrinsicResidual R₀ P T` if and
only if `R₀.intrinsicOp S = weightedResidual P (R₀.intrinsicOp T)`. -/
theorem eq_intrinsicResidual_iff {R₀ P : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) (hP : IsStarProjection P)
    {T S : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    S = intrinsicResidual R₀ P T ↔ R₀.intrinsicOp S = weightedResidual P (R₀.intrinsicOp T) := by
  rw [← intrinsicOp_intrinsicResidual hR₀ hP hT0 hT1, R₀.intrinsicOp_inj]

/-- Step-wise Loewner decrease `intrinsicResidual R₀ P T ≤ T` for `0 ≤ T ≤ 1`. -/
theorem intrinsicResidual_le_self {R₀ P : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) (hP : IsStarProjection P)
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    intrinsicResidual R₀ P T ≤ T := by
  rw [← R₀.intrinsicOp_le_intrinsicOp_iff, intrinsicOp_intrinsicResidual hR₀ hP hT0 hT1]
  exact weightedResidual_le_self hP (R₀.intrinsicOp_nonneg hT0)

/-- Upper bound `intrinsicResidual R₀ P T ≤ 1` for `0 ≤ T ≤ 1`. -/
theorem intrinsicResidual_le_one {R₀ P : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) (hP : IsStarProjection P)
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    intrinsicResidual R₀ P T ≤ 1 :=
  (intrinsicResidual_le_self hR₀ hP hT0 hT1).trans hT1

/-- Contraction bound `‖intrinsicResidual R₀ P T‖ ≤ 1` for `0 ≤ T ≤ 1`. -/
theorem norm_intrinsicResidual_le_one {R₀ P : H →L[𝕜] H} (hR₀ : 0 ≤ R₀) (hP : IsStarProjection P)
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ‖intrinsicResidual R₀ P T‖ ≤ 1 :=
  (ContinuousLinearMap.norm_le_one_iff_le_one_of_nonneg
    (intrinsicResidual_nonneg R₀ P T)).mpr (intrinsicResidual_le_one hR₀ hP hT0 hT1)

/-- **Fixed-point property below the shorted subspace projector**: if `K ≤ P.ker` and
`0 ≤ T ≤ (R₀.shortedSubspace K).starProjection`, then `intrinsicResidual R₀ P T = T`. -/
theorem intrinsicResidual_eq_self_of_le_starProjection {R₀ P : H →L[𝕜] H} (hR₀ : 0 ≤ R₀)
    (hP : IsStarProjection P) {K : Submodule 𝕜 H} (hKP : K ≤ P.ker)
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT0 : 0 ≤ T)
    (hTM : T ≤ (R₀.shortedSubspace K).starProjection) :
    intrinsicResidual R₀ P T = T := by
  have hPM_le_one : (R₀.shortedSubspace K).starProjection ≤ 1 := by
    calc
      (R₀.shortedSubspace K).starProjection
        ≤ (⊤ : Submodule 𝕜 R₀.sqrtRangeClosure).starProjection :=
          Submodule.starProjection_le_starProjection_iff.mpr le_top
      _ = 1 := Submodule.starProjection_top'
  have hT1 : T ≤ 1 := hTM.trans hPM_le_one
  have hR_nn : 0 ≤ R₀.intrinsicOp T := R₀.intrinsicOp_nonneg hT0
  have hR_le_short : R₀.intrinsicOp T ≤ R₀.shorted P.ker := by
    calc
      R₀.intrinsicOp T ≤ R₀.intrinsicOp (R₀.shortedSubspace K).starProjection :=
        R₀.intrinsicOp_mono hTM
      _ = R₀.shorted K := (R₀.shorted_def K).symm
      _ ≤ R₀.shorted P.ker := R₀.shorted_mono_right hKP
  have hR_range : (R₀.intrinsicOp T).range ≤ P.ker :=
    (range_le_posSqrt hR_nn).trans <|
      (ContinuousLinearMap.range_posSqrt_le_of_nonneg_of_le hR_nn hR_le_short).trans <|
        posSqrt_range_le_of_range_le (R₀.shorted_nonneg P.ker) P.isClosed_ker
          (R₀.range_shorted_le P.isClosed_ker)
  have hfix : weightedResidual P (R₀.intrinsicOp T) = R₀.intrinsicOp T :=
    (weightedResidual_eq_self_iff hP hR_nn).mpr hR_range
  rw [intrinsicResidual_def, hfix, R₀.intrinsicPull_intrinsicOp hR₀ hT0 hT1]

/-- For `0 ≤ T ≤ P_M` where `M = R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)`, `Ψ_{P_A}(T) = T`. -/
theorem intrinsicResidual_left_eq_self_of_le_starProjection {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hR₀ : 0 ≤ R₀)
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT0 : 0 ≤ T)
    (hTM : T ≤ (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection) :
    intrinsicResidual R₀ P_A T = T :=
  intrinsicResidual_eq_self_of_le_starProjection hR₀ hA inf_le_left hT0 hTM

/-- For `0 ≤ T ≤ P_M` where `M = R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)`, `Ψ_{P_B}(T) = T`. -/
theorem intrinsicResidual_right_eq_self_of_le_starProjection {P_A P_B R₀ : H →L[𝕜] H}
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀)
    {T : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure} (hT0 : 0 ≤ T)
    (hTM : T ≤ (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection) :
    intrinsicResidual R₀ P_B T = T :=
  intrinsicResidual_eq_self_of_le_starProjection hR₀ hB inf_le_right hT0 hTM

/-- The **intrinsic alternating weighted residual sequence** `T_n` on `R₀.sqrtRangeClosure`,
initialized at `T_0 = 1` and updated via `T_{n+1} = Ψ_{P_B}(T_n)` for even `n` and
`T_{n+1} = Ψ_{P_A}(T_n)` for odd `n`. -/
noncomputable def intrinsicAltWRSeq (R₀ P_A P_B : H →L[𝕜] H) :
    ℕ → R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure
  | 0 => 1
  | n + 1 => intrinsicResidual R₀ (altWRProj P_A P_B n) (intrinsicAltWRSeq R₀ P_A P_B n)

/-- Base step `T_0 = 1` of `intrinsicAltWRSeq`. -/
@[simp, grind =]
theorem intrinsicAltWRSeq_zero (R₀ P_A P_B : H →L[𝕜] H) :
    intrinsicAltWRSeq R₀ P_A P_B 0 = 1 := by
  rfl

/-- Inductive step of `intrinsicAltWRSeq`. -/
@[simp, grind =]
theorem intrinsicAltWRSeq_succ (R₀ P_A P_B : H →L[𝕜] H) (n : ℕ) :
    intrinsicAltWRSeq R₀ P_A P_B (n + 1) =
      intrinsicResidual R₀ (altWRProj P_A P_B n) (intrinsicAltWRSeq R₀ P_A P_B n) := by
  rfl

/-- Even-step update `T_{n+1} = Ψ_{P_B}(T_n)`. -/
theorem intrinsicAltWRSeq_even_succ (R₀ P_A P_B : H →L[𝕜] H) {n : ℕ} (hn : Even n) :
    intrinsicAltWRSeq R₀ P_A P_B (n + 1) =
      intrinsicResidual R₀ P_B (intrinsicAltWRSeq R₀ P_A P_B n) := by
  rw [intrinsicAltWRSeq_succ, altWRProj_even P_A P_B hn]

/-- Odd-step update `T_{n+1} = Ψ_{P_A}(T_n)`. -/
theorem intrinsicAltWRSeq_odd_succ (R₀ P_A P_B : H →L[𝕜] H) {n : ℕ} (hn : Odd n) :
    intrinsicAltWRSeq R₀ P_A P_B (n + 1) =
      intrinsicResidual R₀ P_A (intrinsicAltWRSeq R₀ P_A P_B n) := by
  rw [intrinsicAltWRSeq_succ, altWRProj_odd P_A P_B hn]

/-- Every term of `intrinsicAltWRSeq` is nonnegative in the Loewner order. -/
theorem intrinsicAltWRSeq_nonneg (R₀ P_A P_B : H →L[𝕜] H) :
    ∀ n, 0 ≤ intrinsicAltWRSeq R₀ P_A P_B n
  | 0 => ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  | n + 1 => intrinsicResidual_nonneg R₀ (altWRProj P_A P_B n) (intrinsicAltWRSeq R₀ P_A P_B n)

/-- Every term of `intrinsicAltWRSeq` is bounded above by `1` in the Loewner order. -/
theorem intrinsicAltWRSeq_le_one {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    ∀ n, intrinsicAltWRSeq R₀ P_A P_B n ≤ 1
  | 0 => le_rfl
  | n + 1 =>
      intrinsicResidual_le_one hR₀ (isStarProjection_altWRProj hA hB n)
        (intrinsicAltWRSeq_nonneg R₀ P_A P_B n) (intrinsicAltWRSeq_le_one hA hB hR₀ n)

/-- Step-wise Loewner decrease `T_{n+1} ≤ T_n` of `intrinsicAltWRSeq`. -/
theorem intrinsicAltWRSeq_succ_le {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (n : ℕ) :
    intrinsicAltWRSeq R₀ P_A P_B (n + 1) ≤ intrinsicAltWRSeq R₀ P_A P_B n :=
  intrinsicResidual_le_self hR₀ (isStarProjection_altWRProj hA hB n)
    (intrinsicAltWRSeq_nonneg R₀ P_A P_B n) (intrinsicAltWRSeq_le_one hA hB hR₀ n)

/-- The intrinsic sequence `intrinsicAltWRSeq R₀ P_A P_B` is antitone in the Loewner order. -/
theorem intrinsicAltWRSeq_antitone {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    Antitone (intrinsicAltWRSeq R₀ P_A P_B) :=
  antitone_nat_of_succ_le (intrinsicAltWRSeq_succ_le hA hB hR₀)

/-- Pushing forward `intrinsicAltWRSeq R₀ P_A P_B n` recovers the ambient iterate
`altWRSeq P_A P_B R₀ n`. -/
theorem intrinsicOp_intrinsicAltWRSeq_eq_altWRSeq {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    ∀ n, R₀.intrinsicOp (intrinsicAltWRSeq R₀ P_A P_B n) = altWRSeq P_A P_B R₀ n
  | 0 => by rw [intrinsicAltWRSeq_zero, altWRSeq_zero, R₀.intrinsicOp_one hR₀]
  | n + 1 => by
      rw [intrinsicAltWRSeq_succ,
        intrinsicOp_intrinsicResidual hR₀ (isStarProjection_altWRProj hA hB n)
          (intrinsicAltWRSeq_nonneg R₀ P_A P_B n) (intrinsicAltWRSeq_le_one hA hB hR₀ n),
        intrinsicOp_intrinsicAltWRSeq_eq_altWRSeq hA hB hR₀ n, altWRSeq_succ]

/-- `intrinsicAltWRSeq R₀ P_A P_B n` coincides with `R₀.intrinsicPull (altWRSeq P_A P_B R₀ n)`. -/
theorem intrinsicAltWRSeq_eq_intrinsicPull_altWRSeq {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (n : ℕ) :
    intrinsicAltWRSeq R₀ P_A P_B n = R₀.intrinsicPull (altWRSeq P_A P_B R₀ n) := by
  rw [← intrinsicOp_intrinsicAltWRSeq_eq_altWRSeq hA hB hR₀ n,
    R₀.intrinsicPull_intrinsicOp hR₀ (intrinsicAltWRSeq_nonneg R₀ P_A P_B n)
      (intrinsicAltWRSeq_le_one hA hB hR₀ n)]

/-- **Strong-operator-topology convergence of `intrinsicAltWRSeq`**: `T_n` converges strongly on
`R₀.sqrtRangeClosure` to the positive contraction `T_∞ = R₀.intrinsicPull (altWRLimit P_A P_B R₀)`
satisfying `altWRLimit P_A P_B R₀ = R₀.intrinsicOp T_∞`. -/
theorem tendsto_intrinsicAltWRSeq_intrinsicPull_altWRLimit {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀)
    (u : R₀.sqrtRangeClosure) :
    Tendsto (fun n ↦ intrinsicAltWRSeq R₀ P_A P_B n u) atTop
      (𝓝 (R₀.intrinsicPull (altWRLimit P_A P_B R₀) u)) := by
  obtain ⟨T_star, -, hT_lim, -, -⟩ :=
    ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow (IsSelfAdjoint.zero _)
      (intrinsicAltWRSeq_antitone hA hB hR₀) (intrinsicAltWRSeq_nonneg R₀ P_A P_B)
  have hpush_lim : ∀ x : H,
      Tendsto (fun n ↦ altWRSeq P_A P_B R₀ n x) atTop (𝓝 (R₀.intrinsicOp T_star x)) := fun x ↦ by
    let ux : R₀.sqrtRangeClosure := R₀.sqrtRangeClosure.orthogonalProjectionOnto (R₀.posSqrt x)
    have hstep : ∀ S : R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure,
        (R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL) (S ux) = R₀.intrinsicOp S x :=
      fun S ↦ (R₀.intrinsicOp_apply S x).symm
    have hcont :=
      ((R₀.posSqrt ∘L R₀.sqrtRangeClosure.subtypeL).continuous.tendsto (T_star ux)).comp
        (hT_lim ux)
    simp_rw [Function.comp_def, hstep,
      intrinsicOp_intrinsicAltWRSeq_eq_altWRSeq hA hB hR₀] at hcont
    exact hcont
  have hpush_eq : R₀.intrinsicOp T_star = altWRLimit P_A P_B R₀ :=
    eq_altWRLimit_of_tendsto hA hB hR₀ hpush_lim
  have hT_eq : T_star = R₀.intrinsicPull (altWRLimit P_A P_B R₀) :=
    R₀.intrinsicOp_injective (hpush_eq.trans (altWRLimit_eq_intrinsicOp_pullback hA hB hR₀))
  exact hT_eq ▸ hT_lim u

end IntrinsicResidualMaps

section GapAndSupport

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The **intrinsic non-commutative gap operator** `G := P_M - T_∞` on `R₀.sqrtRangeClosure`,
measuring the discrepancy between the shorted subspace projector and the intrinsic pullback of
`altWRLimit P_A P_B R₀`. -/
noncomputable def altWRGap (R₀ P_A P_B : H →L[𝕜] H) :
    R₀.sqrtRangeClosure →L[𝕜] R₀.sqrtRangeClosure :=
  (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection -
    R₀.intrinsicPull (altWRLimit P_A P_B R₀)

/-- Definitional unfolding of `altWRGap`. -/
theorem altWRGap_def (R₀ P_A P_B : H →L[𝕜] H) :
    altWRGap R₀ P_A P_B =
      (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection -
        R₀.intrinsicPull (altWRLimit P_A P_B R₀) := by
  rfl

/-- Pointwise evaluation of `altWRGap`. -/
@[simp, grind =]
theorem altWRGap_apply (R₀ P_A P_B : H →L[𝕜] H) (u : R₀.sqrtRangeClosure) :
    altWRGap R₀ P_A P_B u =
      (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection u -
        R₀.intrinsicPull (altWRLimit P_A P_B R₀) u := by
  rfl

/-- Positivity `0 ≤ G` of the intrinsic gap operator `altWRGap R₀ P_A P_B`. -/
theorem altWRGap_nonneg {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    0 ≤ altWRGap R₀ P_A P_B :=
  sub_nonneg.mpr (intrinsicPull_altWRLimit_le_starProjection hA hB hR₀)

/-- Range localization `ran(G) ≤ M` of the intrinsic gap operator inside
`R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)`. -/
theorem range_altWRGap_le {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    (altWRGap R₀ P_A P_B).range ≤ R₀.shortedSubspace (P_A.ker ⊓ P_B.ker) := by
  set M := R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)
  have hG_nn : 0 ≤ altWRGap R₀ P_A P_B := altWRGap_nonneg hA hB hR₀
  have hG_le : altWRGap R₀ P_A P_B ≤ M.starProjection := by
    rw [altWRGap_def]
    exact sub_le_self _ (R₀.intrinsicPull_nonneg _)
  have hPM_sqrt : M.starProjection.posSqrt = M.starProjection :=
    ContinuousLinearMap.posSqrt_of_isStarProjection (isStarProjection_starProjection (U := M))
  have hPM_range : M.starProjection.range ≤ M := by
    rintro _ ⟨u, rfl⟩
    exact Submodule.starProjection_apply_mem M u
  refine (range_le_posSqrt hG_nn).trans ?_
  refine (ContinuousLinearMap.range_posSqrt_le_of_nonneg_of_le hG_nn hG_le).trans ?_
  rwa [hPM_sqrt]

/-- **Gap factorization**: `S - R_∞ = R₀.intrinsicOp (altWRGap R₀ P_A P_B)`. -/
theorem shorted_sub_altWRLimit_eq_intrinsicOp_altWRGap {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    R₀.shorted (P_A.ker ⊓ P_B.ker) - altWRLimit P_A P_B R₀ =
      R₀.intrinsicOp (altWRGap R₀ P_A P_B) := by
  rw [altWRGap_def, R₀.intrinsicOp_sub, ← shorted_inf_ker_eq_intrinsicOp_starProjection,
    ← altWRLimit_eq_intrinsicOp_pullback hA hB hR₀]

/-- Vanishing of the gap characterizes equality `S = R_∞`:
`R₀.shorted (P_A.ker ⊓ P_B.ker) = altWRLimit P_A P_B R₀ ↔ altWRGap R₀ P_A P_B = 0`. -/
theorem shorted_eq_altWRLimit_iff_altWRGap_eq_zero {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    R₀.shorted (P_A.ker ⊓ P_B.ker) = altWRLimit P_A P_B R₀ ↔ altWRGap R₀ P_A P_B = 0 := by
  rw [← sub_eq_zero, shorted_sub_altWRLimit_eq_intrinsicOp_altWRGap hA hB hR₀,
    ← R₀.intrinsicOp_zero, R₀.intrinsicOp_inj]

/-- **Kernel comparison**: `ker S ≤ ker R_∞` for `S = R₀.shorted (P_A.ker ⊓ P_B.ker)` and
`R_∞ = altWRLimit P_A P_B R₀`. -/
theorem shorted_ker_le_altWRLimit_ker {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    (R₀.shorted (P_A.ker ⊓ P_B.ker)).ker ≤ (altWRLimit P_A P_B R₀).ker :=
  ContinuousLinearMap.ker_le_ker_of_nonneg_of_le (altWRLimit_nonneg hA hB hR₀)
    (altWRLimit_le_shorted hA hB hR₀)

/-- **Support projection comparison**: `R_∞.supportProj ≤ S.supportProj` for
`S = R₀.shorted (P_A.ker ⊓ P_B.ker)` and `R_∞ = altWRLimit P_A P_B R₀`. -/
theorem altWRLimit_supportProj_le_shorted_supportProj {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) :
    (altWRLimit P_A P_B R₀).supportProj ≤ (R₀.shorted (P_A.ker ⊓ P_B.ker)).supportProj :=
  ContinuousLinearMap.supportProj_le_of_nonneg_of_le (altWRLimit_nonneg hA hB hR₀)
    (altWRLimit_le_shorted hA hB hR₀)

end GapAndSupport

section CommutingCase

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- First iterate in the commuting case: if `0 ≤ R₀` commutes with `P_B`, then
`altWRSeq P_A P_B R₀ 1 = R₀ ∘L (1 - P_B)`. -/
theorem altWRSeq_one_of_commute (P_A : H →L[𝕜] H) {P_B R₀ : H →L[𝕜] H} (hR₀ : 0 ≤ R₀)
    (hR₀B : Commute R₀ P_B) :
    altWRSeq P_A P_B R₀ 1 = R₀ ∘L (1 - P_B) := by
  rw [altWRSeq_even_succ P_A P_B R₀ Even.zero, altWRSeq_zero]
  exact weightedResidual_eq_comp_one_sub_of_commute hR₀ hR₀B

/-- Second iterate in the commuting case: if `0 ≤ R₀` and `P_B` is an orthogonal projection with
`Commute R₀ P_A`, `Commute R₀ P_B`, and `Commute P_A P_B`, then
`altWRSeq P_A P_B R₀ 2 = R₀ ∘L (1 - P_B) ∘L (1 - P_A)`. -/
theorem altWRSeq_two_of_commute {P_A P_B R₀ : H →L[𝕜] H} (hB : IsStarProjection P_B)
    (hR₀ : 0 ≤ R₀) (hR₀A : Commute R₀ P_A) (hR₀B : Commute R₀ P_B) (hAB : Commute P_A P_B) :
    altWRSeq P_A P_B R₀ 2 = R₀ ∘L (1 - P_B) ∘L (1 - P_A) := by
  have h1_nn : 0 ≤ R₀ ∘L (1 - P_B) := by
    rw [← altWRSeq_one_of_commute P_A hR₀ hR₀B, altWRSeq_even_succ P_A P_B R₀ Even.zero,
      altWRSeq_zero]
    exact weightedResidual_nonneg hB R₀
  have hcomm1A : Commute (R₀ ∘L (1 - P_B)) P_A :=
    hR₀A.mul_left ((Commute.one_left P_A).sub_left hAB.symm)
  calc
    altWRSeq P_A P_B R₀ 2
      = weightedResidual P_A (altWRSeq P_A P_B R₀ 1) :=
          altWRSeq_odd_succ P_A P_B R₀ odd_one
    _ = weightedResidual P_A (R₀ ∘L (1 - P_B)) := by rw [altWRSeq_one_of_commute P_A hR₀ hR₀B]
    _ = (R₀ ∘L (1 - P_B)) ∘L (1 - P_A) :=
          weightedResidual_eq_comp_one_sub_of_commute h1_nn hcomm1A
    _ = R₀ ∘L (1 - P_B) ∘L (1 - P_A) := by rw [ContinuousLinearMap.comp_assoc]

/-- Exact finite-step stabilization in the commuting case: for all `n ≥ 2`,
`altWRSeq P_A P_B R₀ n = R₀ ∘L (1 - P_B) ∘L (1 - P_A)`. -/
theorem altWRSeq_eq_of_two_le_of_commute {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (hR₀A : Commute R₀ P_A) (hR₀B : Commute R₀ P_B)
    (hAB : Commute P_A P_B) {n : ℕ} (hn : 2 ≤ n) :
    altWRSeq P_A P_B R₀ n = R₀ ∘L (1 - P_B) ∘L (1 - P_A) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have h1A_idem : (1 - P_A) * (1 - P_A) = 1 - P_A := hA.one_sub.isIdempotentElem.eq
  have h1B_idem : (1 - P_B) * (1 - P_B) = 1 - P_B := hB.one_sub.isIdempotentElem.eq
  have hcomm_1A_1B : Commute (1 - P_A) (1 - P_B) :=
    ((Commute.one_right _).sub_right ((Commute.one_left P_B).sub_left hAB))
  have hcomm2A : Commute (R₀ ∘L (1 - P_B) ∘L (1 - P_A)) P_A :=
    hR₀A.mul_left (((Commute.one_left P_A).sub_left hAB.symm).mul_left
      ((Commute.one_left P_A).sub_left (Commute.refl P_A)))
  have hcomm2B : Commute (R₀ ∘L (1 - P_B) ∘L (1 - P_A)) P_B :=
    hR₀B.mul_left (((Commute.one_left P_B).sub_left (Commute.refl P_B)).mul_left
      ((Commute.one_left P_B).sub_left hAB))
  induction m with
  | zero => exact altWRSeq_two_of_commute hB hR₀ hR₀A hR₀B hAB
  | succ m ih =>
      have h2_nn : 0 ≤ R₀ ∘L (1 - P_B) ∘L (1 - P_A) := by
        rw [← ih]
        exact altWRSeq_nonneg hA hB hR₀ (m + 2)
      change altWRSeq P_A P_B R₀ ((m + 2) + 1) = R₀ ∘L (1 - P_B) ∘L (1 - P_A)
      rcases Nat.even_or_odd (m + 2) with hm | hm
      · rw [altWRSeq_even_succ P_A P_B R₀ hm, ih,
          weightedResidual_eq_comp_one_sub_of_commute h2_nn hcomm2B]
        change (R₀ * ((1 - P_B) * (1 - P_A))) * (1 - P_B) = R₀ * ((1 - P_B) * (1 - P_A))
        rw [mul_assoc, mul_assoc (1 - P_B), hcomm_1A_1B.eq, ← mul_assoc (1 - P_B), h1B_idem]
      · rw [altWRSeq_odd_succ P_A P_B R₀ hm, ih,
          weightedResidual_eq_comp_one_sub_of_commute h2_nn hcomm2A]
        change (R₀ * ((1 - P_B) * (1 - P_A))) * (1 - P_A) = R₀ * ((1 - P_B) * (1 - P_A))
        rw [mul_assoc, mul_assoc (1 - P_B), h1A_idem]

/-- For commuting orthogonal projections `P_A` and `P_B`, `(1 - P_B) ∘L (1 - P_A)` is the
orthogonal projection onto `P_A.ker ⊓ P_B.ker`. -/
theorem one_sub_comp_one_sub_eq_starProjection_inf_ker_of_commute {P_A P_B : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hAB : Commute P_A P_B) :
    let K := P_A.ker ⊓ P_B.ker
    have : K.HasOrthogonalProjection := hasOrthogonalProjection_inf_ker P_A P_B
    (1 - P_B) ∘L (1 - P_A) = K.starProjection := by
  intro K
  have : K.HasOrthogonalProjection := hasOrthogonalProjection_inf_ker P_A P_B
  let Q : H →L[𝕜] H := (1 - P_B) ∘L (1 - P_A)
  have hcomm_1B_1A : Commute (1 - P_B) (1 - P_A) :=
    (Commute.one_right _).sub_right ((Commute.one_left P_A).sub_left hAB.symm)
  have hQ : IsStarProjection Q := hB.one_sub.mul hA.one_sub hcomm_1B_1A
  have hQ_mem : ∀ x, Q x ∈ K := fun x ↦ by
    refine ⟨?_, ?_⟩
    · change (P_A * ((1 - P_B) * (1 - P_A))) x = 0
      have hcommA : P_A * (1 - P_B) = (1 - P_B) * P_A :=
        ((Commute.one_right P_A).sub_right hAB).eq
      rw [← mul_assoc, hcommA, mul_assoc, hA.mul_one_sub_self, mul_zero, zero_apply]
    · change (P_B * ((1 - P_B) * (1 - P_A))) x = 0
      rw [← mul_assoc, hB.mul_one_sub_self, zero_mul, zero_apply]
  have hPK_Q : K.starProjection ∘L Q = Q := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (hQ_mem x)
  have hQ_PK : Q ∘L K.starProjection = K.starProjection := by
    ext x
    obtain ⟨hPAx, hPBx⟩ : K.starProjection x ∈ P_A.ker ∧ K.starProjection x ∈ P_B.ker :=
      Submodule.starProjection_apply_mem K x
    change (1 - P_B) ((1 - P_A) (K.starProjection x)) = K.starProjection x
    have hPA0 : P_A (K.starProjection x) = 0 := hPAx
    have hPB0 : P_B (K.starProjection x) = 0 := hPBx
    simp [sub_apply, hPA0, hPB0]
  have hadj := congrArg ContinuousLinearMap.adjoint hPK_Q
  rw [ContinuousLinearMap.adjoint_comp, hQ.isSelfAdjoint.adjoint_eq,
    (isStarProjection_starProjection (U := K)).isSelfAdjoint.adjoint_eq, hQ_PK] at hadj
  exact hadj.symm

/-- **Commuting case**: if `0 ≤ R₀`, `P_A`, and `P_B` all commute, then `altWRLimit P_A P_B R₀`
equals `R₀ ∘L (P_A.ker ⊓ P_B.ker).starProjection` and coincides with the shorted operator
`R₀.shorted (P_A.ker ⊓ P_B.ker)`. -/
theorem altWRLimit_eq_shorted_of_commute {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (hR₀A : Commute R₀ P_A) (hR₀B : Commute R₀ P_B)
    (hAB : Commute P_A P_B) :
    let K := P_A.ker ⊓ P_B.ker
    have : K.HasOrthogonalProjection := hasOrthogonalProjection_inf_ker P_A P_B
    altWRLimit P_A P_B R₀ = R₀ ∘L K.starProjection ∧
      altWRLimit P_A P_B R₀ = R₀.shorted K := by
  intro K
  have : K.HasOrthogonalProjection := hasOrthogonalProjection_inf_ker P_A P_B
  have hPK_eq : (1 - P_B) ∘L (1 - P_A) = K.starProjection :=
    one_sub_comp_one_sub_eq_starProjection_inf_ker_of_commute hA hB hAB
  have hlim_prod : altWRLimit P_A P_B R₀ = R₀ ∘L (1 - P_B) ∘L (1 - P_A) := by
    refine (eq_altWRLimit_of_tendsto hA hB hR₀ fun x ↦ ?_).symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ eventually_ge_atTop 2 ] with n hn
    rw [altWRSeq_eq_of_two_le_of_commute hA hB hR₀ hR₀A hR₀B hAB hn]
  have hlim_PK : altWRLimit P_A P_B R₀ = R₀ ∘L K.starProjection := by
    rwa [hPK_eq] at hlim_prod
  have hcomm_PK : Commute R₀ K.starProjection := by
    rw [← hPK_eq]
    exact ((Commute.one_right R₀).sub_right hR₀B).mul_right
      ((Commute.one_right R₀).sub_right hR₀A)
  exact ⟨hlim_PK, hlim_PK.trans (R₀.shorted_eq_comp_starProjection_of_commute hR₀ hcomm_PK).symm⟩

/-- Intrinsic form of the commuting case: when `0 ≤ R₀`, `P_A`, and `P_B` all commute,
`R₀.intrinsicPull (altWRLimit P_A P_B R₀)` equals
`(R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection`. -/
theorem intrinsicPull_altWRLimit_eq_starProjection_of_commute {P_A P_B R₀ : H →L[𝕜] H}
    (hA : IsStarProjection P_A) (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀)
    (hR₀A : Commute R₀ P_A) (hR₀B : Commute R₀ P_B) (hAB : Commute P_A P_B) :
    R₀.intrinsicPull (altWRLimit P_A P_B R₀) =
      (R₀.shortedSubspace (P_A.ker ⊓ P_B.ker)).starProjection :=
  (altWRLimit_eq_shorted_iff_intrinsicPull_eq_starProjection hA hB hR₀).mp
    (altWRLimit_eq_shorted_of_commute hA hB hR₀ hR₀A hR₀B hAB).2

/-- In the commuting case, the intrinsic gap operator `altWRGap R₀ P_A P_B` vanishes. -/
theorem altWRGap_eq_zero_of_commute {P_A P_B R₀ : H →L[𝕜] H} (hA : IsStarProjection P_A)
    (hB : IsStarProjection P_B) (hR₀ : 0 ≤ R₀) (hR₀A : Commute R₀ P_A) (hR₀B : Commute R₀ P_B)
    (hAB : Commute P_A P_B) :
    altWRGap R₀ P_A P_B = 0 :=
  (shorted_eq_altWRLimit_iff_altWRGap_eq_zero hA hB hR₀).mp
    (altWRLimit_eq_shorted_of_commute hA hB hR₀ hR₀A hR₀B hAB).2.symm

end CommutingCase

end Papers.arxiv_2512_06968
