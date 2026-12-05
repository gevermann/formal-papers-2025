module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Welters, "Effective Operators in the
   Theory of Composites: Hilbert Space Framework", arXiv:2512.09860 (v1),
   https://arxiv.org/abs/2512.09860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09860.ZProblemCore

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# Variational Principles, Operator Bounds, Monotonicity, and Concavity

Formalizes Section 2 (`ThmClassicalDiriMinPrin` through `prop:EffOpMonotConvavity`) of
Aaron Welters, *Effective Operators in the Theory of Composites: Hilbert Space Framework*
(`arXiv:2512.09860v1`), together with a concrete counterexample for the literal dual minimizer
formula in `ThmClassicalThomMinPrin`, the repaired principle, and non-vacuity witnesses.

## Main declarations

* `ringInverse_le_ringInverse_of_le`: Loewner order antitonicity `A ≤ B → B⁻¹ ≤ A⁻¹` for
  strictly positive Hilbert-space operators.
* `thm_dirichletMinimizationPrinciple`: Dirichlet minimization principle under `(H1)`, uniqueness
  of the minimizer `E = -L₁₁⁻¹ L₁₀ E₀`, uniqueness of `L_*`, and upper bound `L_* ≤ L₀₀`.
* `thomson_literal_minimizer_counterexample`: standard-Lean-axioms counterexample on
  `EuclideanSpace ℝ (Fin 3)` refuting the paper's literal minimizer `-L₂₂⁻¹ L₂₀ J₀` (`L304`).
* `thm_thomsonMinimizationPrinciple`: repaired Thomson minimization principle under `(H2)` with
  unique minimizer `J = -[(L⁻¹)₂₂]⁻¹ (L⁻¹)₂₀ J₀` and two-sided bounds
  `0 ≤ [(L⁻¹)₀₀]⁻¹ ≤ L_* ≤ L₀₀`.
* `prop_effectiveOp_monotone`, `prop_effectiveOp_concave`: Loewner monotonicity and concavity of
  the effective operator map on `L(H)₊₊`.
* `exists_hypH1_not_hypH2_witness`, `exists_abstractKellerDykhneMendelson_witness`: concrete
  non-vacuity witnesses separating `(H1)` from `(H2)` and verifying
  `cor_abstractKellerDykhneMendelsonDuality`.

## Source correspondence

Cites `AWeltersEffectiveOperatorsTheoryCompositesHilbertSpaceFramework.tex` (`arXiv:2512.09860v1`):
* `ThmClassicalDiriMinPrin` (`L277–294`): `thm_dirichletMinimizationPrinciple`.
* `ThmClassicalThomMinPrin` (`L297–315`): `thomson_literal_minimizer_counterexample` (literal `L304`
  refutation), `thm_thomsonMinimizationPrinciple` (repaired).
* `prop:EffOpMonotConvavity` (`L322–347`): `prop_effectiveOp_monotone`, `prop_effectiveOp_concave`.

## Formalization notes

* Discrepancy in `ThmClassicalThomMinPrin`
  (`AWeltersEffectiveOperatorsTheoryCompositesHilbertSpaceFramework.tex:304`, `arXiv:2512.09860v1`):
  the paper writes `J = -L₂₂⁻¹ L₂₀ J₀` instead of `J = -[(L⁻¹)₂₂]⁻¹ (L⁻¹)₂₀ J₀`. Refuted by
  `thomson_literal_minimizer_counterexample` and repaired in `thm_thomsonMinimizationPrinciple`;
  documented in `Papers/arxiv-2512.09860/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_09860

open ContinuousLinearMap Submodule
open scoped InnerProductSpace

/-! ### 1. Variational Principles, Dual-Minimizer Counterexample, Monotonicity, and Concavity -/

section VariationalAndOrder

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private theorem mul_inverse_cancel_apply' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {A : E →L[𝕜] E} (hA : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  have h := DFunLike.congr_fun (Ring.mul_inverse_cancel A hA) x
  change (A * Ring.inverse A) x = (1 : E →L[𝕜] E) x at h
  rw [ContinuousLinearMap.mul_def] at h
  exact h

private theorem ringInverse_ringInverse' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {A : E →L[𝕜] E} (hA : IsUnit A) :
    Ring.inverse (Ring.inverse A) = A := by
  rw [← hA.unit_spec, Ring.inverse_unit, Ring.inverse_unit, inv_inv]

/-- Polarization identity recovery for self-adjoint operators from equal real quadratic forms. -/
private theorem eq_of_isSelfAdjoint_of_re_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {A B : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ x : E, RCLike.re ⟪x, A x⟫_𝕜 = RCLike.re ⟪x, B x⟫_𝕜) : A = B := by
  have hAB : IsSelfAdjoint (A - B) := hA.sub hB
  have hzero : ∀ x : E, ⟪(A - B : E →ₗ[𝕜] E) x, x⟫_𝕜 = 0 := fun x ↦ by
    have hre : RCLike.re ⟪(A - B) x, x⟫_𝕜 = 0 := by
      rw [inner_re_symm, sub_apply, inner_sub_right, map_sub, h x, sub_self]
    have hreal : star ⟪(A - B) x, x⟫_𝕜 = ⟪(A - B) x, x⟫_𝕜 := by
      rw [RCLike.star_def, inner_conj_symm, ← adjoint_inner_left, hAB.adjoint_eq]
    have him : RCLike.im ⟪(A - B) x, x⟫_𝕜 = 0 := by
      have him' := congrArg RCLike.im hreal
      simp only [RCLike.star_def, RCLike.conj_im] at him'
      linarith
    exact RCLike.ext (by simpa using hre) (by simpa using him)
  have hlin : (A - B : E →ₗ[𝕜] E) = 0 := hAB.isSymmetric.inner_map_self_eq_zero.mp hzero
  exact sub_eq_zero.mp (coe_inj.mp hlin)

/-- Loewner order inverse antitonicity: if `A` and `B` are strictly positive (`0 ≤ ·` and
`IsUnit ·`) and `A ≤ B`, then `Ring.inverse B ≤ Ring.inverse A`. -/
theorem ringInverse_le_ringInverse_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (hAB : A ≤ B) :
    Ring.inverse B ≤ Ring.inverse A := by
  have hAinv : IsStrictlyPositive (Ring.inverse A) :=
    ContinuousLinearMap.IsStrictlyPositive.ringInverse hA
  have hBinv : IsStrictlyPositive (Ring.inverse B) :=
    ContinuousLinearMap.IsStrictlyPositive.ringInverse hB
  have hAsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA.nonneg).isSelfAdjoint
  have hAinv_sa : IsSelfAdjoint (Ring.inverse A) :=
    (nonneg_iff_isPositive.mp hAinv.nonneg).isSelfAdjoint
  have hBinv_sa : IsSelfAdjoint (Ring.inverse B) :=
    (nonneg_iff_isPositive.mp hBinv.nonneg).isSelfAdjoint
  rw [ContinuousLinearMap.le_def, isPositive_def']
  refine ⟨hAinv_sa.sub hBinv_sa, fun y ↦ ?_⟩
  rw [reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, sub_nonneg, inner_re_symm,
    inner_re_symm (x := y)]
  set u : E := Ring.inverse B y
  have hBu : B u = y := mul_inverse_cancel_apply' hB.isUnit y
  have hAAinv : A (Ring.inverse A y) = y := mul_inverse_cancel_apply' hA.isUnit y
  have hnonneg : 0 ≤ RCLike.re ⟪u - Ring.inverse A y, A (u - Ring.inverse A y)⟫_𝕜 := by
    rw [inner_re_symm]
    exact (nonneg_iff_isPositive.mp hA.nonneg).re_inner_nonneg_left _
  have huAu : RCLike.re ⟪u, A u⟫_𝕜 ≤ RCLike.re ⟪u, y⟫_𝕜 := by
    simpa only [hBu] using re_inner_right_le_of_le hAB u
  have hexp : RCLike.re ⟪u - Ring.inverse A y, A (u - Ring.inverse A y)⟫_𝕜 =
      RCLike.re ⟪u, A u⟫_𝕜 - 2 * RCLike.re ⟪u, y⟫_𝕜 + RCLike.re ⟪Ring.inverse A y, y⟫_𝕜 := by
    have h1 : ⟪Ring.inverse A y, A u⟫_𝕜 = ⟪y, u⟫_𝕜 := by
      calc
        ⟪Ring.inverse A y, A u⟫_𝕜 = ⟪Ring.inverse A y, A.adjoint u⟫_𝕜 := by rw [hAsa.adjoint_eq]
        _ = ⟪A (Ring.inverse A y), u⟫_𝕜 := adjoint_inner_right _ _ _
        _ = ⟪y, u⟫_𝕜 := by rw [hAAinv]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hAAinv, h1,
      map_sub, map_sub, map_sub, inner_re_symm (x := y) (y := u)]
    ring
  rw [hexp] at hnonneg
  linarith

/-- Square-completion quadratic identity for the Dirichlet minimization principle under `(H1)`. -/
private theorem dirichlet_quad_identity (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H}
    (h1 : HypH1 T L) (E₀ : T.U) (E : T.E) :
    RCLike.re ⟪(E₀ : H) + (E : H), L ((E₀ : H) + (E : H))⟫_𝕜 =
      RCLike.re ⟪E₀, effectiveOp T L E₀⟫_𝕜 +
        RCLike.re ⟪E + Ring.inverse (T.block11 L) (T.block10 L E₀),
          T.block11 L (E + Ring.inverse (T.block11 L) (T.block10 L E₀))⟫_𝕜 := by
  obtain ⟨hAsa, _, h11unit⟩ := (hypH1_def T L).mp h1
  have h01_eq : (T.block10 L).adjoint = T.block01 L := by
    rw [T.adjoint_block10, hAsa.adjoint_eq]
  have h11sa : IsSelfAdjoint (T.block11 L) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', T.adjoint_block11, hAsa.adjoint_eq]
  set E_min : T.E := -(Ring.inverse (T.block11 L) (T.block10 L E₀))
  have h11min : T.block11 L E_min = -(T.block10 L E₀) := by
    simp only [E_min, map_neg, mul_inverse_cancel_apply' h11unit]
  have hblk_id :
      RCLike.re ⟪WithLp.toLp 2 (E₀, E),
        blockOp (T.block00 L) (T.block01 L) (T.block10 L) (T.block11 L)
          (WithLp.toLp 2 (E₀, E))⟫_𝕜 =
      RCLike.re ⟪E₀, effectiveOp T L E₀⟫_𝕜 +
        RCLike.re ⟪E - E_min, T.block11 L (E - E_min)⟫_𝕜 := by
    have hL : RCLike.re ⟪WithLp.toLp 2 (E₀, E),
        blockOp (T.block00 L) (T.block01 L) (T.block10 L) (T.block11 L)
          (WithLp.toLp 2 (E₀, E))⟫_𝕜 =
        RCLike.re ⟪E₀, T.block00 L E₀⟫_𝕜 + 2 * RCLike.re ⟪E₀, T.block01 L E⟫_𝕜 +
          RCLike.re ⟪E, T.block11 L E⟫_𝕜 := by
      rw [inner_blockOp_apply]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_add]
      have hcross : RCLike.re ⟪E, T.block10 L E₀⟫_𝕜 = RCLike.re ⟪E₀, T.block01 L E⟫_𝕜 := by
        rw [← h01_eq, adjoint_inner_right, inner_re_symm]
      rw [hcross]; ring
    have hR1 : RCLike.re ⟪E₀, effectiveOp T L E₀⟫_𝕜 =
        RCLike.re ⟪E₀, T.block00 L E₀⟫_𝕜 + RCLike.re ⟪E₀, T.block01 L E_min⟫_𝕜 := by
      rw [effectiveOp_apply, inner_sub_right, map_sub]
      simp [E_min, map_neg, sub_eq_add_neg]
    have hR2 : RCLike.re ⟪E - E_min, T.block11 L (E - E_min)⟫_𝕜 =
        RCLike.re ⟪E, T.block11 L E⟫_𝕜 + 2 * RCLike.re ⟪E₀, T.block01 L E⟫_𝕜 -
          RCLike.re ⟪E₀, T.block01 L E_min⟫_𝕜 := by
      have hsym (a b : T.E) :
          RCLike.re ⟪a, T.block11 L b⟫_𝕜 = RCLike.re ⟪b, T.block11 L a⟫_𝕜 := by
        calc
          RCLike.re ⟪a, T.block11 L b⟫_𝕜 = RCLike.re ⟪a, (T.block11 L).adjoint b⟫_𝕜 := by
            rw [h11sa.adjoint_eq]
          _ = RCLike.re ⟪T.block11 L a, b⟫_𝕜 := by rw [adjoint_inner_right]
          _ = RCLike.re ⟪b, T.block11 L a⟫_𝕜 := inner_re_symm (T.block11 L a) b
      have hE_cross : RCLike.re ⟪E, T.block11 L E_min⟫_𝕜 = -RCLike.re ⟪E₀, T.block01 L E⟫_𝕜 := by
        rw [h11min, inner_neg_right, map_neg, ← h01_eq, adjoint_inner_right, inner_re_symm]
      have hmin_self :
          RCLike.re ⟪E_min, T.block11 L E_min⟫_𝕜 = -RCLike.re ⟪E₀, T.block01 L E_min⟫_𝕜 := by
        rw [h11min, inner_neg_right, map_neg, ← h01_eq, adjoint_inner_right, inner_re_symm]
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, map_sub, map_sub, map_sub,
        hsym E_min E, hE_cross, hmin_self]
      ring
    rw [hL, hR1, hR2]; ring
  have hconj :
      ⟪(E₀ : H) + (E : H), L ((E₀ : H) + (E : H))⟫_𝕜 =
        ⟪WithLp.toLp 2 (E₀, E),
          blockOp (T.block00 L) (T.block01 L) (T.block10 L) (T.block11 L)
            (WithLp.toLp 2 (E₀, E))⟫_𝕜 := by
    rw [inner_blockOp_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, T.block00_def, T.block01_def, T.block10_def,
      T.block11_def, comp_apply, adjoint_inner_right, Submodule.subtypeL_apply, inner_add_left,
      inner_add_right, map_add]
    ring
  rw [hconj, hblk_id, sub_eq_add_neg, neg_neg]

/-- **Dirichlet Minimization Principle** (`ThmClassicalDiriMinPrin`): under `(H1)`, `L_*` is the
unique self-adjoint operator on `U` satisfying `⟪E₀, L_* E₀⟫ = min_{E ∈ E} ⟪E₀ + E, L(E₀ + E)⟫`,
the unique minimizer at each `E₀ ∈ U` is `E = -L₁₁⁻¹ L₁₀ E₀`, and `L_* ≤ L₀₀`. -/
theorem thm_dirichletMinimizationPrinciple (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H}
    (h1 : HypH1 T L) :
    IsSelfAdjoint (effectiveOp T L) ∧
    (∀ E₀ : T.U,
      IsLeast {r : ℝ | ∃ E : T.E, r = RCLike.re ⟪(E₀ : H) + (E : H), L ((E₀ : H) + (E : H))⟫_𝕜}
        (RCLike.re ⟪E₀, effectiveOp T L E₀⟫_𝕜)) ∧
    (∀ (E₀ : T.U) (E : T.E),
      RCLike.re ⟪(E₀ : H) + (E : H), L ((E₀ : H) + (E : H))⟫_𝕜 =
        RCLike.re ⟪E₀, effectiveOp T L E₀⟫_𝕜 ↔
      E = -(Ring.inverse (T.block11 L) (T.block10 L E₀))) ∧
    (∀ M : ↥T.U →L[𝕜] ↥T.U, IsSelfAdjoint M →
      (∀ E₀ : T.U,
        IsLeast {r : ℝ | ∃ E : T.E, r = RCLike.re ⟪(E₀ : H) + (E : H), L ((E₀ : H) + (E : H))⟫_𝕜}
          (RCLike.re ⟪E₀, M E₀⟫_𝕜)) →
      M = effectiveOp T L) ∧
    effectiveOp T L ≤ T.block00 L := by
  obtain ⟨hAsa, h11pos0, h11unit⟩ := (hypH1_def T L).mp h1
  have h11sp : IsStrictlyPositive (T.block11 L) :=
    (hypH2_iff_isStrictlyPositive (T.block11 L)).mp <|
      (hypH2_def (T.block11 L)).mpr ⟨by
        rw [ContinuousLinearMap.isSelfAdjoint_iff', T.adjoint_block11, hAsa.adjoint_eq],
        h11pos0, h11unit⟩
  have h11inv_sp : IsStrictlyPositive (Ring.inverse (T.block11 L)) :=
    ContinuousLinearMap.IsStrictlyPositive.ringInverse h11sp
  have h11inv_sa : IsSelfAdjoint (Ring.inverse (T.block11 L)) :=
    (nonneg_iff_isPositive.mp h11inv_sp.nonneg).isSelfAdjoint
  have hsa : IsSelfAdjoint (effectiveOp T L) := by
    rw [effectiveOp_def, ContinuousLinearMap.isSelfAdjoint_iff', adjoint_opSchurComplement22,
      T.adjoint_block00, T.adjoint_block01, T.adjoint_block10, hAsa.adjoint_eq,
      h11inv_sa.adjoint_eq]
  have h11pos := nonneg_iff_isPositive.mp h11pos0
  have hleast (E₀ : T.U) :
      IsLeast {r : ℝ | ∃ E : T.E, r = RCLike.re ⟪(E₀ : H) + (E : H), L ((E₀ : H) + (E : H))⟫_𝕜}
        (RCLike.re ⟪E₀, effectiveOp T L E₀⟫_𝕜) := by
    refine ⟨⟨-(Ring.inverse (T.block11 L) (T.block10 L E₀)), ?_⟩, ?_⟩
    · rw [dirichlet_quad_identity T h1 E₀]; simp
    · rintro r ⟨E, rfl⟩
      rw [dirichlet_quad_identity T h1 E₀ E]
      linarith [h11pos.re_inner_nonneg_right (E + Ring.inverse (T.block11 L) (T.block10 L E₀))]
  refine ⟨hsa, hleast, fun E₀ E ↦ ?_, fun M hMsa hMleast ↦ ?_, ?_⟩
  · constructor
    · intro hEq
      rw [dirichlet_quad_identity T h1 E₀ E] at hEq
      have hquad0 :
          RCLike.re ⟪E + Ring.inverse (T.block11 L) (T.block10 L E₀),
            T.block11 L (E + Ring.inverse (T.block11 L) (T.block10 L E₀))⟫_𝕜 = 0 := by linarith
      obtain ⟨_, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp h11sp
      have hnorm0 : ‖E + Ring.inverse (T.block11 L) (T.block10 L E₀)‖ = 0 := by
        have hle := hcoer (E + Ring.inverse (T.block11 L) (T.block10 L E₀))
        rw [hquad0] at hle
        have hmul0 : c * ‖E + Ring.inverse (T.block11 L) (T.block10 L E₀)‖ ^ 2 = 0 :=
          le_antisymm hle (mul_nonneg hc.le (sq_nonneg _))
        have hsq0 : ‖E + Ring.inverse (T.block11 L) (T.block10 L E₀)‖ ^ 2 = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left hc.ne'
        exact sq_eq_zero_iff.mp hsq0
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hnorm0)
    · rintro rfl
      rw [dirichlet_quad_identity T h1 E₀]; simp
  · refine eq_of_isSelfAdjoint_of_re_inner_eq hMsa hsa fun E₀ ↦ ?_
    exact (hMleast E₀).unique (hleast E₀)
  · have hsub : T.block00 L - effectiveOp T L =
        (T.block10 L).adjoint ∘L Ring.inverse (T.block11 L) ∘L T.block10 L := by
      rw [effectiveOp_def, opSchurComplement22_def, T.adjoint_block10, hAsa.adjoint_eq]
      abel
    rw [ContinuousLinearMap.le_def, hsub]
    exact (nonneg_iff_isPositive.mp h11inv_sp.nonneg).adjoint_conj (T.block10 L)

/-- **Dual-Minimizer Counterexample** (`ThmClassicalThomMinPrin`, `L304`):
On `EuclideanSpace ℝ (Fin 3)` with standard coordinate triple `(U, E, J)` and symmetric positive
definite operator `L = [[2, 0, 1], [0, 2, 1], [1, 1, 2]]` satisfying `(H2)`, for `J₀ = e₀ ∈ U` the
paper's literal formula `J_lit = -L₂₂⁻¹ L₂₀ J₀ = -(1/2) e₂` achieves strictly larger dual energy
`3/2 > 1/2` than the true minimizer `J_true = -[(L⁻¹)₂₂]⁻¹ (L⁻¹)₂₀ J₀ = +(1/2) e₂`, and therefore
does not attain the minimum in `ThmClassicalThomMinPrin`. -/
theorem thomson_literal_minimizer_counterexample :
    ∃ (T : OrthogonalTriple ℝ (EuclideanSpace ℝ (Fin 3)))
      (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (J₀ : T.U),
      HypH2 L ∧
      let J_lit : T.J := -(Ring.inverse (T.block22 L) (T.block20 L J₀))
      let J_true : T.J := -(Ring.inverse (T.block22 (Ring.inverse L))
        (T.block20 (Ring.inverse L) J₀))
      ⟪(J₀ : EuclideanSpace ℝ (Fin 3)) + J_true,
          Ring.inverse L ((J₀ : EuclideanSpace ℝ (Fin 3)) + J_true)⟫_ℝ = 1 / 2 ∧
      ⟪(J₀ : EuclideanSpace ℝ (Fin 3)) + J_lit,
          Ring.inverse L ((J₀ : EuclideanSpace ℝ (Fin 3)) + J_lit)⟫_ℝ = 3 / 2 ∧
      ¬ IsLeast
        {r : ℝ | ∃ J : T.J, r = ⟪(J₀ : EuclideanSpace ℝ (Fin 3)) + (J : EuclideanSpace ℝ (Fin 3)),
          Ring.inverse L ((J₀ : EuclideanSpace ℝ (Fin 3)) + (J : EuclideanSpace ℝ (Fin 3)))⟫_ℝ}
        ⟪(J₀ : EuclideanSpace ℝ (Fin 3)) + J_lit,
          Ring.inverse L ((J₀ : EuclideanSpace ℝ (Fin 3)) + J_lit)⟫_ℝ := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e 0
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e 1
  let J : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e 2
  have horth {i j : Fin 3} (hij : i ≠ j) : (ℝ ∙ e i).IsOrtho (ℝ ∙ e j) := by
    rw [Submodule.isOrtho_span]
    rintro _ ⟨rfl⟩ _ ⟨rfl⟩
    simp [e, EuclideanSpace.inner_single_left, hij]
  have htop : U ⊔ E ⊔ J = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
      ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
    rw [hx]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  let T : OrthogonalTriple ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { U := U, E := E, J := J
      isClosedU := U.isClosed_of_finiteDimensional
      isClosedE := E.isClosed_of_finiteDimensional
      isClosedJ := J.isClosed_of_finiteDimensional
      orthoUE := horth (by decide)
      orthoUJ := horth (by decide)
      orthoEJ := horth (by decide)
      sup_eq_top := htop }
  let L_fun (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![2 * x 0 + x 2, 2 * x 1 + x 2, x 0 + x 1 + 2 * x 2]
  let Linv_fun (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2
      ![(3 * y 0 + y 1 - 2 * y 2) / 4,
        (y 0 + 3 * y 1 - 2 * y 2) / 4,
        (-2 * y 0 - 2 * y 1 + 4 * y 2) / 4]
  let L_lin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := L_fun
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp [L_fun] <;> ring
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp [L_fun] <;> ring }
  let Linv_lin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := Linv_fun
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp [Linv_fun] <;> ring
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp [Linv_fun] <;> ring }
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := L_lin.toContinuousLinearMap
  let Linv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Linv_lin.toContinuousLinearMap
  have hL_apply (x : EuclideanSpace ℝ (Fin 3)) : L x = L_fun x := rfl
  have hLinv_apply (x : EuclideanSpace ℝ (Fin 3)) : Linv x = Linv_fun x := rfl
  have hL_inner (x y : EuclideanSpace ℝ (Fin 3)) :
      ⟪x, L y⟫_ℝ = x 0 * (2 * y 0 + y 2) + x 1 * (2 * y 1 + y 2) + x 2 * (y 0 + y 1 + 2 * y 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [hL_apply, L_fun, RCLike.inner_apply, mul_comm]
  have hLsa : IsSelfAdjoint L := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    refine ((ContinuousLinearMap.eq_adjoint_iff L L).mpr fun x y ↦ ?_).symm
    calc
      ⟪L x, y⟫_ℝ = ⟪y, L x⟫_ℝ := real_inner_comm _ _
      _ = y 0 * (2 * x 0 + x 2) + y 1 * (2 * x 1 + x 2) + y 2 * (x 0 + x 1 + 2 * x 2) :=
        hL_inner y x
      _ = x 0 * (2 * y 0 + y 2) + x 1 * (2 * y 1 + y 2) + x 2 * (y 0 + y 1 + 2 * y 2) := by ring
      _ = ⟪x, L y⟫_ℝ := (hL_inner x y).symm
  have hLcoer (x : EuclideanSpace ℝ (Fin 3)) : (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, L x⟫_ℝ := by
    have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [hL_inner, hnorm]
    nlinarith [sq_nonneg (x 0 + (2 / 3 : ℝ) * x 2), sq_nonneg (x 1 + (2 / 3 : ℝ) * x 2),
      sq_nonneg (x 2)]
  have hLsp : IsStrictlyPositive L :=
    isStrictlyPositive_iff_exists_coercive.mpr ⟨hLsa, 1 / 2, by norm_num, hLcoer⟩
  have hLH2 : HypH2 L := (hypH2_iff_isStrictlyPositive L).mpr hLsp
  have hLLinv : L * Linv = 1 := by
    rw [ContinuousLinearMap.mul_def]
    ext x i; fin_cases i <;> simp [hL_apply, hLinv_apply, L_fun, Linv_fun] <;> ring
  have hLinvL : Linv * L = 1 := by
    rw [ContinuousLinearMap.mul_def]
    ext x i; fin_cases i <;> simp [hL_apply, hLinv_apply, L_fun, Linv_fun] <;> ring
  have hInvEq : Ring.inverse L = Linv := by
    have hLunit : IsUnit L := ((hypH2_def L).mp hLH2).2.2
    have h1 := Ring.mul_inverse_cancel L hLunit
    calc
      Ring.inverse L = (Linv * L) * Ring.inverse L := by rw [hLinvL, one_mul]
      _ = Linv * (L * Ring.inverse L) := mul_assoc _ _ _
      _ = Linv := by rw [h1, mul_one]
  let J₀ : T.U := ⟨e 0, Submodule.mem_span_singleton_self _⟩
  let e₂J : T.J := ⟨e 2, Submodule.mem_span_singleton_self _⟩
  have he₂_norm : ‖e 2‖ = 1 := by simp [e]
  have h22_inv (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (c : ℝ) (hc : c ≠ 0)
      (hA : T.block22 A e₂J = c • e₂J) :
      Ring.inverse (T.block22 A) e₂J = c⁻¹ • e₂J := by
    have hunit : IsUnit (T.block22 A) := by
      refine isUnit_iff_exists.mpr ⟨c⁻¹ • 1, ?_, ?_⟩ <;>
      · refine ContinuousLinearMap.ext fun x ↦ ?_
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.2
        have hx : x = r • e₂J := Subtype.ext hr.symm
        simp only [ContinuousLinearMap.mul_def, comp_apply, hx, map_smul, smul_apply,
          one_apply_eq_self, hA, smul_smul]
        congr 1
        field_simp [hc]
    have hmul : T.block22 A (c⁻¹ • e₂J) = e₂J := by
      rw [map_smul, hA, smul_smul, inv_mul_cancel₀ hc, one_smul]
    calc
      Ring.inverse (T.block22 A) e₂J =
          Ring.inverse (T.block22 A) (T.block22 A (c⁻¹ • e₂J)) := by rw [hmul]
      _ = c⁻¹ • e₂J := by
        have h1 := DFunLike.congr_fun (Ring.inverse_mul_cancel (T.block22 A) hunit) (c⁻¹ • e₂J)
        change (Ring.inverse (T.block22 A) * T.block22 A) (c⁻¹ • e₂J) =
          (1 : T.J →L[ℝ] T.J) (c⁻¹ • e₂J) at h1
        rw [ContinuousLinearMap.mul_def] at h1
        exact h1
  have hJ_proj (y : EuclideanSpace ℝ (Fin 3)) :
      T.J.orthogonalProjectionOnto y = (y 2) • e₂J := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) fun z hz ↦ ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [Submodule.coe_smul, inner_smul_left, inner_sub_right, inner_smul_right]
    have hye : ⟪y, e 2⟫_ℝ = y 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [e, EuclideanSpace.single]
    have hee : ⟪e 2, e 2⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
    have he₂ : (e₂J : EuclideanSpace ℝ (Fin 3)) = e 2 := rfl
    rw [real_inner_comm, hye, he₂, hee]; ring
  have hL22 : T.block22 L e₂J = (2 : ℝ) • e₂J := by
    rw [T.block22_apply, hJ_proj]
    have h2 : (L (e₂J : EuclideanSpace ℝ (Fin 3))) 2 = 2 := by
      simp [e₂J, e, hL_apply, L_fun, EuclideanSpace.single]
    rw [h2]
  have hL20 : T.block20 L J₀ = (1 : ℝ) • e₂J := by
    rw [T.block20_apply, hJ_proj]
    have h2 : (L (J₀ : EuclideanSpace ℝ (Fin 3))) 2 = 1 := by
      simp [J₀, e, hL_apply, L_fun, EuclideanSpace.single]
    rw [h2]
  have hLinv22 : T.block22 Linv e₂J = (1 : ℝ) • e₂J := by
    rw [T.block22_apply, hJ_proj]
    have h2 : (Linv (e₂J : EuclideanSpace ℝ (Fin 3))) 2 = 1 := by
      simp [e₂J, e, hLinv_apply, Linv_fun, EuclideanSpace.single]
    rw [h2]
  have hLinv20 : T.block20 Linv J₀ = (-1 / 2 : ℝ) • e₂J := by
    rw [T.block20_apply, hJ_proj]
    have h2 : (Linv (J₀ : EuclideanSpace ℝ (Fin 3))) 2 = -1 / 2 := by
      simp [J₀, e, hLinv_apply, Linv_fun, EuclideanSpace.single]; norm_num
    rw [h2]
  have hJ_lit_eq : -(Ring.inverse (T.block22 L) (T.block20 L J₀)) = (-1 / 2 : ℝ) • e₂J := by
    rw [hL20, one_smul, h22_inv L 2 two_ne_zero hL22, ← neg_smul]
    norm_num
  have hJ_true_eq : -(Ring.inverse (T.block22 (Ring.inverse L))
      (T.block20 (Ring.inverse L) J₀)) = (1 / 2 : ℝ) • e₂J := by
    rw [hInvEq, hLinv20, map_smul, h22_inv Linv 1 one_ne_zero hLinv22, inv_one, one_smul,
      ← neg_smul]
    norm_num
  have hval (t : ℝ) :
      ⟪(J₀ : EuclideanSpace ℝ (Fin 3)) + (t • e₂J : T.J),
        Ring.inverse L ((J₀ : EuclideanSpace ℝ (Fin 3)) + (t • e₂J : T.J))⟫_ℝ =
      (3 - 4 * t + 4 * t ^ 2) / 4 := by
    rw [hInvEq, hLinv_apply, PiLp.inner_apply, Fin.sum_univ_three]
    have h0 : ((J₀ : EuclideanSpace ℝ (Fin 3)) + (t • e₂J : T.J)) 0 = 1 := by
      simp [J₀, e₂J, e, EuclideanSpace.single]
    have h1 : ((J₀ : EuclideanSpace ℝ (Fin 3)) + (t • e₂J : T.J)) 1 = 0 := by
      simp [J₀, e₂J, e, EuclideanSpace.single]
    have h2 : ((J₀ : EuclideanSpace ℝ (Fin 3)) + (t • e₂J : T.J)) 2 = t := by
      simp [J₀, e₂J, e, EuclideanSpace.single]
    simp only [Linv_fun, h0, h1, h2, RCLike.inner_apply, conj_trivial]
    norm_num; ring
  have hval_true :
      ⟪(J₀ : EuclideanSpace ℝ (Fin 3)) +
          -(Ring.inverse (T.block22 (Ring.inverse L)) (T.block20 (Ring.inverse L) J₀)),
        Ring.inverse L ((J₀ : EuclideanSpace ℝ (Fin 3)) +
          -(Ring.inverse (T.block22 (Ring.inverse L)) (T.block20 (Ring.inverse L) J₀)))⟫_ℝ =
        1 / 2 := by
    rw [← Submodule.coe_neg, hJ_true_eq, hval]; norm_num
  have hval_lit :
      ⟪(J₀ : EuclideanSpace ℝ (Fin 3)) + -(Ring.inverse (T.block22 L) (T.block20 L J₀)),
        Ring.inverse L ((J₀ : EuclideanSpace ℝ (Fin 3)) +
          -(Ring.inverse (T.block22 L) (T.block20 L J₀)))⟫_ℝ =
        3 / 2 := by
    rw [← Submodule.coe_neg, hJ_lit_eq, hval]; norm_num
  refine ⟨T, L, J₀, hLH2, hval_true, hval_lit, fun hleast ↦ ?_⟩
  have hle := hleast.2 ⟨-(Ring.inverse (T.block22 (Ring.inverse L))
    (T.block20 (Ring.inverse L) J₀)), rfl⟩
  change ⟪(J₀ : EuclideanSpace ℝ (Fin 3)) +
        (-(Ring.inverse (T.block22 L) (T.block20 L J₀)) : T.J),
      Ring.inverse L ((J₀ : EuclideanSpace ℝ (Fin 3)) +
        (-(Ring.inverse (T.block22 L) (T.block20 L J₀)) : T.J))⟫_ℝ ≤
    ⟪(J₀ : EuclideanSpace ℝ (Fin 3)) +
        (-(Ring.inverse (T.block22 (Ring.inverse L)) (T.block20 (Ring.inverse L) J₀)) : T.J),
      Ring.inverse L ((J₀ : EuclideanSpace ℝ (Fin 3)) +
        (-(Ring.inverse (T.block22 (Ring.inverse L)) (T.block20 (Ring.inverse L) J₀)) : T.J))⟫_ℝ
    at hle
  rw [Submodule.coe_neg, Submodule.coe_neg, hval_lit, hval_true] at hle
  linarith

/-- **Repaired Thomson Minimization Principle** (`ThmClassicalThomMinPrin`): under `(H2)`,
`L_*` is invertible, `(L_*)⁻¹` is the unique self-adjoint operator on `U` satisfying
`⟪J₀, (L_*)⁻¹ J₀⟫ = min_{J ∈ J} ⟪J₀ + J, L⁻¹ (J₀ + J)⟫`, the unique minimizer for each `J₀ ∈ U`
is `J = -[(L⁻¹)₂₂]⁻¹ (L⁻¹)₂₀ J₀`, and `0 ≤ [(L⁻¹)₀₀]⁻¹ ≤ L_* ≤ L₀₀`. -/
theorem thm_thomsonMinimizationPrinciple (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H}
    (h2 : HypH2 L) :
    IsUnit (effectiveOp T L) ∧ HypH2 (effectiveOp T L) ∧
    IsSelfAdjoint (Ring.inverse (effectiveOp T L)) ∧
    (∀ J₀ : T.U,
      IsLeast {r : ℝ | ∃ J : T.J,
        r = RCLike.re ⟪(J₀ : H) + (J : H), Ring.inverse L ((J₀ : H) + (J : H))⟫_𝕜}
        (RCLike.re ⟪J₀, Ring.inverse (effectiveOp T L) J₀⟫_𝕜)) ∧
    (∀ (J₀ : T.U) (J : T.J),
      RCLike.re ⟪(J₀ : H) + (J : H), Ring.inverse L ((J₀ : H) + (J : H))⟫_𝕜 =
        RCLike.re ⟪J₀, Ring.inverse (effectiveOp T L) J₀⟫_𝕜 ↔
      J = -(Ring.inverse (T.block22 (Ring.inverse L)) (T.block20 (Ring.inverse L) J₀))) ∧
    (∀ M : ↥T.U →L[𝕜] ↥T.U, IsSelfAdjoint M →
      (∀ J₀ : T.U,
        IsLeast {r : ℝ | ∃ J : T.J,
          r = RCLike.re ⟪(J₀ : H) + (J : H), Ring.inverse L ((J₀ : H) + (J : H))⟫_𝕜}
          (RCLike.re ⟪J₀, M J₀⟫_𝕜)) →
      M = Ring.inverse (effectiveOp T L)) ∧
    (IsUnit (T.block00 (Ring.inverse L)) ∧
      0 ≤ Ring.inverse (T.block00 (Ring.inverse L)) ∧
      Ring.inverse (T.block00 (Ring.inverse L)) ≤ effectiveOp T L ∧
      effectiveOp T L ≤ T.block00 L) := by
  have hLM : HypLM L := hypLM_of_hypH2 h2
  obtain ⟨_, _, _, hLstarUnit, hdualEq⟩ := cor_fundThmOnDualityZProbs T hLM
  have hLsp : IsStrictlyPositive L := (hypH2_iff_isStrictlyPositive L).mp h2
  have hLinv_sp : IsStrictlyPositive (Ring.inverse L) :=
    ContinuousLinearMap.IsStrictlyPositive.ringInverse hLsp
  have hLinvH2 : HypH2 (Ring.inverse L) :=
    (hypH2_iff_isStrictlyPositive (Ring.inverse L)).mpr hLinv_sp
  have hLinvH1 : HypH1 T.dual (Ring.inverse L) := hypH1_of_hypH2 T.dual hLinvH2
  obtain ⟨hDualSa, hDualLeast, hDualMin, hDualUniq, hDualLe⟩ :=
    thm_dirichletMinimizationPrinciple T.dual hLinvH1
  have hL1H1 : HypH1 T L := hypH1_of_hypH2 T h2
  have hDiriUpper : effectiveOp T L ≤ T.block00 L :=
    (thm_dirichletMinimizationPrinciple T hL1H1).2.2.2.2
  have hInvSa : IsSelfAdjoint (Ring.inverse (effectiveOp T L)) := hdualEq ▸ hDualSa
  have hLstarH2 : HypH2 (effectiveOp T L) := by
    rw [hypH2_iff_isStrictlyPositive]
    obtain ⟨_, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hLsp
    refine isStrictlyPositive_iff_exists_coercive.mpr ⟨?_, c, hc, fun E₀ ↦ ?_⟩
    · exact (thm_dirichletMinimizationPrinciple T hL1H1).1
    · have hmin := (thm_dirichletMinimizationPrinciple T hL1H1).2.1 E₀
      obtain ⟨E, hE⟩ := hmin.1
      have hnorm : ‖E₀‖ ^ 2 ≤ ‖(E₀ : H) + (E : H)‖ ^ 2 := by
        rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (E₀ : H) (E : H)
          (T.orthoUE.inner_eq E₀.2 E.2), ← sq, ← sq, Submodule.norm_coe]
        linarith [sq_nonneg ‖(E : H)‖]
      rw [hE]
      exact (mul_le_mul_of_nonneg_left hnorm hc.le).trans (hcoer ((E₀ : H) + (E : H)))
  have hLstarSp : IsStrictlyPositive (effectiveOp T L) :=
    (hypH2_iff_isStrictlyPositive (effectiveOp T L)).mp hLstarH2
  have hLinv00_sp : IsStrictlyPositive (T.block00 (Ring.inverse L)) := by
    obtain ⟨hsa, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hLinv_sp
    refine isStrictlyPositive_iff_exists_coercive.mpr ⟨?_, c, hc, fun u ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', T.adjoint_block00, hsa.adjoint_eq]
    · simpa [T.block00_def, adjoint_inner_right, Submodule.coe_subtypeL, Submodule.norm_coe] using
        hcoer (u : H)
  have hInvStarSp : IsStrictlyPositive (Ring.inverse (effectiveOp T L)) :=
    ContinuousLinearMap.IsStrictlyPositive.ringInverse hLstarSp
  have hDualLe' : Ring.inverse (effectiveOp T L) ≤ T.block00 (Ring.inverse L) := by
    rw [hdualEq, T.dual_block00] at hDualLe
    exact hDualLe
  have hLower : Ring.inverse (T.block00 (Ring.inverse L)) ≤ effectiveOp T L := by
    have hle := ringInverse_le_ringInverse_of_le hInvStarSp hLinv00_sp hDualLe'
    rwa [ringInverse_ringInverse' hLstarUnit] at hle
  refine ⟨hLstarUnit, hLstarH2, hInvSa, ?_, ?_, ?_, hLinv00_sp.isUnit,
    (ContinuousLinearMap.IsStrictlyPositive.ringInverse hLinv00_sp).nonneg, hLower, hDiriUpper⟩
  · intro J₀
    rw [← hdualEq]
    exact hDualLeast J₀
  · intro J₀ J
    rw [← hdualEq, ← T.dual_block11, ← T.dual_block10]
    exact hDualMin J₀ J
  · intro M hMsa hMleast
    rw [← hdualEq]
    exact hDualUniq M hMsa hMleast

/-- **Monotonicity of the Effective Operator Map** (`prop:EffOpMonotConvavity` (i)): for
`L, M ∈ L(H)₊₊`, `L ≤ M` implies `L_* ≤ M_*`. -/
theorem prop_effectiveOp_monotone (T : OrthogonalTriple 𝕜 H) {L M : H →L[𝕜] H}
    (hL : HypH2 L) (hM : HypH2 M) (hLM : L ≤ M) :
    effectiveOp T L ≤ effectiveOp T M := by
  have hL1 := hypH1_of_hypH2 T hL
  have hM1 := hypH1_of_hypH2 T hM
  obtain ⟨hLsa, hLleast, _, _, _⟩ := thm_dirichletMinimizationPrinciple T hL1
  obtain ⟨hMsa, hMleast, _, _, _⟩ := thm_dirichletMinimizationPrinciple T hM1
  rw [ContinuousLinearMap.le_def, isPositive_def']
  refine ⟨hMsa.sub hLsa, fun E₀ ↦ ?_⟩
  rw [reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, sub_nonneg,
    inner_re_symm (effectiveOp T M E₀) E₀, inner_re_symm (effectiveOp T L E₀) E₀]
  obtain ⟨E, hE⟩ := (hMleast E₀).1
  calc
    RCLike.re ⟪E₀, effectiveOp T L E₀⟫_𝕜
        ≤ RCLike.re ⟪(E₀ : H) + (E : H), L ((E₀ : H) + (E : H))⟫_𝕜 :=
          (hLleast E₀).2 ⟨E, rfl⟩
    _ ≤ RCLike.re ⟪(E₀ : H) + (E : H), M ((E₀ : H) + (E : H))⟫_𝕜 :=
          re_inner_right_le_of_le hLM ((E₀ : H) + (E : H))
    _ = RCLike.re ⟪E₀, effectiveOp T M E₀⟫_𝕜 := hE.symm

/-- **Concavity of the Effective Operator Map** (`prop:EffOpMonotConvavity` (ii)): for
`L, M ∈ L(H)₊₊` and `t ∈ [0, 1]`, `t • L + (1 - t) • M ∈ L(H)₊₊` and
`t • L_* + (1 - t) • M_* ≤ [t • L + (1 - t) • M]_*`. -/
theorem prop_effectiveOp_concave (T : OrthogonalTriple 𝕜 H) {L M : H →L[𝕜] H}
    (hL : HypH2 L) (hM : HypH2 M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HypH2 ((t : 𝕜) • L + ((1 - t : ℝ) : 𝕜) • M) ∧
    (t : 𝕜) • effectiveOp T L + ((1 - t : ℝ) : 𝕜) • effectiveOp T M ≤
      effectiveOp T ((t : 𝕜) • L + ((1 - t : ℝ) : 𝕜) • M) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hLsp : IsStrictlyPositive L := (hypH2_iff_isStrictlyPositive L).mp hL
  have hMsp : IsStrictlyPositive M := (hypH2_iff_isStrictlyPositive M).mp hM
  obtain ⟨hLsa, c₁, hc₁, hLcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hLsp
  obtain ⟨hMsa, c₂, hc₂, hMcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hMsp
  let L_t : H →L[𝕜] H := (t : 𝕜) • L + ((1 - t : ℝ) : 𝕜) • M
  have hLtsa : IsSelfAdjoint L_t := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [L_t, map_add, map_smulₛₗ, hLsa.adjoint_eq, hMsa.adjoint_eq]
  have hc_pos : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hLt_coer (x : H) : min c₁ c₂ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, L_t x⟫_𝕜 := by
    have hre : RCLike.re ⟪x, L_t x⟫_𝕜 =
        t * RCLike.re ⟪x, L x⟫_𝕜 + (1 - t) * RCLike.re ⟪x, M x⟫_𝕜 := by
      simp [L_t, inner_add_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hLcoer x) ht0
    have h2 := mul_le_mul_of_nonneg_left (hMcoer x) h1t
    have hm₁ : min c₁ c₂ * ‖x‖ ^ 2 ≤ c₁ * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg _)
    have hm₂ : min c₁ c₂ * ‖x‖ ^ 2 ≤ c₂ * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg _)
    have ht₁ := mul_le_mul_of_nonneg_left hm₁ ht0
    have ht₂ := mul_le_mul_of_nonneg_left hm₂ h1t
    linarith
  have hLt_sp : IsStrictlyPositive L_t :=
    isStrictlyPositive_iff_exists_coercive.mpr ⟨hLtsa, min c₁ c₂, hc_pos, hLt_coer⟩
  have hLtH2 : HypH2 L_t := (hypH2_iff_isStrictlyPositive L_t).mpr hLt_sp
  obtain ⟨hL_sa, hL_least, _, _, _⟩ :=
    thm_dirichletMinimizationPrinciple T (hypH1_of_hypH2 T hL)
  obtain ⟨hM_sa, hM_least, _, _, _⟩ :=
    thm_dirichletMinimizationPrinciple T (hypH1_of_hypH2 T hM)
  obtain ⟨hLt_sa, hLt_least, _, _, _⟩ :=
    thm_dirichletMinimizationPrinciple T (hypH1_of_hypH2 T hLtH2)
  refine ⟨hLtH2, ?_⟩
  have hcomb_sa :
      IsSelfAdjoint ((t : 𝕜) • effectiveOp T L + ((1 - t : ℝ) : 𝕜) • effectiveOp T M) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [map_add, map_smulₛₗ, hL_sa.adjoint_eq, hM_sa.adjoint_eq]
  rw [ContinuousLinearMap.le_def, isPositive_def']
  refine ⟨hLt_sa.sub hcomb_sa, fun E₀ ↦ ?_⟩
  rw [reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, sub_nonneg,
    inner_re_symm (effectiveOp T L_t E₀) E₀,
    inner_re_symm (((t : 𝕜) • effectiveOp T L + ((1 - t : ℝ) : 𝕜) • effectiveOp T M) E₀) E₀]
  obtain ⟨E, hE⟩ := (hLt_least E₀).1
  have hLle := (hL_least E₀).2 ⟨E, rfl⟩
  have hMle := (hM_least E₀).2 ⟨E, rfl⟩
  have hLtle :
      t * RCLike.re ⟪(E₀ : H) + (E : H), L ((E₀ : H) + (E : H))⟫_𝕜 +
          (1 - t) * RCLike.re ⟪(E₀ : H) + (E : H), M ((E₀ : H) + (E : H))⟫_𝕜 =
        RCLike.re ⟪(E₀ : H) + (E : H), L_t ((E₀ : H) + (E : H))⟫_𝕜 := by
    simp [L_t, inner_add_right, inner_smul_right]; ring
  have hcomb_inner :
      RCLike.re ⟪E₀, ((t : 𝕜) • effectiveOp T L + ((1 - t : ℝ) : 𝕜) • effectiveOp T M) E₀⟫_𝕜 =
        t * RCLike.re ⟪E₀, effectiveOp T L E₀⟫_𝕜 +
          (1 - t) * RCLike.re ⟪E₀, effectiveOp T M E₀⟫_𝕜 := by
    simp [inner_add_right, inner_smul_right]
  rw [hcomb_inner, hE, ← hLtle]
  exact add_le_add (mul_le_mul_of_nonneg_left hLle ht0) (mul_le_mul_of_nonneg_left hMle h1t)

end VariationalAndOrder

/-! ### 2. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness separating `(H1)` from `(H2)` on `EuclideanSpace ℝ (Fin 3)`:
diagonal `L = diag(-1, 2, 3)` satisfies `HypH1` (with effective operator `-1 ≤ 2`), yet does not
satisfy `HypH2`. -/
theorem exists_hypH1_not_hypH2_witness :
    ∃ (T : OrthogonalTriple ℝ (EuclideanSpace ℝ (Fin 3)))
      (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      HypH1 T L ∧ ¬ HypH2 L := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e 0
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e 1
  let J : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e 2
  have horth {i j : Fin 3} (hij : i ≠ j) : (ℝ ∙ e i).IsOrtho (ℝ ∙ e j) := by
    rw [Submodule.isOrtho_span]
    rintro _ ⟨rfl⟩ _ ⟨rfl⟩
    simp [e, EuclideanSpace.inner_single_left, hij]
  have htop : U ⊔ E ⊔ J = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
      ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
    rw [hx]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  let T : OrthogonalTriple ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { U := U, E := E, J := J
      isClosedU := U.isClosed_of_finiteDimensional
      isClosedE := E.isClosed_of_finiteDimensional
      isClosedJ := J.isClosed_of_finiteDimensional
      orthoUE := horth (by decide)
      orthoUJ := horth (by decide)
      orthoEJ := horth (by decide)
      sup_eq_top := htop }
  let L_lin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![-x 0, 2 * x 1, 3 * x 2]
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp <;> ring }
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := L_lin.toContinuousLinearMap
  have hLsa : IsSelfAdjoint L := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    refine ((ContinuousLinearMap.eq_adjoint_iff L L).mpr fun x y ↦ ?_).symm
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [L, L_lin, RCLike.inner_apply]; ring
  have h11 : T.block11 L = (2 : ℝ) • 1 := by
    refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.2
    have hx : x = r • ⟨e 1, Submodule.mem_span_singleton_self _⟩ := Subtype.ext hr.symm
    have hLe1 : L (e 1) = (2 : ℝ) • e 1 := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [L, L_lin, e, EuclideanSpace.single]
    rw [hx, map_smul, smul_apply, one_apply_eq_self, T.block11_apply,
      Submodule.coe_smul, Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_smul,
      show ((⟨e 1, Submodule.mem_span_singleton_self _⟩ : T.E) : EuclideanSpace ℝ (Fin 3)) =
        e 1 from rfl,
      hLe1, Submodule.starProjection_eq_self_iff.mpr
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)),
      Submodule.coe_smul, smul_smul, smul_smul, mul_comm r 2]
  have h11pos : 0 ≤ T.block11 L := by
    rw [h11, ContinuousLinearMap.le_def, isPositive_def']
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', sub_zero, map_smulₛₗ, adjoint_one,
        starRingEnd_apply, star_trivial]
    · simp only [reApplyInnerSelf, sub_zero, smul_apply, one_apply_eq_self, inner_smul_left]
      exact mul_nonneg (by norm_num) real_inner_self_nonneg
  have h11unit : IsUnit (T.block11 L) := by
    rw [h11]
    refine isUnit_iff_exists.mpr ⟨(2⁻¹ : ℝ) • 1, ?_, ?_⟩ <;>
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [smul_smul]
  refine ⟨T, L, (hypH1_def T L).mpr ⟨hLsa, h11pos, h11unit⟩, fun h2 ↦ ?_⟩
  obtain ⟨_, hpos, _⟩ := (hypH2_def L).mp h2
  have h0 : 0 ≤ ⟪e 0, L (e 0)⟫_ℝ := (nonneg_iff_isPositive.mp hpos).re_inner_nonneg_right (e 0)
  have hL0 : L (e 0) = -(e 0) := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [L, L_lin, e, EuclideanSpace.single]
  rw [hL0, inner_neg_right, real_inner_self_eq_norm_sq, show ‖e 0‖ = 1 by simp [e]] at h0
  norm_num at h0

/-- Concrete non-vacuity witness for `cor_abstractKellerDykhneMendelsonDuality` on
`EuclideanSpace ℝ (Fin 4)` with a 2D `U`, 1D `E`, 1D `J`, skew-adjoint rotation `R`, and
positive definite `L = 1`. -/
theorem exists_abstractKellerDykhneMendelson_witness :
    ∃ (T : OrthogonalTriple ℝ (EuclideanSpace ℝ (Fin 4)))
      (R L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)),
      IsUnit R ∧ R.adjoint = Ring.inverse R ∧ Ring.inverse R = -R ∧
      (∀ x ∈ T.U, R x ∈ T.U) ∧ (∀ x ∈ T.E, R x ∈ T.J) ∧ (∀ x ∈ T.J, R x ∈ T.E) ∧
      HypLM L := by
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i 1
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := (ℝ ∙ e 0) ⊔ (ℝ ∙ e 1)
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := ℝ ∙ e 2
  let J : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := ℝ ∙ e 3
  have horth {i j : Fin 4} (hij : i ≠ j) : (ℝ ∙ e i).IsOrtho (ℝ ∙ e j) := by
    rw [Submodule.isOrtho_span]
    rintro _ ⟨rfl⟩ _ ⟨rfl⟩
    simp [e, EuclideanSpace.inner_single_left, hij]
  have hUE : U.IsOrtho E :=
    Submodule.isOrtho_iff_le.mpr (sup_le (Submodule.isOrtho_iff_le.mp (horth (by decide)))
      (Submodule.isOrtho_iff_le.mp (horth (by decide))))
  have hUJ : U.IsOrtho J :=
    Submodule.isOrtho_iff_le.mpr (sup_le (Submodule.isOrtho_iff_le.mp (horth (by decide)))
      (Submodule.isOrtho_iff_le.mp (horth (by decide))))
  have htop : U ⊔ E ⊔ J = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = (x 0 • e 0 + x 1 • e 1) + x 2 • e 2 + x 3 • e 3 := by
      ext i; fin_cases i <;> simp [e, EuclideanSpace.single]
    rw [hx]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup
        (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  let T : OrthogonalTriple ℝ (EuclideanSpace ℝ (Fin 4)) :=
    { U := U, E := E, J := J
      isClosedU := U.isClosed_of_finiteDimensional
      isClosedE := E.isClosed_of_finiteDimensional
      isClosedJ := J.isClosed_of_finiteDimensional
      orthoUE := hUE
      orthoUJ := hUJ
      orthoEJ := horth (by decide)
      sup_eq_top := htop }
  let R_lin : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, -x 0, x 3, -x 2]
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp }
  let R : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := R_lin.toContinuousLinearMap
  have hRR : R ∘L R = -1 := by
    ext x i; fin_cases i <;> simp [R, R_lin]
  have hRunit : IsUnit R := by
    refine isUnit_iff_exists.mpr ⟨-R, ?_, ?_⟩ <;>
    · ext x
      have h := DFunLike.congr_fun hRR x
      simp only [ContinuousLinearMap.mul_def, comp_apply, map_neg, neg_apply,
        one_apply_eq_self] at h ⊢
      rw [h, neg_neg]
  have hRinv : Ring.inverse R = -R := by
    have hmul : R * (-R) = 1 := by
      rw [ContinuousLinearMap.mul_def]
      ext x
      have h := DFunLike.congr_fun hRR x
      simp only [comp_apply, neg_apply, one_apply_eq_self] at h ⊢
      rw [map_neg, h, neg_neg]
    have h1 := Ring.inverse_mul_cancel R hRunit
    calc
      Ring.inverse R = Ring.inverse R * 1 := (mul_one _).symm
      _ = Ring.inverse R * (R * (-R)) := by rw [hmul]
      _ = (Ring.inverse R * R) * (-R) := (mul_assoc _ _ _).symm
      _ = -R := by rw [h1, one_mul]
  have hRadj : R.adjoint = Ring.inverse R := by
    rw [hRinv]
    refine ((ContinuousLinearMap.eq_adjoint_iff (-R) R).mpr fun x y ↦ ?_).symm
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [R, R_lin, RCLike.inner_apply]; ring
  have hRU : ∀ x ∈ T.U, R x ∈ T.U := by
    intro x hx
    obtain ⟨u0, hu0, u1, hu1, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu0
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu1
    have hRvec : R (a • e 0 + b • e 1) = b • e 0 + (-a) • e 1 := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [R, R_lin, e, EuclideanSpace.single]
    rw [hRvec]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hRE : ∀ x ∈ T.E, R x ∈ T.J := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hRvec : R (a • e 2) = (-a) • e 3 := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [R, R_lin, e, EuclideanSpace.single]
    rw [hRvec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hRJ : ∀ x ∈ T.J, R x ∈ T.E := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hRvec : R (a • e 3) = a • e 2 := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [R, R_lin, e, EuclideanSpace.single]
    rw [hRvec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hLM : HypLM (1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    refine (hypLM_iff_coercive _).mpr ⟨1, 1, one_ne_zero, zero_lt_one, fun x ↦ ?_⟩
    simp
  exact ⟨T, R, 1, hRunit, hRadj, hRinv, hRU, hRE, hRJ, hLM⟩

end Witnesses

end Papers.arxiv_2512_09860

end
