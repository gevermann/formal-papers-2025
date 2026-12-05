module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaokai Chang, Junfeng Yang, Jianchao Bai,
   Jianxiong Cao, "A primal-dual splitting algorithm with convex combination and larger step
   sizes for composite monotone inclusion problems", arXiv:2510.00437,
   https://arxiv.org/abs/2510.00437. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00437.Defs
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Optimization.GameTheory.InverseVariationalInequality
public import PaperLib.Optimization.MonotoneOperator.MetricInverse
public import PaperLib.Optimization.MonotoneOperator.PreconditionedForwardBackward
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
public import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries and Block-Operator Coercivity for `arxiv-2510.00437`

Formalizes Section 2 of Chang–Yang–Bai–Cao (`arXiv:2510.00437`), reusing canonical `PaperLib`
carriers (`MonotoneOperator.metricInv`, `_root_.IsNonexpansiveOn`,
`MonotoneOperator.IsMaximalMonotone.resolvent_opInv_eq`,
`MonotoneOperator.metric_browder_demiclosed`, and
`MonotoneOperator.opial_tendsto_toWeakSpace_of_tendsto_metricNorm_sub`):
- Quadratic-form identities (Equations `id` and `id2`),
- Positive semidefinite Cauchy–Schwarz bound and metric-operator congruence,
- Extended $M$-averaged operators (Definition 2.1, Lemma 2.1 `lem-ne`, Remark 2.1 including the
  counterexample when $M \prec I$ fails),
- Summable nonincreasing sequence rate $o(1/n)$ (Lemma 2.2 `lem-con-rate`),
- Coercivity and symmetry properties of the block operators `phiK`, `diagP`, `nondiagP`.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2510_00437

/-! ### Quadratic-Form Identities (Equations `id` and `id2`) -/

section Identities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Identity (6) (`eq:id`): for any self-adjoint $M \in \mathcal{B}(E)$ and $x, y, z \in E$,
$2\langle x - y, x - z \rangle_M = \|x - y\|_M^2 + \|x - z\|_M^2 - \|y - z\|_M^2$. -/
theorem two_mul_innerWeighted_sub_eq {M : E →L[ℝ] E} (hM : M.toLinearMap.IsSymmetric)
    (x y z : E) :
    2 * innerWeighted M (x - y) (x - z) =
      quadForm M (x - y) + quadForm M (x - z) - quadForm M (y - z) := by
  have hsymm : ∀ a b : E, ⟪M a, b⟫_ℝ = ⟪a, M b⟫_ℝ := fun a b ↦ hM a b
  have hcomm : ∀ a b : E, ⟪a, M b⟫_ℝ = ⟪b, M a⟫_ℝ := fun a b ↦ by
    rw [real_inner_comm, hsymm b a]
  simp only [innerWeighted_apply, quadForm_apply, map_sub, inner_sub_left, inner_sub_right]
  rw [hcomm x y, hcomm x z, hcomm y z]
  ring

/-- Identity (7) (`eq:id2`): for any self-adjoint $M \in \mathcal{B}(E)$ and $x, y \in E$,
$\|M x + (I - M) y\|^2 = \|x\|_M^2 + \|y\|_{I - M}^2 - \|x - y\|_{M(I - M)}^2$. -/
theorem norm_map_add_sub_map_sq {M : E →L[ℝ] E} (hM : M.toLinearMap.IsSymmetric) (x y : E) :
    ‖M x + (ContinuousLinearMap.id ℝ E - M) y‖ ^ 2 =
      quadForm M x + quadForm (ContinuousLinearMap.id ℝ E - M) y -
        quadForm (M.comp (ContinuousLinearMap.id ℝ E - M)) (x - y) := by
  have hsymm : ∀ a b : E, ⟪M a, b⟫_ℝ = ⟪a, M b⟫_ℝ := fun a b ↦ hM a b
  have hcomm : ∀ a b : E, ⟪a, M b⟫_ℝ = ⟪b, M a⟫_ℝ := fun a b ↦ by
    rw [real_inner_comm, hsymm b a]
  have h1 : M x + (ContinuousLinearMap.id ℝ E - M) y = y + M (x - y) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]; abel
  rw [h1, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  have h2 : ⟪M (x - y), M (x - y)⟫_ℝ = ⟪x - y, M (M (x - y))⟫_ℝ := hsymm (x - y) (M (x - y))
  have h3 : ⟪M (x - y), y⟫_ℝ = ⟪y, M (x - y)⟫_ℝ := real_inner_comm _ _
  rw [h2, h3]
  simp only [quadForm_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub, inner_sub_left, inner_sub_right]
  rw [hcomm y x]
  ring

end Identities

/-! ### Metric Operator Algebra and Positive Semidefinite Bounds -/

section MetricAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz bound for any self-adjoint positive semidefinite operator $S \in \mathcal{B}(E)$:
$\|S x\|^2 \le \|S\| \langle x, S x \rangle$. -/
theorem norm_apply_sq_le_opNorm_mul_quadForm {S : E →L[ℝ] E} (hSymm : S.toLinearMap.IsSymmetric)
    (hPsd : ∀ z : E, 0 ≤ quadForm S z) (x : E) :
    ‖S x‖ ^ 2 ≤ ‖S‖ * quadForm S x := by
  have hS_symm : ∀ a b : E, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ := fun a b ↦ hSymm a b
  by_cases hSx : S x = 0
  · simp only [hSx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (norm_nonneg S) (hPsd x)
  · have hdisc : ∀ y : E, ⟪y, S x⟫_ℝ ^ 2 ≤ quadForm S x * quadForm S y := by
      intro y
      by_cases hy : quadForm S y = 0
      · by_contra hgt
        push Not at hgt
        have hne : ⟪y, S x⟫_ℝ ≠ 0 := by
          intro h0; rw [h0, zero_pow two_ne_zero, hy, mul_zero] at hgt; exact lt_irrefl _ hgt
        set t : ℝ := -(quadForm S x + 1) / (2 * ⟪y, S x⟫_ℝ)
        have hnn := hPsd (x + t • y)
        simp only [quadForm_apply, map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right] at hnn
        have hcomm : ⟪x, S y⟫_ℝ = ⟪y, S x⟫_ℝ := by rw [real_inner_comm, hS_symm y x]
        have hy' : ⟪y, S y⟫_ℝ = 0 := by rwa [quadForm_apply] at hy
        rw [hcomm, hy'] at hnn
        have hsimp : t * ⟪y, S x⟫_ℝ + t * ⟪y, S x⟫_ℝ = -(⟪x, S x⟫_ℝ + 1) := by
          dsimp only [t]; rw [quadForm_apply]; field_simp [hne]; ring
        linarith
      · have hypos : 0 < quadForm S y := lt_of_le_of_ne (hPsd y) (Ne.symm hy)
        have hypos' : 0 < ⟪y, S y⟫_ℝ := by rwa [quadForm_apply] at hypos
        set t : ℝ := -⟪y, S x⟫_ℝ / ⟪y, S y⟫_ℝ
        have hnn := hPsd (x + t • y)
        simp only [quadForm_apply, map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right] at hnn
        have hcomm : ⟪x, S y⟫_ℝ = ⟪y, S x⟫_ℝ := by rw [real_inner_comm, hS_symm y x]
        rw [hcomm] at hnn
        have hmul := mul_nonneg hnn hypos'.le
        have hsimp : (⟪x, S x⟫_ℝ + t * ⟪y, S x⟫_ℝ +
            (t * ⟪y, S x⟫_ℝ + t * (t * ⟪y, S y⟫_ℝ))) * ⟪y, S y⟫_ℝ =
            ⟪x, S x⟫_ℝ * ⟪y, S y⟫_ℝ - ⟪y, S x⟫_ℝ ^ 2 := by
          dsimp only [t]; field_simp [hypos'.ne']; ring
        rw [quadForm_apply, quadForm_apply]
        linarith
    have h4 := hdisc (S x)
    rw [real_inner_self_eq_norm_sq] at h4
    have hS2 : quadForm S (S x) ≤ ‖S‖ * ‖S x‖ ^ 2 := by
      calc quadForm S (S x) = ⟪S x, S (S x)⟫_ℝ := quadForm_apply S (S x)
        _ ≤ ‖S x‖ * ‖S (S x)‖ := real_inner_le_norm _ _
        _ ≤ ‖S x‖ * (‖S‖ * ‖S x‖) :=
            mul_le_mul_of_nonneg_left (S.le_opNorm (S x)) (norm_nonneg _)
        _ = ‖S‖ * ‖S x‖ ^ 2 := by ring
    have hsq_pos : 0 < ‖S x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hSx)
    have hprod : (‖S x‖ ^ 2) ^ 2 ≤ (‖S‖ * quadForm S x) * ‖S x‖ ^ 2 := by
      calc (‖S x‖ ^ 2) ^ 2 ≤ quadForm S x * quadForm S (S x) := h4
        _ ≤ quadForm S x * (‖S‖ * ‖S x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hS2 (hPsd x)
        _ = (‖S‖ * quadForm S x) * ‖S x‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right (by nlinarith) hsq_pos

/-- Existence of spectral bounds making `MonotoneOperator.metricInv hM` a metric operator on an
arbitrary Hilbert space (using exact bounds `lMax⁻¹`, `lMin⁻¹` on nontrivial spaces). -/
theorem exists_isMetricOperator_metricInv [CompleteSpace E] {M : E →L[ℝ] E} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) :
    ∃ lI uI : ℝ, MonotoneOperator.IsMetricOperator (MonotoneOperator.metricInv hM) lI uI := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    exact ⟨lMax⁻¹, lMin⁻¹, MonotoneOperator.isMetricOperator_metricInv_of_nontrivial hM⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton E := hnt
    refine ⟨1, 1, fun x y ↦ MonotoneOperator.inner_metricInv_symm hM x y, zero_lt_one,
      fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    · rw [Subsingleton.eq_zero x]; simp

/-- For any self-adjoint $M \in \mathcal{B}(E)$, `M.adjoint = M`. -/
theorem adjoint_eq_self_of_isSymmetric [CompleteSpace E] {M : E →L[ℝ] E}
    (hM : M.toLinearMap.IsSymmetric) : M.adjoint = M := by
  ext x
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hM y x

/-- Congruence $M^* D M$ of a metric operator $D$ by a metric operator $M$ is a metric operator
(with exact bounds `lD * lM ^ 2` and `uD * uM ^ 2` when `0 < uM`). -/
theorem exists_isMetricOperator_conj [CompleteSpace E] {M D : E →L[ℝ] E} {lM uM lD uD : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lM uM)
    (hD : MonotoneOperator.IsMetricOperator D lD uD) :
    ∃ lC uC : ℝ, MonotoneOperator.IsMetricOperator (M.adjoint.comp (D.comp M)) lC uC := by
  have hMadj : M.adjoint = M := adjoint_eq_self_of_isSymmetric hM.isSymmetric
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hx0_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    have huM_pos : 0 < uM :=
      pos_of_mul_pos_left ((mul_pos hM.pos_lower hx0_pos).trans_le
        ((hM.lower_le x₀).trans (hM.le_upper x₀))) (sq_nonneg _)
    have huD_pos : 0 < uD :=
      pos_of_mul_pos_left ((mul_pos hD.pos_lower hx0_pos).trans_le
        ((hD.lower_le x₀).trans (hD.le_upper x₀))) (sq_nonneg _)
    refine ⟨lD * lM ^ 2, uD * uM ^ 2, ?_, mul_pos hD.pos_lower (sq_pos_of_pos hM.pos_lower),
      fun x ↦ ?_, fun x ↦ ?_⟩
    · intro x y
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hMadj]
      rw [hM.inner_symm, hD.inner_symm, ← hM.inner_symm]
    · simp only [ContinuousLinearMap.comp_apply, hMadj]
      rw [← hM.inner_symm]
      have hMx : lM * ‖x‖ ≤ ‖M x‖ := by
        by_cases hx : ‖x‖ = 0
        · simp [hx, norm_nonneg]
        · have h1 := hM.lower_le x
          have h2 : ⟪x, M x⟫_ℝ ≤ ‖x‖ * ‖M x‖ := real_inner_le_norm _ _
          exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
      have hsq : lM ^ 2 * ‖x‖ ^ 2 ≤ ‖M x‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hM.pos_lower.le (norm_nonneg x)) hMx 2
      calc lD * lM ^ 2 * ‖x‖ ^ 2 = lD * (lM ^ 2 * ‖x‖ ^ 2) := by ring
        _ ≤ lD * ‖M x‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hD.pos_lower.le
        _ ≤ ⟪M x, D (M x)⟫_ℝ := hD.lower_le (M x)
    · simp only [ContinuousLinearMap.comp_apply, hMadj]
      rw [← hM.inner_symm]
      have hMx : ‖M x‖ ≤ uM * ‖x‖ := by
        have h1 := MonotoneOperator.norm_apply_le_sqrt_upper_mul_metricNorm hM x
        have h2 := MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM x
        calc ‖M x‖ ≤ Real.sqrt uM * (Real.sqrt uM * ‖x‖) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
          _ = (Real.sqrt uM * Real.sqrt uM) * ‖x‖ := by ring
          _ = uM * ‖x‖ := by rw [Real.mul_self_sqrt huM_pos.le]
      have hsq : ‖M x‖ ^ 2 ≤ uM ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hMx 2
      calc ⟪M x, D (M x)⟫_ℝ ≤ uD * ‖M x‖ ^ 2 := hD.le_upper (M x)
        _ ≤ uD * (uM ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hsq huD_pos.le
        _ = uD * uM ^ 2 * ‖x‖ ^ 2 := by ring
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton E := hnt
    refine ⟨1, 1, ?_, zero_lt_one, fun x ↦ ?_, fun x ↦ ?_⟩
    · intro x y
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hMadj]
      rw [hM.inner_symm, hD.inner_symm, ← hM.inner_symm]
    · rw [Subsingleton.eq_zero x]; simp
    · rw [Subsingleton.eq_zero x]; simp

end MetricAlgebra

/-! ### Extended Averaged Operators (Definition 2.1, Lemma 2.1, Remark 2.1) -/

section ExtendedAveraged

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Definition 2.1 (Extended averaged operator): $T : D \to E$ is *$M$-averaged* if there exists
an operator $R : D \to E$ nonexpansive on $D$ (`_root_.IsNonexpansiveOn`) such that
$T(x) = (I - M) x + M (R x)$ on $D$. -/
def IsExtendedAveraged (D : Set E) (M : E →L[ℝ] E) (T : E → E) : Prop :=
  ∃ R : E → E, _root_.IsNonexpansiveOn D R ∧
    ∀ x ∈ D, T x = (ContinuousLinearMap.id ℝ E - M) x + M (R x)

/-- Lemma 2.1(i) (`lem-ne`): $T$ is $M$-averaged on $D$ iff $(I - M^{-1}) + M^{-1} T$ is
nonexpansive on $D$. -/
theorem isExtendedAveraged_iff_nonexpansive {D : Set E} {M : E →L[ℝ] E} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {T : E → E} :
    IsExtendedAveraged D M T ↔
      _root_.IsNonexpansiveOn D (fun x ↦
        (ContinuousLinearMap.id ℝ E - MonotoneOperator.metricInv hM) x +
          MonotoneOperator.metricInv hM (T x)) := by
  constructor
  · rintro ⟨R, hR, hT⟩ x hx y hy
    have hEq : ∀ z ∈ D,
        (ContinuousLinearMap.id ℝ E - MonotoneOperator.metricInv hM) z +
          MonotoneOperator.metricInv hM (T z) = R z := by
      intro z hz
      rw [hT z hz]
      simp only [sub_apply, ContinuousLinearMap.id_apply, map_add, map_sub,
        MonotoneOperator.metricInv_apply_metric]
      abel
    dsimp only
    rw [hEq x hx, hEq y hy]
    exact hR hx hy
  · intro hne
    refine ⟨fun x ↦ (ContinuousLinearMap.id ℝ E - MonotoneOperator.metricInv hM) x +
        MonotoneOperator.metricInv hM (T x), hne, fun x _ ↦ ?_⟩
    simp only [sub_apply, ContinuousLinearMap.id_apply, map_add, map_sub,
      MonotoneOperator.apply_metricInv]
    abel

/-- Lemma 2.1(ii) (`lem-ne`): $T$ is $M$-averaged on $D$ iff for all $x, y \in D$,
$\|T x - T y\|_{M^{-1}}^2 \le \|x - y\|_{M^{-1}}^2 -
\|(I - T) x - (I - T) y\|_{M^{-1}(I - M)M^{-1}}^2$. -/
theorem isExtendedAveraged_iff_quadForm_le {D : Set E} {M : E →L[ℝ] E} {lMin lMax : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lMin lMax) {T : E → E} :
    IsExtendedAveraged D M T ↔
      ∀ x ∈ D, ∀ y ∈ D,
        quadForm (MonotoneOperator.metricInv hM) (T x - T y) ≤
          quadForm (MonotoneOperator.metricInv hM) (x - y) -
            quadForm ((MonotoneOperator.metricInv hM).comp
              ((ContinuousLinearMap.id ℝ E - M).comp (MonotoneOperator.metricInv hM)))
              ((x - T x) - (y - T y)) := by
  rw [isExtendedAveraged_iff_nonexpansive hM, isNonexpansiveOn_iff]
  set MInv := MonotoneOperator.metricInv hM
  obtain ⟨lI, uI, hMInv⟩ := exists_isMetricOperator_metricInv hM
  have hKey : ∀ x y : E,
      ‖((ContinuousLinearMap.id ℝ E - MInv) x + MInv (T x)) -
        ((ContinuousLinearMap.id ℝ E - MInv) y + MInv (T y))‖ ^ 2 - ‖x - y‖ ^ 2 =
      quadForm MInv (T x - T y) - quadForm MInv (x - y) +
        quadForm (MInv.comp ((ContinuousLinearMap.id ℝ E - M).comp MInv))
          ((x - T x) - (y - T y)) := by
    intro x y
    have hlin :
        ((ContinuousLinearMap.id ℝ E - MInv) x + MInv (T x)) -
          ((ContinuousLinearMap.id ℝ E - MInv) y + MInv (T y)) =
        MInv (T x - T y) + (ContinuousLinearMap.id ℝ E - MInv) (x - y) := by
      simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]; abel
    rw [hlin, norm_map_add_sub_map_sq hMInv.isSymmetric (T x - T y) (x - y)]
    have hIdSub : quadForm (ContinuousLinearMap.id ℝ E - MInv) (x - y) =
        ‖x - y‖ ^ 2 - quadForm MInv (x - y) := by
      rw [quadForm_sub, quadForm_id]
    have hDiff : (T x - T y) - (x - y) = -((x - T x) - (y - T y)) := by abel
    have hOp :
        MInv.comp (ContinuousLinearMap.id ℝ E - MInv) =
          -(MInv.comp ((ContinuousLinearMap.id ℝ E - M).comp MInv)) := by
      ext z
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
        neg_apply, map_sub,
        show MInv (M (MInv z)) = MInv z from by rw [MonotoneOperator.apply_metricInv]]
      abel
    rw [hIdSub, hDiff, quadForm_neg, hOp]
    simp only [quadForm_apply, neg_apply, inner_neg_right]
    ring
  refine forall₄_congr fun x _ y _ ↦ ?_
  have hsq : ‖((ContinuousLinearMap.id ℝ E - MInv) x + MInv (T x)) -
        ((ContinuousLinearMap.id ℝ E - MInv) y + MInv (T y))‖ ≤ ‖x - y‖ ↔
      ‖((ContinuousLinearMap.id ℝ E - MInv) x + MInv (T x)) -
        ((ContinuousLinearMap.id ℝ E - MInv) y + MInv (T y))‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    constructor
    · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · intro h
      have habs := sq_le_sq.mp h
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  rw [hsq]
  have hk := hKey x y
  constructor <;> intro h <;> linarith

/-- Remark 2.1 (first sentence): if $T$ is $M$-averaged with $0 \prec M \preceq I$, then $T$ is
nonexpansive with respect to the $M^{-1}$-norm. -/
theorem metricNonexpansive_of_isExtendedAveraged_of_le_id {D : Set E} {M : E →L[ℝ] E}
    {lMin lMax : ℝ} (hM : MonotoneOperator.IsMetricOperator M lMin lMax)
    (hle : ∀ z : E, 0 ≤ quadForm (ContinuousLinearMap.id ℝ E - M) z) {T : E → E}
    (hT : IsExtendedAveraged D M T) :
    ∀ x ∈ D, ∀ y ∈ D,
      MonotoneOperator.metricNorm (MonotoneOperator.metricInv hM) (T x - T y) ≤
        MonotoneOperator.metricNorm (MonotoneOperator.metricInv hM) (x - y) := by
  obtain ⟨lI, uI, hMInv⟩ := exists_isMetricOperator_metricInv hM
  have hineq := (isExtendedAveraged_iff_quadForm_le hM).mp hT
  intro x hx y hy
  have h1 := hineq x hx y hy
  have hnn : 0 ≤ quadForm ((MonotoneOperator.metricInv hM).comp
      ((ContinuousLinearMap.id ℝ E - M).comp (MonotoneOperator.metricInv hM)))
      ((x - T x) - (y - T y)) := by
    simp only [quadForm_apply, ContinuousLinearMap.comp_apply]
    rw [← hMInv.inner_symm]
    simpa only [quadForm_apply] using hle _
  have hsq : MonotoneOperator.metricNorm (MonotoneOperator.metricInv hM) (T x - T y) ^ 2 ≤
      MonotoneOperator.metricNorm (MonotoneOperator.metricInv hM) (x - y) ^ 2 := by
    rw [← quadForm_eq_metricNorm_sq hMInv, ← quadForm_eq_metricNorm_sq hMInv]
    linarith
  nlinarith [MonotoneOperator.metricNorm_nonneg (MonotoneOperator.metricInv hM) (T x - T y),
    MonotoneOperator.metricNorm_nonneg (MonotoneOperator.metricInv hM) (x - y)]

/-- Remark 2.1 (second sentence): without the upper bound $M \prec I$, an $M$-averaged operator
with $M \succ 0$ need not be nonexpansive in the $M^{-1}$-norm (witnessed on $\mathbb{R}$ by
$M = 2I$, $R = -I$, $T = -3I$). -/
theorem exists_isExtendedAveraged_not_metricNonexpansive :
    ∃ (M : ℝ →L[ℝ] ℝ) (hM : MonotoneOperator.IsMetricOperator M 2 2) (T : ℝ → ℝ),
      IsExtendedAveraged Set.univ M T ∧
        ¬ (∀ x y : ℝ,
          MonotoneOperator.metricNorm (MonotoneOperator.metricInv hM) (T x - T y) ≤
            MonotoneOperator.metricNorm (MonotoneOperator.metricInv hM) (x - y)) := by
  let M : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hM : MonotoneOperator.IsMetricOperator M 2 2 := by
    refine ⟨fun x y ↦ ?_, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, M, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_smul_right]
    · simp only [M, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, le_refl]
    · simp only [M, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, le_refl]
  let T : ℝ → ℝ := fun x ↦ (-3 : ℝ) * x
  refine ⟨M, hM, T, ?_, ?_⟩
  · refine ⟨fun x ↦ -x, ?_, fun x _ ↦ ?_⟩
    · intro x _ y _
      rw [show -x - -y = -(x - y) by ring, norm_neg]
    · simp only [T, M, sub_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul]
      ring
  · intro hne
    have h1 := hne 1 0
    have hMInv := MonotoneOperator.isMetricOperator_metricInv hM (by norm_num)
    have hsq := pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg _ _) h1 2
    rw [MonotoneOperator.metricNorm_sq hMInv, MonotoneOperator.metricNorm_sq hMInv] at hsq
    have hinv : ∀ z : ℝ, MonotoneOperator.metricInv hM z = z / 2 := by
      intro z
      have h2 : M (z / 2) = z := by
        simp only [M, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
      calc MonotoneOperator.metricInv hM z = MonotoneOperator.metricInv hM (M (z / 2)) := by
            rw [h2]
        _ = z / 2 := MonotoneOperator.metricInv_apply_metric hM (z / 2)
    simp only [T, hinv, mul_one, mul_zero, sub_zero, RCLike.inner_apply, conj_trivial] at hsq
    norm_num at hsq

end ExtendedAveraged

/-! ### Lemma 2.2: $o(1/n)$ Rate for Nonincreasing Summable Sequences -/

section ConvergenceRateLemma

/-- Lemma 2.2 (`lem-con-rate`, Davis–Yin Lemma 1.1): if $\{a_n\}_{n \in \mathbb{N}} \subseteq \R$
is nonnegative, monotonically nonincreasing, and summable, then $n a_n \to 0$ as $n \to \infty$. -/
theorem tendsto_natCast_mul_zero_of_antitone_summable {a : ℕ → ℝ}
    (hnn : ∀ n, 0 ≤ a n) (hanti : Antitone a) (hsum : Summable a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 0) := by
  have htail : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, a (k + m)) atTop (𝓝 0) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun m : ℕ ↦ (∑' k : ℕ, a k) - ∑ k ∈ Finset.range m, a k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, a k)).sub h1
    refine h2.congr fun m ↦ ?_
    have hsplit := hsum.sum_add_tsum_nat_add m
    linarith
  have hhalf : Tendsto (fun n : ℕ ↦ 2 * ∑' k : ℕ, a (k + n / 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    simpa using (htail.comp hdiv).const_mul 2
  refine squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hnn n)) (fun n ↦ ?_) hhalf
  set m := n / 2
  have hcount : n ≤ 2 * (n - m + 1) := by omega
  have hle_sum : ((n - m + 1 : ℕ) : ℝ) * a n ≤
      ∑ k ∈ Finset.range (n - m + 1), a (k + m) := by
    calc ((n - m + 1 : ℕ) : ℝ) * a n
        = ∑ _k ∈ Finset.range (n - m + 1), a n := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (n - m + 1), a (k + m) := by
            refine Finset.sum_le_sum fun k hk ↦ hanti ?_
            rw [Finset.mem_range] at hk
            omega
  have hsum_le_tsum : ∑ k ∈ Finset.range (n - m + 1), a (k + m) ≤ ∑' k : ℕ, a (k + m) :=
    (hsum.comp_injective (add_left_injective m)).sum_le_tsum _ (fun k _ ↦ hnn (k + m))
  have hcast : (n : ℝ) ≤ 2 * ((n - m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcount
  calc (n : ℝ) * a n ≤ (2 * ((n - m + 1 : ℕ) : ℝ)) * a n :=
        mul_le_mul_of_nonneg_right hcast (hnn n)
    _ = 2 * (((n - m + 1 : ℕ) : ℝ) * a n) := by ring
    _ ≤ 2 * ∑' k : ℕ, a (k + m) :=
        mul_le_mul_of_nonneg_left (hle_sum.trans hsum_le_tsum) (by norm_num)

/-- Shifted form of Lemma 2.2: $N a_{N-1} \to 0$ as $N \to \infty$. -/
theorem tendsto_natCast_mul_pred_zero_of_antitone_summable {a : ℕ → ℝ}
    (hnn : ∀ n, 0 ≤ a n) (hanti : Antitone a) (hsum : Summable a) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * a (N - 1)) atTop (𝓝 0) := by
  have hmain := tendsto_natCast_mul_zero_of_antitone_summable hnn hanti hsum
  have hzero : Tendsto a atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hshift : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) * a (N - 1) + a (N - 1)) atTop (𝓝 0) := by
    have hpred : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
    simpa using (hmain.comp hpred).add (hzero.comp hpred)
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    have : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    exact_mod_cast this
  calc ((N - 1 : ℕ) : ℝ) * a (N - 1) + a (N - 1)
      = (((N - 1 : ℕ) : ℝ) + 1) * a (N - 1) := by ring
    _ = (N : ℝ) * a (N - 1) := by rw [hcast]

end ConvergenceRateLemma

/-! ### Symmetry and Coercivity of Block Operators `phiK`, `diagP`, `nondiagP` -/

section BlockProperties

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Quadratic form evaluation for `diagP`. -/
theorem quadForm_diagP (θ η γ : ℝ) (z : WithLp 2 (H × G)) :
    quadForm (diagP θ η γ) z = θ * ‖z.ofLp.1‖ ^ 2 + η * γ * ‖z.ofLp.2‖ ^ 2 := by
  simp only [quadForm_apply, diagP_apply, WithLp.prod_inner_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- `diagP θ η γ` is a metric operator whenever $\theta, \eta, \gamma > 0$. -/
theorem isMetricOperator_diagP {θ η γ : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hγ : 0 < γ) :
    MonotoneOperator.IsMetricOperator (diagP (H := H) (G := G) θ η γ)
      (min θ (η * γ)) (max θ (η * γ)) := by
  refine ⟨fun x y ↦ ?_, lt_min hθ (mul_pos hη hγ), fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, diagP_apply, WithLp.prod_inner_apply,
      real_inner_smul_left, real_inner_smul_right]
  · rw [← quadForm_apply, quadForm_diagP, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    have h1 : min θ (η * γ) * ‖z.ofLp.1‖ ^ 2 ≤ θ * ‖z.ofLp.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min θ (η * γ) * ‖z.ofLp.2‖ ^ 2 ≤ η * γ * ‖z.ofLp.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    change min θ (η * γ) * ‖z.ofLp.1‖ ^ 2 + min θ (η * γ) * ‖z.ofLp.2‖ ^ 2 ≤ _
    linarith
  · rw [← quadForm_apply, quadForm_diagP, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    have h1 : θ * ‖z.ofLp.1‖ ^ 2 ≤ max θ (η * γ) * ‖z.ofLp.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : η * γ * ‖z.ofLp.2‖ ^ 2 ≤ max θ (η * γ) * ‖z.ofLp.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    change _ ≤ max θ (η * γ) * ‖z.ofLp.1‖ ^ 2 + max θ (η * γ) * ‖z.ofLp.2‖ ^ 2
    linarith

variable [CompleteSpace H] [CompleteSpace G]

/-- Quadratic form evaluation for `phiK`. -/
theorem quadForm_phiK (K : H →L[ℝ] G) (γ : ℝ) (z : WithLp 2 (H × G)) :
    quadForm (phiK K γ) z =
      2 * ‖z.ofLp.1‖ ^ 2 + 2 * γ * ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ + 2 * γ * ‖z.ofLp.2‖ ^ 2 := by
  simp only [quadForm_apply, phiK_apply, WithLp.prod_inner_apply,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm (K z.ofLp.1) z.ofLp.2]
  ring

/-- `phiK K γ` is self-adjoint (symmetric). -/
theorem isSymmetric_phiK (K : H →L[ℝ] G) (γ : ℝ) : (phiK K γ).toLinearMap.IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, phiK_apply, WithLp.prod_inner_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Quadratic form evaluation for `nondiagP`. -/
theorem quadForm_nondiagP (K : H →L[ℝ] G) (θ η γ : ℝ) (z : WithLp 2 (H × G)) :
    quadForm (nondiagP K θ η γ) z =
      θ * ‖z.ofLp.1‖ ^ 2 + 2 * γ * ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ + η * γ * ‖z.ofLp.2‖ ^ 2 := by
  simp only [quadForm_apply, nondiagP_apply, WithLp.prod_inner_apply,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm (K z.ofLp.1) z.ofLp.2]
  ring

/-- `nondiagP K θ η γ` is self-adjoint (symmetric). -/
theorem isSymmetric_nondiagP (K : H →L[ℝ] G) (θ η γ : ℝ) :
    (nondiagP K θ η γ).toLinearMap.IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, nondiagP_apply, WithLp.prod_inner_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

omit [CompleteSpace H] [CompleteSpace G] in
/-- Helper: $a \|v\|^2 + 2\gamma \langle u, K v \rangle + b \gamma \|u\|^2$ is positive semidefinite
whenever $a > 0$, $b > 0$, $\gamma > 0$, and $\gamma \|K\|^2 \le a b$. -/
private lemma block_quad_nonneg (K : H →L[ℝ] G) {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : 0 < γ) (hcond : γ * ‖K‖ ^ 2 ≤ a * b) (v : H) (u : G) :
    0 ≤ a * ‖v‖ ^ 2 + 2 * γ * ⟪u, K v⟫_ℝ + b * γ * ‖u‖ ^ 2 := by
  have hcs : |⟪u, K v⟫_ℝ| ≤ ‖u‖ * (‖K‖ * ‖v‖) :=
    (abs_real_inner_le_norm u (K v)).trans
      (mul_le_mul_of_nonneg_left (K.le_opNorm v) (norm_nonneg u))
  have hcross : -2 * γ * (‖u‖ * (‖K‖ * ‖v‖)) ≤ 2 * γ * ⟪u, K v⟫_ℝ := by
    have h1 := neg_abs_le ⟪u, K v⟫_ℝ
    nlinarith
  have hsqrt : γ * ‖K‖ ≤ Real.sqrt (a * (b * γ)) := by
    have hsq : (γ * ‖K‖) ^ 2 ≤ a * (b * γ) := by nlinarith
    calc γ * ‖K‖ = Real.sqrt ((γ * ‖K‖) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg hγ.le (norm_nonneg K))).symm
      _ ≤ Real.sqrt (a * (b * γ)) := Real.sqrt_le_sqrt hsq
  have hamgm : 2 * (Real.sqrt a * ‖v‖) * (Real.sqrt (b * γ) * ‖u‖) ≤
      (Real.sqrt a * ‖v‖) ^ 2 + (Real.sqrt (b * γ) * ‖u‖) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt a * ‖v‖ - Real.sqrt (b * γ) * ‖u‖)]
  have hsq1 : (Real.sqrt a * ‖v‖) ^ 2 = a * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
  have hsq2 : (Real.sqrt (b * γ) * ‖u‖) ^ 2 = b * γ * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hb.le hγ.le)]
  have hmul_rt : Real.sqrt a * Real.sqrt (b * γ) = Real.sqrt (a * (b * γ)) :=
    (Real.sqrt_mul ha.le (b * γ)).symm
  have h1 : 2 * (γ * ‖K‖) * (‖v‖ * ‖u‖) ≤ 2 * Real.sqrt (a * (b * γ)) * (‖v‖ * ‖u‖) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
      (mul_nonneg (norm_nonneg v) (norm_nonneg u))
  have h2 : 2 * γ * (‖u‖ * (‖K‖ * ‖v‖)) = 2 * (γ * ‖K‖) * (‖v‖ * ‖u‖) := by ring
  have h3 : 2 * Real.sqrt (a * (b * γ)) * (‖v‖ * ‖u‖) =
      2 * (Real.sqrt a * ‖v‖) * (Real.sqrt (b * γ) * ‖u‖) := by
    rw [← hmul_rt]; ring
  linarith

omit [CompleteSpace H] [CompleteSpace G] in
/-- Helper: strict inequality $\gamma \|K\|^2 < a b$ gives coercivity for the $2 \times 2$
symmetric block quadratic form. -/
private lemma block_quad_coercive (K : H →L[ℝ] G) {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : 0 < γ) (hcond : γ * ‖K‖ ^ 2 < a * b) :
    ∃ lMin lMax : ℝ, 0 < lMin ∧
      (∀ z : WithLp 2 (H × G),
        lMin * ‖z‖ ^ 2 ≤ a * ‖z.ofLp.1‖ ^ 2 + 2 * γ * ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ +
          b * γ * ‖z.ofLp.2‖ ^ 2) ∧
      (∀ z : WithLp 2 (H × G),
        a * ‖z.ofLp.1‖ ^ 2 + 2 * γ * ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ + b * γ * ‖z.ofLp.2‖ ^ 2 ≤
          lMax * ‖z‖ ^ 2) := by
  set r := (γ * ‖K‖ ^ 2) / (a * b)
  have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg hγ.le (sq_nonneg _)) (mul_pos ha hb).le
  have hr_lt : r < 1 := (div_lt_one (mul_pos ha hb)).mpr hcond
  set δ := (1 - Real.sqrt r) / 2
  have hsqrt_lt : Real.sqrt r < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hr_lt
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have h1mδ_pos : 0 < 1 - δ := by
    have hnn : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    dsimp only [δ]; linarith
  have hcond_scaled : γ * ‖K‖ ^ 2 ≤ ((1 - δ) * a) * ((1 - δ) * b) := by
    have hge : Real.sqrt r ≤ 1 - δ := by dsimp only [δ]; linarith
    have hsq : r ≤ (1 - δ) ^ 2 := by
      calc r = Real.sqrt r ^ 2 := (Real.sq_sqrt hr_nonneg).symm
        _ ≤ (1 - δ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg r) hge 2
    have hmul := mul_le_mul_of_nonneg_right hsq (mul_pos ha hb).le
    rw [div_mul_cancel₀ _ (mul_pos ha hb).ne'] at hmul
    linarith
  refine ⟨min (δ * a) (δ * b * γ), max (a + γ * ‖K‖) (b * γ + γ * ‖K‖),
    lt_min (mul_pos hδ_pos ha) (mul_pos (mul_pos hδ_pos hb) hγ), fun z ↦ ?_, fun z ↦ ?_⟩
  · have hrem := block_quad_nonneg K (mul_pos h1mδ_pos ha) (mul_pos h1mδ_pos hb) hγ hcond_scaled
      z.ofLp.1 z.ofLp.2
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_add]
    have h1 : min (δ * a) (δ * b * γ) * ‖z.ofLp.1‖ ^ 2 ≤ δ * a * ‖z.ofLp.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min (δ * a) (δ * b * γ) * ‖z.ofLp.2‖ ^ 2 ≤ δ * b * γ * ‖z.ofLp.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    change min (δ * a) (δ * b * γ) * ‖z.ofLp.1‖ ^ 2 +
        min (δ * a) (δ * b * γ) * ‖z.ofLp.2‖ ^ 2 ≤ _
    linarith
  · rw [WithLp.prod_norm_sq_eq_of_L2, mul_add]
    have hcs : ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ ≤ ‖z.ofLp.2‖ * (‖K‖ * ‖z.ofLp.1‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
    have hamgm : 2 * ‖z.ofLp.2‖ * ‖z.ofLp.1‖ ≤ ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖z.ofLp.1‖ - ‖z.ofLp.2‖)]
    have hcross : 2 * γ * ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ ≤
        γ * ‖K‖ * (‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2) := by
      have h1 : 2 * γ * ⟪z.ofLp.2, K z.ofLp.1⟫_ℝ ≤
          γ * ‖K‖ * (2 * ‖z.ofLp.2‖ * ‖z.ofLp.1‖) := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hamgm (mul_nonneg hγ.le (norm_nonneg K)))
    have h1 : (a + γ * ‖K‖) * ‖z.ofLp.1‖ ^ 2 ≤
        max (a + γ * ‖K‖) (b * γ + γ * ‖K‖) * ‖z.ofLp.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : (b * γ + γ * ‖K‖) * ‖z.ofLp.2‖ ^ 2 ≤
        max (a + γ * ‖K‖) (b * γ + γ * ‖K‖) * ‖z.ofLp.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    change _ ≤ max (a + γ * ‖K‖) (b * γ + γ * ‖K‖) * ‖z.ofLp.1‖ ^ 2 +
        max (a + γ * ‖K‖) (b * γ + γ * ‖K‖) * ‖z.ofLp.2‖ ^ 2
    linarith

/-- For $(\theta, \eta, \gamma) \in \Theta$, $\Phi_K - \mathrm{Diag}(\theta I, \eta\gamma I)$
is a metric operator (strongly positive definite and self-adjoint). -/
theorem exists_isMetricOperator_phiK_sub_diagP {K : H →L[ℝ] G} {θ η γ : ℝ}
    (hparam : (θ, η, γ) ∈ paramSet K) :
    ∃ lMin lMax : ℝ, MonotoneOperator.IsMetricOperator (phiK K γ - diagP θ η γ) lMin lMax := by
  obtain ⟨⟨hθ0, hθ2⟩, ⟨hη0, hη2⟩, hγ, hcond⟩ := mem_paramSet_iff.mp hparam
  obtain ⟨lMin, lMax, hlpos, hlow, hup⟩ :=
    block_quad_coercive K (sub_pos.mpr hθ2) (sub_pos.mpr hη2) hγ hcond
  refine ⟨lMin, lMax, ?_, hlpos, fun z ↦ ?_, fun z ↦ ?_⟩
  · intro x y
    have h1 := isSymmetric_phiK K γ x y
    have h2 := (isMetricOperator_diagP (H := H) (G := G) hθ0 hη0 hγ).isSymmetric x y
    simp only [ContinuousLinearMap.coe_coe, sub_apply, inner_sub_left, inner_sub_right] at h1 h2 ⊢
    linarith
  · rw [← quadForm_apply, quadForm_sub, quadForm_phiK, quadForm_diagP]
    have h := hlow z
    linarith
  · rw [← quadForm_apply, quadForm_sub, quadForm_phiK, quadForm_diagP]
    have h := hup z
    linarith

/-- In the limiting regime $\gamma \|K\|^2 \le (2 - \theta)(2 - \eta)$,
$\Phi_K - \mathrm{Diag}(\theta I, \eta\gamma I)$ is positive semidefinite. -/
theorem quadForm_phiK_sub_diagP_nonneg {K : H →L[ℝ] G} {θ η γ : ℝ}
    (hθ2 : θ < 2) (hη2 : η < 2) (hγ : 0 < γ)
    (hcond : γ * ‖K‖ ^ 2 ≤ (2 - θ) * (2 - η)) (z : WithLp 2 (H × G)) :
    0 ≤ quadForm (phiK K γ - diagP θ η γ) z := by
  rw [quadForm_sub, quadForm_phiK, quadForm_diagP]
  have h := block_quad_nonneg K (sub_pos.mpr hθ2) (sub_pos.mpr hη2) hγ hcond z.ofLp.1 z.ofLp.2
  linarith

/-- For $(\theta, \eta, \gamma) \in \widehat{\Theta}$, the nondiagonal operator `nondiagP K θ η γ`
is a metric operator. -/
theorem exists_isMetricOperator_nondiagP {K : H →L[ℝ] G} {θ η γ : ℝ}
    (hparam : (θ, η, γ) ∈ paramSetHat K) :
    ∃ lMin lMax : ℝ, MonotoneOperator.IsMetricOperator (nondiagP K θ η γ) lMin lMax := by
  obtain ⟨⟨hθ0, _⟩, ⟨hη0, _⟩, hγ, hcond⟩ := mem_paramSetHat_iff.mp hparam
  obtain ⟨lMin, lMax, hlpos, hlow, hup⟩ := block_quad_coercive K hθ0 hη0 hγ hcond
  refine ⟨lMin, lMax, isSymmetric_nondiagP K θ η γ, hlpos, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [← quadForm_apply, quadForm_nondiagP]; exact hlow z
  · rw [← quadForm_apply, quadForm_nondiagP]; exact hup z

/-- For $(\theta, \eta, \gamma) \in \widehat{\Theta}$, $\Phi_K - P = \mathrm{Diag}((2-\theta)I,
(2-\eta)\gamma I)$ is a metric operator. -/
theorem isMetricOperator_phiK_sub_nondiagP {K : H →L[ℝ] G} {θ η γ : ℝ}
    (hparam : (θ, η, γ) ∈ paramSetHat K) :
    MonotoneOperator.IsMetricOperator (phiK K γ - nondiagP K θ η γ)
      (min (2 - θ) ((2 - η) * γ)) (max (2 - θ) ((2 - η) * γ)) := by
  obtain ⟨⟨_, hθ2⟩, ⟨_, hη2⟩, hγ, _⟩ := mem_paramSetHat_iff.mp hparam
  have heq : phiK K γ - nondiagP K θ η γ = diagP (2 - θ) (2 - η) γ := by
    ext z : 1
    apply WithLp.ofLp_injective
    simp only [sub_apply, phiK_apply, nondiagP_apply, diagP_apply, WithLp.ofLp_sub]
    ext
    · change ((2 : ℝ) • z.ofLp.1 + γ • K.adjoint z.ofLp.2) -
        (θ • z.ofLp.1 + γ • K.adjoint z.ofLp.2) = (2 - θ) • z.ofLp.1
      rw [sub_smul]; abel
    · change (γ • K z.ofLp.1 + (2 * γ) • z.ofLp.2) -
        (γ • K z.ofLp.1 + (η * γ) • z.ofLp.2) = ((2 - η) * γ) • z.ofLp.2
      rw [sub_mul, sub_smul]; abel
  rw [heq]
  exact isMetricOperator_diagP (sub_pos.mpr hθ2) (sub_pos.mpr hη2) hγ

end BlockProperties

end Papers.arxiv_2510_00437
