module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Nang Thieu and
   Nguyen Dong Yen, "The Hartman-Stampacchia Theorem and the Maximum
   Displacements of Nonvanishing Continuous Vector-Valued Functions",
   arXiv:2502.00746, https://arxiv.org/abs/2502.00746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2502_00746.Defs

import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Maximum Displacements and Approximate Eigenvalues on the Euclidean Unit Ball

This module formalizes the finite-dimensional Hartman–Stampacchia variational inequality theorem on
compact convex subsets of `ℝⁿ`, proves the sharp lower bound `γ_f ≤ d_f` for the maximum
displacement of any nonvanishing continuous map on the closed Euclidean unit ball, analyzes the
vanishing identity and planar rotation benchmark families on `B̄(0, 1)`, and establishes the scaled
approximate-eigenvalue lower estimate `μ + inf ‖f x‖ ≤ sup ‖f x - μ • x‖` for `μ > 0` together with
its one-dimensional quadratic witness `x ↦ x² + 1`.

## Main declarations

* `EuclideanSpace.hartman_stampacchia`: existence of a variational inequality solution `x ∈ K`
  satisfying `0 ≤ ⟪f x, y - x⟫` for all `y ∈ K` on any nonempty compact convex `K ⊆ ℝⁿ`.
* `EuclideanSpace.unitBallLowerEstimate_le_unitBallMaxDisplacement` and
  `EuclideanSpace.not_exists_nonvanishing_unitBallMaxDisplacement_lt`: every nonvanishing
  continuous map `f` on `B̄(0, 1) ⊆ ℝⁿ` satisfies `γ_f ≤ d_f`, so no such map can satisfy
  `d_f < γ_f`.
* `EuclideanSpace.unitBallMaxDisplacement_coe`, `EuclideanSpace.unitBallLowerEstimate_coe`, and
  `EuclideanSpace.unitBallMaxDisplacement_coe_lt_unitBallLowerEstimate`: identity-map sharpness
  witness showing that `γ_f ≤ d_f` fails when `f` vanishes at `0`.
* `EuclideanSpace.planarUnitBallRotation`, `EuclideanSpace.planarUnitBallRotation_def`,
  `EuclideanSpace.planarUnitBallRotation_apply_zero`,
  `EuclideanSpace.planarUnitBallRotation_apply_one`,
  `EuclideanSpace.continuous_planarUnitBallRotation`,
  `EuclideanSpace.norm_planarUnitBallRotation`,
  `EuclideanSpace.planarUnitBallRotation_mem_closedBall`,
  `EuclideanSpace.unitBallLowerEstimate_planarUnitBallRotation`,
  `EuclideanSpace.unitBallMaxDisplacement_planarUnitBallRotation`,
  `EuclideanSpace.unitBallMaxDisplacement_planarUnitBallRotation_pi_div_three`,
  `EuclideanSpace.unitBallMaxDisplacement_planarUnitBallRotation_neg_pi_div_three`,
  `EuclideanSpace.unitBallLowerEstimate_lt_unitBallMaxDisplacement_planarUnitBallRotation`, and
  `EuclideanSpace.unitBallMaxDisplacement_lt_unitBallLowerEstimate_planarUnitBallRotation`:
  complete analysis of the planar rotation family `f_α` on `B̄(0, 1) ⊆ ℝ²` with
  `d_{f_α} = 2 |sin(α / 2)|` and `γ_{f_α} = 1`.
* `EuclideanSpace.add_sInf_le_sSup_norm_sub_smul` and
  `EuclideanSpace.not_exists_nonvanishing_norm_sub_smul_le`: for any nonvanishing continuous map
  `f` on `B̄(0, 1) ⊆ ℝⁿ` and `μ > 0`, `μ + inf ‖f x‖ ≤ sup ‖f x - μ • x‖`, ruling out
  `∀ x, ‖f x - μ • x‖ ≤ μ`.
* `EuclideanSpace.quadPlusOneUnitBall`, `EuclideanSpace.quadPlusOneUnitBall_def`,
  `EuclideanSpace.quadPlusOneUnitBall_apply_zero`,
  `EuclideanSpace.continuous_quadPlusOneUnitBall`,
  `EuclideanSpace.quadPlusOneUnitBall_ne_zero`,
  `EuclideanSpace.sInf_norm_quadPlusOneUnitBall`,
  `EuclideanSpace.norm_quadPlusOneUnitBall_sub_smul_neg_single`,
  `EuclideanSpace.sSup_norm_quadPlusOneUnitBall_sub_smul`, and
  `EuclideanSpace.add_sInf_lt_sSup_norm_quadPlusOneUnitBall_sub_smul`: one-dimensional quadratic
  witness `f(x) = x² + 1` on `[-1, 1]` attaining `sup |f(x) - μ x| = 2 + μ > μ + 1` at `x = -1`.

## Source correspondence

* `main.tex` (`arXiv:2502.00746`):
  * Section 2: `\label{hs_thm}` (`EuclideanSpace.hartman_stampacchia`), `\label{thm_1a}` and
    `\eqref{ine1}`–`\eqref{inq1}`
    (`EuclideanSpace.unitBallLowerEstimate_le_unitBallMaxDisplacement`,
    `EuclideanSpace.not_exists_nonvanishing_unitBallMaxDisplacement_lt`), the identity-map remark on
    lines 276–277 (`EuclideanSpace.unitBallMaxDisplacement_coe`,
    `EuclideanSpace.unitBallLowerEstimate_coe`,
    `EuclideanSpace.unitBallMaxDisplacement_coe_lt_unitBallLowerEstimate`), and the planar rotation
    remark on lines 279–286 (`EuclideanSpace.planarUnitBallRotation` and regime theorems).
  * Section 4.1: `\label{prop_7}` and `\eqref{eigenvalue}`
    (`EuclideanSpace.not_exists_nonvanishing_norm_sub_smul_le`), `\label{thm_1a-appl}` and
    `\eqref{inq1-appl}` (`EuclideanSpace.add_sInf_le_sSup_norm_sub_smul`), and the quadratic example
    on lines 512–513 (`EuclideanSpace.quadPlusOneUnitBall` and associated extremum theorems).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_00746

namespace EuclideanSpace

section HartmanStampacchia

/-- Finite-dimensional Hartman–Stampacchia variational inequality theorem: for any nonempty compact
convex subset `K ⊆ ℝⁿ` and any continuous map `f : K → ℝⁿ`, there exists `x : K` such that
`0 ≤ ⟪f x, y - x⟫` for all `y ∈ K`. -/
theorem hartman_stampacchia {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K)
    (f : K → EuclideanSpace ℝ (Fin n)) (hf : Continuous f) :
    ∃ x : K, ∀ y ∈ K, 0 ≤ inner ℝ (f x) (y - (x : EuclideanSpace ℝ (Fin n))) := by
  have hcpl : IsComplete K := hK.isComplete
  let proj : EuclideanSpace ℝ (Fin n) → K := fun z ↦
    ⟨GameTheory.hilbertProjection K hne hcpl hconv z,
      GameTheory.hilbertProjection_mem K hne hcpl hconv z⟩
  have hproj_cont : Continuous proj :=
    (GameTheory.continuous_hilbertProjection K hne hcpl hconv).subtype_mk _
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ f (proj z)
  have hG_cont : Continuous G := hf.comp hproj_cont
  obtain ⟨x₀, hx₀⟩ :=
    GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hK hconv hG_cont.continuousOn
  rw [GameTheory.isVariationalInequalitySol_iff] at hx₀
  rcases hx₀ with ⟨hx₀_mem, hx₀_vi⟩
  have hproj_eq : proj x₀ = ⟨x₀, hx₀_mem⟩ :=
    Subtype.ext (GameTheory.hilbertProjection_eq_self hne hcpl hconv hx₀_mem)
  have hG_eq : G x₀ = f ⟨x₀, hx₀_mem⟩ := congrArg f hproj_eq
  refine ⟨⟨x₀, hx₀_mem⟩, fun y hy ↦ ?_⟩
  simpa only [hG_eq] using hx₀_vi y hy

end HartmanStampacchia

section UnitBallEstimate

/-- For every nonvanishing continuous map `f` from the closed Euclidean unit ball `B̄(0, 1) ⊆ ℝⁿ`
to `ℝⁿ`, the maximum displacement `unitBallMaxDisplacement f` is bounded below by
`unitBallLowerEstimate f = 1 + inf ‖f x‖`. -/
theorem unitBallLowerEstimate_le_unitBallMaxDisplacement {n : ℕ}
    (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    unitBallLowerEstimate f ≤ unitBallMaxDisplacement f := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have hne : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hconv : Convex ℝ K := convex_closedBall 0 1
  obtain ⟨x, hvi⟩ := hartman_stampacchia hne hK hconv f hf
  have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr (h0 x)
  let y : EuclideanSpace ℝ (Fin n) := -(‖f x‖⁻¹ • f x)
  have hy_mem : y ∈ K := by
    rw [mem_closedBall_zero_iff, norm_neg, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hfx_pos.ne']
  have hvi_y := hvi y hy_mem
  have hinner_y : inner ℝ (f x) y = -‖f x‖ := by
    simp only [y, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hfx_pos.ne']
  rw [inner_sub_right, hinner_y] at hvi_y
  have hinner_le : inner ℝ (f x) (x : EuclideanSpace ℝ (Fin n)) ≤ -‖f x‖ := by linarith
  have hx_norm_le : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  have hcs : -inner ℝ (f x) (x : EuclideanSpace ℝ (Fin n)) ≤
      ‖f x‖ * ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
    have h := abs_real_inner_le_norm (f x) (x : EuclideanSpace ℝ (Fin n))
    exact (neg_le_abs _).trans h
  have hmul_le : ‖f x‖ * 1 ≤ ‖f x‖ * ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
    linarith
  have hx_norm_ge : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ :=
    le_of_mul_le_mul_left hmul_le hfx_pos
  have hx_norm_eq : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := le_antisymm hx_norm_le hx_norm_ge
  have hinner_eq : inner ℝ (f x) (x : EuclideanSpace ℝ (Fin n)) = -‖f x‖ := by
    have hge : -‖f x‖ ≤ inner ℝ (f x) (x : EuclideanSpace ℝ (Fin n)) := by
      rw [hx_norm_eq, mul_one] at hcs
      linarith
    exact le_antisymm hinner_le hge
  have hsq : ‖f x - (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = (1 + ‖f x‖) ^ 2 := by
    rw [norm_sub_sq_real, hinner_eq, hx_norm_eq]
    ring
  have hnorm_eq : 1 + ‖f x‖ = ‖f x - (x : EuclideanSpace ℝ (Fin n))‖ := by
    have h1 : 0 ≤ 1 + ‖f x‖ := by positivity
    have h2 : 0 ≤ ‖f x - (x : EuclideanSpace ℝ (Fin n))‖ := norm_nonneg _
    nlinarith
  exact (unitBallLowerEstimate_le_one_add_norm f x).trans
    (hnorm_eq.trans_le (le_unitBallMaxDisplacement_of_continuous hf x))

/-- There exists no nonvanishing continuous map on the closed Euclidean unit ball `B̄(0, 1) ⊆ ℝⁿ`
whose maximum displacement is strictly smaller than `1 + inf ‖f x‖`. -/
theorem not_exists_nonvanishing_unitBallMaxDisplacement_lt (n : ℕ) :
    ¬ ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n),
      Continuous f ∧ (∀ x, f x ≠ 0) ∧
        unitBallMaxDisplacement f < unitBallLowerEstimate f := by
  rintro ⟨f, hf, h0, hlt⟩
  exact hlt.not_ge (unitBallLowerEstimate_le_unitBallMaxDisplacement f hf h0)

end UnitBallEstimate

section IdentityAndRotationRemarks

/-- The inclusion map `x ↦ x` on the closed Euclidean unit ball has zero maximum displacement. -/
@[simp]
theorem unitBallMaxDisplacement_coe {n : ℕ} :
    unitBallMaxDisplacement
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n))) = 0 := by
  refine le_antisymm ?_ (unitBallMaxDisplacement_nonneg _)
  exact (unitBallMaxDisplacement_le_iff_of_continuous continuous_subtype_val).mpr fun x ↦ by simp

/-- The inclusion map `x ↦ x` on the closed Euclidean unit ball has `unitBallLowerEstimate = 1`. -/
@[simp]
theorem unitBallLowerEstimate_coe {n : ℕ} :
    unitBallLowerEstimate
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n))) = 1 := by
  refine le_antisymm ?_ (one_le_unitBallLowerEstimate _)
  simpa using unitBallLowerEstimate_le_one_add_norm
    (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (x : EuclideanSpace ℝ (Fin n)))
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- Sharpness of the nonvanishing hypothesis: for the vanishing inclusion map `x ↦ x` on
`B̄(0, 1) ⊆ ℝⁿ`, `unitBallMaxDisplacement` (`0`) is strictly smaller than `unitBallLowerEstimate`
(`1`). -/
theorem unitBallMaxDisplacement_coe_lt_unitBallLowerEstimate (n : ℕ) :
    unitBallMaxDisplacement
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n))) <
    unitBallLowerEstimate
      (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n))) := by
  simp

/-- Planar rotation by angle `α : ℝ` restricted to the closed Euclidean unit ball in `ℝ²`. -/
noncomputable def planarUnitBallRotation (α : ℝ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![x.1 0 * Real.cos α - x.1 1 * Real.sin α, x.1 0 * Real.sin α + x.1 1 * Real.cos α]

/-- Explicit coordinate-vector formula for `EuclideanSpace.planarUnitBallRotation`. -/
theorem planarUnitBallRotation_def (α : ℝ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    planarUnitBallRotation α x =
      WithLp.toLp 2
        ![x.1 0 * Real.cos α - x.1 1 * Real.sin α, x.1 0 * Real.sin α + x.1 1 * Real.cos α] :=
  rfl

/-- First coordinate of `EuclideanSpace.planarUnitBallRotation α x`. -/
@[simp, grind =]
theorem planarUnitBallRotation_apply_zero (α : ℝ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    planarUnitBallRotation α x 0 = x.1 0 * Real.cos α - x.1 1 * Real.sin α :=
  rfl

/-- Second coordinate of `EuclideanSpace.planarUnitBallRotation α x`. -/
@[simp, grind =]
theorem planarUnitBallRotation_apply_one (α : ℝ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    planarUnitBallRotation α x 1 = x.1 0 * Real.sin α + x.1 1 * Real.cos α :=
  rfl

/-- `EuclideanSpace.planarUnitBallRotation α` fixes the origin `0 ∈ B̄(0, 1)`. -/
@[simp]
theorem planarUnitBallRotation_zero (α : ℝ) :
    planarUnitBallRotation α ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = 0 := by
  ext i
  fin_cases i <;> simp

/-- Continuity of `EuclideanSpace.planarUnitBallRotation α` for every angle `α : ℝ`. -/
@[fun_prop]
theorem continuous_planarUnitBallRotation (α : ℝ) :
    Continuous (planarUnitBallRotation α) := by
  have h0 : Continuous (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ x.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  have h1 : Continuous (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ x.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simp only [Fin.isValue]
    exact continuous_sub.comp
      ((continuous_mul.comp (h0.prodMk continuous_const)).prodMk
        (continuous_mul.comp (h1.prodMk continuous_const)))
  · simp only [Fin.isValue]
    exact continuous_add.comp
      ((continuous_mul.comp (h0.prodMk continuous_const)).prodMk
        (continuous_mul.comp (h1.prodMk continuous_const)))

/-- `EuclideanSpace.planarUnitBallRotation α` preserves the Euclidean norm of every point in
`B̄(0, 1)`. -/
@[simp]
theorem norm_planarUnitBallRotation (α : ℝ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖planarUnitBallRotation α x‖ = ‖(x : EuclideanSpace ℝ (Fin 2))‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.isValue,
    planarUnitBallRotation_apply_zero, planarUnitBallRotation_apply_one, Real.norm_eq_abs, sq_abs]
  congr 1
  calc
    (x.1 0 * Real.cos α - x.1 1 * Real.sin α) ^ 2 +
        (x.1 0 * Real.sin α + x.1 1 * Real.cos α) ^ 2
      = (x.1 0 ^ 2 + x.1 1 ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
    _ = (x.1 0 ^ 2 + x.1 1 ^ 2) * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = x.1 0 ^ 2 + x.1 1 ^ 2 := mul_one _

/-- `EuclideanSpace.planarUnitBallRotation α` maps the closed unit ball into itself. -/
theorem planarUnitBallRotation_mem_closedBall (α : ℝ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    planarUnitBallRotation α x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_closedBall_zero_iff, norm_planarUnitBallRotation]
  exact mem_closedBall_zero_iff.mp x.2

/-- For every angle `α : ℝ`, `unitBallLowerEstimate (planarUnitBallRotation α) = 1`. -/
@[simp]
theorem unitBallLowerEstimate_planarUnitBallRotation (α : ℝ) :
    unitBallLowerEstimate (planarUnitBallRotation α) = 1 := by
  refine le_antisymm ?_ (one_le_unitBallLowerEstimate _)
  simpa using unitBallLowerEstimate_le_one_add_norm (planarUnitBallRotation α)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private lemma norm_planarUnitBallRotation_sub (α : ℝ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖planarUnitBallRotation α x - (x : EuclideanSpace ℝ (Fin 2))‖ =
      2 * |Real.sin (α / 2)| * ‖(x : EuclideanSpace ℝ (Fin 2))‖ := by
  have hsq : ‖planarUnitBallRotation α x - (x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (2 * |Real.sin (α / 2)| * ‖(x : EuclideanSpace ℝ (Fin 2))‖) ^ 2 := by
    have hnorm_x : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt]
      · simp [Real.norm_eq_abs, sq_abs]
      · positivity
    have hlhs : ‖planarUnitBallRotation α x - (x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (x.1 0 * Real.cos α - x.1 1 * Real.sin α - x.1 0) ^ 2 +
          (x.1 0 * Real.sin α + x.1 1 * Real.cos α - x.1 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt]
      · simp [Real.norm_eq_abs, sq_abs]
      · positivity
    have htrig : 2 - 2 * Real.cos α = 4 * Real.sin (α / 2) ^ 2 := by
      have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
        have h2 : 2 * (α / 2) = α := by ring
        conv_lhs => rw [← h2]
        exact Real.cos_two_mul_eq_one_sub (α / 2)
      linarith
    rw [hlhs]
    calc
      (x.1 0 * Real.cos α - x.1 1 * Real.sin α - x.1 0) ^ 2 +
          (x.1 0 * Real.sin α + x.1 1 * Real.cos α - x.1 1) ^ 2
        = (x.1 0 ^ 2 + x.1 1 ^ 2) *
            ((Real.cos α ^ 2 + Real.sin α ^ 2) + 1 - 2 * Real.cos α) := by ring
      _ = (x.1 0 ^ 2 + x.1 1 ^ 2) * (2 - 2 * Real.cos α) := by
        rw [Real.cos_sq_add_sin_sq]
        ring
      _ = (x.1 0 ^ 2 + x.1 1 ^ 2) * (4 * Real.sin (α / 2) ^ 2) := by rw [htrig]
      _ = 4 * |Real.sin (α / 2)| ^ 2 * ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
        rw [sq_abs, hnorm_x]
        ring
      _ = (2 * |Real.sin (α / 2)| * ‖(x : EuclideanSpace ℝ (Fin 2))‖) ^ 2 := by ring
  have hnonneg_lhs : 0 ≤ ‖planarUnitBallRotation α x - (x : EuclideanSpace ℝ (Fin 2))‖ :=
    norm_nonneg _
  have hnonneg_rhs : 0 ≤ 2 * |Real.sin (α / 2)| * ‖(x : EuclideanSpace ℝ (Fin 2))‖ := by
    positivity
  nlinarith

/-- For every angle `α : ℝ`, the maximum displacement of `planarUnitBallRotation α` on `B̄(0, 1)`
equals `2 * |Real.sin (α / 2)|`. -/
@[simp]
theorem unitBallMaxDisplacement_planarUnitBallRotation (α : ℝ) :
    unitBallMaxDisplacement (planarUnitBallRotation α) = 2 * |Real.sin (α / 2)| := by
  have hcont := continuous_planarUnitBallRotation α
  refine le_antisymm ?_ ?_
  · refine (unitBallMaxDisplacement_le_iff_of_continuous hcont).mpr fun x ↦ ?_
    rw [norm_planarUnitBallRotation_sub]
    have hx_le : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    calc
      2 * |Real.sin (α / 2)| * ‖(x : EuclideanSpace ℝ (Fin 2))‖
        ≤ 2 * |Real.sin (α / 2)| * 1 := by gcongr
      _ = 2 * |Real.sin (α / 2)| := mul_one _
  · let e₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have hle := le_unitBallMaxDisplacement_of_continuous hcont e₀
    rw [norm_planarUnitBallRotation_sub] at hle
    simpa [e₀] using hle

/-- At `α = π / 3`, the vanishing planar rotation satisfies
`unitBallMaxDisplacement (planarUnitBallRotation (π / 3)) =
unitBallLowerEstimate (planarUnitBallRotation (π / 3))`. -/
theorem unitBallMaxDisplacement_planarUnitBallRotation_pi_div_three :
    unitBallMaxDisplacement (planarUnitBallRotation (Real.pi / 3)) =
      unitBallLowerEstimate (planarUnitBallRotation (Real.pi / 3)) := by
  rw [unitBallMaxDisplacement_planarUnitBallRotation,
    unitBallLowerEstimate_planarUnitBallRotation,
    show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  norm_num

/-- At `α = -π / 3`, the vanishing planar rotation satisfies
`unitBallMaxDisplacement (planarUnitBallRotation (-π / 3)) =
unitBallLowerEstimate (planarUnitBallRotation (-π / 3))`. -/
theorem unitBallMaxDisplacement_planarUnitBallRotation_neg_pi_div_three :
    unitBallMaxDisplacement (planarUnitBallRotation (-Real.pi / 3)) =
      unitBallLowerEstimate (planarUnitBallRotation (-Real.pi / 3)) := by
  rw [unitBallMaxDisplacement_planarUnitBallRotation,
    unitBallLowerEstimate_planarUnitBallRotation,
    show -Real.pi / 3 / 2 = -(Real.pi / 6) by ring, Real.sin_neg, abs_neg, Real.sin_pi_div_six]
  norm_num

private lemma abs_sin_half_eq_sin_abs_half {α : ℝ} (hα : |α| ≤ Real.pi) :
    |Real.sin (α / 2)| = Real.sin (|α| / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_div : |α / 2| = |α| / 2 := by
    rw [abs_div]
    norm_num
  have hsin_abs : |Real.sin (α / 2)| = |Real.sin (|α / 2|)| := by
    rcases le_total 0 (α / 2) with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, Real.sin_neg, abs_neg]
  rw [hsin_abs, habs_div, abs_of_nonneg]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)

/-- For every angle `α ∈ [-π, π] \ [-π / 3, π / 3]`, the planar rotation satisfies the strict
inequality `unitBallLowerEstimate (planarUnitBallRotation α) <
unitBallMaxDisplacement (planarUnitBallRotation α)`. -/
theorem unitBallLowerEstimate_lt_unitBallMaxDisplacement_planarUnitBallRotation {α : ℝ}
    (hα : α ∈ Set.Icc (-Real.pi) Real.pi \ Set.Icc (-Real.pi / 3) (Real.pi / 3)) :
    unitBallLowerEstimate (planarUnitBallRotation α) <
      unitBallMaxDisplacement (planarUnitBallRotation α) := by
  rcases hα with ⟨⟨hlo, hhi⟩, hnot⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_le : |α| ≤ Real.pi := abs_le.mpr ⟨hlo, hhi⟩
  have habs_gt : Real.pi / 3 < |α| := by
    by_contra hle
    push Not at hle
    have hbounds := abs_le.mp hle
    exact hnot ⟨by linarith, by linarith⟩
  rw [unitBallLowerEstimate_planarUnitBallRotation,
    unitBallMaxDisplacement_planarUnitBallRotation, abs_sin_half_eq_sin_abs_half habs_le]
  have hlt_sin : Real.sin (Real.pi / 6) < Real.sin (|α| / 2) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.sin_pi_div_six] at hlt_sin
  linarith

/-- For every angle `α ∈ (-π / 3, π / 3)`, the planar rotation satisfies the strict reverse
inequality `unitBallMaxDisplacement (planarUnitBallRotation α) <
unitBallLowerEstimate (planarUnitBallRotation α)`. -/
theorem unitBallMaxDisplacement_lt_unitBallLowerEstimate_planarUnitBallRotation {α : ℝ}
    (hα : α ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) :
    unitBallMaxDisplacement (planarUnitBallRotation α) <
      unitBallLowerEstimate (planarUnitBallRotation α) := by
  rcases hα with ⟨hlo, hhi⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_lt : |α| < Real.pi / 3 := abs_lt.mpr ⟨by linarith, hhi⟩
  have habs_le : |α| ≤ Real.pi := by linarith
  rw [unitBallMaxDisplacement_planarUnitBallRotation,
    unitBallLowerEstimate_planarUnitBallRotation, abs_sin_half_eq_sin_abs_half habs_le]
  have hlt_sin : Real.sin (|α| / 2) < Real.sin (Real.pi / 6) :=
    Real.strictMonoOn_sin ⟨by linarith [abs_nonneg α], by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.sin_pi_div_six] at hlt_sin
  linarith

end IdentityAndRotationRemarks

section ApproximateEigenvalues

/-- For any nonvanishing continuous map `f` on the closed Euclidean unit ball `B̄(0, 1) ⊆ ℝⁿ` and
any positive scalar `μ > 0`, `μ + inf ‖f x‖ ≤ sup ‖f x - μ • x‖`. -/
theorem add_sInf_le_sSup_norm_sub_smul {n : ℕ}
    (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    μ + sInf (Set.range fun x ↦ ‖f x‖) ≤
      sSup (Set.range fun x ↦ ‖f x - μ • (x : EuclideanSpace ℝ (Fin n))‖) := by
  let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ μ⁻¹ • f x
  have hg_cont : Continuous g := (continuous_const_smul μ⁻¹).comp hf
  have hg_ne : ∀ x, g x ≠ 0 := fun x ↦ smul_ne_zero (inv_ne_zero hμ.ne') (h0 x)
  have hmain := unitBallLowerEstimate_le_unitBallMaxDisplacement g hg_cont hg_ne
  obtain ⟨xₘ, hxₘ⟩ := exists_eq_unitBallMaxDisplacement_of_continuous hg_cont
  have hcomp : IsCompact (Set.univ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isCompact_iff_isCompact_univ.mp (isCompact_closedBall 0 1)
  have hcont_sub : Continuous (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖f x - μ • (x : EuclideanSpace ℝ (Fin n))‖) :=
    continuous_norm.comp
      (continuous_sub.comp (hf.prodMk ((continuous_const_smul μ).comp continuous_subtype_val)))
  have hbdd_sup : BddAbove (Set.range fun x ↦ ‖f x - μ • (x : EuclideanSpace ℝ (Fin n))‖) := by
    simpa [Set.image_univ] using (hcomp.image hcont_sub).bddAbove
  have hsup_ge : ‖f xₘ - μ • (xₘ : EuclideanSpace ℝ (Fin n))‖ ≤
      sSup (Set.range fun x ↦ ‖f x - μ • (x : EuclideanSpace ℝ (Fin n))‖) :=
    le_csSup hbdd_sup ⟨xₘ, rfl⟩
  have hg_sub : ‖g xₘ - (xₘ : EuclideanSpace ℝ (Fin n))‖ =
      μ⁻¹ * ‖f xₘ - μ • (xₘ : EuclideanSpace ℝ (Fin n))‖ := by
    have hfactor : g xₘ - (xₘ : EuclideanSpace ℝ (Fin n)) =
        μ⁻¹ • (f xₘ - μ • (xₘ : EuclideanSpace ℝ (Fin n))) := by
      simp [g, smul_sub, inv_smul_smul₀ hμ.ne']
    rw [hfactor, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  have hinf_le : μ⁻¹ * sInf (Set.range fun x ↦ ‖f x‖) ≤ sInf (Set.range fun x ↦ ‖g x‖) := by
    have hne_g : (Set.range fun x ↦ ‖g x‖).Nonempty :=
      ⟨‖g ⟨0, Metric.mem_closedBall_self zero_le_one⟩‖,
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
    refine le_csInf hne_g ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    have hgx : ‖g x‖ = μ⁻¹ * ‖f x‖ := by
      simp [g, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    rw [hgx]
    gcongr
    exact csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨x, rfl⟩
  rw [unitBallLowerEstimate_def, ← hxₘ, hg_sub] at hmain
  have hcomb : 1 + μ⁻¹ * sInf (Set.range fun x ↦ ‖f x‖) ≤
      μ⁻¹ * sSup (Set.range fun x ↦ ‖f x - μ • (x : EuclideanSpace ℝ (Fin n))‖) :=
    calc
      1 + μ⁻¹ * sInf (Set.range fun x ↦ ‖f x‖)
        ≤ 1 + sInf (Set.range fun x ↦ ‖g x‖) := add_le_add_right hinf_le 1
      _ ≤ μ⁻¹ * ‖f xₘ - μ • (xₘ : EuclideanSpace ℝ (Fin n))‖ := hmain
      _ ≤ μ⁻¹ * sSup (Set.range fun x ↦ ‖f x - μ • (x : EuclideanSpace ℝ (Fin n))‖) :=
        mul_le_mul_of_nonneg_left hsup_ge (inv_nonneg.mpr hμ.le)
  have hmul := mul_le_mul_of_nonneg_left hcomb hμ.le
  rwa [mul_add, mul_one, mul_inv_cancel_left₀ hμ.ne', mul_inv_cancel_left₀ hμ.ne'] at hmul

/-- There exists no nonvanishing continuous map `f` on `B̄(0, 1) ⊆ ℝⁿ` and scalar `μ > 0`
satisfying `‖f x - μ • x‖ ≤ μ` for all `x ∈ B̄(0, 1)`. -/
theorem not_exists_nonvanishing_norm_sub_smul_le (n : ℕ) :
    ¬ ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n),
      Continuous f ∧ (∀ x, f x ≠ 0) ∧
        ∃ μ > 0, ∀ x, ‖f x - μ • (x : EuclideanSpace ℝ (Fin n))‖ ≤ μ := by
  rintro ⟨f, hf, h0, μ, hμ, hbound⟩
  have hlow := add_sInf_le_sSup_norm_sub_smul f hf h0 hμ
  have hpos := sInf_norm_pos_of_continuous_of_ne_zero hf h0
  have hne_range :
      (Set.range fun x ↦ ‖f x - μ • (x : EuclideanSpace ℝ (Fin n))‖).Nonempty :=
    ⟨_, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
  have hsup_le : sSup (Set.range fun x ↦ ‖f x - μ • (x : EuclideanSpace ℝ (Fin n))‖) ≤ μ :=
    csSup_le hne_range (by rintro _ ⟨x, rfl⟩; exact hbound x)
  linarith

/-- The nonvanishing quadratic map `x ↦ x² + 1` on the closed unit ball `[-1, 1]` of
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def quadPlusOneUnitBall
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(x.1 0) ^ 2 + 1]

/-- Explicit coordinate-vector formula for `EuclideanSpace.quadPlusOneUnitBall`. -/
theorem quadPlusOneUnitBall_def
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    quadPlusOneUnitBall x = WithLp.toLp 2 ![(x.1 0) ^ 2 + 1] :=
  rfl

/-- Coordinate evaluation of `EuclideanSpace.quadPlusOneUnitBall`. -/
@[simp, grind =]
theorem quadPlusOneUnitBall_apply_zero
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    quadPlusOneUnitBall x 0 = (x.1 0) ^ 2 + 1 :=
  rfl

/-- Continuity of `EuclideanSpace.quadPlusOneUnitBall`. -/
@[fun_prop]
theorem continuous_quadPlusOneUnitBall : Continuous quadPlusOneUnitBall := by
  have h0 : Continuous (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ x.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  simp only [Fin.isValue]
  exact continuous_add.comp (((continuous_pow 2).comp h0).prodMk continuous_const)

/-- `EuclideanSpace.quadPlusOneUnitBall` is nonvanishing at every point of the closed unit ball. -/
theorem quadPlusOneUnitBall_ne_zero
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    quadPlusOneUnitBall x ≠ 0 := by
  intro h0
  have hval : quadPlusOneUnitBall x 0 = 0 := by rw [h0]; simp
  rw [quadPlusOneUnitBall_apply_zero] at hval
  nlinarith [sq_nonneg (x.1 0)]

private lemma norm_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- The minimum norm of `EuclideanSpace.quadPlusOneUnitBall` on `[-1, 1]` equals `1`. -/
@[simp]
theorem sInf_norm_quadPlusOneUnitBall :
    sInf (Set.range fun x ↦ ‖quadPlusOneUnitBall x‖) = 1 := by
  let x₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  refine le_antisymm ?_ ?_
  · have hle : sInf (Set.range fun x ↦ ‖quadPlusOneUnitBall x‖) ≤ ‖quadPlusOneUnitBall x₀‖ :=
      csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨x₀, rfl⟩
    have hx₀_norm : ‖quadPlusOneUnitBall x₀‖ = 1 := by
      rw [norm_fin_one]
      simp [x₀]
    exact hle.trans_eq hx₀_norm
  · have hne : (Set.range fun x ↦ ‖quadPlusOneUnitBall x‖).Nonempty := ⟨_, x₀, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [norm_fin_one, quadPlusOneUnitBall_apply_zero, abs_of_pos (by positivity)]
    nlinarith [sq_nonneg (x.1 0)]

/-- At `x = -e₀` (`-1`), `‖quadPlusOneUnitBall x - μ • x‖ = 2 + μ` for every `μ > 0`. -/
theorem norm_quadPlusOneUnitBall_sub_smul_neg_single {μ : ℝ} (hμ : 0 < μ) :
    ‖quadPlusOneUnitBall ⟨-EuclideanSpace.single 0 1, by simp⟩ -
      μ • (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 2 + μ := by
  rw [norm_fin_one]
  have hval :
      (quadPlusOneUnitBall ⟨-EuclideanSpace.single 0 1, by simp⟩ -
        μ • (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 = 2 + μ := by
    simp
    ring
  rw [hval, abs_of_pos (by linarith)]

/-- For every `μ > 0`, `sSup (Set.range fun x ↦ ‖quadPlusOneUnitBall x - μ • x‖) = 2 + μ`. -/
theorem sSup_norm_quadPlusOneUnitBall_sub_smul {μ : ℝ} (hμ : 0 < μ) :
    sSup (Set.range fun x ↦
      ‖quadPlusOneUnitBall x - μ • (x : EuclideanSpace ℝ (Fin 1))‖) = 2 + μ := by
  let x_neg : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hne : (Set.range fun x ↦
      ‖quadPlusOneUnitBall x - μ • (x : EuclideanSpace ℝ (Fin 1))‖).Nonempty :=
    ⟨_, x_neg, rfl⟩
  have hbound : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ‖quadPlusOneUnitBall x - μ • (x : EuclideanSpace ℝ (Fin 1))‖ ≤ 2 + μ := by
    intro x
    have hx_abs : |x.1 0| ≤ 1 := by
      rw [← norm_fin_one]
      exact mem_closedBall_zero_iff.mp x.2
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx_abs
    have hsq_le : (x.1 0) ^ 2 ≤ 1 := by nlinarith
    rw [norm_fin_one]
    have hcoord : (quadPlusOneUnitBall x - μ • (x : EuclideanSpace ℝ (Fin 1))) 0 =
        (x.1 0) ^ 2 + 1 - μ * x.1 0 := by
      simp
    rw [hcoord]
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (x.1 0)]
    · nlinarith
  refine le_antisymm (csSup_le hne (by rintro _ ⟨x, rfl⟩; exact hbound x)) ?_
  have hbdd : BddAbove (Set.range fun x ↦
      ‖quadPlusOneUnitBall x - μ • (x : EuclideanSpace ℝ (Fin 1))‖) :=
    ⟨2 + μ, by rintro _ ⟨x, rfl⟩; exact hbound x⟩
  calc
    2 + μ = ‖quadPlusOneUnitBall x_neg - μ • (x_neg : EuclideanSpace ℝ (Fin 1))‖ :=
      (norm_quadPlusOneUnitBall_sub_smul_neg_single hμ).symm
    _ ≤ sSup (Set.range fun x ↦ ‖quadPlusOneUnitBall x - μ • (x : EuclideanSpace ℝ (Fin 1))‖) :=
      le_csSup hbdd ⟨x_neg, rfl⟩

/-- For the quadratic witness `f(x) = x² + 1` on `[-1, 1]` and every `μ > 0`, the lower bound
`μ + inf ‖f x‖ ≤ sup ‖f x - μ • x‖` holds as a strict inequality (`μ + 1 < 2 + μ`). -/
theorem add_sInf_lt_sSup_norm_quadPlusOneUnitBall_sub_smul {μ : ℝ} (hμ : 0 < μ) :
    μ + sInf (Set.range fun x ↦ ‖quadPlusOneUnitBall x‖) <
      sSup (Set.range fun x ↦
        ‖quadPlusOneUnitBall x - μ • (x : EuclideanSpace ℝ (Fin 1))‖) := by
  rw [sInf_norm_quadPlusOneUnitBall, sSup_norm_quadPlusOneUnitBall_sub_smul hμ]
  linarith

end ApproximateEigenvalues

end EuclideanSpace

end Papers.arxiv_2502_00746
