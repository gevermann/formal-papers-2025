module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski, Simeon Reich, Rafał
   Zalas, "Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond
   Two", arXiv:2502.06642, https://arxiv.org/abs/2502.06642v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2502_06642.AlgorithmConvergence

/-!
# Numerical Example and Joint Non-Vacuity Witnesses

This module formalizes the Section 4.1 numerical example of Cegielski, Reich, and Zalas on two
lines in
$\mathbb{R}^2$ intersecting at the origin with angle $\pi / 6$, together with joint intended-domain
non-vacuity witnesses for Theorems `thm:main` and `thm:main2` in the beyond-two regime
$\lambda = 3 > 2, \mu = 1$.

## Main declarations

- `exampleLineVecA`, `exampleLineVecB`, `exampleLineA`, `exampleLineB` (with `_def` lemmas)
- `numExp_geometry`: exact norms, $\pi/6$ inner product, closedness/convexity, intersection `{0}`,
  and global `5`-linear regularity of `{exampleLineA, exampleLineB}`
- `numExp_MAP`: exact trajectory and Q-linear convergence of alternating projections
- `numExp_DR`: exact contraction factor $\sqrt{3}/2$, global linear regularity modulus `1/2`, and
  linear convergence of Douglas–Rachford
- `numExp_NEW_eq`, `numExp_NEW_prose`: first-step comparison and Q-linear convergence via
  `cor_main4_iii_of_two_le_max` for both the displayed iteration (`λ = 3, μ = 1`) and the prose
  parameters (`λ = 1, μ = 3`)
- `thm_main_nonvacuity`, `thm_main2_nonvacuity`: simultaneous satisfiability of all hypotheses of
  `thm_main_i`/`ii`/`iii_of_two_le_max` and `thm_main2_i`/`ii`/`iii_of_two_le_max` with a genuine
  non-quasi-nonexpansive $3$-relaxed cutter (`‖T x₀‖ = 2 > 1 = ‖x₀‖`) and distinct fixed-point sets

## Source correspondence

Anchored to `CRZ20250206.tex` (`arXiv:2502.06642v1`), Section 4.1:
- `\label{numExp:MAP}`: `numExp_MAP`
- `\label{numExp:DR}`: `numExp_DR`
- `\label{numExp:NEW}`: `numExp_NEW_eq`, `numExp_NEW_prose`

## Formalization Notes

- In `\label{numExp:NEW}`, the prose writes `λ = 1, μ = 3`, whereas the displayed equation writes
  `P_B (P_A)_3` (`λ = 3, μ = 1`). Both give `ν = 4` and Q-linear convergence to `0`, though their
  first iterates from `(1, 0)` differ (`(15/16, √3/16)` vs `(13/16, 3√3/16)`), verified in
  `numExp_NEW_eq` and `numExp_NEW_prose`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2502_06642

/-! ### Two Lines at Angle `π / 6` in `ℝ²` -/

section GeometrySetup

/-- Unit direction vector `(1, 0)` spanning the first line `exampleLineA` in `ℝ²`. -/
noncomputable def exampleLineVecA : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), 0]

/-- Definitional equality for `exampleLineVecA`. -/
theorem exampleLineVecA_def :
    exampleLineVecA = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl

/-- Unit direction vector `(√3 / 2, 1 / 2)` at angle `π / 6` spanning the second line
`exampleLineB` in `ℝ²`. -/
noncomputable def exampleLineVecB : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt 3 / 2, (1 / 2 : ℝ)]

/-- Definitional equality for `exampleLineVecB`. -/
theorem exampleLineVecB_def :
    exampleLineVecB = WithLp.toLp 2 ![Real.sqrt 3 / 2, (1 / 2 : ℝ)] := rfl

/-- First line `A = span {(1, 0)}` in `ℝ²`. -/
noncomputable def exampleLineA : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Submodule.span ℝ {exampleLineVecA} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional equality for `exampleLineA`. -/
theorem exampleLineA_def :
    exampleLineA = (Submodule.span ℝ {exampleLineVecA} : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- Second line `B = span {(√3 / 2, 1 / 2)}` in `ℝ²`. -/
noncomputable def exampleLineB : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Submodule.span ℝ {exampleLineVecB} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional equality for `exampleLineB`. -/
theorem exampleLineB_def :
    exampleLineB = (Submodule.span ℝ {exampleLineVecB} : Set (EuclideanSpace ℝ (Fin 2))) := rfl

private lemma exampleLineVecA_coord :
    exampleLineVecA 0 = 1 ∧ exampleLineVecA 1 = 0 := ⟨rfl, rfl⟩

private lemma exampleLineVecB_coord :
    exampleLineVecB 0 = Real.sqrt 3 / 2 ∧ exampleLineVecB 1 = 1 / 2 := ⟨rfl, rfl⟩

private lemma norm_exampleLineVecA : ‖exampleLineVecA‖ = 1 := by
  have hsq : ‖exampleLineVecA‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [exampleLineVecA]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg exampleLineVecA])

private lemma norm_exampleLineVecB : ‖exampleLineVecB‖ = 1 := by
  have hsq : ‖exampleLineVecB‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [exampleLineVecB, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg exampleLineVecB])

private lemma inner_exampleLineVecA_B :
    ⟪exampleLineVecA, exampleLineVecB⟫_ℝ = Real.sqrt 3 / 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [exampleLineVecA, exampleLineVecB, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma metricProj_span_unit {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj (Submodule.span ℝ {u} : Set (EuclideanSpace ℝ (Fin 2))) x =
      ⟪x, u⟫_ℝ • u := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u}
  have hne : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, L.zero_mem⟩
  have hcl : IsClosed (L : Set (EuclideanSpace ℝ (Fin 2))) := L.isClosed_of_finiteDimensional
  have hcv : Convex ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) := L.convex
  refine ((Optimization.eq_metricProj_iff hne hcl hcv).mpr ⟨?_, fun y hy ↦ ?_⟩).symm
  · exact Submodule.mem_span_singleton.mpr ⟨⟪x, u⟫_ℝ, rfl⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hdiff : c • u - ⟪x, u⟫_ℝ • u = (c - ⟪x, u⟫_ℝ) • u := (sub_smul c _ u).symm
    rw [hdiff, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self, mul_zero]

private lemma metricProj_exampleLineA_apply (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj exampleLineA x =
      WithLp.toLp 2 ![x 0, (0 : ℝ)] := by
  rw [exampleLineA_def, metricProj_span_unit norm_exampleLineVecA]
  have hdot : ⟪x, exampleLineVecA⟫_ℝ = x 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [exampleLineVecA]
  rw [hdot]
  ext i; fin_cases i <;> simp [exampleLineVecA]

private lemma metricProj_exampleLineB_apply (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj exampleLineB x =
      (Real.sqrt 3 / 2 * x 0 + 1 / 2 * x 1) • exampleLineVecB := by
  rw [exampleLineB_def, metricProj_span_unit norm_exampleLineVecB]
  have hdot : ⟪x, exampleLineVecB⟫_ℝ = Real.sqrt 3 / 2 * x 0 + 1 / 2 * x 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [exampleLineVecB, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
  rw [hdot]

private lemma exampleLines_basic :
    IsClosed exampleLineA ∧ Convex ℝ exampleLineA ∧ IsClosed exampleLineB ∧
      Convex ℝ exampleLineB ∧ exampleLineA ∩ exampleLineB = {(0 : EuclideanSpace ℝ (Fin 2))} := by
  let LA := Submodule.span ℝ {exampleLineVecA}
  let LB := Submodule.span ℝ {exampleLineVecB}
  have hAc : IsClosed exampleLineA := LA.isClosed_of_finiteDimensional
  have hBc : IsClosed exampleLineB := LB.isClosed_of_finiteDimensional
  have hAv : Convex ℝ exampleLineA := LA.convex
  have hBv : Convex ℝ exampleLineB := LB.convex
  have hinter : exampleLineA ∩ exampleLineB = {(0 : EuclideanSpace ℝ (Fin 2))} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, exampleLineA_def, exampleLineB_def]
    change v ∈ LA ∧ v ∈ LB ↔ v = 0
    rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      have h1 : (t • exampleLineVecB) 1 = (s • exampleLineVecA) 1 := by rw [ht]
      simp only [PiLp.smul_apply, smul_eq_mul, exampleLineVecA_coord.2,
        exampleLineVecB_coord.2, mul_zero] at h1
      have ht0 : t = 0 := by linarith
      rw [← ht, ht0, zero_smul]
    · rintro rfl; exact ⟨⟨0, zero_smul _ _⟩, ⟨0, zero_smul _ _⟩⟩
  exact ⟨hAc, hAv, hBc, hBv, hinter⟩

private lemma infDist_exampleLineA (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x exampleLineA = |x 1| := by
  obtain ⟨hAc, hAv, -, -, hinter⟩ := exampleLines_basic
  have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ exampleLineA ∩ exampleLineB := by
    rw [hinter]; exact Set.mem_singleton 0
  have hAne : exampleLineA.Nonempty := ⟨0, hz0.1⟩
  rw [← norm_sub_metricProj_eq_infDist hAne hAc hAv x, metricProj_exampleLineA_apply]
  have hsq : ‖x - WithLp.toLp 2 ![x 0, (0 : ℝ)]‖ ^ 2 = (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

private lemma infDist_exampleLineB (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist x exampleLineB = |-(1 / 2 : ℝ) * x 0 + Real.sqrt 3 / 2 * x 1| := by
  obtain ⟨-, -, hBc, hBv, hinter⟩ := exampleLines_basic
  have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ exampleLineA ∩ exampleLineB := by
    rw [hinter]; exact Set.mem_singleton 0
  have hBne : exampleLineB.Nonempty := ⟨0, hz0.2⟩
  rw [← norm_sub_metricProj_eq_infDist hBne hBc hBv x, metricProj_exampleLineB_apply]
  set c := Real.sqrt 3 / 2 * x 0 + 1 / 2 * x 1
  have h0 : (x - c • exampleLineVecB) 0 =
      (1 / 4 : ℝ) * x 0 - (Real.sqrt 3 / 4) * x 1 := by
    simp only [c, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, exampleLineVecB_coord.1]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    ring_nf; rw [show Real.sqrt 3 ^ 2 = 3 by rw [sq, hsq3]]; ring
  have h1 : (x - c • exampleLineVecB) 1 =
      -(Real.sqrt 3 / 4) * x 0 + (3 / 4 : ℝ) * x 1 := by
    simp only [c, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, exampleLineVecB_coord.2]
    ring
  have hsq : ‖x - c • exampleLineVecB‖ ^ 2 =
      (-(1 / 2 : ℝ) * x 0 + Real.sqrt 3 / 2 * x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, h0, h1]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq3]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- Geometric summary for the lines `exampleLineA` and `exampleLineB`: unit direction vectors at
angle `π / 6`, closedness and convexity, trivial intersection `{0}`, and global `5`-linear
regularity. -/
theorem numExp_geometry :
    ‖exampleLineVecA‖ = 1 ∧ ‖exampleLineVecB‖ = 1 ∧
      ⟪exampleLineVecA, exampleLineVecB⟫_ℝ = Real.cos (Real.pi / 6) ∧
      ⟪exampleLineVecA, exampleLineVecB⟫_ℝ = Real.sqrt 3 / 2 ∧
      IsClosed exampleLineA ∧ Convex ℝ exampleLineA ∧
      IsClosed exampleLineB ∧ Convex ℝ exampleLineB ∧
      exampleLineA ∩ exampleLineB = {(0 : EuclideanSpace ℝ (Fin 2))} ∧
      IsLinearlyRegularSetPair 5 exampleLineA exampleLineB := by
  obtain ⟨hAc, hAv, hBc, hBv, hinter⟩ := exampleLines_basic
  refine ⟨norm_exampleLineVecA, norm_exampleLineVecB, ?_, inner_exampleLineVecA_B,
    hAc, hAv, hBc, hBv, hinter, ?_⟩
  · rw [inner_exampleLineVecA_B, Real.cos_pi_div_six]
  · rw [isLinearlyRegularSetPair_iff]
    refine ⟨hAc, hAv, hBc, hBv, ⟨0, by rw [hinter]; rfl⟩, by norm_num, fun x ↦ ?_⟩
    rw [hinter, Metric.infDist_singleton, dist_zero_right]
    set M := max (Metric.infDist x exampleLineA) (Metric.infDist x exampleLineB)
    have hA_le : |x 1| ≤ M := by rw [← infDist_exampleLineA x]; exact le_max_left _ _
    have hB_le : |-(1 / 2 : ℝ) * x 0 + Real.sqrt 3 / 2 * x 1| ≤ M := by
      rw [← infDist_exampleLineB x]; exact le_max_right _ _
    have hx0_id : x 0 =
        -2 * (-(1 / 2 : ℝ) * x 0 + Real.sqrt 3 / 2 * x 1) + Real.sqrt 3 * x 1 := by ring
    have hx0_le : |x 0| ≤ (2 + Real.sqrt 3) * M := calc
      |x 0| = |-2 * (-(1 / 2 : ℝ) * x 0 + Real.sqrt 3 / 2 * x 1) + Real.sqrt 3 * x 1| := by
          rw [← hx0_id]
      _ ≤ |-2 * (-(1 / 2 : ℝ) * x 0 + Real.sqrt 3 / 2 * x 1)| + |Real.sqrt 3 * x 1| :=
          abs_add_le _ _
      _ = 2 * |-(1 / 2 : ℝ) * x 0 + Real.sqrt 3 / 2 * x 1| + Real.sqrt 3 * |x 1| := by
          rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
            abs_of_nonneg (Real.sqrt_nonneg 3)]; norm_num
      _ ≤ 2 * M + Real.sqrt 3 * M := by gcongr
      _ = (2 + Real.sqrt 3) * M := by ring
    have hnorm_le : ‖x‖ ≤ |x 0| + |x 1| := by
      have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
      exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq
    have hsqrt3_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
    have hM0 : 0 ≤ M := le_max_of_le_left Metric.infDist_nonneg
    calc ‖x‖ ≤ |x 0| + |x 1| := hnorm_le
      _ ≤ (2 + Real.sqrt 3) * M + M := add_le_add hx0_le hA_le
      _ = (3 + Real.sqrt 3) * M := by ring
      _ ≤ 5 * M := mul_le_mul_of_nonneg_right (by linarith) hM0

end GeometrySetup

/-! ### Planar Line Numerical Examples -/

section NumericalExamples

/-- Starting from `x₀ = (1, 0)`, the alternating projection sequence `x^{k+1} = P_B(P_A(x^k))` on
`exampleLineA` and `exampleLineB` satisfies `x^{k+1} = ((3/4)^k * √3/2) • exampleLineVecB`, has
contraction factor `3/4` at every step `k ≥ 1`, and converges Q-linearly to `0`. -/
theorem numExp_MAP :
    let x := refProdSeq (Optimization.metricProj exampleLineA)
      (Optimization.metricProj exampleLineB) (fun _ ↦ 1) exampleLineVecA
    (x = relaxedProdSeq 1 1
      (krasnoselskiiAvg 1 (Optimization.metricProj exampleLineA))
      (krasnoselskiiAvg 1 (Optimization.metricProj exampleLineB))
      (fun _ ↦ 4 / 3) exampleLineVecA) ∧
    (∀ k : ℕ, x (k + 1) = ((3 / 4 : ℝ) ^ k * (Real.sqrt 3 / 2)) • exampleLineVecB) ∧
    ‖x 1‖ = Real.sqrt 3 / 2 ∧
    (∀ k : ℕ, ‖x (k + 2)‖ = (3 / 4 : ℝ) * ‖x (k + 1)‖) ∧
    Tendsto x atTop (𝓝 0) ∧
    (∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, ‖x (k + 1) - 0‖ ≤ q * ‖x k - 0‖) := by
  intro x
  have hnu : prodRelaxParam 1 1 = 4 / 3 := by rw [prodRelaxParam_apply]; norm_num
  have hseq_eq : x = relaxedProdSeq 1 1
      (krasnoselskiiAvg 1 (Optimization.metricProj exampleLineA))
      (krasnoselskiiAvg 1 (Optimization.metricProj exampleLineB))
      (fun _ ↦ 4 / 3) exampleLineVecA := by
    funext k; induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [x] at ih ⊢
        simp only [refProdSeq_succ, relaxedProdSeq_succ, ih, hnu,
          div_self (by norm_num : (4 / 3 : ℝ) ≠ 0), one_smul, krasnoselskiiAvg_one]
  have hstep1 : Optimization.metricProj exampleLineB
      (Optimization.metricProj exampleLineA exampleLineVecA) =
      (Real.sqrt 3 / 2) • exampleLineVecB := by
    have hPA : Optimization.metricProj exampleLineA exampleLineVecA = exampleLineVecA := by
      rw [metricProj_exampleLineA_apply]; rfl
    rw [hPA, metricProj_exampleLineB_apply]
    simp only [exampleLineVecA_coord.1, exampleLineVecA_coord.2, mul_one, mul_zero, add_zero]
  have hstep_smul (c : ℝ) : Optimization.metricProj exampleLineB
      (Optimization.metricProj exampleLineA (c • exampleLineVecB)) =
      (c * (3 / 4 : ℝ)) • exampleLineVecB := by
    have hPA : Optimization.metricProj exampleLineA (c • exampleLineVecB) =
        (c * (Real.sqrt 3 / 2)) • exampleLineVecA := by
      rw [metricProj_exampleLineA_apply]
      ext i; fin_cases i <;> simp [exampleLineVecA, exampleLineVecB]
    rw [hPA, metricProj_exampleLineB_apply]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    congr 1
    simp only [PiLp.smul_apply, smul_eq_mul, exampleLineVecA_coord.1, exampleLineVecA_coord.2,
      mul_one, mul_zero, add_zero]
    ring_nf; rw [show Real.sqrt 3 ^ 2 = 3 by rw [sq, hsq3]]; ring
  have hformula (k : ℕ) :
      x (k + 1) = ((3 / 4 : ℝ) ^ k * (Real.sqrt 3 / 2)) • exampleLineVecB := by
    induction k with
    | zero =>
        dsimp only [x]
        rw [refProdSeq_succ, refProdSeq_zero, pow_zero, one_mul, one_smul, add_sub_cancel, hstep1]
    | succ k ih =>
        have hrec : x (k + 2) = Optimization.metricProj exampleLineB
            (Optimization.metricProj exampleLineA (x (k + 1))) := by
          dsimp only [x]; rw [refProdSeq_succ, one_smul, add_sub_cancel]
        rw [hrec, ih, hstep_smul, pow_succ]
        congr 1; ring
  have hx1 : ‖x 1‖ = Real.sqrt 3 / 2 := by
    rw [hformula 0, pow_zero, one_mul, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_exampleLineVecB, mul_one]
  have hratio (k : ℕ) : ‖x (k + 2)‖ = (3 / 4 : ℝ) * ‖x (k + 1)‖ := by
    rw [hformula (k + 1), hformula k, norm_smul, norm_smul, norm_exampleLineVecB, mul_one, mul_one,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
    ring
  obtain ⟨hnormA, -, -, -, hAc, hAv, hBc, hBv, hinter, hpair⟩ := numExp_geometry
  have hz : (0 : EuclideanSpace ℝ (Fin 2)) ∈ exampleLineA ∩ exampleLineB := by
    rw [hinter]; exact Set.mem_singleton 0
  have hr : 0 < ‖exampleLineVecA - 0‖ := by
    rw [sub_zero, norm_exampleLineVecA]; exact zero_lt_one
  have hvA_not : exampleLineVecA ∉ exampleLineA ∩ exampleLineB := by
    rw [hinter, Set.mem_singleton_iff]
    intro h0; rw [h0, norm_zero] at hnormA; norm_num at hnormA
  have hα : ∀ k : ℕ, (4 / 3 : ℝ) ∈ Set.Icc (2 / 3 : ℝ) (2 - 2 / 3) := fun _ ↦
    ⟨by norm_num, by norm_num⟩
  obtain ⟨xStar, hxStar, hlim, -, hrate, hq⟩ :=
    cor_main4_iii_uncond (A := exampleLineA) (B := exampleLineB) zero_lt_one zero_lt_one
      (by norm_num) hz (by norm_num) hα hr (hpair.isLinearlyRegularSetPairOver
        ⟨0, Metric.mem_closedBall_self hr.le⟩)
      ⟨exampleLineVecA, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]), hvA_not⟩
  have hxStar0 : xStar = 0 := by rw [hinter, Set.mem_singleton_iff] at hxStar; exact hxStar
  rw [hxStar0, ← hseq_eq] at hlim hq
  refine ⟨hseq_eq, hformula, hx1, hratio, hlim,
    _, ⟨Real.sqrt_nonneg _, hrate⟩, hq⟩

/-- The Douglas–Rachford operator `V = krasnoselskiiAvg (1/2) ((P_B)_2 ∘ (P_A)_2)` on
`exampleLineA` and `exampleLineB` contracts every vector in `ℝ²` by the exact factor `√3 / 2`, is
globally `(1 / 2)`-linearly regular with fixed-point set `{0}`, and generates iterates satisfying
`‖x k‖ = (√3 / 2) ^ k`. -/
theorem numExp_DR :
    let T := krasnoselskiiAvg 2 (Optimization.metricProj exampleLineA)
    let U := krasnoselskiiAvg 2 (Optimization.metricProj exampleLineB)
    let V := krasnoselskiiAvg (1 / 2 : ℝ) (U ∘ T)
    let x := refProdSeq T U (fun _ ↦ 1 / 2) exampleLineVecA
    (∀ y : EuclideanSpace ℝ (Fin 2), V y = WithLp.toLp 2
      ![3 / 4 * y 0 - Real.sqrt 3 / 4 * y 1, Real.sqrt 3 / 4 * y 0 + 3 / 4 * y 1]) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2), ‖V y‖ = (Real.sqrt 3 / 2) * ‖y‖) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2), ‖V y - y‖ = (1 / 2 : ℝ) * ‖y‖) ∧
    Function.fixedPoints V = {(0 : EuclideanSpace ℝ (Fin 2))} ∧
    IsLinearlyRegular (1 / 2 : ℝ) V ∧
    (∀ k : ℕ, ‖x k‖ = (Real.sqrt 3 / 2) ^ k) ∧
    Tendsto x atTop (𝓝 0) := by
  intro T U V x
  have hT (y : EuclideanSpace ℝ (Fin 2)) : T y = WithLp.toLp 2 ![y 0, -y 1] := by
    dsimp only [T]
    rw [krasnoselskiiAvg_apply, metricProj_exampleLineA_apply]
    ext i; fin_cases i <;> simp <;> ring
  have hV (y : EuclideanSpace ℝ (Fin 2)) : V y = WithLp.toLp 2
      ![3 / 4 * y 0 - Real.sqrt 3 / 4 * y 1, Real.sqrt 3 / 4 * y 0 + 3 / 4 * y 1] := by
    dsimp only [V, U]
    rw [krasnoselskiiAvg_apply, Function.comp_apply, hT y, krasnoselskiiAvg_apply,
      metricProj_exampleLineB_apply]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i
    · simp [exampleLineVecB]
      ring_nf; rw [hsq3]; ring
    · simp [exampleLineVecB]
      ring
  have hV_norm (y : EuclideanSpace ℝ (Fin 2)) : ‖V y‖ = (Real.sqrt 3 / 2) * ‖y‖ := by
    have hsq : ‖V y‖ ^ 2 = ((Real.sqrt 3 / 2) * ‖y‖) ^ 2 := by
      rw [hV y, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, div_pow, Real.sq_sqrt (by norm_num)]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hV_disp (y : EuclideanSpace ℝ (Fin 2)) : ‖V y - y‖ = (1 / 2 : ℝ) * ‖y‖ := by
    have hsq : ‖V y - y‖ ^ 2 = ((1 / 2 : ℝ) * ‖y‖) ^ 2 := by
      rw [hV y, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hfix : Function.fixedPoints V = {(0 : EuclideanSpace ℝ (Fin 2))} := by
    ext y
    rw [Function.mem_fixedPoints_iff, Set.mem_singleton_iff, ← sub_eq_zero, ← norm_eq_zero,
      hV_disp y]
    simp
  have hlin : IsLinearlyRegular (1 / 2 : ℝ) V := by
    rw [isLinearlyRegular_iff, hfix]
    refine ⟨⟨0, rfl⟩, by norm_num, fun y ↦ ?_⟩
    rw [Metric.infDist_singleton, dist_zero_right, hV_disp y]
  have hx_norm (k : ℕ) : ‖x k‖ = (Real.sqrt 3 / 2) ^ k := by
    induction k with
    | zero => exact norm_exampleLineVecA
    | succ k ih =>
        have hstep : x (k + 1) = V (x k) := by
          dsimp only [x, V]
          rw [refProdSeq_succ, krasnoselskiiAvg_eq_add_smul_sub, Function.comp_apply]
        rw [hstep, hV_norm, ih, pow_succ']
  have hq_lt : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
    linarith
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hx_norm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt
  exact ⟨hV, hV_norm, hV_disp, hfix, hlin, hx_norm, hx_lim⟩

private lemma numExp_NEW_common_conv {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hprod : lam * mu < 4) (hmax : 2 ≤ max lam mu) (hnu : prodRelaxParam lam mu = 4) :
    let T := krasnoselskiiAvg lam (Optimization.metricProj exampleLineA)
    let U := krasnoselskiiAvg mu (Optimization.metricProj exampleLineB)
    let x := refProdSeq T U (fun _ ↦ 1 / 4) exampleLineVecA
    (x = relaxedProdSeq lam mu T U (fun _ ↦ 1) exampleLineVecA) ∧
    Tendsto x atTop (𝓝 0) ∧
    Real.sqrt (1 - (1 * thmMainDelta lam mu lam mu 5 / (2 * 4)) ^ 2) < 1 ∧
    ∀ k : ℕ, ‖x (k + 1)‖ ≤
      Real.sqrt (1 - (1 * thmMainDelta lam mu lam mu 5 / (2 * 4)) ^ 2) * ‖x k‖ := by
  intro T U x
  have hseq : x = relaxedProdSeq lam mu T U (fun _ ↦ 1) exampleLineVecA := by
    funext k; induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [x] at ih ⊢
        rw [refProdSeq_succ, relaxedProdSeq_succ, ih, hnu, one_div]
  obtain ⟨hnormA, -, -, -, -, -, -, -, hinter, hpair⟩ := numExp_geometry
  have hz : (0 : EuclideanSpace ℝ (Fin 2)) ∈ exampleLineA ∩ exampleLineB := by
    rw [hinter]; exact Set.mem_singleton 0
  have hr : 0 < ‖exampleLineVecA - 0‖ := by
    rw [sub_zero, norm_exampleLineVecA]; exact zero_lt_one
  have hvA_not : exampleLineVecA ∉ exampleLineA ∩ exampleLineB := by
    rw [hinter, Set.mem_singleton_iff]
    intro h0; rw [h0, norm_zero] at hnormA; norm_num at hnormA
  have hα : ∀ k : ℕ, (1 : ℝ) ∈ Set.Icc (1 : ℝ) (2 - 1) := fun _ ↦ ⟨le_rfl, by norm_num⟩
  obtain ⟨xStar, hxStar, hlim, -, hrate, hq⟩ :=
    cor_main4_iii_of_two_le_max hlam hmu hprod hmax hz zero_lt_one hα hr
      (hpair.isLinearlyRegularSetPairOver ⟨0, Metric.mem_closedBall_self hr.le⟩)
      ⟨exampleLineVecA, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]), hvA_not⟩
  have hxStar0 : xStar = 0 := by rw [hinter, Set.mem_singleton_iff] at hxStar; exact hxStar
  rw [hxStar0] at hlim hq
  rw [hnu] at hrate hq
  rw [← hseq] at hlim hq
  simp only [sub_zero] at hq
  exact ⟨hseq, hlim, hrate, hq⟩

/-- For `λ = 3, μ = 1`, `ν = 4`, and `α_k = 1`, the extrapolated relaxed-projection sequence
`x^{k+1} = x^k + (1/4) • (P_B (P_A)_3 (x^k) - x^k)` starting from `(1, 0)` has first iterate
`(15 / 16, √3 / 16)` and converges Q-linearly to `0`. -/
theorem numExp_NEW_eq :
    let T := krasnoselskiiAvg 3 (Optimization.metricProj exampleLineA)
    let U := krasnoselskiiAvg 1 (Optimization.metricProj exampleLineB)
    let x := refProdSeq T U (fun _ ↦ 1 / 4) exampleLineVecA
    prodRelaxParam 3 1 = 4 ∧
    x 1 = WithLp.toLp 2 ![15 / 16, Real.sqrt 3 / 16] ∧
    Tendsto x atTop (𝓝 0) ∧
    Real.sqrt (1 - (1 * thmMainDelta 3 1 3 1 5 / (2 * 4)) ^ 2) < 1 ∧
    ∀ k : ℕ, ‖x (k + 1)‖ ≤
      Real.sqrt (1 - (1 * thmMainDelta 3 1 3 1 5 / (2 * 4)) ^ 2) * ‖x k‖ := by
  intro T U x
  have hnu : prodRelaxParam 3 1 = 4 := by rw [prodRelaxParam_apply]; norm_num
  have hx1 : x 1 = WithLp.toLp 2 ![15 / 16, Real.sqrt 3 / 16] := by
    dsimp only [x, T, U]
    rw [refProdSeq_succ, refProdSeq_zero, krasnoselskiiAvg_one]
    have hPA : Optimization.metricProj exampleLineA exampleLineVecA = exampleLineVecA := by
      rw [metricProj_exampleLineA_apply]; rfl
    have hTA : krasnoselskiiAvg 3 (Optimization.metricProj exampleLineA) exampleLineVecA =
        exampleLineVecA := by
      rw [krasnoselskiiAvg_apply, hPA]; module
    rw [hTA, metricProj_exampleLineB_apply]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i
    · simp [exampleLineVecA, exampleLineVecB]; ring_nf; rw [hsq3]; norm_num
    · simp [exampleLineVecA, exampleLineVecB]; ring
  obtain ⟨-, hlim, hrate, hq⟩ :=
    numExp_NEW_common_conv (lam := 3) (mu := 1) (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) hnu
  exact ⟨hnu, hx1, hlim, hrate, hq⟩

/-- For `λ = 1, μ = 3`, `ν = 4`, and `α_k = 1`, the extrapolated relaxed-projection sequence
`x^{k+1} = x^k + (1/4) • ((P_B)_3 P_A (x^k) - x^k)` starting from `(1, 0)` has first iterate
`(13 / 16, 3√3 / 16)` (distinct from `(15 / 16, √3 / 16)`) and converges Q-linearly to `0`. -/
theorem numExp_NEW_prose :
    let T := krasnoselskiiAvg 1 (Optimization.metricProj exampleLineA)
    let U := krasnoselskiiAvg 3 (Optimization.metricProj exampleLineB)
    let x := refProdSeq T U (fun _ ↦ 1 / 4) exampleLineVecA
    prodRelaxParam 1 3 = 4 ∧
    x 1 = WithLp.toLp 2 ![13 / 16, 3 * Real.sqrt 3 / 16] ∧
    x 1 ≠ WithLp.toLp 2 ![15 / 16, Real.sqrt 3 / 16] ∧
    Tendsto x atTop (𝓝 0) ∧
    Real.sqrt (1 - (1 * thmMainDelta 1 3 1 3 5 / (2 * 4)) ^ 2) < 1 ∧
    ∀ k : ℕ, ‖x (k + 1)‖ ≤
      Real.sqrt (1 - (1 * thmMainDelta 1 3 1 3 5 / (2 * 4)) ^ 2) * ‖x k‖ := by
  intro T U x
  have hnu : prodRelaxParam 1 3 = 4 := by rw [prodRelaxParam_apply]; norm_num
  have hx1 : x 1 = WithLp.toLp 2 ![13 / 16, 3 * Real.sqrt 3 / 16] := by
    dsimp only [x, T, U]
    rw [refProdSeq_succ, refProdSeq_zero, krasnoselskiiAvg_one]
    have hPA : Optimization.metricProj exampleLineA exampleLineVecA = exampleLineVecA := by
      rw [metricProj_exampleLineA_apply]; rfl
    rw [hPA, krasnoselskiiAvg_apply, metricProj_exampleLineB_apply]
    have hdot : Real.sqrt 3 / 2 * exampleLineVecA 0 + 1 / 2 * exampleLineVecA 1 =
        Real.sqrt 3 / 2 := by
      simp [exampleLineVecA]
    rw [hdot]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i
    · simp [exampleLineVecA, exampleLineVecB]; ring_nf; rw [hsq3]; norm_num
    · simp [exampleLineVecA, exampleLineVecB]; ring
  have hne : x 1 ≠ WithLp.toLp 2 ![15 / 16, Real.sqrt 3 / 16] := by
    rw [hx1]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp at h0
  obtain ⟨-, hlim, hrate, hq⟩ :=
    numExp_NEW_common_conv (lam := 1) (mu := 3) zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hnu
  exact ⟨hnu, hx1, hne, hlim, hrate, hq⟩

end NumericalExamples

/-! ### Joint Non-Vacuity Witnesses (`thm:main` and `thm:main2`) -/

section NonVacuityWitnesses

private lemma joint_witness_operators_setup :
    let T := krasnoselskiiAvg 3 (Optimization.metricProj exampleLineA)
    let U := krasnoselskiiAvg 1 (Optimization.metricProj exampleLineB)
    let z : EuclideanSpace ℝ (Fin 2) := 0
    IsRelaxedCutter 3 T ∧ IsRelaxedCutter 1 U ∧
      ¬ IsQuasiNonexpansive T ∧
      Function.fixedPoints T = exampleLineA ∧
      Function.fixedPoints U = exampleLineB ∧
      Function.fixedPoints T ≠ Function.fixedPoints U ∧
      z ∈ Function.fixedPoints T ∩ Function.fixedPoints U ∧
      IsWeaklyRegularOver T (Metric.closedBall z 1) ∧
      IsWeaklyRegularOver U (Metric.closedBall z (max 1 ((3 - 1) * 1))) ∧
      IsRegularOver T (Metric.closedBall z 1) ∧
      IsRegularOver U (Metric.closedBall z (max 1 ((3 - 1) * 1))) ∧
      IsRegularSetPairOver (Function.fixedPoints T) (Function.fixedPoints U)
        (Metric.closedBall z 1) ∧
      IsLinearlyRegularOver 1 T (Metric.closedBall z 1) ∧
      IsLinearlyRegularOver 1 U (Metric.closedBall z (max 1 ((3 - 1) * 1))) ∧
      IsLinearlyRegularSetPairOver 5 (Function.fixedPoints T) (Function.fixedPoints U)
        (Metric.closedBall z 1) := by
  intro T U z
  obtain ⟨-, -, -, -, hAc, hAv, hBc, hBv, hinter, hpair⟩ := numExp_geometry
  have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ exampleLineA ∩ exampleLineB := by
    rw [hinter]; exact Set.mem_singleton 0
  have hAne : exampleLineA.Nonempty := ⟨0, hz0.1⟩
  have hBne : exampleLineB.Nonempty := ⟨0, hz0.2⟩
  have hT_rc : IsRelaxedCutter 3 T :=
    isRelaxedCutter_iff.mpr
      ⟨by norm_num, Optimization.metricProj exampleLineA, isCutter_metricProj hAne hAc hAv, rfl⟩
  have hU_rc : IsRelaxedCutter 1 U :=
    isRelaxedCutter_iff.mpr
      ⟨zero_le_one, Optimization.metricProj exampleLineB, isCutter_metricProj hBne hBc hBv, rfl⟩
  have hfixT : Function.fixedPoints T = exampleLineA := by
    rw [fixedPoints_krasnoselskiiAvg (by norm_num), fixedPoints_metricProj hAne hAc hAv]
  have hfixU : Function.fixedPoints U = exampleLineB := by
    rw [fixedPoints_krasnoselskiiAvg one_ne_zero, fixedPoints_metricProj hBne hBc hBv]
  have hnot_qne : ¬ IsQuasiNonexpansive T := by
    intro hqne
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hw_norm : ‖w - 0‖ = 1 := by
      rw [sub_zero]
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg w])
    have hTw_eq : T w = WithLp.toLp 2 ![(0 : ℝ), -2] := by
      dsimp only [T]
      rw [krasnoselskiiAvg_apply, metricProj_exampleLineA_apply]
      ext i; fin_cases i
      · simp [w]
      · simp [w]; norm_num
    have hTw_norm : ‖T w - 0‖ = 2 := by
      rw [sub_zero, hTw_eq]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), -2]‖ ^ 2 = (2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hle := (isQuasiNonexpansive_iff.mp hqne).2 w 0 (by rw [hfixT]; exact hz0.1)
    linarith
  have hfix_ne : Function.fixedPoints T ≠ Function.fixedPoints U := by
    intro heq
    have hmem : exampleLineVecA ∈ Function.fixedPoints U := by
      rw [← heq, hfixT, exampleLineA_def]
      exact Submodule.subset_span (Set.mem_singleton _)
    rw [hfixU, exampleLineB_def] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
    simp only [PiLp.smul_apply, smul_eq_mul, exampleLineVecB_coord.2,
      exampleLineVecA_coord.2] at h1
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
    simp only [PiLp.smul_apply, smul_eq_mul, exampleLineVecB_coord.1,
      exampleLineVecA_coord.1] at h0
    have ht0 : t = 0 := by linarith
    rw [ht0, zero_mul] at h0
    norm_num at h0
  have hz : z ∈ Function.fixedPoints T ∩ Function.fixedPoints U := by
    rw [hfixT, hfixU, hinter]; exact Set.mem_singleton 0
  have hR_pos : 0 < max (1 : ℝ) ((3 - 1) * 1) := by norm_num
  have hT_wr : IsWeaklyRegularOver T (Metric.closedBall z 1) :=
    (isWeaklyRegular_krasnoselskiiAvg_metricProj (C := exampleLineA)
      (by norm_num)).isBoundedlyWeaklyRegular _
      ⟨z, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall
  have hU_wr : IsWeaklyRegularOver U (Metric.closedBall z (max 1 ((3 - 1) * 1))) :=
    (isWeaklyRegular_krasnoselskiiAvg_metricProj (C := exampleLineB)
      zero_lt_one).isBoundedlyWeaklyRegular _
      ⟨z, Metric.mem_closedBall_self hR_pos.le⟩ Metric.isBounded_closedBall
  have hT_lr3 : IsLinearlyRegular 3 T :=
    isLinearlyRegular_krasnoselskiiAvg_metricProj (by norm_num) hAne hAc hAv
  have hT_lr : IsLinearlyRegularOver 1 T (Metric.closedBall z 1) := by
    have h1 := IsLinearlyRegularOver.mono ⟨z, Metric.mem_closedBall_self zero_le_one⟩
      (Set.subset_univ _) hT_lr3
    refine ⟨h1.1, h1.2.1, zero_lt_one, fun x hx ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 3) Metric.infDist_nonneg).trans
      (h1.2.2.2 x hx)
  have hU_lr : IsLinearlyRegularOver 1 U (Metric.closedBall z (max 1 ((3 - 1) * 1))) :=
    IsLinearlyRegularOver.mono ⟨z, Metric.mem_closedBall_self hR_pos.le⟩ (Set.subset_univ _)
      (isLinearlyRegular_krasnoselskiiAvg_metricProj zero_lt_one hBne hBc hBv)
  have hpair_ball : IsLinearlyRegularSetPairOver 5 (Function.fixedPoints T)
      (Function.fixedPoints U) (Metric.closedBall z 1) := by
    rw [hfixT, hfixU]
    exact hpair.isLinearlyRegularSetPairOver ⟨z, Metric.mem_closedBall_self zero_le_one⟩
  exact ⟨hT_rc, hU_rc, hnot_qne, hfixT, hfixU, hfix_ne, hz, hT_wr, hU_wr,
    hT_lr.isRegularOver, hU_lr.isRegularOver, hpair_ball.isRegularSetPairOver,
    hT_lr, hU_lr, hpair_ball⟩

/-- Joint non-vacuity witness for `thm_main_i`, `thm_main_ii`, and `thm_main_iii_of_two_le_max`
with non-quasi-nonexpansive `3`-relaxed cutter `T = (P_A)_3`, `1`-relaxed cutter `U = P_B`,
distinct fixed-point sets `A ≠ B`, and parameters `λ = 3, μ = 1, δ₁ = δ₂ = 1, κ = 5`. -/
theorem thm_main_nonvacuity :
    let T := krasnoselskiiAvg 3 (Optimization.metricProj exampleLineA)
    let U := krasnoselskiiAvg 1 (Optimization.metricProj exampleLineB)
    let z : EuclideanSpace ℝ (Fin 2) := 0
    IsRelaxedCutter 3 T ∧ IsRelaxedCutter 1 U ∧ ¬ IsQuasiNonexpansive T ∧
      Function.fixedPoints T ≠ Function.fixedPoints U ∧
      z ∈ Function.fixedPoints T ∩ Function.fixedPoints U ∧
      IsWeaklyRegularOver T (Metric.closedBall z 1) ∧
      IsWeaklyRegularOver U (Metric.closedBall z (max 1 ((3 - 1) * 1))) ∧
      IsRegularOver T (Metric.closedBall z 1) ∧
      IsRegularOver U (Metric.closedBall z (max 1 ((3 - 1) * 1))) ∧
      IsRegularSetPairOver (Function.fixedPoints T) (Function.fixedPoints U)
        (Metric.closedBall z 1) ∧
      IsLinearlyRegularOver 1 T (Metric.closedBall z 1) ∧
      IsLinearlyRegularOver 1 U (Metric.closedBall z (max 1 ((3 - 1) * 1))) ∧
      IsLinearlyRegularSetPairOver 5 (Function.fixedPoints T) (Function.fixedPoints U)
        (Metric.closedBall z 1) ∧
      IsWeaklyRegularOver (U ∘ T) (Metric.closedBall z 1) ∧
      IsRegularOver (U ∘ T) (Metric.closedBall z 1) ∧
      IsLinearlyRegularOver (thmMainDelta 3 1 1 1 5) (U ∘ T) (Metric.closedBall z 1) := by
  intro T U z
  obtain ⟨hT_rc, hU_rc, hnot_qne, -, -, hfix_ne, hz, hT_wr, hU_wr, hT_reg, hU_reg, hpair_reg,
    hT_lr, hU_lr, hpair_lr⟩ := joint_witness_operators_setup
  refine ⟨hT_rc, hU_rc, hnot_qne, hfix_ne, hz, hT_wr, hU_wr, hT_reg, hU_reg, hpair_reg,
    hT_lr, hU_lr, hpair_lr,
    thm_main_i hT_rc hU_rc (by norm_num) zero_lt_one (by norm_num) hz zero_lt_one hT_wr hU_wr,
    thm_main_ii hT_rc hU_rc (by norm_num) zero_lt_one (by norm_num) hz zero_lt_one
      hT_reg hU_reg hpair_reg,
    thm_main_iii_of_two_le_max hT_rc hU_rc (by norm_num) zero_lt_one (by norm_num) (by norm_num)
      hz zero_lt_one le_rfl hT_lr hU_lr hpair_lr⟩

/-- Joint non-vacuity witness for `thm_main2_i`, `thm_main2_ii`, `thm_main2_iii_of_two_le_max`,
and `thm_main2_iii_rate_pos` starting at `x₀ = (0, 1) ∉ A ∩ B` (`‖x₀ - 0‖ = 1 > 0`). -/
theorem thm_main2_nonvacuity :
    let T := krasnoselskiiAvg 3 (Optimization.metricProj exampleLineA)
    let U := krasnoselskiiAvg 1 (Optimization.metricProj exampleLineB)
    let z : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let x := relaxedProdSeq 3 1 T U (fun _ ↦ 1) x₀
    ¬ IsQuasiNonexpansive T ∧
      Function.fixedPoints T ≠ Function.fixedPoints U ∧
      ‖x₀ - z‖ = 1 ∧
      x₀ ∉ Function.fixedPoints T ∩ Function.fixedPoints U ∧
      1 * thmMainDelta 3 1 1 1 5 / (2 * prodRelaxParam 3 1) ≤ 1 / 2 ∧
      Tendsto x atTop (𝓝 z) ∧
      Real.sqrt (1 - (1 * thmMainDelta 3 1 1 1 5 / (2 * prodRelaxParam 3 1)) ^ 2) < 1 ∧
      ∀ k : ℕ, ‖x (k + 1) - z‖ ≤
        Real.sqrt (1 - (1 * thmMainDelta 3 1 1 1 5 / (2 * prodRelaxParam 3 1)) ^ 2) *
          ‖x k - z‖ := by
  intro T U z x₀ x
  obtain ⟨hT_rc, hU_rc, hnot_qne, hfixT, hfixU, hfix_ne, hz, -, -, -, -, -,
    hT_lr, hU_lr, hpair_lr⟩ := joint_witness_operators_setup
  have hx₀_norm : ‖x₀ - z‖ = 1 := by
    rw [sub_zero]
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg x₀])
  obtain ⟨-, -, -, -, -, -, -, -, hinter, -⟩ := numExp_geometry
  have hinter_TU : Function.fixedPoints T ∩ Function.fixedPoints U = {z} := by
    rw [hfixT, hfixU, hinter]
  have hx₀_not : x₀ ∉ Function.fixedPoints T ∩ Function.fixedPoints U := by
    rw [hinter_TU, Set.mem_singleton_iff]
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp [x₀, z] at h1
  have hT_lr' : IsLinearlyRegularOver 1 T (Metric.closedBall z ‖x₀ - z‖) := by
    rwa [hx₀_norm]
  have hU_lr' :
      IsLinearlyRegularOver 1 U (Metric.closedBall z (max ‖x₀ - z‖ ((3 - 1) * ‖x₀ - z‖))) := by
    rwa [hx₀_norm]
  have hpair' : IsLinearlyRegularSetPairOver 5 (Function.fixedPoints T) (Function.fixedPoints U)
      (Metric.closedBall z ‖x₀ - z‖) := by
    rwa [hx₀_norm]
  have hr : 0 < ‖x₀ - z‖ := by rw [hx₀_norm]; exact zero_lt_one
  have hα : ∀ k : ℕ, (1 : ℝ) ∈ Set.Icc (1 : ℝ) (2 - 1) := fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hcomp_lr := thm_main_iii_of_two_le_max hT_rc hU_rc (by norm_num) zero_lt_one (by norm_num)
    (by norm_num) hz hr le_rfl hT_lr' hU_lr' hpair'
  have hrate_pos := (thm_main2_iii_rate_pos (α := fun _ ↦ (1 : ℝ)) hT_rc hU_rc (by norm_num)
    zero_lt_one (by norm_num) hz zero_lt_one hα hcomp_lr
    ⟨x₀, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]), hx₀_not⟩).1
  obtain ⟨xStar, hxStar, hlim, -, hrate, hq⟩ := thm_main2_iii_of_two_le_max hT_rc hU_rc
    (by norm_num) zero_lt_one (by norm_num) (by norm_num) hz zero_lt_one hα hr le_rfl
    hT_lr' hU_lr' hpair' ⟨x₀, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]), hx₀_not⟩
  have hxStar_eq : xStar = z := by rwa [hinter_TU, Set.mem_singleton_iff] at hxStar
  rw [hxStar_eq] at hlim hq
  exact ⟨hnot_qne, hfix_ne, hx₀_norm, hx₀_not, hrate_pos, hlim, hrate, hq⟩

end NonVacuityWitnesses

end Papers.arxiv_2502_06642
