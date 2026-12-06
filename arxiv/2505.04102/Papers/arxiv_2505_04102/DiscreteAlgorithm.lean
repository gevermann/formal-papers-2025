module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lkhamsuren Altangerel, "Tseng's Type
   Methods in Continuous and Discrete Time for Quasi-Variational Inequalities",
   arXiv:2505.04102, https://arxiv.org/abs/2505.04102. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Optimization.MonotoneOperator.TsengForwardBackward
public import Papers.arxiv_2505_04102.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PaperLib.Analysis.InnerProductSpace.DiagonalNorm

/-!
# Discrete-Time Tseng Algorithm, `ℓ²` Example, and Moving-Set QVIs

Formalization of Section 4 (`Discrete system of the Tseng type`) of Altangerel
(arXiv:2505.04102v1):

- Discrete Tseng QVI scheme eq. `(8)` (`tsengDiscY`, `tsengDiscStep`, `tsengDiscSeq`) and
  fixed-point reduction for constant sets (Remark 4 on VI reduction);
- Theorem 4.1 and Remark 5: proof that the source inequality
  `(1 + θ) * (1 + λ * L) < √(4 - l ^ 2 + 2 * l) - 1` (bounded above by `√5 - 1 ≈ 1.236`, not
  `1.13`, `remark5_delta_max_and_approx_erratum`) is unsatisfiable on every nontrivial Hilbert space
  (`thm41_hyp_unsatisfiable`), together with the repaired non-vacuous linear convergence theorem
  under `0 < λ * L < 1` and `tsengDiscRate L ρ l λ < 1` (`thm41_one_step_contraction`,
  `thm41_linear_convergence`), and an active nontrivial witness on `EuclideanSpace ℝ (Fin 2)`;
- Example 1 on `ℓ² = lp (fun _ : ℕ ↦ ℝ) 2`: operator `ex1Operator α x = α • x + |sin x|`
  (`(α + 1)`-Lipschitz, `(α - 1)`-strongly monotone for `α > 1`), constraint set
  `ex1Constraint x = {y | x 0 / 10 ≤ y 0 ∧ ∀ k ≥ 1, y k = 0}`, explicit 3-branch formula for
  `P_{ex1Constraint x}(z)`, uniform `(1 / 10)`-Lipschitzness in `x`, proof that `0` is the
  unique QVI solution (`ex1_unique_sol`), verification that `l = 1 / 10` exceeds the Noor–Oettli
  threshold at `α = 2` (`ex1_alpha2_exceeds_noorOettli`), and linear convergence at `λ = 1 / 10` and
  `λ = 1 / 5`;
- Lemma 4.2, Remark 6, and Proposition 2: moving-set projection identity
  `P_{m(x) +ᵥ K}(z) = m(x) + P_K(z - m(x))`, `2 * β`- and sharp `β`-Lipschitz bounds,
  unsatisfiability of `(1 + θ) * (1 + λ * L) < 2 * √(1 - β ^ 2 + β) - 1`, and repaired
  moving-set linear convergence with a concrete witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2505_04102.tsengDiscY`, `Papers.arxiv_2505_04102.tsengDiscStep`,
  `Papers.arxiv_2505_04102.tsengDiscSeq`, `Papers.arxiv_2505_04102.tsengDiscRate`,
  `Papers.arxiv_2505_04102.thm41_hyp_unsatisfiable`,
  `Papers.arxiv_2505_04102.remark5_delta_max_and_approx_erratum`,
  `Papers.arxiv_2505_04102.thm41_one_step_contraction`,
  `Papers.arxiv_2505_04102.thm41_linear_convergence`,
  `Papers.arxiv_2505_04102.thm41_nontrivial_witness`.
- `Papers.arxiv_2505_04102.ex1Operator`, `Papers.arxiv_2505_04102.ex1Operator_lipschitz`,
  `Papers.arxiv_2505_04102.ex1Operator_stronglyMonotone`,
  `Papers.arxiv_2505_04102.ex1Constraint`, `Papers.arxiv_2505_04102.ex1Proj`,
  `Papers.arxiv_2505_04102.ex1Proj_eq_proj`,
  `Papers.arxiv_2505_04102.ex1Proj_lipschitz`, `Papers.arxiv_2505_04102.ex1_unique_sol`,
  `Papers.arxiv_2505_04102.ex1_alpha2_exceeds_noorOettli`,
  `Papers.arxiv_2505_04102.ex1_alpha2_disc_converges`,
  `Papers.arxiv_2505_04102.ex1_alpha2_tsengDiscRate_witness`.
- `Papers.arxiv_2505_04102.lemma4_moving_proj`,
  `Papers.arxiv_2505_04102.remark6_moving_proj_two_mul`,
  `Papers.arxiv_2505_04102.remark6_moving_proj_sharp`,
  `Papers.arxiv_2505_04102.prop2_hyp_unsatisfiable`,
  `Papers.arxiv_2505_04102.prop2_linear_convergence`,
  `Papers.arxiv_2505_04102.prop2_nontrivial_witness`.

## Source correspondence

- `Tseng_QVI_L.Altangerel_May.tex` (`arXiv:2505.04102v1`),
  Section 4 (`Discrete system of the Tseng type`, lines 251–421): scheme `(8)`, Remark 4,
  Theorem 4.1, Remark 5, Example 1, Lemma 4.2, Remark 6, Proposition 2.
-/

public section

open Filter Real Set
open scoped NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2505_04102

section DiscreteScheme

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Auxiliary projected point `y^k = P_{K x^k}(x^k - λ • F x^k)` of the discrete Tseng QVI
algorithm. -/
@[expose] noncomputable def tsengDiscY (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x : H) : H :=
  proj (K x) (hne x) (hclosed x) (hconv x) (x - lam • F x)

/-- Definitional equality for `tsengDiscY`. -/
theorem tsengDiscY_def (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x : H) :
    tsengDiscY K hne hclosed hconv F lam x =
      proj (K x) (hne x) (hclosed x) (hconv x) (x - lam • F x) :=
  rfl

/-- One step of the discrete Tseng QVI algorithm:
`x^{k+1} = y^k + λ • (F x^k - F y^k)`. -/
@[expose] noncomputable def tsengDiscStep (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x : H) : H :=
  let y := tsengDiscY K hne hclosed hconv F lam x
  y + lam • (F x - F y)

/-- Definitional equality for `tsengDiscStep`. -/
theorem tsengDiscStep_def (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x : H) :
    tsengDiscStep K hne hclosed hconv F lam x =
      tsengDiscY K hne hclosed hconv F lam x +
        lam • (F x - F (tsengDiscY K hne hclosed hconv F lam x)) :=
  rfl

/-- Iterate sequence `{x^k}` generated by `tsengDiscStep` from initial point `x₀`. -/
@[expose] noncomputable def tsengDiscSeq (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => tsengDiscStep K hne hclosed hconv F lam (tsengDiscSeq K hne hclosed hconv F lam x₀ k)

/-- Initial iterate of `tsengDiscSeq`. -/
@[simp, grind =]
theorem tsengDiscSeq_zero (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x₀ : H) :
    tsengDiscSeq K hne hclosed hconv F lam x₀ 0 = x₀ :=
  rfl

/-- Recurrence step of `tsengDiscSeq`. -/
@[simp, grind =]
theorem tsengDiscSeq_succ (K : H → Set H) (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H)
    (lam : ℝ) (x₀ : H) (k : ℕ) :
    tsengDiscSeq K hne hclosed hconv F lam x₀ (k + 1) =
      tsengDiscStep K hne hclosed hconv F lam (tsengDiscSeq K hne hclosed hconv F lam x₀ k) :=
  rfl

/-- For a constant set `C`, `tsengDiscStep` agrees with `MonotoneOperator.tsengStep`. -/
theorem tsengDiscStep_const_eq (C : Set H) (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (F : H → H) (lam : ℝ) (x : H) :
    tsengDiscStep (fun _ ↦ C) (fun _ ↦ hne) (fun _ ↦ hclosed) (fun _ ↦ hconv) F lam x =
      MonotoneOperator.tsengStep C F lam x := by
  have hproj : proj C hne hclosed hconv (x - lam • F x) =
      Metric.nearestPointProj C (x - lam • F x) := by
    symm
    rw [proj_def, GameTheory.eq_hilbertProjection_iff hne hclosed.isComplete hconv]
    exact ⟨(VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hne hclosed hconv
        (x - lam • F x)).1,
      fun y hy ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp
        (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hne hclosed hconv
          (x - lam • F x))).2 y hy⟩
  rw [tsengDiscStep_def, tsengDiscY_def, MonotoneOperator.tsengStep_apply,
    MonotoneOperator.tsengTildeStep_apply, ← hproj, smul_sub, smul_sub, sub_eq_add_neg]
  abel

end DiscreteScheme

section Theorem41

/-- Repaired discrete Tseng QVI one-step linear contraction factor:
`r = √(1 - ω(ρ, L, λ)) + l * √(1 - 2 * λ * ρ + λ ^ 2 * L ^ 2)`. -/
@[expose] noncomputable def tsengDiscRate (L ρ l lam : ℝ) : ℝ :=
  Real.sqrt (1 - MonotoneOperator.tsengContractionRate ρ L lam) +
    l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2)

/-- Definitional equality for `tsengDiscRate`. -/
theorem tsengDiscRate_def (L ρ l lam : ℝ) :
    tsengDiscRate L ρ l lam =
      Real.sqrt (1 - MonotoneOperator.tsengContractionRate ρ L lam) +
        l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) :=
  rfl

/-- Unsatisfiability of `(1 + thetaConst L ρ l λ) * (1 + λ * L) < √(4 - l ^ 2 + 2 * l) - 1`:
on every nontrivial real inner product space `H`, if `F` is `L`-Lipschitz and `ρ`-strongly
monotone, `0 ≤ l`, and `0 < λ`, then the inequality fails. -/
theorem thm41_hyp_unsatisfiable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {L ρ l lam : ℝ} {F : H → H} (hLip : IsLipschitzOp L F)
    (hStrong : IsStronglyMonotoneOp ρ F) (hl : 0 ≤ l) (hlam : 0 < lam) :
    ¬ ((1 + thetaConst L ρ l lam) * (1 + lam * L) < Real.sqrt (4 - l ^ 2 + 2 * l) - 1) := by
  have hρL := strongMonotonicity_le_lipschitz hLip hStrong
  have hge := two_le_one_add_mul_one_add_thetaConst hStrong.1 hρL hl hlam
  have hsqrt_le : Real.sqrt (4 - l ^ 2 + 2 * l) ≤ 3 := by
    have h4 : 4 - l ^ 2 + 2 * l ≤ 9 := by nlinarith [sq_nonneg (l - 1)]
    have h9 : Real.sqrt (4 - l ^ 2 + 2 * l) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt h4
    have hsq9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

/-- Sharp upper bound `4 - l ^ 2 + 2 * l ≤ 5` (attained at `l = 1`), the resulting bound
`√(4 - l ^ 2 + 2 * l) - 1 ≤ √5 - 1`, and the strict inequality `123 / 100 < √5 - 1` (refuting the
printed `1.13` approximation). -/
theorem remark5_delta_max_and_approx_erratum :
    (∀ l : ℝ, 4 - l ^ 2 + 2 * l ≤ 5) ∧ (4 - (1 : ℝ) ^ 2 + 2 * 1 = 5) ∧
      (∀ l : ℝ, Real.sqrt (4 - l ^ 2 + 2 * l) - 1 ≤ Real.sqrt 5 - 1) ∧
      (123 / 100 : ℝ) < Real.sqrt 5 - 1 := by
  refine ⟨fun l ↦ by nlinarith [sq_nonneg (l - 1)], by norm_num, fun l ↦ ?_, ?_⟩
  · exact sub_le_sub_right (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (l - 1)])) 1
  · have hlt : (223 / 100 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

/-- Repaired one-step contraction for the discrete Tseng QVI scheme: if `x*` solves `QVI(K, F)`,
`F` is `L`-Lipschitz and `ρ`-strongly monotone, `P_{K x}(z)` is uniformly `l`-Lipschitz in `x`,
`0 < λ`, and `λ * L < 1`, then
`‖tsengDiscStep ... x - x*‖ ≤ tsengDiscRate L ρ l λ * ‖x - x*‖`. -/
theorem thm41_one_step_contraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : H → Set H} (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x))
    (hconv : ∀ x, Convex ℝ (K x)) {F : H → H} {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F)
    (hStrong : IsStronglyMonotoneOp ρ F)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1) {x_star : H} (hx_sol : IsQVISol K F x_star)
    (x : H) :
    ‖tsengDiscStep K hne hclosed hconv F lam x - x_star‖ ≤
      tsengDiscRate L ρ l lam * ‖x - x_star‖ := by
  set y := tsengDiscY K hne hclosed hconv F lam x
  set yh := proj (K x_star) (hne x_star) (hclosed x_star) (hconv x_star) (x - lam • F x)
  set xhat := yh + lam • (F x - F yh)
  have hxhat_sq : ‖xhat - x_star‖ ^ 2 ≤
      (1 - MonotoneOperator.tsengContractionRate ρ L lam) * ‖x - x_star‖ ^ 2 := by
    have hxhat_eq : xhat = MonotoneOperator.tsengStep (K x_star) F lam x := by
      have hc := tsengDiscStep_const_eq (K x_star) (hne x_star) (hclosed x_star) (hconv x_star)
        F lam x
      simpa [tsengDiscStep_def, tsengDiscY_def, xhat, yh] using hc
    have hvi : GameTheory.IsVariationalInequalitySol (K x_star) F x_star := hx_sol
    have hstrong_on : GameTheory.IsStronglyMonotoneOperatorOn (K x_star) ρ F :=
      fun u _ v _ ↦ hStrong.2 u (Set.mem_univ u) v (Set.mem_univ v)
    have h_one := MonotoneOperator.tsengStep_norm_sq_le (hne x_star) (hclosed x_star) (hconv x_star)
      hStrong.1 hLip.1.le hlam hlamL hstrong_on hLip.2 hvi x
    rwa [← hxhat_eq] at h_one
  have hxhat_norm : ‖xhat - x_star‖ ≤
      Real.sqrt (1 - MonotoneOperator.tsengContractionRate ρ L lam) * ‖x - x_star‖ := by
    have hω_lt : MonotoneOperator.tsengContractionRate ρ L lam < 1 :=
      MonotoneOperator.tsengContractionRate_lt_one hStrong.1 hLip.1.le hlam hlamL
    have hrad_nn : 0 ≤ 1 - MonotoneOperator.tsengContractionRate ρ L lam := sub_nonneg.mpr hω_lt.le
    have hrhs_sq : (Real.sqrt (1 - MonotoneOperator.tsengContractionRate ρ L lam) *
        ‖x - x_star‖) ^ 2 =
        (1 - MonotoneOperator.tsengContractionRate ρ L lam) * ‖x - x_star‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_nn]
    exact le_of_sq_le_sq (hxhat_sq.trans_eq hrhs_sq.symm)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  set pert := (y - yh) - lam • (F y - F yh)
  have hpert_sq : ‖pert‖ ^ 2 ≤ (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖ ^ 2 := by
    have hF_sq : ‖F y - F yh‖ ^ 2 ≤ L ^ 2 * ‖y - yh‖ ^ 2 := by
      have h0 := norm_nonneg (F y - F yh)
      have hL := hLip.2 y yh
      nlinarith
    have hstr := (isStronglyMonotoneOp_iff.mp hStrong).2 y yh
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    nlinarith [sq_nonneg lam]
  have hy_yh : ‖y - yh‖ ≤ l * ‖x - x_star‖ := hK_lip x x_star (x - lam • F x)
  have hpert_norm : ‖pert‖ ≤ l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖x - x_star‖ := by
    have hstep1 : ‖pert‖ ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (y - yh)) with hy0 | hy_pos
      · have hs : ‖pert‖ ^ 2 ≤ 0 := by simpa [← hy0] using hpert_sq
        have hp0 : ‖pert‖ = 0 := by nlinarith [norm_nonneg pert]
        rw [hp0, ← hy0, mul_zero]
      · have hrad_nn : 0 ≤ 1 - 2 * lam * ρ + lam ^ 2 * L ^ 2 := by
          have hpos : 0 < ‖y - yh‖ ^ 2 := sq_pos_of_pos hy_pos
          nlinarith [sq_nonneg ‖pert‖]
        have hrhs_sq : (Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖) ^ 2 =
            (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_nn]
        exact le_of_sq_le_sq (hpert_sq.trans_eq hrhs_sq.symm)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    calc ‖pert‖ ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖y - yh‖ := hstep1
      _ ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * (l * ‖x - x_star‖) :=
          mul_le_mul_of_nonneg_left hy_yh (Real.sqrt_nonneg _)
      _ = l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖x - x_star‖ := by ring
  have hstep_split : tsengDiscStep K hne hclosed hconv F lam x - x_star =
      (xhat - x_star) + pert := by
    rw [tsengDiscStep_def]
    change y + lam • (F x - F y) - x_star =
      ((yh + lam • (F x - F yh)) - x_star) + ((y - yh) - lam • (F y - F yh))
    rw [smul_sub, smul_sub, smul_sub]
    abel
  calc ‖tsengDiscStep K hne hclosed hconv F lam x - x_star‖
      = ‖(xhat - x_star) + pert‖ := by rw [hstep_split]
    _ ≤ ‖xhat - x_star‖ + ‖pert‖ := norm_add_le _ _
    _ ≤ Real.sqrt (1 - MonotoneOperator.tsengContractionRate ρ L lam) * ‖x - x_star‖ +
          l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) * ‖x - x_star‖ :=
        add_le_add hxhat_norm hpert_norm
    _ = tsengDiscRate L ρ l lam * ‖x - x_star‖ := by rw [tsengDiscRate_def]; ring

private lemma existsUnique_qvi_of_tsengDiscRate_lt_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H}
    {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hl : 0 ≤ l)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (hr_lt : tsengDiscRate L ρ l lam < 1) :
    ∃! x_star : H, IsQVISol K F x_star := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · refine ⟨0, ⟨?_, fun y _ ↦ ?_⟩, fun y _ ↦ Subsingleton.elim y 0⟩
    · obtain ⟨a, ha⟩ := hne 0
      simpa [Subsingleton.elim (0 : H) a] using ha
    · rw [Subsingleton.elim y 0, sub_self, inner_zero_right]
  · have hρL : ρ ≤ L := strongMonotonicity_le_lipschitz hLip hStrong
    have hl_lt : l < 1 / (L / ρ) := by
      by_contra hge
      push Not at hge
      have hL : 0 < L := hLip.1
      have hρ : 0 < ρ := hStrong.1
      set r : ℝ := ρ / L
      set t : ℝ := lam * L
      set a : ℝ := 1 - r
      set b : ℝ := 1 - t
      have hr_pos : 0 < r := div_pos hρ hL
      have hr_le : r ≤ 1 := (div_le_one hL).mpr hρL
      have ht_pos : 0 < t := mul_pos hlam hL
      have ht_lt : t < 1 := hlamL
      have ha_nn : 0 ≤ a := sub_nonneg.mpr hr_le
      have hb_pos : 0 < b := sub_pos.mpr ht_lt
      have hpoly_pos : 0 < (1 - r * t) * (2 - r + r * r * t) * (2 * r * t + 1 - t ^ 2) -
          2 * t * (1 - t ^ 2) := by
        have hid : (1 - r * t) * (2 - r + r * r * t) * (2 * r * t + 1 - t ^ 2) -
              2 * t * (1 - t ^ 2) =
            2 * a ^ 4 * b ^ 2 * (1 + t) +
              r * a ^ 3 * (7 * b ^ 4 + 22 * t * b ^ 3 + 17 * t ^ 2 * b ^ 2 +
                6 * t ^ 3 * b + 4 * t ^ 4) +
              r ^ 2 * a ^ 2 * (9 * b ^ 4 + 30 * t * b ^ 3 + 23 * t ^ 2 * b ^ 2 +
                8 * t ^ 3 * b + 6 * t ^ 4) +
              r ^ 3 * a * (5 * b ^ 4 + 18 * t * b ^ 3 + 14 * t ^ 2 * b ^ 2 +
                4 * t ^ 3 * b + 4 * t ^ 4) +
              r ^ 4 * b ^ 2 * (1 + t) ^ 2 := by
          dsimp only [a, b]
          ring
        rw [hid]
        have hlast : 0 < r ^ 4 * b ^ 2 * (1 + t) ^ 2 := by positivity
        have hrest : 0 ≤ 2 * a ^ 4 * b ^ 2 * (1 + t) +
            r * a ^ 3 * (7 * b ^ 4 + 22 * t * b ^ 3 + 17 * t ^ 2 * b ^ 2 +
              6 * t ^ 3 * b + 4 * t ^ 4) +
            r ^ 2 * a ^ 2 * (9 * b ^ 4 + 30 * t * b ^ 3 + 23 * t ^ 2 * b ^ 2 +
              8 * t ^ 3 * b + 6 * t ^ 4) +
            r ^ 3 * a * (5 * b ^ 4 + 18 * t * b ^ 3 + 14 * t ^ 2 * b ^ 2 +
              4 * t ^ 3 * b + 4 * t ^ 4) := by positivity
        linarith
      have hden_pos : 0 < 2 * (r * t) + (1 - t ^ 2) := by
        have : 0 < 1 - t ^ 2 := by nlinarith
        nlinarith [mul_pos hr_pos ht_pos]
      have hω_eq : MonotoneOperator.tsengContractionRate ρ L lam =
          2 * (r * t) * (1 - t ^ 2) / (2 * (r * t) + (1 - t ^ 2)) := by
        rw [MonotoneOperator.tsengContractionRate_def]
        dsimp only [r, t]
        field_simp
      have hω_lt : MonotoneOperator.tsengContractionRate ρ L lam <
          r * (1 - r * t) * (2 - r * (1 - r * t)) := by
        rw [hω_eq, div_lt_iff₀ hden_pos]
        nlinarith
      have hsq_lt : (1 - r * (1 - r * t)) ^ 2 <
          1 - MonotoneOperator.tsengContractionRate ρ L lam := by
        nlinarith
      have hsqrt1 : 1 - r * (1 - r * t) <
          Real.sqrt (1 - MonotoneOperator.tsengContractionRate ρ L lam) :=
        Real.lt_sqrt_of_sq_lt hsq_lt
      have hrad_ge : (1 - r * t) ^ 2 ≤ 1 - 2 * lam * ρ + lam ^ 2 * L ^ 2 := by
        have hdiff : 1 - 2 * lam * ρ + lam ^ 2 * L ^ 2 - (1 - r * t) ^ 2 =
            (1 - r ^ 2) * t ^ 2 := by
          dsimp only [r, t]
          field_simp
          ring
        nlinarith [sub_nonneg.mpr (by nlinarith : r ^ 2 ≤ 1), sq_nonneg t]
      have h1rt_nn : 0 ≤ 1 - r * t := by nlinarith
      have hsqrt2 : 1 - r * t ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) :=
        Real.le_sqrt_of_sq_le hrad_ge
      have hl_ge : r ≤ l := by
        simpa only [r, one_div, inv_div] using hge
      have hprod : r * (1 - r * t) ≤ l * Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) :=
        mul_le_mul hl_ge hsqrt2 h1rt_nn hl
      rw [tsengDiscRate_def] at hr_lt
      linarith
    exact remark2_existsUnique_qvi hne hclosed hconv hLip hStrong hρL hl hl_lt hK_lip

/-- Repaired linear convergence for the discrete Tseng QVI algorithm: if `0 ≤ l`, `0 < λ`,
`λ * L < 1`, and `r := tsengDiscRate L ρ l λ < 1`, then `QVI(K, F)` admits a unique solution `x*`,
and the discrete Tseng QVI sequence satisfies `‖x^k - x*‖ ≤ r ^ k * ‖x₀ - x*‖` for every `k : ℕ`
and converges to `x*`. -/
theorem thm41_linear_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : H → Set H} (hne : ∀ x, (K x).Nonempty) (hclosed : ∀ x, IsClosed (K x))
    (hconv : ∀ x, Convex ℝ (K x)) {F : H → H} {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F)
    (hStrong : IsStronglyMonotoneOp ρ F) (hl : 0 ≤ l)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (hr_lt : tsengDiscRate L ρ l lam < 1)
    (x₀ : H) :
    ∃ x_star : H,
      IsQVISol K F x_star ∧
      (∀ y : H, IsQVISol K F y → y = x_star) ∧
      (∀ k : ℕ, ‖tsengDiscSeq K hne hclosed hconv F lam x₀ k - x_star‖ ≤
          tsengDiscRate L ρ l lam ^ k * ‖x₀ - x_star‖) ∧
      Filter.Tendsto (tsengDiscSeq K hne hclosed hconv F lam x₀) Filter.atTop (𝓝 x_star) := by
  obtain ⟨x_star, hx_sol, huniq⟩ := existsUnique_qvi_of_tsengDiscRate_lt_one hne hclosed hconv
    hLip hStrong hl hK_lip hlam hlamL hr_lt
  let r := tsengDiscRate L ρ l lam
  have hr_nn : 0 ≤ r := by
    dsimp only [r, tsengDiscRate]
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hl (Real.sqrt_nonneg _))
  have hbound : ∀ k : ℕ, ‖tsengDiscSeq K hne hclosed hconv F lam x₀ k - x_star‖ ≤
      r ^ k * ‖x₀ - x_star‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [tsengDiscSeq_succ]
        have hstep := thm41_one_step_contraction hne hclosed hconv hLip hStrong hK_lip hlam hlamL
          hx_sol (tsengDiscSeq K hne hclosed hconv F lam x₀ k)
        calc ‖tsengDiscStep K hne hclosed hconv F lam
                (tsengDiscSeq K hne hclosed hconv F lam x₀ k) - x_star‖
            ≤ r * ‖tsengDiscSeq K hne hclosed hconv F lam x₀ k - x_star‖ := hstep
          _ ≤ r * (r ^ k * ‖x₀ - x_star‖) := mul_le_mul_of_nonneg_left ih hr_nn
          _ = r ^ (k + 1) * ‖x₀ - x_star‖ := by ring
  refine ⟨x_star, hx_sol, huniq, hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hr_pow : Filter.Tendsto (fun k : ℕ ↦ r ^ k * ‖x₀ - x_star‖) Filter.atTop
      (𝓝 (0 * ‖x₀ - x_star‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const _
  rw [zero_mul] at hr_pow
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hr_pow

/-- Active nontrivial joint-domain witness for the discrete Tseng QVI convergence theorem on
`EuclideanSpace ℝ (Fin 2)` with `F(z₀, z₁) = (2 z₀, 3 z₁)` (`L = 3`, `ρ = 2`), moving ball
`K(z) = (1 / 10) • z +ᵥ closedBall 0 1` (`l = 1 / 10`), and step size `λ = 1 / 4`:
`tsengDiscRate 3 2 (1 / 10) (1 / 4) < 1` and the discrete Tseng QVI iterates converge linearly to
the unique QVI solution for every `x₀`. -/
theorem thm41_nontrivial_witness :
    tsengDiscRate 3 2 (1 / 10) (1 / 4) < 1 ∧
      ∃ x_star : EuclideanSpace ℝ (Fin 2),
        IsQVISol
          (fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1]) x_star ∧
        (∃ (hne : _) (hclosed : _) (hconv : _),
          ∀ x₀ : EuclideanSpace ℝ (Fin 2),
            (∀ k : ℕ, ‖tsengDiscSeq
                (fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
                hne hclosed hconv
                (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1])
                (1 / 4) x₀ k - x_star‖ ≤
                tsengDiscRate 3 2 (1 / 10) (1 / 4) ^ k * ‖x₀ - x_star‖) ∧
              Filter.Tendsto
                (tsengDiscSeq
                  (fun z ↦
                    ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
                  hne hclosed hconv
                  (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1])
                  (1 / 4) x₀)
                Filter.atTop (𝓝 x_star)) := by
  have hr_lt : tsengDiscRate 3 2 (1 / 10) (1 / 4) < 1 := by
    rw [tsengDiscRate_def]
    have hω : MonotoneOperator.tsengContractionRate 2 3 (1 / 4) = 7 / 23 := by
      rw [MonotoneOperator.tsengContractionRate_def]
      norm_num
    rw [hω]
    have h1 : Real.sqrt (1 - 7 / 23 : ℝ) < 9 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : Real.sqrt (1 - 2 * (1 / 4 : ℝ) * 2 + (1 / 4 : ℝ) ^ 2 * 3 ^ 2) < 4 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let K : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ B
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have hB_conv : Convex ℝ B := convex_closedBall 0 1
  have hne : ∀ x, (K x).Nonempty := fun x ↦ Optimization.nonempty_vadd hB_ne ((1 / 10 : ℝ) • x)
  have hclosed : ∀ x, IsClosed (K x) := fun x ↦
    (Optimization.isComplete_vadd hB_closed.isComplete ((1 / 10 : ℝ) • x)).isClosed
  have hconv : ∀ x, Convex ℝ (K x) := fun x ↦ hB_conv.vadd ((1 / 10 : ℝ) • x)
  have hLip : IsLipschitzOp (3 : ℝ) F := by
    refine ⟨by norm_num, fun x y ↦ ?_⟩
    have hsq : ‖F x - F y‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, F, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      nlinarith
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
  have hStrong : IsStronglyMonotoneOp (2 : ℝ) F := by
    refine ⟨by norm_num, fun x _ y _ ↦ ?_⟩
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Fin.isValue, PiLp.sub_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, F,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ (1 / 10 : ℝ) * ‖x - y‖ := by
    intro x y z
    have h := Optimization.norm_hilbertProjection_vadd_sub_le hB_ne hB_closed.isComplete hB_conv
      ((1 / 10 : ℝ) • x) ((1 / 10 : ℝ) • y) z (hne x) (hclosed x).isComplete (hconv x)
      (hne y) (hclosed y).isComplete (hconv y)
    rwa [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  obtain ⟨x_star, hx_sol, -⟩ :=
    Optimization.existsUnique_isQuasiVariationalInequalitySol_fin2_witness
  refine ⟨hr_lt, x_star, hx_sol, hne, hclosed, hconv, fun x₀ ↦ ?_⟩
  obtain ⟨x_star', _, huniq, hseq, htend⟩ :=
    thm41_linear_convergence hne hclosed hconv hLip hStrong (by norm_num : (0 : ℝ) ≤ 1 / 10)
      hK_lip (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) * 3 < 1) hr_lt x₀
  obtain rfl := huniq x_star hx_sol
  exact ⟨hseq, htend⟩

end Theorem41

section Example1

/-- Real Hilbert sequence space `ℓ² = lp (fun _ : ℕ ↦ ℝ) 2`. -/
abbrev EllTwo : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Square-summability of `k ↦ |Real.sin (x k)|` for any `x ∈ ℓ²`. -/
theorem memℓp_abs_sin (x : EllTwo) : Memℓp (fun k : ℕ ↦ |Real.sin (x k)|) 2 := by
  have hx : Memℓp (⇑x) 2 := lp.memℓp x
  refine hx.mono' fun k ↦ ?_
  simpa only [Real.norm_eq_abs, abs_abs] using Real.abs_sin_le_abs (x := x k)

/-- Nonlinear operator `F(x) = α • x + |sin x|` on `ℓ²` (`α > 1`). -/
@[expose] noncomputable def ex1Operator (α : ℝ) (x : EllTwo) : EllTwo :=
  α • x + ⟨fun k ↦ |Real.sin (x k)|, memℓp_abs_sin x⟩

/-- Definitional equality for `ex1Operator`. -/
theorem ex1Operator_def (α : ℝ) (x : EllTwo) :
    ex1Operator α x = α • x + ⟨fun k ↦ |Real.sin (x k)|, memℓp_abs_sin x⟩ :=
  rfl

/-- Definitional coordinate evaluation of `ex1Operator`. -/
@[simp, grind =]
theorem ex1Operator_apply (α : ℝ) (x : EllTwo) (k : ℕ) :
    ex1Operator α x k = α * x k + |Real.sin (x k)| :=
  rfl

private lemma abs_sin_sub_abs_sin_le (u v : ℝ) :
    |(|Real.sin u| - |Real.sin v|)| ≤ |u - v| :=
  (abs_abs_sub_abs_le_abs_sub (Real.sin u) (Real.sin v)).trans (Real.abs_sin_sub_sin_le u v)

private lemma norm_abs_sin_sub_le (x y : EllTwo) :
    ‖(⟨fun k ↦ |Real.sin (x k)|, memℓp_abs_sin x⟩ : EllTwo) -
        ⟨fun k ↦ |Real.sin (y k)|, memℓp_abs_sin y⟩‖ ≤ ‖x - y‖ := by
  let sx : EllTwo := ⟨fun k ↦ |Real.sin (x k)|, memℓp_abs_sin x⟩
  let sy : EllTwo := ⟨fun k ↦ |Real.sin (y k)|, memℓp_abs_sin y⟩
  have hcoord : ∀ k : ℕ, ‖(sx - sy) k‖ ≤ ‖(x - y) k‖ := fun k ↦ by
    simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, sx, sy] using
      abs_sin_sub_abs_sin_le (x k) (y k)
  exact lp.norm_mono (by norm_num) hcoord

/-- The operator `ex1Operator α` is `(α + 1)`-Lipschitz continuous on `ℓ²` for `α > 1`. -/
theorem ex1Operator_lipschitz {α : ℝ} (hα : 1 < α) :
    IsLipschitzOp (α + 1) (ex1Operator α) := by
  refine ⟨by linarith, fun x y ↦ ?_⟩
  let sx : EllTwo := ⟨fun k ↦ |Real.sin (x k)|, memℓp_abs_sin x⟩
  let sy : EllTwo := ⟨fun k ↦ |Real.sin (y k)|, memℓp_abs_sin y⟩
  have hsin_le : ‖sx - sy‖ ≤ ‖x - y‖ := norm_abs_sin_sub_le x y
  have hdiff : ex1Operator α x - ex1Operator α y = α • (x - y) + (sx - sy) := by
    ext k
    simp only [lp.coeFn_sub, Pi.sub_apply, ex1Operator_apply, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, sx, sy]
    ring
  calc ‖ex1Operator α x - ex1Operator α y‖
      = ‖α • (x - y) + (sx - sy)‖ := by rw [hdiff]
    _ ≤ ‖α • (x - y)‖ + ‖sx - sy‖ := norm_add_le _ _
    _ = α * ‖x - y‖ + ‖sx - sy‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    _ ≤ α * ‖x - y‖ + ‖x - y‖ := by linarith
    _ = (α + 1) * ‖x - y‖ := by ring

/-- The operator `ex1Operator α` is `(α - 1)`-strongly monotone on `ℓ²` for `α > 1`. -/
theorem ex1Operator_stronglyMonotone {α : ℝ} (hα : 1 < α) :
    IsStronglyMonotoneOp (α - 1) (ex1Operator α) := by
  rw [isStronglyMonotoneOp_iff]
  refine ⟨by linarith, fun x y ↦ ?_⟩
  let sx : EllTwo := ⟨fun k ↦ |Real.sin (x k)|, memℓp_abs_sin x⟩
  let sy : EllTwo := ⟨fun k ↦ |Real.sin (y k)|, memℓp_abs_sin y⟩
  have hdiff : ex1Operator α x - ex1Operator α y = α • (x - y) + (sx - sy) := by
    ext k
    simp only [lp.coeFn_sub, Pi.sub_apply, ex1Operator_apply, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, sx, sy]
    ring
  have hsin_le : ‖sx - sy‖ ≤ ‖x - y‖ := norm_abs_sin_sub_le x y
  have hcs : -‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (sx - sy) := by
    have hle : inner ℝ (x - y) (-(sx - sy)) ≤ ‖x - y‖ * ‖-(sx - sy)‖ :=
      real_inner_le_norm (x - y) (-(sx - sy))
    rw [inner_neg_right, norm_neg] at hle
    have hmul : ‖x - y‖ * ‖sx - sy‖ ≤ ‖x - y‖ ^ 2 := by
      calc ‖x - y‖ * ‖sx - sy‖ ≤ ‖x - y‖ * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left hsin_le (norm_nonneg _)
        _ = ‖x - y‖ ^ 2 := (sq _).symm
    linarith
  rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- Constraint set `K(x) = {y ∈ ℓ² | x 0 / 10 ≤ y 0 ∧ ∀ k ≥ 1, y k = 0}` on `ℓ²`. -/
@[expose] def ex1Constraint (x : EllTwo) : Set EllTwo :=
  {y : EllTwo | x 0 / 10 ≤ y 0 ∧ ∀ k : ℕ, 1 ≤ k → y k = 0}

/-- Definitional equality for `ex1Constraint`. -/
theorem ex1Constraint_def (x : EllTwo) :
    ex1Constraint x = {y : EllTwo | x 0 / 10 ≤ y 0 ∧ ∀ k : ℕ, 1 ≤ k → y k = 0} :=
  rfl

/-- Definitional membership characterization of `ex1Constraint`. -/
@[simp, grind =]
theorem mem_ex1Constraint_iff (x y : EllTwo) :
    y ∈ ex1Constraint x ↔ x 0 / 10 ≤ y 0 ∧ ∀ k : ℕ, 1 ≤ k → y k = 0 :=
  Iff.rfl

/-- Each set `ex1Constraint x` on `ℓ²` is nonempty. -/
theorem ex1Constraint_nonempty (x : EllTwo) : (ex1Constraint x).Nonempty := by
  refine ⟨lp.single 2 0 (x 0 / 10), ?_⟩
  simp only [mem_ex1Constraint_iff, lp.coeFn_single, Pi.single_eq_same]
  refine ⟨le_rfl, fun k hk ↦ ?_⟩
  exact Pi.single_eq_of_ne (by omega) _

/-- Each set `ex1Constraint x` is closed in `ℓ²`. -/
theorem ex1Constraint_isClosed (x : EllTwo) : IsClosed (ex1Constraint x) := by
  have h0 : IsClosed {y : EllTwo | x 0 / 10 ≤ y 0} :=
    isClosed_le continuous_const ((lp.coordProj (𝕜 := ℝ) (H := ℝ) 0).continuous)
  have hrest : IsClosed {y : EllTwo | ∀ k : ℕ, 1 ≤ k → y k = 0} := by
    have heq : {y : EllTwo | ∀ k : ℕ, 1 ≤ k → y k = 0} =
        ⋂ (k : ℕ) (_ : 1 ≤ k), {y : EllTwo | y k = 0} := by
      ext y
      simp
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (lp.coordProj (𝕜 := ℝ) (H := ℝ) k).continuous continuous_const
  simpa [ex1Constraint, Set.ofPred_and] using h0.inter hrest

/-- Each set `ex1Constraint x` is convex in `ℓ²`. -/
theorem ex1Constraint_convex (x : EllTwo) : Convex ℝ (ex1Constraint x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  simp only [mem_ex1Constraint_iff, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hy₁ hy₂ ⊢
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have h1 : a * (x 0 / 10) ≤ a * y₁ 0 := mul_le_mul_of_nonneg_left hy₁.1 ha
    have h2 : b * (x 0 / 10) ≤ b * y₂ 0 := mul_le_mul_of_nonneg_left hy₂.1 hb
    calc x 0 / 10 = (a + b) * (x 0 / 10) := by rw [hab, one_mul]
      _ = a * (x 0 / 10) + b * (x 0 / 10) := by ring
      _ ≤ a * y₁ 0 + b * y₂ 0 := add_le_add h1 h2
  · rw [hy₁.2 k hk, hy₂.2 k hk, mul_zero, mul_zero, add_zero]

/-- Explicit closed-form metric projection onto `ex1Constraint x`, matching the three-branch
formula:
- `z` if `z ∈ ex1Constraint x`,
- `(x 0 / 10, 0, 0, ...)` if `z 0 < x 0 / 10`,
- `(z 0, 0, 0, ...)` otherwise. -/
@[expose] noncomputable def ex1Proj (x z : EllTwo) : EllTwo :=
  lp.single 2 0 (max (z 0) (x 0 / 10))

/-- Definitional equality for `ex1Proj`. -/
theorem ex1Proj_def (x z : EllTwo) :
    ex1Proj x z = lp.single 2 0 (max (z 0) (x 0 / 10)) :=
  rfl

/-- Verification that `ex1Proj x z` equals the three-branch formula onto `ex1Constraint x`. -/
theorem ex1Proj_cases (x z : EllTwo) :
    (z ∈ ex1Constraint x → ex1Proj x z = z) ∧
      (z ∉ ex1Constraint x → z 0 < x 0 / 10 → ex1Proj x z = lp.single 2 0 (x 0 / 10)) ∧
      (z ∉ ex1Constraint x → x 0 / 10 ≤ z 0 → ex1Proj x z = lp.single 2 0 (z 0)) := by
  refine ⟨fun hz ↦ ?_, fun _ hlt ↦ ?_, fun _ hle ↦ ?_⟩
  · ext k
    rcases k with _ | k
    · simp [ex1Proj, max_eq_left hz.1]
    · simp [ex1Proj, hz.2 (k + 1) (by omega), Pi.single_eq_of_ne]
  · simp [ex1Proj, max_eq_right hlt.le]
  · simp [ex1Proj, max_eq_left hle]

/-- `ex1Proj x z` coincides with the Hilbert metric projection `proj (ex1Constraint x) ... z`. -/
theorem ex1Proj_eq_proj (x z : EllTwo) :
    ex1Proj x z =
      proj (ex1Constraint x) (ex1Constraint_nonempty x) (ex1Constraint_isClosed x)
        (ex1Constraint_convex x) z := by
  rw [proj_def, GameTheory.eq_hilbertProjection_iff]
  refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun y hy ↦ ?_⟩
  · simp [ex1Proj]
  · simp [ex1Proj, Pi.single_eq_of_ne (by omega : k ≠ 0)]
  · have hinner : inner ℝ (z - ex1Proj x z) (y - ex1Proj x z) =
        (z 0 - max (z 0) (x 0 / 10)) * (y 0 - max (z 0) (x 0 / 10)) := by
      rw [lp.inner_eq_tsum]
      have hterm : ∀ k : ℕ, k ≠ 0 →
          inner ℝ ((z - ex1Proj x z) k) ((y - ex1Proj x z) k) = 0 := fun k hk ↦ by
        simp [ex1Proj, Pi.single_eq_of_ne hk, hy.2 k (Nat.pos_of_ne_zero hk)]
      rw [tsum_eq_single 0 hterm]
      simp [ex1Proj, RCLike.inner_apply, mul_comm]
    rw [hinner]
    rcases le_total (z 0) (x 0 / 10) with hle | hge
    · rw [max_eq_right hle]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hy.1)
    · rw [max_eq_left hge, sub_self, zero_mul]

/-- Uniform `(1 / 10)`-Lipschitz continuity of `x ↦ P_{ex1Constraint x}(z)`. -/
theorem ex1Proj_lipschitz (x y z : EllTwo) :
    ‖proj (ex1Constraint x) (ex1Constraint_nonempty x) (ex1Constraint_isClosed x)
          (ex1Constraint_convex x) z -
        proj (ex1Constraint y) (ex1Constraint_nonempty y) (ex1Constraint_isClosed y)
          (ex1Constraint_convex y) z‖ ≤ (1 / 10 : ℝ) * ‖x - y‖ := by
  rw [← ex1Proj_eq_proj x z, ← ex1Proj_eq_proj y z]
  have hsingle : ex1Proj x z - ex1Proj y z =
      lp.single 2 0 (max (z 0) (x 0 / 10) - max (z 0) (y 0 / 10)) := by
    ext k
    rcases k with _ | k <;> simp [ex1Proj, Pi.single_eq_of_ne]
  rw [hsingle, lp.norm_single (by norm_num)]
  have hmax : |max (z 0) (x 0 / 10) - max (z 0) (y 0 / 10)| ≤ |x 0 / 10 - y 0 / 10| := by
    rcases le_total (z 0) (x 0 / 10) with hx | hx <;>
      rcases le_total (z 0) (y 0 / 10) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (x - y) 0
  calc ‖max (z 0) (x 0 / 10) - max (z 0) (y 0 / 10)‖
      = |max (z 0) (x 0 / 10) - max (z 0) (y 0 / 10)| := Real.norm_eq_abs _
    _ ≤ |x 0 / 10 - y 0 / 10| := hmax
    _ = (1 / 10 : ℝ) * |x 0 - y 0| := by
        rw [show x 0 / 10 - y 0 / 10 = (1 / 10 : ℝ) * (x 0 - y 0) by ring, abs_mul,
          abs_of_pos (by norm_num)]
    _ ≤ (1 / 10 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord (by norm_num)

/-- In the `ℓ²` sequence-space model (`α > 1`), `0 : ℓ²` is the unique solution of
`QVI(ex1Constraint, ex1Operator α)`, characterized by
`IsQVISol ex1Constraint (ex1Operator α) x ↔ x = 0`. -/
theorem ex1_unique_sol {α : ℝ} (hα : 1 < α) (x : EllTwo) :
    IsQVISol ex1Constraint (ex1Operator α) x ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hmem := hx.mem
    have hx0_nn : 0 ≤ x 0 := by
      have := hmem.1
      linarith
    let y₀ : EllTwo := lp.single 2 0 (x 0 / 10)
    have hy_mem : y₀ ∈ ex1Constraint x := by
      refine ⟨by simp [y₀], fun k hk ↦ ?_⟩
      change (lp.single 2 0 (x 0 / 10) : EllTwo) k = 0
      rw [lp.coeFn_single, Pi.single_eq_of_ne (by omega : k ≠ 0)]
    have hvi := hx.inner_nonneg hy_mem
    have hinner : inner ℝ (ex1Operator α x) (y₀ - x) =
        (α * x 0 + |Real.sin (x 0)|) * (x 0 / 10 - x 0) := by
      rw [lp.inner_eq_tsum]
      have hterm : ∀ k : ℕ, k ≠ 0 →
          inner ℝ (ex1Operator α x k) ((y₀ - x) k) = 0 := fun k hk ↦ by
        have hsub0 : (y₀ - x) k = 0 := by
          simp [y₀, Pi.single_eq_of_ne hk, hmem.2 k (Nat.pos_of_ne_zero hk)]
        rw [hsub0, inner_zero_right]
      rw [tsum_eq_single 0 hterm]
      simp [y₀, RCLike.inner_apply, mul_comm]
    rw [hinner] at hvi
    have hx0_zero : x 0 = 0 := by
      by_contra hne0
      have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0_nn (Ne.symm hne0)
      have hpos : 0 < α * x 0 + |Real.sin (x 0)| :=
        add_pos_of_pos_of_nonneg (mul_pos (by linarith) hx0_pos) (abs_nonneg _)
      have hneg : x 0 / 10 - x 0 < 0 := by linarith
      linarith [mul_neg_of_pos_of_neg hpos hneg]
    ext k
    rcases k with _ | k
    · simpa using hx0_zero
    · exact hmem.2 (k + 1) (by omega)
  · rintro rfl
    refine ⟨⟨by simp, fun _ _ ↦ rfl⟩, fun y _ ↦ ?_⟩
    have h0 : ex1Operator α 0 = 0 := by
      ext k
      simp [ex1Operator]
    rw [h0, inner_zero_left]

/-- At `α = 2` (`L = 3`, `ρ = 1`, `γ = 3`), the projection Lipschitz constant `l = 1 / 10` exceeds
the Noor–Oettli threshold `(3 * (3 + √8))⁻¹ ≈ 0.0572`, while staying strictly below the inverse
condition number `1 / 3`. -/
theorem ex1_alpha2_exceeds_noorOettli :
    Optimization.noorOettliThreshold (3 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 3 := by
  refine ⟨?_, by norm_num⟩
  rw [Optimization.noorOettliThreshold_eq_one_sub_sqrt (by norm_num)]
  have hlt : (9 / 10 : ℝ) < Real.sqrt (1 - 1 / (3 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end Example1

section MovingSetProp2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Translation identity for the Hilbert metric projection onto a shifted nonempty closed convex
set: `P_{m(x) +ᵥ K}(z) = m x + P_K(z - m x)`. -/
theorem lemma4_moving_proj {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (m : H → H) (x z : H)
    (hne' : (m x +ᵥ K).Nonempty := Optimization.nonempty_vadd hne (m x))
    (hclosed' : IsClosed (m x +ᵥ K) :=
      (Optimization.isComplete_vadd hclosed.isComplete (m x)).isClosed)
    (hconv' : Convex ℝ (m x +ᵥ K) := hconv.vadd (m x)) :
    proj (m x +ᵥ K) hne' hclosed' hconv' z = m x + proj K hne hclosed hconv (z - m x) := by
  simpa only [proj_def] using
    Optimization.hilbertProjection_vadd hne hclosed.isComplete hconv (m x) z hne'
      hclosed'.isComplete hconv'

/-- Triangle-inequality `(2 * β)`-Lipschitz dependence of the moving-set projection: if
`m : H → H` is `β`-Lipschitz, then `‖P_{m x +ᵥ K}(z) - P_{m y +ᵥ K}(z)‖ ≤ (2 * β) * ‖x - y‖`. -/
theorem remark6_moving_proj_two_mul {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {m : H → H} {β : ℝ} (hm_lip : ∀ x y : H, ‖m x - m y‖ ≤ β * ‖x - y‖)
    (x y z : H)
    (hnex : (m x +ᵥ K).Nonempty := Optimization.nonempty_vadd hne (m x))
    (hclosedx : IsClosed (m x +ᵥ K) :=
      (Optimization.isComplete_vadd hclosed.isComplete (m x)).isClosed)
    (hconvx : Convex ℝ (m x +ᵥ K) := hconv.vadd (m x))
    (hney : (m y +ᵥ K).Nonempty := Optimization.nonempty_vadd hne (m y))
    (hclosedy : IsClosed (m y +ᵥ K) :=
      (Optimization.isComplete_vadd hclosed.isComplete (m y)).isClosed)
    (hconvy : Convex ℝ (m y +ᵥ K) := hconv.vadd (m y)) :
    ‖proj (m x +ᵥ K) hnex hclosedx hconvx z - proj (m y +ᵥ K) hney hclosedy hconvy z‖ ≤
      (2 * β) * ‖x - y‖ := by
  have h1 := Optimization.norm_hilbertProjection_vadd_sub_le_two_mul hne hclosed.isComplete hconv
    (m x) (m y) z hnex hclosedx.isComplete hconvx hney hclosedy.isComplete hconvy
  have h2 : 2 * ‖m x - m y‖ ≤ (2 * β) * ‖x - y‖ := by
    calc 2 * ‖m x - m y‖ ≤ 2 * (β * ‖x - y‖) := mul_le_mul_of_nonneg_left (hm_lip x y) (by norm_num)
      _ = (2 * β) * ‖x - y‖ := by ring
  simpa only [proj_def] using h1.trans h2

/-- Sharp `β`-Lipschitz dependence of the moving-set projection via firm non-expansiveness: if
`m : H → H` is `β`-Lipschitz, then `‖P_{m x +ᵥ K}(z) - P_{m y +ᵥ K}(z)‖ ≤ β * ‖x - y‖`. -/
theorem remark6_moving_proj_sharp {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {m : H → H} {β : ℝ} (hm_lip : ∀ x y : H, ‖m x - m y‖ ≤ β * ‖x - y‖)
    (x y z : H)
    (hnex : (m x +ᵥ K).Nonempty := Optimization.nonempty_vadd hne (m x))
    (hclosedx : IsClosed (m x +ᵥ K) :=
      (Optimization.isComplete_vadd hclosed.isComplete (m x)).isClosed)
    (hconvx : Convex ℝ (m x +ᵥ K) := hconv.vadd (m x))
    (hney : (m y +ᵥ K).Nonempty := Optimization.nonempty_vadd hne (m y))
    (hclosedy : IsClosed (m y +ᵥ K) :=
      (Optimization.isComplete_vadd hclosed.isComplete (m y)).isClosed)
    (hconvy : Convex ℝ (m y +ᵥ K) := hconv.vadd (m y)) :
    ‖proj (m x +ᵥ K) hnex hclosedx hconvx z - proj (m y +ᵥ K) hney hclosedy hconvy z‖ ≤
      β * ‖x - y‖ := by
  have h1 := Optimization.norm_hilbertProjection_vadd_sub_le hne hclosed.isComplete hconv
    (m x) (m y) z hnex hclosedx.isComplete hconvx hney hclosedy.isComplete hconvy
  simpa only [proj_def] using h1.trans (hm_lip x y)

omit [CompleteSpace H] in
/-- Unsatisfiability of `(1 + thetaConst L ρ (2 * β) λ) * (1 + λ * L) < 2 * √(1 - β ^ 2 + β) - 1`:
on every nontrivial Hilbert space `H`, if `F` is `L`-Lipschitz and `ρ`-strongly monotone,
`0 ≤ β`, and `0 < λ`, then the inequality fails. -/
theorem prop2_hyp_unsatisfiable [Nontrivial H] {L ρ β lam : ℝ} {F : H → H}
    (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F) (hβ : 0 ≤ β)
    (hlam : 0 < lam) :
    ¬ ((1 + thetaConst L ρ (2 * β) lam) * (1 + lam * L) <
        2 * Real.sqrt (1 - β ^ 2 + β) - 1) := by
  have hρL := strongMonotonicity_le_lipschitz hLip hStrong
  have hge := two_le_one_add_mul_one_add_thetaConst hStrong.1 hρL (by linarith : 0 ≤ 2 * β) hlam
  have hsqrt_le : 2 * Real.sqrt (1 - β ^ 2 + β) ≤ 3 := by
    have h9 : 1 - β ^ 2 + β ≤ 9 / 4 := by nlinarith [sq_nonneg (β - 1 / 2)]
    have hsq : Real.sqrt (1 - β ^ 2 + β) ≤ Real.sqrt (9 / 4) := Real.sqrt_le_sqrt h9
    have hval : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hcomm : (1 + thetaConst L ρ (2 * β) lam) * (1 + lam * L) =
      (1 + lam * L) * (1 + thetaConst L ρ (2 * β) lam) := mul_comm _ _
  linarith

/-- Direct one-step linear contraction on `ℓ²` at parameters `α = 2` and `λ = 1 / 10`: for every
`x₀ : ℓ²`, `‖tsengDiscSeq ... 2 (1 / 10) x₀ k‖ ≤ (17 / 20) ^ k * ‖x₀‖` and the sequence converges
to `0`. -/
theorem ex1_alpha2_disc_converges (x₀ : EllTwo) :
    (∀ k : ℕ, ‖tsengDiscSeq ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
        ex1Constraint_convex (ex1Operator 2) (1 / 10) x₀ k‖ ≤
        (17 / 20 : ℝ) ^ k * ‖x₀‖) ∧
      Filter.Tendsto (tsengDiscSeq ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
        ex1Constraint_convex (ex1Operator 2) (1 / 10) x₀) Filter.atTop (𝓝 0) := by
  have hstep : ∀ x : EllTwo,
      ‖tsengDiscStep ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
          ex1Constraint_convex (ex1Operator 2) (1 / 10) x‖ ≤ (17 / 20 : ℝ) * ‖x‖ := by
    intro x
    let y := tsengDiscY ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
      ex1Constraint_convex (ex1Operator 2) (1 / 10) x
    have hy_eq : y = ex1Proj x (x - (1 / 10 : ℝ) • ex1Operator 2 x) :=
      (ex1Proj_eq_proj x _).symm
    let y0 : ℝ := max (x 0 - (1 / 10 : ℝ) * (2 * x 0 + |Real.sin (x 0)|)) (x 0 / 10)
    have hy_coord0 : y 0 = y0 := by
      rw [hy_eq, ex1Proj_def, lp.coeFn_single, Pi.single_eq_same]
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        ex1Operator_apply, y0, one_div]
    have hy_coord_pos : ∀ k : ℕ, 1 ≤ k → y k = 0 := fun k hk ↦ by
      rw [hy_eq, ex1Proj_def, lp.coeFn_single, Pi.single_eq_of_ne (by omega)]
    let next := tsengDiscStep ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
      ex1Constraint_convex (ex1Operator 2) (1 / 10) x
    have h0_bound : |next 0| ≤ (17 / 20 : ℝ) * |x 0| := by
      have hnext0 : next 0 =
          y0 + (1 / 10 : ℝ) * ((2 * x 0 + |Real.sin (x 0)|) - (2 * y0 + |Real.sin y0|)) := by
        change (y + (1 / 10 : ℝ) • (ex1Operator 2 x - ex1Operator 2 y)) 0 = _
        simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.coeFn_sub, Pi.sub_apply, ex1Operator_apply, hy_coord0]
      have hsin_diff : |(|Real.sin (x 0)| - |Real.sin y0|)| ≤ |x 0 - y0| :=
        abs_sin_sub_abs_sin_le (x 0) y0
      have hnext_rew : next 0 = (4 / 5 : ℝ) * y0 + (1 / 5 : ℝ) * x 0 +
          (1 / 10 : ℝ) * (|Real.sin (x 0)| - |Real.sin y0|) := by
        linarith
      rcases le_total 0 (x 0) with hx0 | hx0
      · have hsin_x_le : |Real.sin (x 0)| ≤ x 0 := by
          simpa [abs_of_nonneg hx0] using Real.abs_sin_le_abs (x := x 0)
        have hsin_x_nn : 0 ≤ |Real.sin (x 0)| := abs_nonneg _
        have hy0_def : y0 = (4 / 5 : ℝ) * x 0 - (1 / 10 : ℝ) * |Real.sin (x 0)| := by
          dsimp only [y0]
          rw [max_eq_left (by linarith)]
          ring
        have hy0_nn : 0 ≤ y0 := by linarith
        have hsin_y_nn : 0 ≤ |Real.sin y0| := abs_nonneg _
        have hsin_y_le : |Real.sin y0| ≤ y0 := by
          simpa [abs_of_nonneg hy0_nn] using Real.abs_sin_le_abs (x := y0)
        have hupper : next 0 ≤ (17 / 20 : ℝ) * x 0 := by
          have h1 : next 0 = (21 / 25 : ℝ) * x 0 + (1 / 50 : ℝ) * |Real.sin (x 0)| -
              (1 / 10 : ℝ) * |Real.sin y0| := by
            rw [hnext_rew, hy0_def]
            ring
          have hkey : 2 * |Real.sin (x 0)| ≤ x 0 + 10 * |Real.sin y0| := by
            rcases le_total (x 0) 2 with hx2 | hx2
            · have hy0_ge : (7 / 10 : ℝ) * x 0 ≤ y0 := by linarith
              have hy0_le : y0 ≤ 8 / 5 := by linarith
              have hsin_half : (1 / 2 : ℝ) * y0 ≤ |Real.sin y0| := by
                rcases eq_or_lt_of_le hy0_nn with hy0_zero | hy0_pos
                · rw [← hy0_zero]
                  simp
                · have hcube : y0 - y0 ^ 3 / 6 < Real.sin y0 := Real.sin_gt_sub_cube hy0_pos
                  have hy_sq : y0 ^ 2 ≤ 3 := by nlinarith
                  have hhalf_le : (1 / 2 : ℝ) * y0 ≤ y0 - y0 ^ 3 / 6 := by nlinarith
                  exact (hhalf_le.trans hcube.le).trans (le_abs_self _)
              linarith
            · have hsin_one : |Real.sin (x 0)| ≤ 1 := Real.abs_sin_le_one (x 0)
              linarith
          linarith
        have hlower : -(17 / 20 : ℝ) * x 0 ≤ next 0 := by linarith
        rw [abs_le, abs_of_nonneg hx0]
        exact ⟨by linarith, hupper⟩
      · have hy0_def : y0 = x 0 / 10 := by
          dsimp only [y0]
          have hsin_x_le : |Real.sin (x 0)| ≤ -x 0 := by
            simpa [abs_of_nonpos hx0] using Real.abs_sin_le_abs (x := x 0)
          exact max_eq_right (by linarith [abs_nonneg (Real.sin (x 0))])
        have hsin_x_nn : 0 ≤ |Real.sin (x 0)| := abs_nonneg _
        have hsin_y_nn : 0 ≤ |Real.sin y0| := abs_nonneg _
        have hsin_x_le : |Real.sin (x 0)| ≤ -x 0 := by
          simpa [abs_of_nonpos hx0] using Real.abs_sin_le_abs (x := x 0)
        have hsin_y_le : |Real.sin y0| ≤ -y0 := by
          simpa [abs_of_nonpos (by linarith : y0 ≤ 0)] using Real.abs_sin_le_abs (x := y0)
        have hupper : next 0 ≤ -(17 / 20 : ℝ) * x 0 := by linarith
        have hlower : (17 / 20 : ℝ) * x 0 ≤ next 0 := by linarith
        rw [abs_le, abs_of_nonpos hx0]
        exact ⟨by linarith, by linarith⟩
    have htail_bound : ∀ k : ℕ, 1 ≤ k → |next k| ≤ (17 / 20 : ℝ) * |x k| := by
      intro k hk
      let s : ℝ := |Real.sin (x k)|
      have hnextk : next k = (1 / 10 : ℝ) * (2 * x k + s) := by
        change (y + (1 / 10 : ℝ) • (ex1Operator 2 x - ex1Operator 2 y)) k = _
        simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.coeFn_sub, Pi.sub_apply, ex1Operator_apply, hy_coord_pos k hk, mul_zero,
          Real.sin_zero, abs_zero, add_zero, sub_zero, zero_add, s]
      have hsin_k : s ≤ |x k| := Real.abs_sin_le_abs (x := x k)
      have htri : |2 * x k + s| ≤ 3 * |x k| := by
        have habs : |2 * x k + s| ≤ |2 * x k| + |s| := abs_add_le _ _
        have hs : |s| = s := abs_of_nonneg (abs_nonneg _)
        have h2x : |2 * x k| = 2 * |x k| := by rw [abs_mul, abs_of_pos (by norm_num)]
        linarith
      calc |next k| = |(1 / 10 : ℝ) * (2 * x k + s)| := by rw [hnextk]
        _ = (1 / 10 : ℝ) * |2 * x k + s| := by
            rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 10 : ℝ) * (3 * |x k|) := mul_le_mul_of_nonneg_left htri (by norm_num)
        _ ≤ (17 / 20 : ℝ) * |x k| := by nlinarith [abs_nonneg (x k)]
    have hcoord : ∀ k : ℕ, ‖next k‖ ≤ ‖((17 / 20 : ℝ) • x) k‖ := fun k ↦ by
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (show (0 : ℝ) < 17 / 20 by norm_num)]
      rcases k with _ | k
      · exact h0_bound
      · exact htail_bound (k + 1) (by omega)
    calc ‖next‖ ≤ ‖(17 / 20 : ℝ) • x‖ := lp.norm_mono (by norm_num) hcoord
      _ = (17 / 20 : ℝ) * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hbound : ∀ k : ℕ, ‖tsengDiscSeq ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
      ex1Constraint_convex (ex1Operator 2) (1 / 10) x₀ k‖ ≤ (17 / 20 : ℝ) ^ k * ‖x₀‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [tsengDiscSeq_succ]
        calc ‖tsengDiscStep ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
                ex1Constraint_convex (ex1Operator 2) (1 / 10)
                (tsengDiscSeq ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
                  ex1Constraint_convex (ex1Operator 2) (1 / 10) x₀ k)‖
            ≤ (17 / 20 : ℝ) * ‖tsengDiscSeq ex1Constraint ex1Constraint_nonempty
                ex1Constraint_isClosed ex1Constraint_convex (ex1Operator 2) (1 / 10) x₀ k‖ :=
              hstep _
          _ ≤ (17 / 20 : ℝ) * ((17 / 20 : ℝ) ^ k * ‖x₀‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (17 / 20 : ℝ) ^ (k + 1) * ‖x₀‖ := by ring
  refine ⟨hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hr_pow : Filter.Tendsto (fun k : ℕ ↦ (17 / 20 : ℝ) ^ k * ‖x₀‖) Filter.atTop
      (𝓝 (0 * ‖x₀‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at hr_pow
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hr_pow
  simpa only [sub_zero] using hbound k

/-- Verification that `tsengDiscRate 3 1 (1 / 10) (1 / 5) < 1` at `α = 2` (`L = 3`, `ρ = 1`,
`l = 1 / 10`, `λ = 1 / 5`), certifying linear convergence via `thm41_linear_convergence` on `ℓ²`.
-/
theorem ex1_alpha2_tsengDiscRate_witness (x₀ : EllTwo) :
    tsengDiscRate 3 1 (1 / 10) (1 / 5) < 1 ∧
      (∀ k : ℕ, ‖tsengDiscSeq ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
          ex1Constraint_convex (ex1Operator 2) (1 / 5) x₀ k‖ ≤
          tsengDiscRate 3 1 (1 / 10) (1 / 5) ^ k * ‖x₀‖) ∧
      Filter.Tendsto (tsengDiscSeq ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed
        ex1Constraint_convex (ex1Operator 2) (1 / 5) x₀) Filter.atTop (𝓝 0) := by
  have hr_lt : tsengDiscRate 3 1 (1 / 10) (1 / 5) < 1 := by
    rw [tsengDiscRate_def]
    have hω : MonotoneOperator.tsengContractionRate 1 3 (1 / 5) = 16 / 65 := by
      rw [MonotoneOperator.tsengContractionRate_def]
      norm_num
    rw [hω]
    have h1 : Real.sqrt (1 - 16 / 65 : ℝ) < 88 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : Real.sqrt (1 - 2 * (1 / 5 : ℝ) * 1 + (1 / 5 : ℝ) ^ 2 * 3 ^ 2) < 99 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hLip : IsLipschitzOp (3 : ℝ) (ex1Operator 2) := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using ex1Operator_lipschitz (α := 2) (by norm_num)
  have hStrong : IsStronglyMonotoneOp (1 : ℝ) (ex1Operator 2) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      ex1Operator_stronglyMonotone (α := 2) (by norm_num)
  have h0 : IsQVISol ex1Constraint (ex1Operator 2) 0 :=
    (ex1_unique_sol (α := 2) (by norm_num) 0).mpr rfl
  obtain ⟨x_star, _, huniq, hseq, htend⟩ := thm41_linear_convergence ex1Constraint_nonempty
    ex1Constraint_isClosed ex1Constraint_convex hLip hStrong (by norm_num : (0 : ℝ) ≤ 1 / 10)
    ex1Proj_lipschitz (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) * 3 < 1) hr_lt x₀
  obtain rfl := huniq 0 h0
  refine ⟨hr_lt, fun k ↦ ?_, htend⟩
  simpa only [sub_zero] using hseq k

/-- Repaired moving-set linear convergence: for `K(x) = m(x) +ᵥ C` with `C` nonempty closed
convex and `m` `β`-Lipschitz (`0 ≤ β`), if `F` is `L`-Lipschitz and `ρ`-strongly monotone, `0 < λ`,
`λ * L < 1`, and `tsengDiscRate L ρ β λ < 1`, then `QVI(fun x ↦ m x +ᵥ C, F)` admits a unique
solution `x*` and the discrete Tseng QVI algorithm converges linearly to `x*` at rate
`tsengDiscRate L ρ β λ`. -/
theorem prop2_linear_convergence {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {m : H → H} {F : H → H} {L ρ β lam : ℝ}
    (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F) (hβ : 0 ≤ β)
    (hm_lip : ∀ x y : H, ‖m x - m y‖ ≤ β * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (hr_lt : tsengDiscRate L ρ β lam < 1)
    (x₀ : H) :
    ∃ x_star : H,
      IsQVISol (fun x ↦ m x +ᵥ C) F x_star ∧
      (∀ y : H, IsQVISol (fun x ↦ m x +ᵥ C) F y → y = x_star) ∧
      (∀ k : ℕ, ‖tsengDiscSeq (fun x ↦ m x +ᵥ C) (fun x ↦ Optimization.nonempty_vadd hne (m x))
          (fun x ↦ (Optimization.isComplete_vadd hclosed.isComplete (m x)).isClosed)
          (fun x ↦ hconv.vadd (m x)) F lam x₀ k - x_star‖ ≤
          tsengDiscRate L ρ β lam ^ k * ‖x₀ - x_star‖) ∧
      Filter.Tendsto
        (tsengDiscSeq (fun x ↦ m x +ᵥ C) (fun x ↦ Optimization.nonempty_vadd hne (m x))
          (fun x ↦ (Optimization.isComplete_vadd hclosed.isComplete (m x)).isClosed)
          (fun x ↦ hconv.vadd (m x)) F lam x₀)
        Filter.atTop (𝓝 x_star) :=
  thm41_linear_convergence (fun x ↦ Optimization.nonempty_vadd hne (m x))
    (fun x ↦ (Optimization.isComplete_vadd hclosed.isComplete (m x)).isClosed)
    (fun x ↦ hconv.vadd (m x)) hLip hStrong hβ
    (fun x y z ↦ remark6_moving_proj_sharp hne hclosed hconv hm_lip x y z)
    hlam hlamL hr_lt x₀

/-- Active nontrivial joint-domain witness for moving-set discrete Tseng convergence on
`EuclideanSpace ℝ (Fin 2)` with `K(z) = (1 / 10) • z +ᵥ closedBall 0 1` (`β = 1 / 10`),
`F(z₀, z₁) = (2 z₀, 3 z₁)`, and `λ = 1 / 4`. -/
theorem prop2_nontrivial_witness :
    tsengDiscRate 3 2 (1 / 10) (1 / 4) < 1 ∧
      ∃ x_star : EuclideanSpace ℝ (Fin 2),
        IsQVISol
          (fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1]) x_star ∧
        (∃ (hne : _) (hclosed : _) (hconv : _),
          ∀ x₀ : EuclideanSpace ℝ (Fin 2),
            (∀ k : ℕ, ‖tsengDiscSeq
                (fun z ↦ ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
                hne hclosed hconv
                (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1])
                (1 / 4) x₀ k - x_star‖ ≤
                tsengDiscRate 3 2 (1 / 10) (1 / 4) ^ k * ‖x₀ - x_star‖) ∧
              Filter.Tendsto
                (tsengDiscSeq
                  (fun z ↦
                    ((1 / 10 : ℝ) • z) +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
                  hne hclosed hconv
                  (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, 3 * z 1])
                  (1 / 4) x₀)
                Filter.atTop (𝓝 x_star)) :=
  thm41_nontrivial_witness

end MovingSetProp2

end Papers.arxiv_2505_04102

end
