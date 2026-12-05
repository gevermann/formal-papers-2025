module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyi Li, Zichen Wang, Yifan Bai, Yunxi
   Duan, Yuqing Gao, Pengfei Hao, Zaiwen Wen, "Formalization of Algorithms for Optimization with
   Block Structures", arXiv:2503.18806, https://arxiv.org/abs/2503.18806. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18806.ADMM
public import Papers.arxiv_2503_18806.BCD

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Formalization Errata Counterexamples and Repaired Equivalences

This module collects compiling, genuine-carrier counterexamples demonstrating the exact statement
discrepancies found in `algorithm-formalization.tex`
(`arXiv:2503.18806`), alongside the corresponding sharp equivalences under standard Lean axioms.

## Main Results

- `prox_connection_converse_counterexample`: nonconvex `C^∞`, bounded-below counterexample to the
  unconditional equivalence `u ∈ prox_f(x) ↔ x - u ∈ ∂f(u)` (`eq: proximal connection`).
- `mem_proxSet_smul_iff_isMinOn_inv`, `bcd_ori_vs_prox_scaling_discrepancy`: exact variational
  equivalence for `proxSet (c • f) (x - c • g)` (`1 / (2 * c)` vs `c / 2` in `eq : BCD update ori`
  and `eq : BCD update`).
- `bcd_sufficient_descent_h_counterexample`, `bcd_sufficient_descent_factor_counterexample`:
  bounded PALM counterexamples showing both that `H` itself need not decrease and that the tight
  constant for `alg.psi` is `(γ - 1) * l / 2` rather than `(γ - 1) * l`
  (`thm: sufficient descent bcd` part 1).
- `bcd_subdiff_literal_counterexample`: counterexample to both the uninverted `c_{k-1}, d_{k-1}`
  formula and the mismatched `y^k` gradient argument in `lemma: BCD subdifferential`.
- `bcd_unbounded_kl_counterexample`: unbounded PALM counterexample showing that finite-length
  summability and convergence fail without boundedness of `{z^k}` (`thm: bounded length bcd`).
- `admm_optProblem_univ_counterexample`: counterexample showing that the literal unconstrained
  `univ` minimization in the `Opt_problem` code snippet excludes strictly convex constrained ADMM
  instances (`assumption: ADMM`).
-/

public section

namespace Papers.arxiv_2503_18806

open Filter Set
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Erratum 1: Proximal Connection Equivalence (`eq: proximal connection`) -/

section ProxErratum

/-- **Erratum 1 counterexample (`eq: proximal connection`, lines 284–290)**: for the `C^∞`,
bounded-below, nonconvex function `f t = (t^2 - 1)^2` on `ℝ`, `0 - 0 ∈ frechetSubdiff f 0` and
`0 - 0 ∈ limitingSubdiff f 0`, yet `0 ∉ proxSet f 0`. -/
theorem prox_connection_converse_counterexample :
    ∃ (f : ℝ → ℝ) (x u : ℝ),
      ContDiff ℝ ∞ f ∧
      BddBelow (f '' Set.univ) ∧
      x - u ∈ frechetSubdiff f u ∧
      x - u ∈ limitingSubdiff f u ∧
      u ∉ proxSet f x := by
  let f : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) ^ 2
  have hc : ContDiff ℝ ∞ f := ((contDiff_id.pow 2).sub contDiff_const).pow 2
  have hbd : BddBelow (f '' Set.univ) := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact sq_nonneg _⟩
  have hderiv : HasDerivAt f 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * 0) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).sub_const (1 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2)
        (2 * (0 ^ 2 - 1) ^ (2 - 1) * (2 * 0)) 0 := h1.pow 2
    simpa [f] using h2
  have hgrad : HasGradientAt f (0 : ℝ) 0 := hderiv.hasGradientAt'
  have hfmem : (0 : ℝ) - 0 ∈ frechetSubdiff f 0 := by
    rw [sub_zero, frechetSubdiff_eq_singleton_of_hasGradientAt hgrad, Set.mem_singleton_iff]
  have hlmem : (0 : ℝ) - 0 ∈ limitingSubdiff f 0 :=
    frechetSubdiff_subset_limitingSubdiff f 0 hfmem
  have hnot : (0 : ℝ) ∉ proxSet f 0 := by
    rw [mem_proxSet_iff]
    push Not
    refine ⟨1, ?_⟩
    simp only [f]
    norm_num
  exact ⟨f, 0, 0, hc, hbd, hfmem, hlmem, hnot⟩

end ProxErratum

/-! ### Erratum 2: Penalty/Stepsize Scaling in `eq : BCD update ori` vs `eq : BCD update` -/

section BCDScalingErratum

/-- Exact variational equivalence for `proxSet (c • f) (x - c • g)`: for `0 < c`, the proximal
update `u ∈ proxSet (c • f) (x - c • g)` characterizes minimizers of
`w ↦ f w + ⟪g, w - x⟫_ℝ + (1 / (2 * c)) * ‖w - x‖^2`, with quadratic coefficient `1 / (2 * c)`
rather than `c / 2` (`eq : BCD update ori`). -/
theorem mem_proxSet_smul_iff_isMinOn_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {c : ℝ} (hc : 0 < c) (x g u : E) :
    u ∈ proxSet (c • f) (x - c • g) ↔
      IsMinOn (fun w ↦ f w + ⟪g, w - x⟫_ℝ + (1 / (2 * c)) * ‖w - x‖ ^ 2) Set.univ u := by
  rw [mem_proxSet_iff, isMinOn_univ_iff]
  have hquad : ∀ w : E,
      c * f w + ‖w - (x - c • g)‖ ^ 2 / 2 =
        c * (f w + ⟪g, w - x⟫_ℝ + (1 / (2 * c)) * ‖w - x‖ ^ 2) + c ^ 2 * ‖g‖ ^ 2 / 2 := by
    intro w
    have hsub : w - (x - c • g) = (w - x) + c • g := by abel
    rw [hsub, norm_add_sq_real, real_inner_smul_right, real_inner_comm (w - x) g, norm_smul,
      Real.norm_of_nonneg hc.le, mul_pow]
    field_simp [hc.ne']
    ring
  simp only [Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun w ↦ ?_
  rw [hquad u, hquad w, add_le_add_iff_right, mul_le_mul_iff_of_pos_left hc]

/-- **Erratum 2 discrepancy (`eq : BCD update ori` vs `eq : BCD update`, lines 379–393)**:
at `c = 1 / 2`, `1 / 2 ∈ proxSet ((1 / 2) • (· ^ 2)) (1 - (1 / 2) • 0)` is NOT a minimizer of
`w ↦ w^2 + ⟪0, w - 1⟫_ℝ + (c / 2) * ‖w - 1‖^2`. -/
theorem bcd_ori_vs_prox_scaling_discrepancy :
    let f : ℝ → ℝ := fun w ↦ w ^ 2
    let c : ℝ := 1 / 2
    (1 / 2 : ℝ) ∈ proxSet (c • f) (1 - c • (0 : ℝ)) ∧
      ¬ IsMinOn (fun w : ℝ ↦ f w + ⟪(0 : ℝ), w - 1⟫_ℝ + (c / 2) * ‖w - 1‖ ^ 2)
        Set.univ (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [mem_proxSet_smul_iff_isMinOn_inv (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [isMinOn_univ_iff]
    intro w
    simp only [inner_zero_left, add_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (w - 1 / 2)]
  · rw [isMinOn_univ_iff]
    push Not
    refine ⟨1 / 5, ?_⟩
    simp only [inner_zero_left, add_zero, Real.norm_eq_abs, sq_abs]
    norm_num

end BCDScalingErratum

/-! ### Erratum 3: Sufficient Descent Objective and Constant (`thm: sufficient descent bcd`) -/

section SufficientDescentErratum

private noncomputable def errHStep : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 + errHStep k / 4

private lemma errHStep_prox (k : ℕ) :
    errHStep (k + 1) ∈
      proxSet ((1 / 2 : ℝ) • fun x : ℝ ↦ (x - 2) ^ 2) (errHStep k - (1 / 2 : ℝ) * errHStep k) := by
  rw [mem_proxSet_iff]
  intro y
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, errHStep]
  have hid : (1 / 2 : ℝ) * (1 + errHStep k / 4 - 2) ^ 2 +
      (1 + errHStep k / 4 - (errHStep k - 1 / 2 * errHStep k)) ^ 2 / 2 +
      (y - (1 + errHStep k / 4)) ^ 2 =
      (1 / 2 : ℝ) * (y - 2) ^ 2 + (y - (errHStep k - 1 / 2 * errHStep k)) ^ 2 / 2 := by ring
  nlinarith [sq_nonneg (y - (1 + errHStep k / 4))]

private lemma errH_hasGradientAt (z : WithLp 2 (ℝ × ℝ)) :
    HasGradientAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2 / 2)
      (WithLp.toLp 2 (z.fst, (0 : ℝ))) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) (WithLp.fstL 2 ℝ ℝ ℝ) z :=
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hmul : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2 / 2)
      (z.fst • WithLp.fstL 2 ℝ ℝ ℝ) z := by
    have hp := (hf.pow 2).const_mul (1 / 2 : ℝ)
    convert hp using 1
    · ext w; ring
    · ext w
      simp [two_smul]
      ring
  convert hmul using 1
  ext w
  simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  ring

private lemma errH_contDiff : ContDiff ℝ 1 (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2 / 2) :=
  ((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.pow 2).div_const 2

private lemma errH_lip :
    LipschitzWith 1 (gradient (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2 / 2)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    (errH_hasGradientAt z₁).gradient, (errH_hasGradientAt z₂).gradient]
  have h1 : WithLp.toLp 2 (z₁.fst, (0 : ℝ)) - WithLp.toLp 2 (z₂.fst, (0 : ℝ)) =
      WithLp.toLp 2 (z₁.fst - z₂.fst, (0 : ℝ)) := by
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
  rw [h1]
  have hsq : ‖WithLp.toLp 2 (z₁.fst - z₂.fst, (0 : ℝ))‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [sq_nonneg]
  nlinarith [norm_nonneg (WithLp.toLp 2 (z₁.fst - z₂.fst, (0 : ℝ))), norm_nonneg (z₁ - z₂)]

private noncomputable def errMkBCD {f : ℝ → ℝ} {H : WithLp 2 (ℝ × ℝ) → ℝ}
    {gx : WithLp 2 (ℝ × ℝ) → ℝ} {x : ℕ → ℝ} {x₀ : ℝ} (hx0 : x 0 = x₀)
    (lbdf : BddBelow (f '' Set.univ)) (hf : LowerSemicontinuous f)
    (conf : ContDiff ℝ 1 H) (lip : LipschitzWith 1 (gradient H))
    (hgrad : ∀ z, HasGradientAt H (WithLp.toLp 2 (gx z, (0 : ℝ))) z)
    (hs₁ : ∀ k, x (k + 1) ∈ proxSet ((1 / 2 : ℝ) • f)
      (x k - (1 / 2 : ℝ) • gx (WithLp.toLp 2 (x k, 0)))) :
    BCD f (fun _ : ℝ ↦ 0) H 1 x₀ 0 where
  lbdf := lbdf
  lbdg := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  hf := hf
  hg := continuous_const.lowerSemicontinuous
  conf := conf
  lpos := one_pos
  lip := lip
  x := x
  y := fun _ ↦ 0
  hx0 := hx0
  hy0 := rfl
  c := fun _ ↦ 1 / 2
  d := fun _ ↦ 1 / 2
  s₁ k := by
    rw [gradFst_apply, (hgrad _).gradient, WithLp.toLp_fst]
    exact hs₁ k
  s₂ k := by
    rw [gradSnd_apply, (hgrad _).gradient, WithLp.toLp_snd, smul_zero, sub_zero, mem_proxSet_iff]
    intro w
    simp only [Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, sub_zero, Real.norm_eq_abs, sq_abs]
    norm_num
    linarith [sq_nonneg w]

private lemma errMkBCD_spec {f : ℝ → ℝ} {H : WithLp 2 (ℝ × ℝ) → ℝ}
    {gx : WithLp 2 (ℝ × ℝ) → ℝ} {x : ℕ → ℝ} {x₀ : ℝ} (hx0 : x 0 = x₀)
    (lbdf : BddBelow (f '' Set.univ)) (hf : LowerSemicontinuous f)
    (conf : ContDiff ℝ 1 H) (lip : LipschitzWith 1 (gradient H))
    (hgrad : ∀ z, HasGradientAt H (WithLp.toLp 2 (gx z, (0 : ℝ))) z)
    (hs₁ : ∀ k, x (k + 1) ∈ proxSet ((1 / 2 : ℝ) • f)
      (x k - (1 / 2 : ℝ) • gx (WithLp.toLp 2 (x k, 0)))) :
    ∃ alg : BCD f (fun _ : ℝ ↦ 0) H 1 x₀ 0,
      (∀ k, alg.z k = WithLp.toLp 2 (x k, (0 : ℝ))) ∧
      (∀ k, alg.c k = 1 / 2) ∧ (∀ k, alg.d k = 1 / 2) := by
  refine ⟨errMkBCD hx0 lbdf hf conf lip hgrad hs₁, fun k ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [BCD.z_def]
  rfl

/-- **Erratum 3(a) counterexample (`thm: sufficient descent bcd` part 1, lines 434–441)**:
with `f x = (x - 2)^2`, `g = 0`, `H (x, y) = x^2 / 2`, `l = 1`, `γ = 2`, `c_k = d_k = 1 / 2`,
and `(x_0, y_0) = (0, 0)`, all standing hypotheses hold and `{z^k}` is bounded, yet `H` strictly
increases from `z 0` to `z 1`, falsifying `(γ - 1) * l * ‖z 1 - z 0‖^2 ≤ H (z 0) - H (z 1)`. -/
theorem bcd_sufficient_descent_h_counterexample :
    ∃ alg : BCD (fun x : ℝ ↦ (x - 2) ^ 2) (fun _ : ℝ ↦ 0)
        (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst ^ 2 / 2) 1 0 0,
      (∀ k, alg.c k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      (∀ k, alg.d k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      Bornology.IsBounded (alg.z '' Set.univ) ∧
      BddBelow (alg.psi '' Set.univ) ∧
      (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst ^ 2 / 2) (alg.z 0) -
        (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst ^ 2 / 2) (alg.z 1) <
        (2 - 1) * ((1 : NNReal) : ℝ) * ‖alg.z 1 - alg.z 0‖ ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (x - 2) ^ 2
  let lbdf : BddBelow (f '' Set.univ) := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg _⟩
  let hf := (by fun_prop : Continuous f).lowerSemicontinuous
  let hs₁ : ∀ k, errHStep (k + 1) ∈ proxSet ((1 / 2 : ℝ) • f)
      (errHStep k - (1 / 2 : ℝ) • (WithLp.toLp 2 (errHStep k, (0 : ℝ))).fst) := fun k ↦ by
    simpa [f] using errHStep_prox k
  obtain ⟨alg, hz, hc, hd⟩ :=
    errMkBCD_spec (x₀ := (0 : ℝ)) rfl lbdf hf errH_contDiff errH_lip errH_hasGradientAt hs₁
  have hbd_step : ∀ k, 0 ≤ errHStep k ∧ errHStep k ≤ 2 := fun k ↦ by
    induction k with
    | zero => norm_num [errHStep]
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := ih
      exact ⟨by simp [errHStep]; linarith, by simp [errHStep]; linarith⟩
  have hbd : Bornology.IsBounded (alg.z '' Set.univ) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (ℝ × ℝ))]
    refine ⟨2, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖alg.z k‖ ^ 2 ≤ 2 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hz k]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
      obtain ⟨hlo, hhi⟩ := hbd_step k
      nlinarith
    nlinarith [norm_nonneg (alg.z k)]
  have hlbd : BddBelow (alg.psi '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    simp only [BCD.psi_apply, f]
    positivity
  refine ⟨alg, fun k ↦ by rw [hc k]; norm_num, fun k ↦ by rw [hd k]; norm_num, hbd, hlbd, ?_⟩
  have hz0 : alg.z 0 = WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) := by rw [hz 0]; simp [errHStep]
  have hz1 : alg.z 1 = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by rw [hz 1]; simp [errHStep]
  rw [hz0, hz1, ← WithLp.toLp_sub, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Prod.mk_sub_mk, Real.norm_eq_abs, sq_abs]
  norm_num

private noncomputable def errFactorStep : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

private lemma errFactorStep_prox (k : ℕ) :
    errFactorStep (k + 1) ∈
      proxSet ((1 / 2 : ℝ) • fun x : ℝ ↦ max 0 (x - x ^ 2))
        (errFactorStep k - (1 / 2 : ℝ) * errFactorStep k) := by
  rw [mem_proxSet_iff]
  intro y
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rcases k with _ | k
  · simp only [errFactorStep]
    have hmax : 0 ≤ max 0 (y - y ^ 2) + (y ^ 2 - y) := by
      linarith [le_max_right 0 (y - y ^ 2)]
    have h0 : (1 / 2 : ℝ) * max 0 (0 - 0 ^ 2) + (0 - (1 - 1 / 2 * 1)) ^ 2 / 2 = 1 / 8 := by
      norm_num
    have hid : (1 / 2 : ℝ) * max 0 (y - y ^ 2) + (y - (1 - 1 / 2 * 1)) ^ 2 / 2 =
        1 / 2 * (max 0 (y - y ^ 2) + (y ^ 2 - y)) + 1 / 8 := by ring
    linarith
  · simp only [errFactorStep]
    have hm : 0 ≤ max 0 (y - y ^ 2) := le_max_left 0 _
    have h0 : (1 / 2 : ℝ) * max 0 (0 - 0 ^ 2) + (0 - (0 - 1 / 2 * 0)) ^ 2 / 2 = 0 := by
      norm_num
    have h1 : 0 ≤ (1 / 2 : ℝ) * max 0 (y - y ^ 2) + (y - (0 - 1 / 2 * 0)) ^ 2 / 2 := by
      positivity
    linarith

/-- **Erratum 3(b) counterexample (`thm: sufficient descent bcd` part 1, lines 434–441)**:
even after replacing `H` with `alg.psi`, the nonconvex `BCD` instance with
`f x = max 0 (x - x^2)`, `g = 0`, `H (x, y) = x^2 / 2`, `l = 1`, `γ = 2`, `c_k = d_k = 1 / 2`,
and `(x_0, y_0) = (1, 0)` satisfies `alg.psi (z 0) - alg.psi (z 1) = 1 / 2 < 1`, proving the
factor `1 / 2` in `sufficient_descent1` is sharp and `(γ - 1) * l * ‖z 1 - z 0‖^2` fails. -/
theorem bcd_sufficient_descent_factor_counterexample :
    ∃ alg : BCD (fun x : ℝ ↦ max 0 (x - x ^ 2)) (fun _ : ℝ ↦ 0)
        (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst ^ 2 / 2) 1 1 0,
      (∀ k, alg.c k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      (∀ k, alg.d k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      Bornology.IsBounded (alg.z '' Set.univ) ∧
      BddBelow (alg.psi '' Set.univ) ∧
      alg.psi (alg.z 0) - alg.psi (alg.z 1) <
        (2 - 1) * ((1 : NNReal) : ℝ) * ‖alg.z 1 - alg.z 0‖ ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ max 0 (x - x ^ 2)
  have hf_cont : Continuous f := by fun_prop
  let lbdf : BddBelow (f '' Set.univ) := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact le_max_left 0 _⟩
  let hs₁ : ∀ k, errFactorStep (k + 1) ∈ proxSet ((1 / 2 : ℝ) • f)
      (errFactorStep k - (1 / 2 : ℝ) • (WithLp.toLp 2 (errFactorStep k, (0 : ℝ))).fst) := fun k ↦ by
    simpa [f] using errFactorStep_prox k
  obtain ⟨alg, hz, hc, hd⟩ := errMkBCD_spec (x₀ := (1 : ℝ)) rfl lbdf hf_cont.lowerSemicontinuous
    errH_contDiff errH_lip errH_hasGradientAt hs₁
  have hbd : Bornology.IsBounded (alg.z '' Set.univ) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (ℝ × ℝ))]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖alg.z k‖ ^ 2 ≤ 1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hz k]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
      rcases k with _ | k <;> simp [errFactorStep]
    nlinarith [norm_nonneg (alg.z k)]
  have hlbd : BddBelow (alg.psi '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    simp only [BCD.psi_apply, f]
    linarith [le_max_left 0 (z.fst - z.fst ^ 2), sq_nonneg z.fst]
  refine ⟨alg, fun k ↦ by rw [hc k]; norm_num, fun k ↦ by rw [hd k]; norm_num, hbd, hlbd, ?_⟩
  have hz0 : alg.z 0 = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by rw [hz 0]; simp [errFactorStep]
  have hz1 : alg.z 1 = WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) := by rw [hz 1]; simp [errFactorStep]
  rw [hz0, hz1, ← WithLp.toLp_sub, WithLp.prod_norm_sq_eq_of_L2]
  simp only [BCD.psi_apply, f, WithLp.toLp_fst, WithLp.toLp_snd, Prod.mk_sub_mk]
  norm_num

end SufficientDescentErratum

/-! ### Erratum 4: Explicit Subgradient Formula (`lemma: BCD subdifferential`) -/

section BCDSubdiffErratum

private lemma witness_psi_grad (z : WithLp 2 (ℝ × ℝ)) :
    HasGradientAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2 + w.snd ^ 2 + w.fst * w.snd)
      (WithLp.toLp 2 (2 * z.fst + z.snd, 2 * z.snd + z.fst)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) (WithLp.fstL 2 ℝ ℝ ℝ) z :=
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hg : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.snd) (WithLp.sndL 2 ℝ ℝ ℝ) z :=
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  convert ((hf.pow 2).add (hg.pow 2)).add (hf.mul hg) using 1
  ext w
  simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  ring

private lemma witness_h_grad (z : WithLp 2 (ℝ × ℝ)) :
    HasGradientAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst * w.snd) (WithLp.toLp 2 (z.snd, z.fst)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) (WithLp.fstL 2 ℝ ℝ ℝ) z :=
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hg : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.snd) (WithLp.sndL 2 ℝ ℝ ℝ) z :=
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  convert hf.mul hg using 1
  ext w
  simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  ring

/-- **Erratum 4 counterexample (`lemma: BCD subdifferential`, lines 461–471)**: on the coupled
quadratic `BCD` scheme from `exists_nontrivial_bcd_example`, both the literal paper formula
`(c_0 (x_0 - x_1) + ∇_x H(x_1, y_1) - ∇_x H(x_0, y_1), d_0 (y_0 - y_1) + ...)` (`(1/4, 1/16)`) and
its half-corrected variant inverting `c_0, d_0` while keeping `∇_x H(x_0, y_1)` (`(1, 1/4)`) fail
to belong to `frechetSubdiff alg.psi (alg.z 1) = {(7/8, 1/4)}`. -/
theorem bcd_subdiff_literal_counterexample :
    ∃ alg : BCD (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2)
        (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) 1 1 0,
      (∀ k, alg.c k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      (∀ k, alg.d k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      Bornology.IsBounded (alg.z '' Set.univ) ∧
      BddBelow (alg.psi '' Set.univ) ∧
      WithLp.toLp 2
          (alg.c 0 • (alg.x 0 - alg.x 1) +
              gradFst (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) (alg.y 1) (alg.x 1) -
              gradFst (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) (alg.y 1) (alg.x 0),
           alg.d 0 • (alg.y 0 - alg.y 1) +
              gradSnd (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) (alg.x 1) (alg.y 1) -
              gradSnd (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) (alg.x 1) (alg.y 0)) ∉
        frechetSubdiff alg.psi (alg.z 1) ∧
      WithLp.toLp 2
          ((alg.c 0)⁻¹ • (alg.x 0 - alg.x 1) +
              gradFst (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) (alg.y 1) (alg.x 1) -
              gradFst (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) (alg.y 1) (alg.x 0),
           (alg.d 0)⁻¹ • (alg.y 0 - alg.y 1) +
              gradSnd (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) (alg.x 1) (alg.y 1) -
              gradSnd (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) (alg.x 1) (alg.y 0)) ∉
        frechetSubdiff alg.psi (alg.z 1) := by
  obtain ⟨alg, hck, hdk, hbd, hlbd, _, hx1, _, _, _⟩ := exists_nontrivial_bcd_example
  have hy0 : alg.y 0 = 0 := alg.hy0
  have hy1 : alg.y 1 = -1 / 8 := by
    have hs2 := alg.s₂ 0
    have hd0 : alg.d 0 = 1 / 2 := by simpa using hdk 0
    have hgrad : gradSnd (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) (alg.x 1) (alg.y 0) =
        alg.x 1 := by
      rw [gradSnd_apply, (witness_h_grad _).gradient]
      rfl
    rw [hd0, hgrad, hy0, hx1, mem_proxSet_iff] at hs2
    have hle := hs2 (-1 / 8)
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hle
    have hsq : (alg.y 1 + 1 / 8) ^ 2 ≤ 0 := by linarith
    have hzero : alg.y 1 + 1 / 8 = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
    linarith
  have hpsi_eq : alg.psi = fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2 + w.snd ^ 2 + w.fst * w.snd := by
    ext w; simp [BCD.psi_apply]
  have hsing : frechetSubdiff alg.psi (alg.z 1) =
      {WithLp.toLp 2 (2 * alg.x 1 + alg.y 1, 2 * alg.y 1 + alg.x 1)} := by
    rw [hpsi_eq]
    have hg := witness_psi_grad (alg.z 1)
    simp only [BCD.z_fst, BCD.z_snd] at hg
    exact frechetSubdiff_eq_singleton_of_hasGradientAt hg
  have hx0 : alg.x 0 = 1 := alg.hx0
  have hc0 : alg.c 0 = 1 / 2 := by simpa using hck 0
  refine ⟨alg, hck, hdk, hbd, hlbd, ?_, ?_⟩
  · rw [hsing, Set.mem_singleton_iff]
    intro heq
    have hfst := congrArg WithLp.fst heq
    simp only [WithLp.toLp_fst, gradFst_apply, (witness_h_grad _).gradient, smul_eq_mul,
      hc0, hx0, hx1, hy1] at hfst
    norm_num at hfst
  · rw [hsing, Set.mem_singleton_iff]
    intro heq
    have hfst := congrArg WithLp.fst heq
    simp only [WithLp.toLp_fst, gradFst_apply, (witness_h_grad _).gradient, smul_eq_mul,
      hc0, hx0, hx1, hy1] at hfst
    norm_num at hfst

end BCDSubdiffErratum

/-! ### Erratum 5: Omitted Boundedness Hypothesis (`thm: bounded length bcd`) -/

section BCDBoundednessErratum

private noncomputable def unbPsi (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2) - x

private noncomputable def unbDeriv (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2) - 1

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma sqrt_one_add_sq_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.2 (one_add_sq_pos x)

private lemma hasDerivAt_unbPsi (x : ℝ) : HasDerivAt unbPsi (unbDeriv x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
      (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x :=
    h1.sqrt (one_add_sq_pos x).ne'
  have hsub := hsq.sub (hasDerivAt_id x)
  have hfn : (fun t : ℝ ↦ √(1 + t ^ 2)) - id = unbPsi := rfl
  rw [hfn] at hsub
  convert hsub using 1
  have hs := (sqrt_one_add_sq_pos x).ne'
  rw [unbDeriv]
  field_simp [hs]

private lemma hasDerivAt_unbDeriv (x : ℝ) :
    HasDerivAt unbDeriv (1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
      (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x :=
    h1.sqrt (one_add_sq_pos x).ne'
  have hdiv := (hasDerivAt_id x).div hsq (sqrt_one_add_sq_pos x).ne'
  have hsub := hdiv.sub_const 1
  have hfn : (fun t : ℝ ↦ id t / √(1 + t ^ 2) - 1) = unbDeriv := rfl
  rw [← hfn]
  convert hsub using 1
  have hs := (sqrt_one_add_sq_pos x).ne'
  have hs2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
  simp only [id_eq]
  field_simp [hs]
  nlinarith [hs2]

private lemma lipschitz_unbDeriv : LipschitzWith 1 unbDeriv := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_unbDeriv x).differentiableAt)
  intro x
  rw [(hasDerivAt_unbDeriv x).deriv]
  have hs1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
  have hs2 : 1 ≤ Real.sqrt (1 + x ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_le_sqrt hs1
  have hpos : 0 < (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) :=
    mul_pos (one_add_sq_pos x) (sqrt_one_add_sq_pos x)
  have hle : 1 / ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) ≤ 1 := by
    rw [div_le_one hpos]
    nlinarith
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_of_nonneg (by positivity)]
  exact hle

private lemma unbH_hasGradientAt (z : WithLp 2 (ℝ × ℝ)) :
    HasGradientAt (fun w : WithLp 2 (ℝ × ℝ) ↦ unbPsi w.fst)
      (WithLp.toLp 2 (unbDeriv z.fst, (0 : ℝ))) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) (WithLp.fstL 2 ℝ ℝ ℝ) z :=
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hcomp := (hasDerivAt_unbPsi z.fst).hasFDerivAt.comp z hf
  have hcomp' : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ unbPsi w.fst)
      (ContinuousLinearMap.toSpanSingleton ℝ (unbDeriv z.fst) ∘SL WithLp.fstL 2 ℝ ℝ ℝ) z :=
    hcomp
  convert hcomp' using 1
  ext w
  simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, mul_comm]

private lemma unbH_contDiff : ContDiff ℝ 1 (fun w : WithLp 2 (ℝ × ℝ) ↦ unbPsi w.fst) := by
  have hf : ContDiff ℝ 1 (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) := (WithLp.fstL 2 ℝ ℝ ℝ).contDiff
  have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ 1 + t ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  have hsq : ContDiff ℝ 1 (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) :=
    h1.sqrt fun t ↦ (one_add_sq_pos t).ne'
  exact (hsq.sub contDiff_id).comp hf

private lemma unbH_lip :
    LipschitzWith 1 (gradient (fun w : WithLp 2 (ℝ × ℝ) ↦ unbPsi w.fst)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    (unbH_hasGradientAt z₁).gradient, (unbH_hasGradientAt z₂).gradient]
  have h1 : WithLp.toLp 2 (unbDeriv z₁.fst, (0 : ℝ)) -
      WithLp.toLp 2 (unbDeriv z₂.fst, (0 : ℝ)) =
      WithLp.toLp 2 (unbDeriv z₁.fst - unbDeriv z₂.fst, (0 : ℝ)) := by
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
  rw [h1]
  have hnorm1 : ‖WithLp.toLp 2 (unbDeriv z₁.fst - unbDeriv z₂.fst, (0 : ℝ))‖ =
      |unbDeriv z₁.fst - unbDeriv z₂.fst| := by
    rw [WithLp.norm_toLp_fst, Real.norm_eq_abs]
  have hnorm2 : |z₁.fst - z₂.fst| ≤ ‖z₁ - z₂‖ := by
    have hfst := WithLp.norm_fst_le ℝ (z₁ - z₂)
    simpa [Real.norm_eq_abs] using hfst
  rw [hnorm1]
  have hlip := lipschitz_unbDeriv.dist_le_mul z₁.fst z₂.fst
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  exact hlip.trans hnorm2

private noncomputable def unbStep : ℕ → ℝ
  | 0 => 0
  | k + 1 => unbStep k - (1 / 2 : ℝ) * unbDeriv (unbStep k)

private lemma unbDeriv_neg (x : ℝ) : unbDeriv x < 0 := by
  have hpos := sqrt_one_add_sq_pos x
  have hlt : x < Real.sqrt (1 + x ^ 2) := by
    have h1 : x ^ 2 < 1 + x ^ 2 := by linarith
    have h2 : |x| < Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) h1
    exact (le_abs_self x).trans_lt h2
  dsimp only [unbDeriv]
  rw [sub_neg, div_lt_one hpos]
  exact hlt

private lemma unbStep_nonneg (k : ℕ) : 0 ≤ unbStep k := by
  induction k with
  | zero => simp [unbStep]
  | succ k ih =>
    simp only [unbStep]
    linarith [unbDeriv_neg (unbStep k)]

private lemma unbStep_unbounded (B : ℝ) : ∃ k, B < unbStep k := by
  by_contra h
  push Not at h
  have hB : 0 ≤ B := (unbStep_nonneg 0).trans (h 0)
  let M : ℝ := Real.sqrt (1 + B ^ 2)
  have hM_pos : 0 < M := sqrt_one_add_sq_pos B
  let δ : ℝ := 1 / (2 * M * (M + B))
  have hδ_pos : 0 < δ := by positivity
  have hstep : ∀ k, δ ≤ unbStep (k + 1) - unbStep k := fun k ↦ by
    have hxk_nn : 0 ≤ unbStep k := unbStep_nonneg k
    have hxk_le : unbStep k ≤ B := h k
    have hs_pos : 0 < Real.sqrt (1 + unbStep k ^ 2) := sqrt_one_add_sq_pos (unbStep k)
    have hs_le : Real.sqrt (1 + unbStep k ^ 2) ≤ M := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have hid : -unbDeriv (unbStep k) =
        1 / (Real.sqrt (1 + unbStep k ^ 2) * (Real.sqrt (1 + unbStep k ^ 2) + unbStep k)) := by
      dsimp only [unbDeriv]
      have hsum_pos : 0 < Real.sqrt (1 + unbStep k ^ 2) + unbStep k := by positivity
      have hs2 : Real.sqrt (1 + unbStep k ^ 2) ^ 2 = 1 + unbStep k ^ 2 :=
        Real.sq_sqrt (one_add_sq_pos (unbStep k)).le
      field_simp [hs_pos.ne', hsum_pos.ne']
      linarith [hs2]
    have hden_le : Real.sqrt (1 + unbStep k ^ 2) * (Real.sqrt (1 + unbStep k ^ 2) + unbStep k) ≤
        M * (M + B) := by
      nlinarith
    have hinv : 1 / (M * (M + B)) ≤ -unbDeriv (unbStep k) := by
      rw [hid]
      exact one_div_le_one_div_of_le (by positivity) hden_le
    have hMB_pos : 0 < M + B := by linarith
    have hδ_eq : δ = (1 / 2 : ℝ) * (1 / (M * (M + B))) := by
      dsimp only [δ]
      field_simp [hM_pos.ne', hMB_pos.ne']
    have hmul : (1 / 2 : ℝ) * (1 / (M * (M + B))) ≤ (1 / 2 : ℝ) * (-unbDeriv (unbStep k)) :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
    simp only [unbStep, sub_sub_cancel_left]
    linarith
  have hge : ∀ k : ℕ, (k : ℝ) * δ ≤ unbStep k := fun k ↦ by
    induction k with
    | zero => simp [unbStep]
    | succ k ih =>
      push_cast
      linarith [hstep k]
  obtain ⟨k, hk⟩ := exists_nat_gt (B / δ)
  have hlt : B < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hk
  exact absurd ((hlt.trans_le (hge k)).trans_le (h k)) (lt_irrefl B)

/-- **Erratum 5 counterexample (`thm: bounded length bcd`, lines 489–499)**:
with `f = 0`, `g = 0`, `H (x, y) = √(1 + x^2) - x`, `l = 1`, `γ = 2`, `c_k = d_k = 1 / 2`, and
`(x_0, y_0) = (0, 0)`, all hypotheses of `ProblemData`, `BddBelow (alg.psi '' Set.univ)`, and
`KLFunction alg.psi` hold (without `IsBounded`), yet both finite-length summability and convergence
to a critical point fail. -/
theorem bcd_unbounded_kl_counterexample :
    ∃ alg : BCD (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ 0)
        (fun z : WithLp 2 (ℝ × ℝ) ↦ Real.sqrt (1 + z.fst ^ 2) - z.fst) 1 0 0,
      (∀ k, alg.c k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      (∀ k, alg.d k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      BddBelow (alg.psi '' Set.univ) ∧
      KLFunction alg.psi ∧
      ¬ Summable (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) ∧
      ¬ ∃ zStar : WithLp 2 (ℝ × ℝ),
        zStar ∈ criticalPoint alg.psi ∧ Tendsto alg.z atTop (𝓝 zStar) := by
  let f : ℝ → ℝ := fun _ ↦ 0
  let lbdf : BddBelow (f '' Set.univ) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  let hs₁ : ∀ k, unbStep (k + 1) ∈ proxSet ((1 / 2 : ℝ) • f)
      (unbStep k - (1 / 2 : ℝ) • unbDeriv (WithLp.toLp 2 (unbStep k, (0 : ℝ))).fst) := fun k ↦ by
    rw [WithLp.toLp_fst, mem_proxSet_iff]
    intro y
    have hEq : unbStep (k + 1) = unbStep k - 1 / 2 * unbDeriv (unbStep k) := rfl
    have hdiff : unbStep (k + 1) - (unbStep k - (1 / 2 : ℝ) • unbDeriv (unbStep k)) = 0 := by
      simp [hEq]
    simp only [Pi.smul_apply, smul_eq_mul, f]
    change (1 / 2 : ℝ) * 0 +
        ‖unbStep (k + 1) - (unbStep k - (1 / 2 : ℝ) • unbDeriv (unbStep k))‖ ^ 2 / 2 ≤
      (1 / 2 : ℝ) * 0 + ‖y - (unbStep k - (1 / 2 : ℝ) • unbDeriv (unbStep k))‖ ^ 2 / 2
    rw [hdiff, norm_zero]
    norm_num
    exact div_nonneg (sq_nonneg _) (by norm_num)
  obtain ⟨alg, hz, hc, hd⟩ := errMkBCD_spec (x₀ := (0 : ℝ)) rfl lbdf
    continuous_const.lowerSemicontinuous unbH_contDiff unbH_lip unbH_hasGradientAt hs₁
  have hlbd : BddBelow (alg.psi '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    rw [BCD.psi_apply]
    dsimp only [f, unbPsi]
    have hle : z.fst ≤ Real.sqrt (1 + z.fst ^ 2) := by
      have h1 : z.fst ^ 2 ≤ 1 + z.fst ^ 2 := by linarith
      exact (le_abs_self z.fst).trans ((Real.sqrt_sq_eq_abs z.fst).symm ▸ Real.sqrt_le_sqrt h1)
    linarith
  have hpsi_eq : alg.psi = fun z : WithLp 2 (ℝ × ℝ) ↦ unbPsi z.fst := by
    ext z; simp [BCD.psi_apply, f]
  have hcrit_empty : ∀ z : WithLp 2 (ℝ × ℝ),
      (0 : WithLp 2 (ℝ × ℝ)) ∉ limitingSubdiff alg.psi z := by
    intro z h0
    have hc1 : ContDiffAt ℝ 1 alg.psi z := by
      rw [hpsi_eq]; exact unbH_contDiff.contDiffAt
    rw [limitingSubdiff_eq_singleton_of_contDiffAt hc1, Set.mem_singleton_iff] at h0
    have hgrad_z : gradient alg.psi z = WithLp.toLp 2 (unbDeriv z.fst, (0 : ℝ)) := by
      rw [hpsi_eq]; exact (unbH_hasGradientAt z).gradient
    rw [hgrad_z] at h0
    have hfst := congrArg WithLp.fst h0.symm
    have hval : (0 : ℝ) = unbDeriv z.fst := by simpa using hfst.symm
    exact (unbDeriv_neg z.fst).ne hval.symm
  have hψ : KLFunction alg.psi := by
    rw [klFunction_iff]
    intro u _
    exact klPoint_of_zero_notMem_limitingSubdiff (hcrit_empty u)
  have hnot_sum : ¬ Summable (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) := by
    intro hsum
    obtain ⟨k, hk⟩ := unbStep_unbounded (∑' j, ‖alg.z (j + 1) - alg.z j‖)
    have hstep_norm : ∀ j, unbStep (j + 1) - unbStep j ≤ ‖alg.z (j + 1) - alg.z j‖ := fun j ↦ by
      have hdiff : (alg.z (j + 1) - alg.z j).fst = unbStep (j + 1) - unbStep j := by
        rw [WithLp.sub_fst, hz (j + 1), hz j, WithLp.toLp_fst, WithLp.toLp_fst]
      rw [← hdiff]
      exact (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using WithLp.norm_fst_le ℝ (alg.z (j + 1) - alg.z j))
    have htel : ∀ n : ℕ, unbStep n = ∑ j ∈ Finset.range n, (unbStep (j + 1) - unbStep j) := by
      intro n
      induction n with
      | zero => simp [unbStep]
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hle : unbStep k ≤ ∑' j, ‖alg.z (j + 1) - alg.z j‖ := by
      calc unbStep k = ∑ j ∈ Finset.range k, (unbStep (j + 1) - unbStep j) := htel k
        _ ≤ ∑ j ∈ Finset.range k, ‖alg.z (j + 1) - alg.z j‖ :=
            Finset.sum_le_sum fun j _ ↦ hstep_norm j
        _ ≤ ∑' j, ‖alg.z (j + 1) - alg.z j‖ :=
            hsum.sum_le_tsum (Finset.range k) fun _ _ ↦ norm_nonneg _
    linarith
  have hnot_conv : ¬ ∃ zStar : WithLp 2 (ℝ × ℝ),
      zStar ∈ criticalPoint alg.psi ∧ Tendsto alg.z atTop (𝓝 zStar) := by
    rintro ⟨zStar, hz_crit, _⟩
    exact hcrit_empty zStar (mem_criticalPoint_iff.1 hz_crit)
  exact ⟨alg, fun k ↦ by rw [hc k]; norm_num, fun k ↦ by rw [hd k]; norm_num,
    hlbd, hψ, hnot_sum, hnot_conv⟩

end BCDBoundednessErratum

/-! ### Erratum 6: Unconstrained `univ` vs Constrained Domain in `Opt_problem` -/

section ADMMErratum

/-- **Erratum 6 discrepancy (`Opt_problem` code snippet, line 559)**: on the strictly convex
coupled instance `f₁ x = x^2 + |x|`, `f₂ y = y^2`, `A₁ = id`, `A₂ = -id`, `b = 1` from
`exists_nontrivial_admm_example`, a constrained minimizer `(1/4, -3/4)` exists on
`{p | A₁ p.1 + A₂ p.2 = b}` (`OptProblem.nonempty`), whereas no feasible point minimizes
`f₁ p.1 + f₂ p.2` globally on `Set.univ`. -/
theorem admm_optProblem_univ_counterexample :
    let f₁ : ℝ → ℝ := fun x ↦ x ^ 2 + |x|
    let f₂ : ℝ → ℝ := fun y ↦ y ^ 2
    let A₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A₂ : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
    (∃ x₁ x₂ : ℝ, A₁ x₁ + A₂ x₂ = 1 ∧
      IsMinOn (fun p : ℝ × ℝ ↦ f₁ p.1 + f₂ p.2) {p : ℝ × ℝ | A₁ p.1 + A₂ p.2 = 1} (x₁, x₂)) ∧
    ¬ (∃ x₁ x₂ : ℝ, A₁ x₁ + A₂ x₂ - 1 = 0 ∧
      IsMinOn (fun p : ℝ × ℝ ↦ f₁ p.1 + f₂ p.2) Set.univ (x₁, x₂)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨1 / 4, -3 / 4, by simp; norm_num, fun ⟨u, v⟩ huv ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, neg_apply, ContinuousLinearMap.id_apply] at huv
    rw [show v = u - 1 by linarith]
    norm_num [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    nlinarith [le_abs_self u, sq_nonneg (u - 1 / 4)]
  · rintro ⟨x₁, x₂, hfeas, hmin⟩
    have h0 := hmin (Set.mem_univ (0, 0))
    simp only [Set.mem_ofPred_eq, neg_apply, ContinuousLinearMap.id_apply] at h0 hfeas
    norm_num at h0
    have hpos : 0 < x₁ ^ 2 + |x₁| + x₂ ^ 2 := by
      have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
        by_contra h
        push Not at h
        linarith [h.1, h.2]
      rcases hne with h1 | h2
      · have hsq : 0 < x₁ ^ 2 := sq_pos_iff.2 h1
        have ha : 0 ≤ |x₁| := abs_nonneg x₁
        have hb : 0 ≤ x₂ ^ 2 := sq_nonneg x₂
        linarith
      · have hsq : 0 < x₂ ^ 2 := sq_pos_iff.2 h2
        have ha : 0 ≤ x₁ ^ 2 := sq_nonneg x₁
        have hb : 0 ≤ |x₁| := abs_nonneg x₁
        linarith
    linarith

end ADMMErratum

end Papers.arxiv_2503_18806
