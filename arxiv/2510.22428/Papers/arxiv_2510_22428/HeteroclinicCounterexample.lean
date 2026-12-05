module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2510_22428.HeteroclinicBaseBound
public import Papers.arxiv_2510_22428.HeteroclinicPathDeriv
public import Papers.arxiv_2510_22428.PowerLawsAndRigidity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Heteroclinic $C^2$ GSP Solution and Refutations of `thm:GSP`, `rem:weaker`, and `lem:wm-var`

Constructs a genuine non-power-law $C^2(0, \infty)$ solution $f_{\mathrm{het}}$ satisfying
$f_{\mathrm{het}} > 0$, $f_{\mathrm{het}}(0^+) = 0$, locally Lipschitz elasticity, and the
Geometric Scaling Property (`HasGeometricScaling` and `HasScaleFreeGSP`), and derives
unconditional standard-Lean-axioms refutations of Theorem 4.1 (`thm:GSP`), Remark 4.3
(`rem:weaker`), and Lemma 4.6 (`lem:wm-var`, both Eqs. (4.8) and (4.9)) in `arXiv:2510.22428`.

## Main declarations
- `R_het`, `p1_het`, `p2_het`, `lam_het`, `scaleOp`, `contractingWith_scaleOp`, `u_het`,
  `heteroclinicF`: contraction parameters, Banach fixed point, and non-power-law solution.
- `heteroclinicF_pos`, `tendsto_heteroclinicF_zero`, `hasGeometricScaling_heteroclinicF`,
  `hasScaleFreeGSP_heteroclinicF`, `contDiffOn_heteroclinicF`, `heteroclinicF_not_powerLaw`.
- `heteroclinic_counterexample_witness`, `refute_thm_GSP`, `refute_thm_GSP_geometric`,
  `refute_rem_weaker`, `refute_lem_wm_var_eq_4_8`, `refute_lem_wm_var_eq_4_9`,
  `refute_lem_wm_var`.

## Source correspondence
- `refute_thm_GSP`, `refute_thm_GSP_geometric`: refutations of Theorem 4.1 (`thm:GSP`).
- `refute_rem_weaker`: refutation of Remark 4.3 (`rem:weaker`).
- `refute_lem_wm_var_eq_4_8`, `refute_lem_wm_var_eq_4_9`, `refute_lem_wm_var`: refutations of
  Lemma 4.6 (`lem:wm-var`), Eqs. (4.8)–(4.9) (`eq:WM-sup`–`eq:Var-sup`).

## Formalization notes
- Verified solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
  via a one-step Banach contraction around the affine reference solution $f_{\mathrm{ref}}(x) =
  1 + x$ with matching exponents $0 < p_1 < p_* < p_2 < 1$.
-/

public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction NNReal

/-! ### 1. Contraction Parameters and Matching Exponents -/

/-- Radius $R_{\mathrm{het}} = 1 / 40000000$ of the Banach contraction ball. -/
@[expose] noncomputable def R_het : ℝ := (1 : ℝ) / 40000000
theorem R_het_def : R_het = (1 : ℝ) / 40000000 := rfl
/-- Strict positivity $R_{\mathrm{het}} > 0$ of the contraction radius. -/
theorem R_het_pos : 0 < R_het := by rw [R_het_def]; norm_num
/-- Nonnegativity $R_{\mathrm{het}} \ge 0$ of the contraction radius. -/
theorem R_het_nonneg : 0 ≤ R_het := R_het_pos.le

/-- Left-tail exponent $p_1 = 10^{-40}$ for the heteroclinic construction. -/
@[expose] noncomputable def p1_het : ℝ := (1 : ℝ) / 10 ^ 40
theorem p1_het_def : p1_het = (1 : ℝ) / 10 ^ 40 := rfl
/-- Strict positivity $p_1 > 0$ of the left-tail exponent. -/
theorem p1_het_pos : 0 < p1_het := by rw [p1_het_def]; positivity
/-- Smallness bound $p_1 \le 1/200$ for the left-tail exponent. -/
theorem p1_het_le_inv200 : p1_het ≤ 1 / 200 := by rw [p1_het_def]; norm_num
/-- Combined smallness bound $p_1 + R_{\mathrm{het}} \le 1/5000$. -/
theorem p1_het_add_R_het_le : p1_het + R_het ≤ 1 / 5000 := by
  rw [p1_het_def, R_het_def]; norm_num

/-- Exact evaluation $p_1^{2/5} = 10^{-16}$ for the contraction margin check. -/
theorem p1_het_rpow_two_fifths : p1_het ^ (2 / 5 : ℝ) = (1 : ℝ) / 10 ^ 16 := by
  have h5 : p1_het = ((1 : ℝ) / 10 ^ 8) ^ ((5 : ℕ) : ℝ) := by
    rw [p1_het_def, Real.rpow_natCast]; norm_num
  rw [h5, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 8) ((5 : ℕ) : ℝ) (2 / 5)]
  have hexp : ((5 : ℕ) : ℝ) * (2 / 5 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]; norm_num

private lemma exists_p2_het :
    ∃ p₂ : ℝ, 1 - 10 * p1_het < p₂ ∧ p₂ < 1 ∧
      powerLawLambda p₂ = powerLawLambda p1_het ∧ powerLawLambda p1_het < 1 / 2 :=
  exists_p2_of_small_p1 p1_het_pos p1_het_le_inv200

/-- Matching right-tail exponent $p_2 \in (1 - 10 p_1, 1)$ with $\lambda(p_2) = \lambda(p_1)$. -/
noncomputable def p2_het : ℝ := Classical.choose exists_p2_het
/-- Lower bound $1 - 10 p_1 < p_2$ on the matching right-tail exponent. -/
theorem p2_het_gt : 1 - 10 * p1_het < p2_het := (Classical.choose_spec exists_p2_het).1
/-- Upper bound $p_2 < 1$ on the matching right-tail exponent. -/
theorem p2_het_lt : p2_het < 1 := (Classical.choose_spec exists_p2_het).2.1
/-- Equal scaling constants $\lambda(p_2) = \lambda(p_1)$ for the matching exponents. -/
theorem powerLawLambda_p2_het : powerLawLambda p2_het = powerLawLambda p1_het :=
  (Classical.choose_spec exists_p2_het).2.2.1

/-- Shared geometric scaling constant $\lambda_{\mathrm{het}} = \lambda(p_1) = \lambda(p_2)$. -/
@[expose] noncomputable def lam_het : ℝ := powerLawLambda p1_het
theorem lam_het_def : lam_het = powerLawLambda p1_het := rfl
/-- Strict positivity $\lambda_{\mathrm{het}} > 0$ of the scaling constant. -/
theorem lam_het_pos : 0 < lam_het := by rw [lam_het_def]; exact powerLawLambda_pos p1_het_pos

/-! ### 2. Contraction Mapping on `closedBall 0 R_het` -/

private lemma uPath_mem_closedBall {u₁ u₂ : ℝ →ᵇ ℝ}
    (hu1 : u₁ ∈ Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het)
    (hu2 : u₂ ∈ Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • u₁ + t • u₂ ∈ Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu1 hu2 ⊢
  refine (BoundedContinuousFunction.norm_le R_het_nonneg).mpr fun τ ↦ ?_
  change |(1 - t) * u₁ τ + t * u₂ τ| ≤ R_het
  have h1 := (u₁.norm_coe_le_norm τ).trans hu1; have h2 := (u₂.norm_coe_le_norm τ).trans hu2
  calc |(1 - t) * u₁ τ + t * u₂ τ|
      ≤ |(1 - t) * u₁ τ| + |t * u₂ τ| := abs_add_le _ _
    _ = (1 - t) * |u₁ τ| + t * |u₂ τ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    _ ≤ (1 - t) * R_het + t * R_het :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left h2 ht.1)
    _ = R_het := by ring

private lemma abs_scaleOpVal_sub_le {u₁ u₂ : ℝ →ᵇ ℝ}
    (hu1 : u₁ ∈ Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het)
    (hu2 : u₂ ∈ Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het) (τ : ℝ) :
    |scaleOpVal p1_het p2_het lam_het u₂ τ - scaleOpVal p1_het p2_het lam_het u₁ τ| ≤
      (99 / 100 : ℝ) * ‖u₂ - u₁‖ := by
  set x : ℝ := Real.exp τ; have hx : 0 < x := Real.exp_pos τ
  let a : ℝ → ℝ := fun t ↦ aPert p1_het p2_het ((1 - t) • u₁ + t • u₂) x
  have ha_eq : ∀ t ∈ Icc (0 : ℝ) 1, (4 / 3) * x ≤ a t ∧ a t ≤ 4 * x ∧
      fnH (fPert p1_het p2_het ((1 - t) • u₁ + t • u₂)) (a t) =
        x * fnF (fPert p1_het p2_het ((1 - t) • u₁ + t • u₂)) (a t) := fun t ht ↦ by
    set u_t : ℝ →ᵇ ℝ := (1 - t) • u₁ + t • u₂
    have hut_mem := dist_zero_right u_t ▸
      Metric.mem_closedBall.mp (uPath_mem_closedBall hu1 hu2 ht)
    have hut_abs : ∀ σ, |u_t σ| ≤ R_het := fun σ ↦ (u_t.norm_coe_le_norm σ).trans hut_mem
    have hbd := aPert_bounds p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
      p1_het_add_R_het_le u_t.continuous hut_abs hx
    exact ⟨hbd.1, hbd.2, fnH_aPert_eq p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
      p1_het_add_R_het_le u_t.continuous hut_abs hx⟩
  have hpath := abs_pathVal_sub_le p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
    p1_het_add_R_het_le lam_het_pos hu1 hu2 hx ha_eq
  have ha0 : a 0 = aPert p1_het p2_het u₁ x := by simp [a]
  have ha1 : a 1 = aPert p1_het p2_het u₂ x := by simp [a]
  rw [ha0, ha1] at hpath
  have h_lip : 98 / 100 + 200000 * (p1_het + R_het) ≤ 99 / 100 := by
    rw [p1_het_def, R_het_def]; norm_num
  have hpath' : |scaleOpVal p1_het p2_het lam_het u₂ τ -
      scaleOpVal p1_het p2_het lam_het u₁ τ| ≤
      (98 / 100 + 200000 * (p1_het + R_het)) * ‖u₂ - u₁‖ := by
    simpa only [scaleOpVal_def] using hpath
  exact hpath'.trans (mul_le_mul_of_nonneg_right h_lip (norm_nonneg _))

private lemma scaleOp_abs_le (u : Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het) (τ : ℝ) :
    |scaleOpVal p1_het p2_het lam_het u.1 τ| ≤ R_het := by
  have h_diff := abs_scaleOpVal_sub_le (Metric.mem_closedBall_self R_het_nonneg) u.2 τ
  rw [sub_zero] at h_diff
  have h0_val : |scaleOpVal p1_het p2_het lam_het (0 : ℝ →ᵇ ℝ) τ| ≤ (1 / 100) * R_het := by
    have hb := scaleOpVal_zero_bound p1_het_pos (by linarith [p1_het_add_R_het_le, R_het_nonneg])
      p2_het_gt p2_het_lt powerLawLambda_p2_het lam_het_def τ
    have hz : 20000 * p1_het ^ (2 / 5 : ℝ) ≤ (1 / 100) * R_het := by
      rw [p1_het_rpow_two_fifths, R_het_def]; norm_num
    change |scaleOpVal p1_het p2_het lam_het (0 : ℝ → ℝ) τ| ≤ (1 / 100) * R_het
    exact hb.trans hz
  have hu_norm : ‖u.1‖ ≤ R_het := dist_zero_right u.1 ▸ Metric.mem_closedBall.mp u.2
  calc |scaleOpVal p1_het p2_het lam_het u.1 τ|
      ≤ |scaleOpVal p1_het p2_het lam_het u.1 τ -
          scaleOpVal p1_het p2_het lam_het (0 : ℝ →ᵇ ℝ) τ| +
          |scaleOpVal p1_het p2_het lam_het (0 : ℝ →ᵇ ℝ) τ| := by
        simpa [sub_add_cancel] using abs_add_le
          (scaleOpVal p1_het p2_het lam_het u.1 τ -
            scaleOpVal p1_het p2_het lam_het (0 : ℝ →ᵇ ℝ) τ)
          (scaleOpVal p1_het p2_het lam_het (0 : ℝ →ᵇ ℝ) τ)
    _ ≤ (99 / 100) * ‖u.1‖ + (1 / 100) * R_het := add_le_add h_diff h0_val
    _ ≤ (99 / 100) * R_het + (1 / 100) * R_het := by gcongr
    _ = R_het := by ring

private noncomputable def scaleOpBCF
    (u : Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het) : ℝ →ᵇ ℝ :=
  have hu_norm : ‖u.1‖ ≤ R_het := dist_zero_right u.1 ▸ Metric.mem_closedBall.mp u.2
  have hcont : Continuous (scaleOpVal p1_het p2_het lam_het u.1) :=
    continuous_scaleOpVal p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
      p1_het_add_R_het_le u.1.continuous (fun τ ↦ (u.1.norm_coe_le_norm τ).trans hu_norm)
      lam_het_pos
  BoundedContinuousFunction.mkOfBound ⟨scaleOpVal p1_het p2_het lam_het u.1, hcont⟩
    (2 * R_het) fun x y ↦ by
      rw [Real.dist_eq]
      change |scaleOpVal p1_het p2_het lam_het u.1 x -
        scaleOpVal p1_het p2_het lam_het u.1 y| ≤ 2 * R_het
      exact (abs_sub _ _).trans (by linarith [scaleOp_abs_le u x, scaleOp_abs_le u y])

private lemma scaleOpBCF_mem (u : Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het) :
    scaleOpBCF u ∈ Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (BoundedContinuousFunction.norm_le R_het_nonneg).mpr fun τ ↦ ?_
  change |scaleOpVal p1_het p2_het lam_het u.1 τ| ≤ R_het; exact scaleOp_abs_le u τ

/-- Self-map $T_{\lambda_{\mathrm{het}}}$ on `Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het`. -/
noncomputable def scaleOp :
    Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het → Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het :=
  fun u ↦ ⟨scaleOpBCF u, scaleOpBCF_mem u⟩

theorem scaleOp_apply (u : Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het) (τ : ℝ) :
    (scaleOp u).1 τ = scaleOpVal p1_het p2_het lam_het u.1 τ := by dsimp [scaleOp, scaleOpBCF]

/-- Contraction property of `scaleOp` with constant $99/100 < 1$. -/
theorem contractingWith_scaleOp : ContractingWith (99 / 100 : ℝ≥0) scaleOp := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun u₁ u₂ ↦ ?_⟩
  change dist (scaleOp u₁).1 (scaleOp u₂).1 ≤ ((99 / 100 : ℝ≥0) : ℝ) * dist u₁.1 u₂.1
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun τ ↦ ?_
  change |(scaleOp u₁).1 τ - (scaleOp u₂).1 τ| ≤ (99 / 100 : ℝ) * ‖u₁.1 - u₂.1‖
  rw [scaleOp_apply, scaleOp_apply, abs_sub_comm, norm_sub_rev]
  exact abs_scaleOpVal_sub_le u₁.2 u₂.2 τ

/-! ### 3. Fixed Point `u_het` and Heteroclinic Solution `heteroclinicF` -/

private instance : Nonempty (Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het) :=
  ⟨⟨0, Metric.mem_closedBall_self R_het_nonneg⟩⟩
private instance : CompleteSpace (Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het) :=
  completeSpace_coe_iff_isComplete.mpr Metric.isClosed_closedBall.isComplete

/-- Unique Banach fixed point of `scaleOp` in `closedBall 0 R_het`. -/
noncomputable def u_het_ball : Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het :=
  contractingWith_scaleOp.fixedPoint scaleOp

/-- Unwrapped bounded continuous fixed point $u_* \in C_b(\mathbb{R})$. -/
@[expose] noncomputable def u_het : ℝ →ᵇ ℝ := u_het_ball.1
theorem u_het_def : u_het = u_het_ball.1 := rfl
/-- Membership of the fixed point $u_*$ in the closed ball of radius $R_{\mathrm{het}}$. -/
theorem u_het_mem : u_het ∈ Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het := u_het_ball.2
/-- Pointwise uniform bound $|u_*(\tau)| \le R_{\mathrm{het}}$ for all $\tau \in \mathbb{R}$. -/
theorem u_het_abs_le (τ : ℝ) : |u_het τ| ≤ R_het :=
  (u_het.norm_coe_le_norm τ).trans (dist_zero_right u_het ▸ Metric.mem_closedBall.mp u_het_mem)

/-- Pointwise fixed-point equation $(T_{\lambda_{\mathrm{het}}} u_*)(\tau) = u_*(\tau)$. -/
theorem u_het_fixed (τ : ℝ) : scaleOpVal p1_het p2_het lam_het u_het τ = u_het τ := by
  have hfp : scaleOp u_het_ball = u_het_ball := contractingWith_scaleOp.fixedPoint_isFixedPt
  have hval := congrArg (fun z : Metric.closedBall (0 : ℝ →ᵇ ℝ) R_het ↦ z.1 τ) hfp
  simpa [scaleOp_apply, u_het_def] using hval

/-- Genuine non-power-law heteroclinic solution $f_{\mathrm{het}} = f_{u_*}$ on $(0, \infty)$. -/
@[expose] noncomputable def heteroclinicF : ℝ → ℝ := fPert p1_het p2_het u_het
theorem heteroclinicF_def (x : ℝ) : heteroclinicF x = fPert p1_het p2_het u_het x := rfl
/-- Strict positivity $f_{\mathrm{het}}(x) > 0$ for all $x > 0$. -/
theorem heteroclinicF_pos : ∀ x > 0, 0 < heteroclinicF x := fun _ hx ↦ fPert_pos hx
/-- Continuity of $f_{\mathrm{het}}$ on $(0, \infty)$. -/
theorem continuousOn_heteroclinicF : ContinuousOn heteroclinicF (Ioi 0) :=
  continuousOn_fPert u_het.continuous
/-- Right-hand limit $f_{\mathrm{het}}(0^+) = 0$ at the origin. -/
theorem tendsto_heteroclinicF_zero :
    Tendsto heteroclinicF (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  tendsto_fPert_zero p1_het_pos u_het_abs_le

/-- `heteroclinicF` satisfies the Geometric Scaling Property with constant `lam_het`. -/
theorem hasGeometricScaling_heteroclinicF : HasGeometricScaling heteroclinicF lam_het := by
  rw [hasGeometricScaling_def]; intro a ha
  set x : ℝ := xBar heteroclinicF a
  have hx : 0 < x :=
    xBar_pos continuousOn_heteroclinicF tendsto_heteroclinicF_zero heteroclinicF_pos ha
  have ha_eq : aPert p1_het p2_het u_het x = a := by
    dsimp [x, heteroclinicF]; exact aPert_xBar p1_het_pos u_het.continuous u_het_abs_le ha
  have hfix := u_het_fixed (Real.log x)
  rw [scaleOpVal_def, Real.exp_log hx, ha_eq] at hfix
  have hw_pos : 0 < wFn x := wFn_pos hx
  have hF_pos := fnF_pos continuousOn_heteroclinicF tendsto_heteroclinicF_zero heteroclinicF_pos ha
  have hG_pos := fnG_pos continuousOn_heteroclinicF tendsto_heteroclinicF_zero heteroclinicF_pos ha
  have hb_pos : 0 < fBase p1_het p2_het x := fBase_pos hx
  have hden_pos : 0 < 2 * lam_het * fnF heteroclinicF a * fBase p1_het p2_het x :=
    mul_pos (mul_pos (mul_pos two_pos lam_het_pos) hF_pos) hb_pos
  have hlog_eq : Real.log (fnG heteroclinicF a /
      (2 * lam_het * fnF heteroclinicF a * fBase p1_het p2_het x)) =
      wFn x * u_het (Real.log x) := by
    have h_eq_f : fPert p1_het p2_het u_het = heteroclinicF :=
      funext fun y ↦ (heteroclinicF_def y).symm
    rw [h_eq_f] at hfix
    have hmul := congrArg (wFn x * ·) hfix
    have h_lhs : wFn x * ((1 / wFn x) * Real.log (fnG heteroclinicF a /
        (2 * lam_het * fnF heteroclinicF a * fBase p1_het p2_het x))) =
        Real.log (fnG heteroclinicF a /
          (2 * lam_het * fnF heteroclinicF a * fBase p1_het p2_het x)) := by
      field_simp [hw_pos.ne']
    rw [← h_lhs, hmul]
  have hexp_eq := congrArg Real.exp hlog_eq
  rw [Real.exp_log (div_pos hG_pos hden_pos)] at hexp_eq
  rw [yBar_def]
  change fnG heteroclinicF a / (2 * fnF heteroclinicF a) = lam_het * heteroclinicF x
  rw [heteroclinicF_def, fPert_def, ← hexp_eq]
  have h_lam_ne : lam_het ≠ 0 := lam_het_pos.ne'
  have h_F_ne : fnF heteroclinicF a ≠ 0 := hF_pos.ne'
  have h_b_ne : fBase p1_het p2_het x ≠ 0 := hb_pos.ne'
  field_simp

/-- `heteroclinicF` satisfies the scale-free Geometric Scaling Property with constant `lam_het`. -/
theorem hasScaleFreeGSP_heteroclinicF : HasScaleFreeGSP heteroclinicF lam_het :=
  (hasGeometricScaling_iff_scaleFree heteroclinicF_pos lam_het).mp
    hasGeometricScaling_heteroclinicF

/-! ### 4. Two-Step $C^2(0, \infty)$ Bootstrap for `heteroclinicF` -/

private lemma contDiffOn_of_hasDerivAt_Ioi_local {g g' : ℝ → ℝ} {n : ℕ}
    (hderiv : ∀ a > 0, HasDerivAt g (g' a) a) (hg' : ContDiffOn ℝ n g' (Ioi 0)) :
    ContDiffOn ℝ (n + 1) g (Ioi 0) := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun a ha ↦ (hderiv a ha).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, hg'.congr fun a ha ↦ (hderiv a ha).deriv⟩

/-- Smoothness $f_{\mathrm{het}} \in C^2(0, \infty)$ via two-step FTC and inverse-function
bootstrap. -/
theorem contDiffOn_heteroclinicF : ContDiffOn ℝ 2 heteroclinicF (Ioi 0) := by
  have hc := continuousOn_heteroclinicF; have h0 := tendsto_heteroclinicF_zero
  have hf_pos := heteroclinicF_pos; set a₀ : ℝ → ℝ := aPert p1_het p2_het u_het
  have ha₀_pos : ∀ x : ℝ, 0 < a₀ x := fun x ↦ aPert_pos p1_het p2_het u_het x
  have ha₀_maps : MapsTo a₀ (Ioi 0) (Ioi 0) := fun x _ ↦ ha₀_pos x
  have hxb_a₀ : ∀ x > 0, xBar heteroclinicF (a₀ x) = x := fun _ hx ↦
    xBar_aPert p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
      p1_het_add_R_het_le u_het.continuous u_het_abs_le hx
  have ha₀_gt_x : ∀ x > 0, x < a₀ x := fun x hx ↦ by
    have hlt := xBar_lt hc h0 hf_pos (ha₀_pos x); rwa [hxb_a₀ x hx] at hlt
  have ha₀_cont : ContinuousOn a₀ (Ioi 0) :=
    continuousOn_aPert p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
      p1_het_add_R_het_le u_het.continuous u_het_abs_le
  set a₀' : ℝ → ℝ := fun x ↦ fnF heteroclinicF (a₀ x) / (heteroclinicF (a₀ x) * (a₀ x - x))
  have ha₀_deriv : ∀ x > 0, HasDerivAt a₀ (a₀' x) x := fun x hx ↦ by
    have hax := ha₀_pos x; have hF_pos := fnF_pos hc h0 hf_pos hax
    have hfa_pos := hf_pos (a₀ x) hax; have hsub_pos := sub_pos.mpr (ha₀_gt_x x hx)
    have hderiv_ne : (heteroclinicF (a₀ x) / fnF heteroclinicF (a₀ x)) *
        (a₀ x - xBar heteroclinicF (a₀ x)) ≠ 0 := by
      rw [hxb_a₀ x hx]; exact (mul_pos (div_pos hfa_pos hF_pos) hsub_pos).ne'
    have hinv := (hasDerivAt_xBar hc h0 hf_pos hax).of_local_left_inverse
      (ha₀_cont.continuousAt (isOpen_Ioi.mem_nhds hx)) hderiv_ne
      (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ hxb_a₀ y hy)
    refine hinv.congr_deriv ?_; rw [hxb_a₀ x hx]
    dsimp [a₀']; field_simp [hF_pos.ne', hfa_pos.ne', hsub_pos.ne']
  have hF1 := contDiffOn_fnF (n := 0) (contDiffOn_zero.mpr hc) h0
  have hG1 := contDiffOn_fnG (n := 0) (contDiffOn_zero.mpr hc) h0
  have ha₀_1 : ContDiffOn ℝ 1 a₀ (Ioi 0) :=
    contDiffOn_of_hasDerivAt_Ioi_local (n := 0) ha₀_deriv (by
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (hF1.continuousOn.comp ha₀_cont ha₀_maps).div
        ((hc.comp ha₀_cont ha₀_maps).mul (ha₀_cont.sub continuousOn_id)) fun x hx ↦
          mul_ne_zero (hf_pos (a₀ x) (ha₀_pos x)).ne' (sub_ne_zero.mpr (ha₀_gt_x x hx).ne'))
  have hf_eq_ratio : ∀ x ∈ Ioi (0 : ℝ), heteroclinicF x =
      fnG heteroclinicF (a₀ x) / (2 * lam_het * fnF heteroclinicF (a₀ x)) := by
    intro x hx; have h_gsp := hasGeometricScaling_heteroclinicF (a₀ x) (ha₀_pos x)
    rw [yBar_def, hxb_a₀ x hx] at h_gsp
    have hF_ne := (fnF_pos hc h0 hf_pos (ha₀_pos x)).ne'
    field_simp [lam_het_pos.ne', hF_ne] at h_gsp ⊢; linarith
  have hf_1 : ContDiffOn ℝ 1 heteroclinicF (Ioi 0) :=
    ContDiffOn.congr ((hG1.comp ha₀_1 ha₀_maps).div
      (contDiffOn_const.mul (hF1.comp ha₀_1 ha₀_maps)) fun x hx ↦
        mul_ne_zero (mul_ne_zero two_ne_zero lam_het_pos.ne')
          (fnF_pos hc h0 hf_pos (ha₀_pos x)).ne') hf_eq_ratio
  have hF2 := contDiffOn_fnF (n := 1) hf_1 h0
  have hG2 := contDiffOn_fnG (n := 1) hf_1 h0
  have ha₀_2 : ContDiffOn ℝ 2 a₀ (Ioi 0) :=
    contDiffOn_of_hasDerivAt_Ioi_local (n := 1) ha₀_deriv
      (((hF2.of_le (by norm_num)).comp ha₀_1 ha₀_maps).div
        ((hf_1.comp ha₀_1 ha₀_maps).mul (ha₀_1.sub contDiffOn_id)) fun x hx ↦
          mul_ne_zero (hf_pos (a₀ x) (ha₀_pos x)).ne' (sub_ne_zero.mpr (ha₀_gt_x x hx).ne'))
  exact ContDiffOn.congr ((hG2.comp ha₀_2 ha₀_maps).div
    (contDiffOn_const.mul (hF2.comp ha₀_2 ha₀_maps)) fun x hx ↦
      mul_ne_zero (mul_ne_zero two_ne_zero lam_het_pos.ne')
        (fnF_pos hc h0 hf_pos (ha₀_pos x)).ne') hf_eq_ratio

/-! ### 5. Non-Power-Law Proof and Elasticity/Moment Estimates -/

private lemma abs_exp_wFn_diff_sub_one_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.exp (wFn x * u_het (Real.log x) - wFn y * u_het (Real.log y)) - 1| ≤
      2 * R_het := by
  have h1 : |wFn x * u_het (Real.log x)| ≤ R_het / 2 := by
    rw [abs_mul, abs_of_nonneg (wFn_pos hx).le]
    exact (mul_le_mul (wFn_le_half hx.le) (u_het_abs_le _) (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)
  have h2 : |wFn y * u_het (Real.log y)| ≤ R_het / 2 := by
    rw [abs_mul, abs_of_nonneg (wFn_pos hy).le]
    exact (mul_le_mul (wFn_le_half hy.le) (u_het_abs_le _) (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)
  have habs : |wFn x * u_het (Real.log x) - wFn y * u_het (Real.log y)| ≤ R_het :=
    (abs_sub _ _).trans (by linarith)
  have hle1 : |wFn x * u_het (Real.log x) - wFn y * u_het (Real.log y)| ≤ 1 := by
    rw [R_het_def] at habs; linarith
  exact (Real.abs_exp_sub_one_le hle1).trans (by linarith)

private lemma heteroclinicF_ratio_eq {x : ℝ} (hx : 0 < x) :
    heteroclinicF (2 * x) / heteroclinicF x =
      (2 : ℝ) ^ p1_het * ((1 + 2 * x) / (1 + x)) ^ (p2_het - p1_het) *
        Real.exp (wFn (2 * x) * u_het (Real.log (2 * x)) - wFn x * u_het (Real.log x)) := by
  rw [heteroclinicF_def, heteroclinicF_def, fPert_def, fPert_def, fBase_def, fBase_def,
    Real.mul_rpow (by norm_num) hx.le]
  have hxp1 : x ^ p1_het ≠ 0 := (Real.rpow_pos_of_pos hx p1_het).ne'
  have h1xp : (1 + x) ^ (p2_het - p1_het) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  calc (2 ^ p1_het * x ^ p1_het * (1 + 2 * x) ^ (p2_het - p1_het) *
        Real.exp (wFn (2 * x) * u_het (Real.log (2 * x)))) /
        (x ^ p1_het * (1 + x) ^ (p2_het - p1_het) *
          Real.exp (wFn x * u_het (Real.log x)))
      = 2 ^ p1_het * ((1 + 2 * x) ^ (p2_het - p1_het) / (1 + x) ^ (p2_het - p1_het)) *
          (Real.exp (wFn (2 * x) * u_het (Real.log (2 * x))) /
            Real.exp (wFn x * u_het (Real.log x))) := by field_simp [hxp1, h1xp]
    _ = (2 : ℝ) ^ p1_het * ((1 + 2 * x) / (1 + x)) ^ (p2_het - p1_het) *
          Real.exp (wFn (2 * x) * u_het (Real.log (2 * x)) - wFn x * u_het (Real.log x)) := by
        rw [← Real.div_rpow (by linarith : 0 ≤ 1 + 2 * x) (by linarith : 0 ≤ 1 + x),
          ← Real.exp_sub]

/-- `heteroclinicF` is not a power law $A x^p$ on $(0, \infty)$. -/
theorem heteroclinicF_not_powerLaw :
    ¬ ∃ (A p : ℝ), ∀ x > 0, heteroclinicF x = A * x ^ p := by
  rintro ⟨A, p, hf_pow⟩
  set x₁ : ℝ := 1 / 100; set x₂ : ℝ := 100
  have hx₁ : 0 < x₁ := by norm_num
  have hx₂ : 0 < x₂ := by norm_num
  have hA_ne : A ≠ 0 := by
    have h1 := hf_pow 1 zero_lt_one; have hpos := heteroclinicF_pos 1 zero_lt_one
    intro h0; rw [h0, zero_mul] at h1; linarith
  have hratio_eq : heteroclinicF (2 * x₁) / heteroclinicF x₁ =
      heteroclinicF (2 * x₂) / heteroclinicF x₂ := by
    have hr : ∀ x > 0, heteroclinicF (2 * x) / heteroclinicF x = (2 : ℝ) ^ p := fun x hx ↦ by
      rw [hf_pow (2 * x) (by positivity), hf_pow x hx, Real.mul_rpow (by norm_num) hx.le]
      field_simp [hA_ne, (Real.rpow_pos_of_pos hx p).ne']
    rw [hr x₁ hx₁, hr x₂ hx₂]
  have hp2_p1_gt : 9 / 10 ≤ p2_het - p1_het := by linarith [p2_het_gt, p1_het_le_inv200]
  have hp2_p1_lt : p2_het - p1_het ≤ 1 := by linarith [p2_het_lt, p1_het_pos]
  have hR2 : 2 * R_het ≤ 1 / 100 := by rw [R_het_def]; norm_num
  have h_small_ub : heteroclinicF (2 * x₁) / heteroclinicF x₁ ≤ 13 / 10 := by
    rw [heteroclinicF_ratio_eq hx₁]
    have h2p : (2 : ℝ) ^ p1_het ≤ 11 / 10 := by
      have h1 : (2 : ℝ) ^ p1_het ≤ (2 : ℝ) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [p1_het_le_inv200])
      have h2 : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 11 / 10 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by norm_num) ?_
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hfrac : ((1 + 2 * x₁) / (1 + x₁)) ^ (p2_het - p1_het) ≤ 11 / 10 :=
      (Real.rpow_le_rpow_of_exponent_le (by dsimp [x₁]; norm_num) hp2_p1_lt).trans_eq
        (Real.rpow_one _) |>.trans (by dsimp [x₁]; norm_num)
    have hexp : Real.exp (wFn (2 * x₁) * u_het (Real.log (2 * x₁)) -
        wFn x₁ * u_het (Real.log x₁)) ≤ 101 / 100 :=
      (sub_le_iff_le_add.mp ((abs_le.mp (abs_exp_wFn_diff_sub_one_le (x := 2 * x₁) (y := x₁)
        (by positivity) hx₁)).2.trans hR2)).trans_eq (by norm_num)
    calc (2 : ℝ) ^ p1_het * ((1 + 2 * x₁) / (1 + x₁)) ^ (p2_het - p1_het) *
          Real.exp (wFn (2 * x₁) * u_het (Real.log (2 * x₁)) -
            wFn x₁ * u_het (Real.log x₁))
        ≤ (11 / 10) * (11 / 10) * (101 / 100) := by gcongr
      _ ≤ 13 / 10 := by norm_num
  have h_large_lb : 14 / 10 ≤ heteroclinicF (2 * x₂) / heteroclinicF x₂ := by
    rw [heteroclinicF_ratio_eq hx₂]
    have h2p : 1 ≤ (2 : ℝ) ^ p1_het := Real.one_le_rpow (by norm_num) p1_het_pos.le
    have hfrac : 3 / 2 ≤ ((1 + 2 * x₂) / (1 + x₂)) ^ (p2_het - p1_het) := by
      have h_pow1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 19 / 10)
        (by dsimp [x₂]; norm_num : (19 / 10 : ℝ) ≤ (1 + 2 * x₂) / (1 + x₂))
        (by norm_num : (0 : ℝ) ≤ 9 / 10)
      have h_pow2 := Real.rpow_le_rpow_of_exponent_le
        (by dsimp [x₂]; norm_num : (1 : ℝ) ≤ (1 + 2 * x₂) / (1 + x₂)) hp2_p1_gt
      have h_num : (3 / 2 : ℝ) ≤ (19 / 10 : ℝ) ^ (9 / 10 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
        rw [← Real.rpow_natCast ((19 / 10 : ℝ) ^ (9 / 10 : ℝ)) 10, ← Real.rpow_mul (by norm_num)]
        have hexp : (9 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_natCast]; norm_num
      linarith
    have hexp : 99 / 100 ≤ Real.exp (wFn (2 * x₂) * u_het (Real.log (2 * x₂)) -
        wFn x₂ * u_het (Real.log x₂)) :=
      (by norm_num : (99 / 100 : ℝ) ≤ -(1 / 100 : ℝ) + 1).trans (le_sub_iff_add_le.mp
        ((neg_le_neg hR2).trans (abs_le.mp (abs_exp_wFn_diff_sub_one_le (x := 2 * x₂) (y := x₂)
          (by positivity) hx₂)).1))
    calc (14 / 10 : ℝ) ≤ 1 * (3 / 2) * (99 / 100) := by norm_num
      _ ≤ (2 : ℝ) ^ p1_het * ((1 + 2 * x₂) / (1 + x₂)) ^ (p2_het - p1_het) *
            Real.exp (wFn (2 * x₂) * u_het (Real.log (2 * x₂)) -
              wFn x₂ * u_het (Real.log x₂)) := by gcongr
  linarith

private lemma elasticity_abs_le_of_heteroclinicF {x : ℝ} (hx : 0 < x) :
    |elasticity heteroclinicF x| ≤ 30 := by
  set a := aPert p1_het p2_het u_het x; have ha : 0 < a := aPert_pos p1_het p2_het u_het x
  have hxb : xBar heteroclinicF a = x := xBar_aPert p1_het_pos p2_het_gt p2_het_lt
    R_het_nonneg p1_het_add_R_het_le u_het.continuous u_het_abs_le hx
  have hprod : a * theta heteroclinicF a = x :=
    (mul_theta_eq_xBar ha.ne' (heteroclinicF_pos a ha).ne').trans hxb
  have hE := elasticity_xBar_of_hasScaleFreeGSP (contDiffOn_heteroclinicF.of_le (by norm_num))
    tendsto_heteroclinicF_zero heteroclinicF_pos hasScaleFreeGSP_heteroclinicF ha
  rw [hprod] at hE
  have h_eq_f : fPert p1_het p2_het u_het = heteroclinicF := rfl
  have hth := theta_fPert_bounds p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
    p1_het_add_R_het_le u_het.continuous u_het_abs_le ha
  have hR_le : R_het ≤ 1 / 200 := by rw [R_het_def]; norm_num
  have hA := normMomentA_fPert_sub_fRef_le p1_het_pos p1_het_le_inv200 p2_het_gt p2_het_lt
    hR_le u_het.continuous u_het_abs_le ha
  have hC := normMomentC_fPert_sub_fRef_le p1_het_pos p1_het_le_inv200 p2_het_gt p2_het_lt
    hR_le u_het.continuous u_het_abs_le ha
  have href := fRef_moment_bounds ha; rw [h_eq_f] at hth hA hC; rw [abs_le] at hA hC
  have hpr : 50 * (p1_het + R_het) ≤ 1 / 100 := by linarith [p1_het_add_R_het_le]
  have hA_bd : 0 ≤ normMomentA heteroclinicF a ∧ normMomentA heteroclinicF a ≤ 2 :=
    ⟨by linarith [hA.1, href.1.1, p1_het_pos, R_het_nonneg],
      by linarith [hA.2, href.1.2, p1_het_pos, R_het_nonneg]⟩
  have hC_bd : 1 / 4 ≤ normMomentC heteroclinicF a := by linarith [hC.1, href.2.2.1.1]
  have hfac1 : |theta heteroclinicF a / (1 - theta heteroclinicF a)| ≤ 3 := by
    have hnn : 0 ≤ theta heteroclinicF a / (1 - theta heteroclinicF a) :=
      div_nonneg (by linarith [hth.1]) (by linarith [hth.2])
    rw [abs_of_nonneg hnn, div_le_iff₀ (by linarith [hth.2])]; linarith [hth.1, hth.2]
  have hfac2 : |normMomentA heteroclinicF a / normMomentC heteroclinicF a - 1| ≤ 9 := by
    have hdiv : normMomentA heteroclinicF a / normMomentC heteroclinicF a ≤ 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith [hA_bd.2, hC_bd]
    have hnn : 0 ≤ normMomentA heteroclinicF a / normMomentC heteroclinicF a :=
      div_nonneg hA_bd.1 (by linarith)
    rw [abs_le]; constructor <;> linarith
  rw [hE, abs_mul]
  exact (mul_le_mul hfac1 hfac2 (abs_nonneg _) (by norm_num)).trans (by norm_num)

private lemma continuousOn_rescaledShape_het {a : ℝ} (ha : 0 < a) :
    ContinuousOn (rescaledShape heteroclinicF a) (Ioi 0) :=
  (continuousOn_heteroclinicF.comp (continuousOn_const.mul continuousOn_id)
    fun _ hs ↦ mul_pos ha hs).div_const (heteroclinicF a)

private lemma tendsto_rescaledShape_het_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (rescaledShape heteroclinicF a) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h_mul : Tendsto (fun s ↦ a * s) (nhdsWithin 0 (Ioi 0)) (nhds (a * 0)) :=
    (tendsto_const_nhds (x := a)).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at h_mul
  have ht_mul : Tendsto (fun s ↦ a * s) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h_mul, eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ mul_pos ha hs⟩
  have h_div := (tendsto_heteroclinicF_zero.comp ht_mul).div_const (heteroclinicF a)
  rw [zero_div] at h_div
  exact h_div.congr fun s ↦ (rescaledShape_def heteroclinicF a s).symm

private lemma intervalIntegrable_wm_of_heteroclinicF {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun u ↦ u * (u - a * theta heteroclinicF a) ^ 2 *
      deriv heteroclinicF u) volume 0 a := by
  have hd_cont := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp
    (contDiffOn_heteroclinicF.of_le (by norm_num))).2.2.continuousOn
  have hc : ContinuousOn (fun u ↦ u * (u - a * theta heteroclinicF a) ^ 2 *
      deriv heteroclinicF u) (Ioi 0) :=
    (continuousOn_id.mul ((continuousOn_id.sub continuousOn_const).pow 2)).mul hd_cont
  have h_lim : Tendsto (fun u ↦ u * (u - a * theta heteroclinicF a) ^ 2 *
      deriv heteroclinicF u) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun u ↦ (u - a * theta heteroclinicF a) ^ 2 *
        30 * heteroclinicF u) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      have heq : u * (u - a * theta heteroclinicF a) ^ 2 * deriv heteroclinicF u =
          (u - a * theta heteroclinicF a) ^ 2 * elasticity heteroclinicF u *
            heteroclinicF u := by
        rw [elasticity_def]; field_simp [(heteroclinicF_pos u hu).ne']
      rw [Real.norm_eq_abs, heq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (heteroclinicF_pos u hu)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (elasticity_abs_le_of_heteroclinicF hu) (sq_nonneg _))
        (heteroclinicF_pos u hu).le
    · simpa using ((((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const
        (a * theta heteroclinicF a)).pow 2).mul_const (30 : ℝ)).mul tendsto_heteroclinicF_zero
  exact intervalIntegrable_of_continuousOn_Ioi hc h_lim ha.le

private lemma intervalIntegrable_var_of_heteroclinicF {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun s ↦ (s - theta heteroclinicF a) ^ 2 *
      rescaledShape heteroclinicF a s *
      (elasticity heteroclinicF (a * s) -
        elasticity heteroclinicF (a * theta heteroclinicF a)) ^ 2) volume 0 1 := by
  have hd_cont := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mp
    (contDiffOn_heteroclinicF.of_le (by norm_num))).2.2.continuousOn
  have hE_cont : ContinuousOn (elasticity heteroclinicF) (Ioi 0) := by
    rw [show elasticity heteroclinicF = fun x ↦ x * deriv heteroclinicF x / heteroclinicF x from
      funext (elasticity_def heteroclinicF)]
    exact (continuousOn_id.mul hd_cont).div continuousOn_heteroclinicF
      fun x hx ↦ (heteroclinicF_pos x hx).ne'
  have hc : ContinuousOn (fun s ↦ (s - theta heteroclinicF a) ^ 2 *
      rescaledShape heteroclinicF a s *
      (elasticity heteroclinicF (a * s) -
        elasticity heteroclinicF (a * theta heteroclinicF a)) ^ 2) (Ioi 0) :=
    (((continuousOn_id.sub continuousOn_const).pow 2).mul
      (continuousOn_rescaledShape_het ha)).mul
      (((hE_cont.comp (continuousOn_const.mul continuousOn_id)
        fun _ hs ↦ mul_pos ha hs).sub continuousOn_const).pow 2)
  have hth_pos := theta_pos continuousOn_heteroclinicF tendsto_heteroclinicF_zero
    heteroclinicF_pos ha
  have hth_lt := theta_lt_one continuousOn_heteroclinicF tendsto_heteroclinicF_zero
    heteroclinicF_pos ha
  have h_lim : Tendsto (fun s ↦ (s - theta heteroclinicF a) ^ 2 *
      rescaledShape heteroclinicF a s *
      (elasticity heteroclinicF (a * s) -
        elasticity heteroclinicF (a * theta heteroclinicF a)) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun s ↦ 3600 * rescaledShape heteroclinicF a s) ?_
      (by simpa using (tendsto_const_nhds (x :=
        (3600 : ℝ))).mul (tendsto_rescaledShape_het_zero ha))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)]
      with s (hs0 : 0 < s) (hs1 : s < 1)
    have hsq1 : (s - theta heteroclinicF a) ^ 2 ≤ 1 := by
      have habs : |s - theta heteroclinicF a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [sq_abs (s - theta heteroclinicF a)]
    have hE_bd : (elasticity heteroclinicF (a * s) -
        elasticity heteroclinicF (a * theta heteroclinicF a)) ^ 2 ≤ 3600 := by
      have habs : |elasticity heteroclinicF (a * s) -
          elasticity heteroclinicF (a * theta heteroclinicF a)| ≤ 60 :=
        (abs_sub _ _).trans (by
          linarith [elasticity_abs_le_of_heteroclinicF (mul_pos ha hs0),
            elasticity_abs_le_of_heteroclinicF (mul_pos ha hth_pos)])
      have hsq := sq_le_sq' (by linarith [(abs_le.mp habs).1]) (abs_le.mp habs).2
      linarith
    have hg_pos : 0 < rescaledShape heteroclinicF a s := by
      rw [rescaledShape_def]
      exact div_pos (heteroclinicF_pos _ (mul_pos ha hs0)) (heteroclinicF_pos a ha)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hg_pos.le)
      (sq_nonneg _))]
    calc (s - theta heteroclinicF a) ^ 2 * rescaledShape heteroclinicF a s *
          (elasticity heteroclinicF (a * s) -
            elasticity heteroclinicF (a * theta heteroclinicF a)) ^ 2
        ≤ 1 * rescaledShape heteroclinicF a s * 3600 := by gcongr
      _ = 3600 * rescaledShape heteroclinicF a s := by ring
  exact intervalIntegrable_of_continuousOn_Ioi hc h_lim zero_le_one

/-! ### 6. Direct Disproofs of `lem:wm-var`, `thm:GSP`, and `rem:weaker` -/

private lemma quadNormalizerD_heteroclinicF_ge :
    13 / 216 - 1 / 10000 ≤ quadNormalizerD heteroclinicF 1 := by
  have hD_r : quadNormalizerD fRef 1 = 13 / 216 := by
    rw [quadNormalizerD_fRef zero_lt_one]; norm_num
  have h_eq_f : fPert p1_het p2_het u_het = heteroclinicF := rfl
  have hth_diff := theta_fPert_sub_fRef_le p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
    p1_het_add_R_het_le u_het.continuous u_het_abs_le zero_lt_one
  have hth_u := theta_fPert_bounds p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
    p1_het_add_R_het_le u_het.continuous u_het_abs_le zero_lt_one
  rw [h_eq_f] at hth_diff hth_u
  have hth_r : theta fRef 1 = 5 / 9 := by rw [theta_fRef zero_lt_one]; norm_num
  have hi_u : IntervalIntegrable (fun s ↦
      (s - theta heteroclinicF 1) ^ 2 * rescaledShape heteroclinicF 1 s) volume 0 1 := by
    have hc : ContinuousOn (fun s ↦ (s - theta heteroclinicF 1) ^ 2 *
        rescaledShape heteroclinicF 1 s) (Ioi 0) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).mul
        (continuousOn_rescaledShape_het zero_lt_one)
    refine intervalIntegrable_of_continuousOn_Ioi hc ?_ zero_le_one
    refine squeeze_zero_norm' (a := fun s ↦ rescaledShape heteroclinicF 1 s) ?_
      (tendsto_rescaledShape_het_zero zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)]
      with s (hs0 : 0 < s) (hs1 : s < 1)
    have habs : |s - theta heteroclinicF 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hth_u.1, hth_u.2]
    have hg_pos : 0 < rescaledShape heteroclinicF 1 s := by
      rw [rescaledShape_def, one_mul]
      exact div_pos (heteroclinicF_pos s hs0) (heteroclinicF_pos 1 zero_lt_one)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hg_pos.le)]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (s - theta heteroclinicF 1)])
      hg_pos.le).trans_eq (one_mul _)
  have hi_ref : IntervalIntegrable (fun s ↦
      (s - theta fRef 1) ^ 2 * rescaledShape fRef 1 s) volume 0 1 := by
    have hc : Continuous (fun s ↦ (s - theta fRef 1) ^ 2 * rescaledShape fRef 1 s) := by
      simp_rw [rescaledShape_def, fRef_def]; fun_prop
    exact hc.intervalIntegrable 0 1
  have hi_bd : IntervalIntegrable (fun s : ℝ ↦
      (1 - s ^ p1_het) + (2 * R_het + 1000 * (p1_het + R_het))) volume 0 1 :=
    (intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_rpow'
      (by linarith [p1_het_pos]))).add intervalIntegrable_const
  have h_diff_ub : quadNormalizerD fRef 1 - quadNormalizerD heteroclinicF 1 ≤ 1 / 10000 := by
    rw [quadNormalizerD_def, quadNormalizerD_def, ← intervalIntegral.integral_sub hi_ref hi_u]
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
      (hi_ref.sub hi_u) hi_bd ?_).trans ?_
    · intro s hs; have hs0 := hs.1; have hs1 := hs.2; set z : ℝ := (1 + s) / 2
      have hz0 : 0 < z := by dsimp [z]; linarith
      have hz1 : z ≤ 1 := by dsimp [z]; linarith
      have h_gr_eq : rescaledShape fRef 1 s = z := by
        rw [rescaledShape_def, fRef_def, fRef_def, one_mul]; dsimp [z]; ring
      have h_gu_eq : rescaledShape heteroclinicF 1 s =
          s ^ p1_het * z ^ (p2_het - p1_het) *
            Real.exp (wFn s * u_het (Real.log s) - wFn 1 * u_het (Real.log 1)) := by
        rw [rescaledShape_def, heteroclinicF_def, heteroclinicF_def, fPert_def, fPert_def,
          fBase_def, fBase_def, one_mul, Real.one_rpow, one_mul]
        have h1p : ((1 : ℝ) + 1) ^ (p2_het - p1_het) ≠ 0 :=
          (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have h_div : (1 + s) ^ (p2_het - p1_het) / (1 + 1) ^ (p2_het - p1_het) =
            z ^ (p2_het - p1_het) := by
          rw [← Real.div_rpow (by linarith : 0 ≤ 1 + s) (by norm_num)]; congr 1; dsimp [z]; ring
        rw [← h_div, Real.exp_sub]; field_simp [h1p]
      have hsp1 : 0 ≤ s ^ p1_het ∧ s ^ p1_het ≤ 1 :=
        ⟨(Real.rpow_pos_of_pos hs0 _).le, Real.rpow_le_one hs0.le hs1.le p1_het_pos.le⟩
      have hzp : 0 ≤ z ^ (p2_het - p1_het) ∧ z ^ (p2_het - p1_het) ≤ 1 :=
        ⟨(Real.rpow_pos_of_pos hz0 _).le,
          Real.rpow_le_one hz0.le hz1 (by linarith [p2_het_gt, p1_het_le_inv200])⟩
      have hE := abs_exp_wFn_diff_sub_one_le hs0 zero_lt_one
      have hE_ub : Real.exp (wFn s * u_het (Real.log s) - wFn 1 * u_het (Real.log 1)) ≤ 2 := by
        have hR : 2 * R_het ≤ 1 := by rw [R_het_def]; norm_num
        linarith [(abs_le.mp hE).2]
      have hgu_ub : rescaledShape heteroclinicF 1 s ≤ 2 := by
        rw [h_gu_eq]
        exact (mul_le_mul (mul_le_mul hsp1.2 hzp.2 hzp.1 (by norm_num)) hE_ub
          (Real.exp_pos _).le (by norm_num)).trans_eq (by norm_num)
      have hz_le : z ≤ z ^ (p2_het - p1_het) := (Real.rpow_one z).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by linarith [p2_het_lt, p1_het_pos]))
      have hgu_lb : z - (1 - s ^ p1_het + 2 * R_het) ≤ rescaledShape heteroclinicF 1 s := by
        rw [h_gu_eq]
        have h1 : s ^ p1_het * z * (1 - 2 * R_het) ≤ s ^ p1_het * z ^ (p2_het - p1_het) *
            Real.exp (wFn s * u_het (Real.log s) - wFn 1 * u_het (Real.log 1)) := by
          have hR_nn : 0 ≤ 1 - 2 * R_het := by rw [R_het_def]; norm_num
          exact mul_le_mul (mul_le_mul_of_nonneg_left hz_le hsp1.1)
            (by linarith [(abs_le.mp hE).1]) hR_nn (mul_nonneg hsp1.1 hzp.1)
        have h2 : z - (1 - s ^ p1_het) ≤ s ^ p1_het * z := by nlinarith [hz1, sub_nonneg.mpr hsp1.2]
        have h3 : s ^ p1_het * z * (2 * R_het) ≤ 2 * R_het := by
          have hsz1 : s ^ p1_het * z ≤ 1 :=
            (mul_le_mul hsp1.2 hz1 hz0.le (by norm_num)).trans_eq (one_mul 1)
          nlinarith [R_het_nonneg]
        linarith
      have hsq_diff : (s - theta fRef 1) ^ 2 - (s - theta heteroclinicF 1) ^ 2 ≤
          500 * (p1_het + R_het) := by
        have hfac : (s - theta fRef 1) ^ 2 - (s - theta heteroclinicF 1) ^ 2 =
            (theta heteroclinicF 1 - theta fRef 1) *
              (2 * s - theta heteroclinicF 1 - theta fRef 1) := by ring
        have h2_bd : |2 * s - theta heteroclinicF 1 - theta fRef 1| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [hth_u.1, hth_u.2, hth_r]
        rw [hfac]
        exact (le_abs_self _).trans (by
          rw [abs_mul]; exact (mul_le_mul hth_diff h2_bd (abs_nonneg _)
            (by linarith [p1_het_pos, R_het_nonneg])).trans_eq (by ring))
      have hsr_sq : (s - theta fRef 1) ^ 2 ≤ 1 := by
        have habs : |s - theta fRef 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hth_r]
        nlinarith [sq_abs (s - theta fRef 1)]
      have hg_pos : 0 ≤ rescaledShape heteroclinicF 1 s := by
        rw [rescaledShape_def, one_mul]
        exact (div_pos (heteroclinicF_pos s hs0) (heteroclinicF_pos 1 zero_lt_one)).le
      have h_t1 : ((s - theta fRef 1) ^ 2 - (s - theta heteroclinicF 1) ^ 2) *
          rescaledShape heteroclinicF 1 s ≤ 1000 * (p1_het + R_het) :=
        (mul_le_mul hsq_diff hgu_ub hg_pos (by linarith [p1_het_pos, R_het_nonneg])).trans_eq
          (by ring)
      have h_t2 : (s - theta fRef 1) ^ 2 *
          (rescaledShape fRef 1 s - rescaledShape heteroclinicF 1 s) ≤
          (1 - s ^ p1_het) + 2 * R_het := by
        have hsub : rescaledShape fRef 1 s - rescaledShape heteroclinicF 1 s ≤
            1 - s ^ p1_het + 2 * R_het := by linarith [h_gr_eq]
        rcases le_or_gt 0 (rescaledShape fRef 1 s - rescaledShape heteroclinicF 1 s) with hp | hn
        · exact (mul_le_mul hsr_sq hsub hp zero_le_one).trans_eq (one_mul _)
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le)
            (by linarith [hsp1.2, R_het_nonneg])
      linarith
    · have hi_p1 : IntervalIntegrable (fun s : ℝ ↦ s ^ p1_het) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith [p1_het_pos])
      rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hi_p1)
          intervalIntegrable_const,
        intervalIntegral.integral_sub intervalIntegrable_const hi_p1,
        intervalIntegral.integral_const, intervalIntegral.integral_const,
        integral_rpow (Or.inl (by linarith [p1_het_pos]))]
      simp only [Real.one_rpow, Real.zero_rpow (by linarith [p1_het_pos] : p1_het + 1 ≠ 0),
        sub_zero, smul_eq_mul, one_mul]
      have hp_div : 1 - 1 / (p1_het + 1) ≤ p1_het := by
        have heq : 1 - 1 / (p1_het + 1) = p1_het / (p1_het + 1) := by
          field_simp [show p1_het + 1 ≠ 0 by linarith [p1_het_pos]]; ring
        rw [heq]; exact div_le_self p1_het_pos.le (by linarith [p1_het_pos])
      rw [p1_het_def] at hp_div ⊢; rw [R_het_def]; linarith
  linarith

private lemma heteroclinicF_disproves_wm_at_one :
    elasticity heteroclinicF (1 * theta heteroclinicF 1) ≠
      (∫ s in (0 : ℝ)..1, (s - theta heteroclinicF 1) ^ 2 *
        rescaledShape heteroclinicF 1 s * elasticity heteroclinicF (1 * s)) /
        quadNormalizerD heteroclinicF 1 := by
  have hE := elasticity_xBar_of_hasScaleFreeGSP (contDiffOn_heteroclinicF.of_le (by norm_num))
    tendsto_heteroclinicF_zero heteroclinicF_pos hasScaleFreeGSP_heteroclinicF zero_lt_one
  have hWM := weighted_elasticity_mean_eq (contDiffOn_heteroclinicF.of_le (by norm_num))
    tendsto_heteroclinicF_zero heteroclinicF_pos zero_lt_one
    (intervalIntegrable_wm_of_heteroclinicF zero_lt_one)
  rw [hE, hWM]
  have h_eq_f : fPert p1_het p2_het u_het = heteroclinicF := rfl
  have hR_le : R_het ≤ 1 / 200 := by rw [R_het_def]; norm_num
  have hA := normMomentA_fPert_sub_fRef_le p1_het_pos p1_het_le_inv200 p2_het_gt p2_het_lt
    hR_le u_het.continuous u_het_abs_le zero_lt_one
  have hC := normMomentC_fPert_sub_fRef_le p1_het_pos p1_het_le_inv200 p2_het_gt p2_het_lt
    hR_le u_het.continuous u_het_abs_le zero_lt_one
  have hth := theta_fPert_sub_fRef_le p1_het_pos p2_het_gt p2_het_lt R_het_nonneg
    p1_het_add_R_het_le u_het.continuous u_het_abs_le zero_lt_one
  rw [h_eq_f] at hA hC hth; rw [abs_le] at hA hC hth
  have hD_lo := quadNormalizerD_heteroclinicF_ge
  have hA_r : normMomentA fRef 1 = 3 / 4 := by rw [normMomentA_fRef zero_lt_one]; norm_num
  have hC_r : normMomentC fRef 1 = 7 / 12 := by rw [normMomentC_fRef zero_lt_one]; norm_num
  have hth_r : theta fRef 1 = 5 / 9 := by rw [theta_fRef zero_lt_one]; norm_num
  have h25 : 25 * (p1_het + R_het) ≤ 1 / 10000 := by rw [p1_het_def, R_het_def]; norm_num
  have h50 : 50 * (p1_het + R_het) ≤ 1 / 10000 := by rw [p1_het_def, R_het_def]; norm_num
  have h250 : 250 * (p1_het + R_het) ≤ 1 / 10000 := by rw [p1_het_def, R_het_def]; norm_num
  have hA_lo : 3 / 4 - 1 / 10000 ≤ normMomentA heteroclinicF 1 := by linarith [hA.1, hA_r]
  have hC_hi : normMomentC heteroclinicF 1 ≤ 7 / 12 + 1 / 10000 := by linarith [hC.2, hC_r]
  have hC_pos : 0 < normMomentC heteroclinicF 1 := by linarith [hC.1, hC_r, h50]
  have hth_lo : 5 / 9 - 1 / 10000 ≤ theta heteroclinicF 1 := by linarith [hth.1, hth_r]
  have hth_hi : theta heteroclinicF 1 ≤ 5 / 9 + 1 / 10000 := by linarith [hth.2, hth_r]
  have h_lhs_gt : 35 / 100 < (theta heteroclinicF 1 / (1 - theta heteroclinicF 1)) *
      (normMomentA heteroclinicF 1 / normMomentC heteroclinicF 1 - 1) := by
    have hfac1 : (5 / 9 - 1 / 10000 : ℝ) / (4 / 9 + 1 / 10000) ≤
        theta heteroclinicF 1 / (1 - theta heteroclinicF 1) :=
      div_le_div₀ (by linarith only [hth_lo]) hth_lo (by linarith only [hth_hi])
        (by linarith only [hth_lo])
    have hfac2 : (3 / 4 - 1 / 10000 : ℝ) / (7 / 12 + 1 / 10000) - 1 ≤
        normMomentA heteroclinicF 1 / normMomentC heteroclinicF 1 - 1 := by gcongr
    have hmul := mul_le_mul hfac1 hfac2 (by norm_num) (div_nonneg (by linarith) (by linarith))
    linarith
  have h_rhs_lt : (1 - theta heteroclinicF 1) ^ 2 / quadNormalizerD heteroclinicF 1 - 3 <
      30 / 100 := by
    have hsq : (1 - theta heteroclinicF 1) ^ 2 ≤ (4 / 9 + 1 / 10000 : ℝ) ^ 2 := by
      gcongr <;> linarith
    have hdiv := div_le_div₀ (by positivity : (0 : ℝ) ≤ (4 / 9 + 1 / 10000) ^ 2) hsq
      (by norm_num : (0 : ℝ) < 13 / 216 - 1 / 10000) hD_lo
    linarith
  linarith

private lemma heteroclinicF_disproves_var :
    ¬ ∀ a > 0, ∫ s in (0 : ℝ)..1, (s - theta heteroclinicF a) ^ 2 *
      rescaledShape heteroclinicF a s *
      (elasticity heteroclinicF (a * s) -
        elasticity heteroclinicF (a * theta heteroclinicF a)) ^ 2 = 0 := by
  intro hvar
  obtain ⟨A, _, p, _, hf_pow, _⟩ := rigidity_of_vanishing_elasticity_variance
    (contDiffOn_heteroclinicF.of_le (by norm_num)) tendsto_heteroclinicF_zero heteroclinicF_pos
    hasGeometricScaling_heteroclinicF
    fun a ha ↦ ⟨intervalIntegrable_var_of_heteroclinicF ha, hvar a ha⟩
  exact heteroclinicF_not_powerLaw ⟨A, p, hf_pow⟩

/-- Joint counterexample witness providing a strictly positive $C^2(0, \infty)$ function with
$f(0^+) = 0$, locally Lipschitz elasticity, and the Geometric Scaling Property that is not a
power law. -/
theorem heteroclinic_counterexample_witness :
    ∃ (f : ℝ → ℝ) (lam : ℝ), 0 < lam ∧ ContDiffOn ℝ 2 f (Ioi 0) ∧
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧ (∀ x > 0, 0 < f x) ∧
      LocallyLipschitzOn (Ioi 0) (elasticity f) ∧
      HasGeometricScaling f lam ∧ HasScaleFreeGSP f lam ∧
      ¬ ∃ (A p : ℝ), ∀ x > 0, f x = A * x ^ p := by
  have hf1 : ContDiffOn ℝ 1 heteroclinicF (Ioi 0) :=
    contDiffOn_heteroclinicF.of_le (by norm_num)
  have hd_c1 : ContDiffOn ℝ 1 (deriv heteroclinicF) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp
      contDiffOn_heteroclinicF).2.2
  have hE_c1 : ContDiffOn ℝ 1 (elasticity heteroclinicF) (Ioi 0) := by
    rw [show elasticity heteroclinicF = fun x ↦ x * deriv heteroclinicF x / heteroclinicF x from
      funext (elasticity_def heteroclinicF)]
    exact (contDiffOn_id.mul hd_c1).div hf1 fun x hx ↦ (heteroclinicF_pos x hx).ne'
  exact ⟨heteroclinicF, lam_het, lam_het_pos, contDiffOn_heteroclinicF,
    tendsto_heteroclinicF_zero, heteroclinicF_pos, hE_c1.locallyLipschitzOn (convex_Ioi 0),
    hasGeometricScaling_heteroclinicF, hasScaleFreeGSP_heteroclinicF, heteroclinicF_not_powerLaw⟩

/-- Refutation of power-law rigidity for $C^2(0, \infty)$ positive functions with $f(0^+) = 0$
satisfying the scale-free Geometric Scaling Property (`HasScaleFreeGSP`). -/
theorem refute_thm_GSP :
    ¬ ∀ (f : ℝ → ℝ) (lam : ℝ), ContDiffOn ℝ 2 f (Ioi 0) →
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) → (∀ x > 0, 0 < f x) →
      HasScaleFreeGSP f lam →
      ∃ A > 0, ∃ p > 0, (∀ x > 0, f x = A * x ^ p) ∧ lam = powerLawLambda p := by
  intro h
  obtain ⟨f, lam, _, hf2, h0, hf_pos, _, _, hgsp, hnot⟩ := heteroclinic_counterexample_witness
  obtain ⟨A, _, p, _, hpow, _⟩ := h f lam hf2 h0 hf_pos hgsp; exact hnot ⟨A, p, hpow⟩

/-- Refutation of power-law rigidity for $C^2(0, \infty)$ positive functions with $f(0^+) = 0$
satisfying the geometric-centroid scaling property (`HasGeometricScaling`). -/
theorem refute_thm_GSP_geometric :
    ¬ ∀ (f : ℝ → ℝ) (lam : ℝ), ContDiffOn ℝ 2 f (Ioi 0) →
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) → (∀ x > 0, 0 < f x) →
      HasGeometricScaling f lam →
      ∃ A > 0, ∃ p > 0, (∀ x > 0, f x = A * x ^ p) ∧ lam = powerLawLambda p := by
  intro h
  obtain ⟨f, lam, _, hf2, h0, hf_pos, _, hgsp, _, hnot⟩ := heteroclinic_counterexample_witness
  obtain ⟨A, _, p, _, hpow, _⟩ := h f lam hf2 h0 hf_pos hgsp; exact hnot ⟨A, p, hpow⟩

/-- Refutation of power-law rigidity under the weaker hypotheses $f \in C^1(0, \infty)$, $f > 0$,
$f(0^+) = 0$, and locally Lipschitz elasticity on $(0, \infty)$. -/
theorem refute_rem_weaker :
    ¬ ∀ (f : ℝ → ℝ) (lam : ℝ), ContDiffOn ℝ 1 f (Ioi 0) →
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) → (∀ x > 0, 0 < f x) →
      LocallyLipschitzOn (Ioi 0) (elasticity f) → HasScaleFreeGSP f lam →
      ∃ A > 0, ∃ p > 0, (∀ x > 0, f x = A * x ^ p) ∧ lam = powerLawLambda p := by
  intro h
  obtain ⟨f, lam, _, hf2, h0, hf_pos, hlip, _, hgsp, hnot⟩ := heteroclinic_counterexample_witness
  obtain ⟨A, _, p, _, hpow, _⟩ := h f lam (hf2.of_le (by norm_num)) h0 hf_pos hlip hgsp
  exact hnot ⟨A, p, hpow⟩

/-- Refutation of the weighted-mean elasticity identity on a $C^2(0, \infty)$ positive solution
satisfying `HasScaleFreeGSP` with $f(0^+) = 0$. -/
theorem refute_lem_wm_var_eq_4_8 :
    ¬ ∀ (f : ℝ → ℝ) (lam : ℝ), ContDiffOn ℝ 2 f (Ioi 0) →
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) → (∀ x > 0, 0 < f x) →
      HasScaleFreeGSP f lam → ∀ a > 0,
        elasticity f (a * theta f a) =
          (∫ s in (0 : ℝ)..1,
            (s - theta f a) ^ 2 * rescaledShape f a s * elasticity f (a * s)) /
            quadNormalizerD f a :=
  fun h ↦ heteroclinicF_disproves_wm_at_one (h heteroclinicF lam_het contDiffOn_heteroclinicF
    tendsto_heteroclinicF_zero heteroclinicF_pos hasScaleFreeGSP_heteroclinicF 1 zero_lt_one)

/-- Refutation of the vanishing weighted elasticity variance identity on a $C^2(0, \infty)$
positive solution satisfying `HasScaleFreeGSP` with $f(0^+) = 0$. -/
theorem refute_lem_wm_var_eq_4_9 :
    ¬ ∀ (f : ℝ → ℝ) (lam : ℝ), ContDiffOn ℝ 2 f (Ioi 0) →
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) → (∀ x > 0, 0 < f x) →
      HasScaleFreeGSP f lam → ∀ a > 0,
        ∫ s in (0 : ℝ)..1, (s - theta f a) ^ 2 * rescaledShape f a s *
          (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2 = 0 :=
  fun h ↦ heteroclinicF_disproves_var (h heteroclinicF lam_het contDiffOn_heteroclinicF
    tendsto_heteroclinicF_zero heteroclinicF_pos hasScaleFreeGSP_heteroclinicF)

/-- Joint refutation of the weighted-mean and vanishing-variance elasticity identities under all
standing $C^2(0, \infty)$ scale-free GSP hypotheses. -/
theorem refute_lem_wm_var :
    ¬ ∀ (f : ℝ → ℝ) (lam : ℝ), ContDiffOn ℝ 2 f (Ioi 0) →
      Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) → (∀ x > 0, 0 < f x) →
      HasScaleFreeGSP f lam →
      (∀ a > 0, elasticity f (a * theta f a) =
        (∫ s in (0 : ℝ)..1,
          (s - theta f a) ^ 2 * rescaledShape f a s * elasticity f (a * s)) /
          quadNormalizerD f a) ∧
      (∀ a > 0, ∫ s in (0 : ℝ)..1, (s - theta f a) ^ 2 * rescaledShape f a s *
        (elasticity f (a * s) - elasticity f (a * theta f a)) ^ 2 = 0) :=
  fun h ↦ refute_lem_wm_var_eq_4_8 fun f lam hf2 h0 hp hgsp ↦ (h f lam hf2 h0 hp hgsp).1

end Papers.arxiv_2510_22428
