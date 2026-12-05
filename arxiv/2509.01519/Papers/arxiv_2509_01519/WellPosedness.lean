module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2509_01519.PhaseSpace

import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Local Lipschitz and Weak Dissipativity Conditions and Pathwise Well-Posedness

This module formalizes assumptions `(H1)` and `(H2)`, the parameter stability condition of
Proposition 3.1, weighted radial retractions on $D_r$, pathwise uniqueness on compact intervals,
and global existence/uniqueness of solutions to the additive-noise functional differential
equations `(1.1)`, `(2.2)`, and `(2.3)` of Hao Yang and Jian Wang, *Weak irreducibility of
stochastic delay differential equation driven by pure jump noise* (`arXiv:2509.01519`, Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2509_01519

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Assumptions (H1), (H2), and parameter stability (Section 3) -/

section AssumptionsH

variable {n : ℕ} {r : ℝ}

/-- Local Lipschitz condition **(H1)** (`arXiv:2509.01519`, Section 3, Eq. `(3.1)`):
for every $k > 0$, there exists $c_k \ge 0$ such that
$\|f(\varphi) - f(\psi)\|^2 \le c_k \|\varphi - \psi\|_r^2$ whenever
$\|\varphi\|_r \vee \|\psi\|_r \le k$. -/
def IsLocalLipschitzDrift (r : ℝ) (f : ExpCadlagPath n r → Euc n) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ c_k : ℝ, 0 ≤ c_k ∧
    ∀ φ ψ : ExpCadlagPath n r, ‖φ‖ ≤ k → ‖ψ‖ ≤ k → ‖f φ - f ψ‖ ^ 2 ≤ c_k * ‖φ - ψ‖ ^ 2

theorem IsLocalLipschitzDrift.norm_sub_le {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) {k : ℝ} (hk : 0 < k) :
    ∃ L_k : ℝ, 0 ≤ L_k ∧
      ∀ φ ψ : ExpCadlagPath n r, ‖φ‖ ≤ k → ‖ψ‖ ≤ k → ‖f φ - f ψ‖ ≤ L_k * ‖φ - ψ‖ := by
  obtain ⟨c_k, hc_nn, hc⟩ := hf k hk
  refine ⟨Real.sqrt c_k, Real.sqrt_nonneg _, fun φ ψ hφ hψ ↦ ?_⟩
  have hsq := hc φ ψ hφ hψ
  have hrhs : (Real.sqrt c_k * ‖φ - ψ‖) ^ 2 = c_k * ‖φ - ψ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc_nn]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans_eq hrhs.symm)

/-- Weak dissipativity condition **(H2)** (`arXiv:2509.01519`, Section 3, Eq. `(3.2)`/`(410)`):
there exist constants $\bar\lambda_1, \bar\lambda_2, \bar K_1, \bar K_2 \ge 0$, probability
measures $\mu_1 \in M_{(2 \vee q_1) r}$ and $\mu_2 \in M_{2r}$ on $(-\infty, 0]$, and a
continuous nonnegative function $H : \mathbb{R}^n \times \mathbb{R}^n \to [0, \infty)$ with
$H(x, x) = 0$ and $H(x, y) \le K(\|x\|^{q_1} + \|y\|^{q_2})$ ($q_1 \wedge q_2 > 0$) satisfying
the one-sided dissipative inequality `(3.2)`. -/
structure WeakDissipativeData (r : ℝ) (f : ExpCadlagPath n r → Euc n) where
  /-- Delay $L^2$-dissipativity weight $\bar\lambda_1 \ge 0$. -/
  lam1 : ℝ
  /-- Instantaneous $L^2$-dissipativity weight $\bar\lambda_2 \ge 0$. -/
  lam2 : ℝ
  /-- Delay $H$-dissipativity weight $\bar K_1 \ge 0$. -/
  K1 : ℝ
  /-- Instantaneous $H$-dissipativity weight $\bar K_2 \ge 0$. -/
  K2 : ℝ
  lam1_nonneg : 0 ≤ lam1
  lam2_nonneg : 0 ≤ lam2
  K1_nonneg : 0 ≤ K1
  K2_nonneg : 0 ≤ K2
  /-- Delay probability measure $\mu_1$ for the $H$-term. -/
  μ1 : Measure NonposReal
  /-- Delay probability measure $\mu_2$ for the quadratic term. -/
  μ2 : Measure NonposReal
  isProb_μ1 : IsProbabilityMeasure μ1
  isProb_μ2 : IsProbabilityMeasure μ2
  /-- Auxiliary Lyapunov-type kernel $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$. -/
  H : Euc n → Euc n → ℝ
  /-- Growth constant $K \ge 0$ for $H(x, y) \le K(\|x\|^{q_1} + \|y\|^{q_2})$. -/
  K : ℝ
  /-- First growth exponent $q_1 > 0$. -/
  q1 : ℝ
  /-- Second growth exponent $q_2 > 0$. -/
  q2 : ℝ
  K_nonneg : 0 ≤ K
  q1_pos : 0 < q1
  q2_pos : 0 < q2
  /-- Exponential moment condition $\mu_1 \in M_{(2 \vee q_1) r}$. -/
  expMoment_μ1 : HasExpMoment μ1 (max (2 * r) (q1 * r))
  /-- Exponential moment condition $\mu_2 \in M_{2r}$. -/
  expMoment_μ2 : HasExpMoment μ2 (2 * r)
  continuous_H : Continuous (Function.uncurry H)
  H_nonneg : ∀ x y : Euc n, 0 ≤ H x y
  H_self : ∀ x : Euc n, H x x = 0
  H_growth : ∀ x y : Euc n, H x y ≤ K * (‖x‖ ^ q1 + ‖y‖ ^ q2)
  /-- Weak dissipativity inequality (`arXiv:2509.01519`, Eq. `(3.2)`/`(410)`). -/
  dissipative : ∀ φ ψ : ExpCadlagPath n r,
    2 * inner ℝ (φ ⟨0, le_rfl⟩ - ψ ⟨0, le_rfl⟩) (f φ - f ψ) ≤
      K1 * (∫ θ : NonposReal, H (φ θ) (ψ θ) ∂μ1) - K2 * H (φ ⟨0, le_rfl⟩) (ψ ⟨0, le_rfl⟩) +
        lam1 * (∫ θ : NonposReal, ‖φ θ - ψ θ‖ ^ 2 ∂μ2) - lam2 * ‖φ ⟨0, le_rfl⟩ - ψ ⟨0, le_rfl⟩‖ ^ 2

attribute [local instance] WeakDissipativeData.isProb_μ1 WeakDissipativeData.isProb_μ2

/-- Stability balance conditions of Proposition 3.1 (`arXiv:2509.01519`, Section 3):
$\bar\lambda_2 - 2r - \bar\lambda_1 \mu_2^{(2r)} \ge 0$ and
$\bar K_2 - \bar K_1 \mu_1^{(2r)} \ge 0$. -/
def WeakDissipativeData.IsStable {f : ExpCadlagPath n r → Euc n}
    (hd : WeakDissipativeData r f) : Prop :=
  0 ≤ hd.lam2 - 2 * r - hd.lam1 * expMoment hd.μ2 (2 * r) ∧
    0 ≤ hd.K2 - hd.K1 * expMoment hd.μ1 (2 * r)

/-- Definitional unfolding of `WeakDissipativeData.IsStable`. -/
theorem WeakDissipativeData.IsStable_def {f : ExpCadlagPath n r → Euc n}
    (hd : WeakDissipativeData r f) :
    hd.IsStable = (0 ≤ hd.lam2 - 2 * r - hd.lam1 * expMoment hd.μ2 (2 * r) ∧
      0 ≤ hd.K2 - hd.K1 * expMoment hd.μ1 (2 * r)) := rfl

end AssumptionsH

/-! ### Radial retraction on $\mathbb{R}^n$ and weighted radial retraction on $D_r$ -/

section Retraction

variable {n : ℕ} {r : ℝ}

/-- Radial retraction onto the closed ball $\overline{B(0, R)} \subset \mathbb{R}^n$ ($R \ge 0$). -/
noncomputable def radialRetract (R : ℝ) (x : Euc n) : Euc n :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

theorem norm_radialRetract_le {R : ℝ} (hR : 0 ≤ R) (x : Euc n) :
    ‖radialRetract R x‖ ≤ R := by
  dsimp only [radialRetract]; split_ifs with h
  · exact h
  · have hx : 0 < ‖x‖ := lt_of_le_of_lt hR (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx.le), div_mul_cancel₀ R hx.ne']

theorem radialRetract_eq_self {R : ℝ} {x : Euc n} (hx : ‖x‖ ≤ R) :
    radialRetract R x = x := by
  simp [radialRetract, hx]

private lemma norm_radialRetract_sub_le_of_le_gt {R : ℝ} (hR : 0 ≤ R) {x y : Euc n}
    (hx : ‖x‖ ≤ R) (hy : R < ‖y‖) :
    ‖radialRetract R x - radialRetract R y‖ ≤ ‖x - y‖ := by
  rw [radialRetract_eq_self hx]
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
  have heq : radialRetract R y = (R / ‖y‖) • y := by simp [radialRetract, not_le.mpr hy]
  rw [heq]
  set c : ℝ := R / ‖y‖
  have hc_nn : 0 ≤ c := div_nonneg hR hy_pos.le
  have hc_lt : c < 1 := (div_lt_one hy_pos).mpr hy
  have h1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have h2 : ‖x - c • y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x (c • y) + ‖c • y‖ ^ 2 :=
    norm_sub_sq_real x (c • y)
  have h3 : inner ℝ x (c • y) = c * inner ℝ x y := inner_smul_right x y c
  have h4 : ‖c • y‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hc_nn]; exact div_mul_cancel₀ R hy_pos.ne'
  have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hcs' : inner ℝ x y ≤ R * ‖y‖ := hcs.trans (mul_le_mul_of_nonneg_right hx hy_pos.le)
  have hdiff : ‖x - y‖ ^ 2 - ‖x - c • y‖ ^ 2 =
      (‖y‖ ^ 2 - R ^ 2) - 2 * (1 - c) * inner ℝ x y := by
    rw [h1, h2, h3, h4]; ring
  have hnonneg : 0 ≤ ‖x - y‖ ^ 2 - ‖x - c • y‖ ^ 2 := by
    rw [hdiff]
    have hprod : 2 * (1 - c) * inner ℝ x y ≤ 2 * (1 - c) * (R * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs' (by linarith)
    have hcr : 2 * (1 - c) * (R * ‖y‖) = 2 * R * ‖y‖ - 2 * R ^ 2 := by
      dsimp only [c]; field_simp [hy_pos.ne']
    nlinarith [sq_nonneg (‖y‖ - R)]
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - c • y)]

theorem norm_radialRetract_sub_le {R : ℝ} (hR : 0 ≤ R) (x y : Euc n) :
    ‖radialRetract R x - radialRetract R y‖ ≤ ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · rw [radialRetract_eq_self hx, radialRetract_eq_self hy]
  · exact norm_radialRetract_sub_le_of_le_gt hR hx (not_le.mp hy)
  · rw [norm_sub_rev (radialRetract R x), norm_sub_rev x]
    exact norm_radialRetract_sub_le_of_le_gt hR hy (not_le.mp hx)
  · have hx_gt : R < ‖x‖ := not_le.mp hx
    have hy_gt : R < ‖y‖ := not_le.mp hy
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hx_gt
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy_gt
    have hrx : radialRetract R x = (R / ‖x‖) • x := by simp [radialRetract, hx]
    have hry : radialRetract R y = (R / ‖y‖) • y := by simp [radialRetract, hy]
    rw [hrx, hry]
    set a : ℝ := R / ‖x‖
    set b : ℝ := R / ‖y‖
    have ha_nn : 0 ≤ a := div_nonneg hR hx_pos.le
    have hb_nn : 0 ≤ b := div_nonneg hR hy_pos.le
    have ha_norm : ‖a • x‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg ha_nn]; exact div_mul_cancel₀ R hx_pos.ne'
    have hb_norm : ‖b • y‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hb_nn]; exact div_mul_cancel₀ R hy_pos.ne'
    have h1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have h2 : ‖a • x - b • y‖ ^ 2 = R ^ 2 - 2 * (a * b * inner ℝ x y) + R ^ 2 := by
      rw [norm_sub_sq_real, ha_norm, hb_norm, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]; ring
    have hab_le : a * b ≤ 1 := by
      calc a * b = (R * R) / (‖x‖ * ‖y‖) := by dsimp only [a, b]; ring
        _ ≤ 1 := (div_le_one (mul_pos hx_pos hy_pos)).mpr
            (mul_le_mul hx_gt.le hy_gt.le hR hx_pos.le)
    have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hdiff : ‖x - y‖ ^ 2 - ‖a • x - b • y‖ ^ 2 =
        (‖x‖ ^ 2 - R ^ 2) + (‖y‖ ^ 2 - R ^ 2) - 2 * (1 - a * b) * inner ℝ x y := by
      rw [h1, h2]; ring
    have hnonneg : 0 ≤ ‖x - y‖ ^ 2 - ‖a • x - b • y‖ ^ 2 := by
      rw [hdiff]
      have hprod : 2 * (1 - a * b) * inner ℝ x y ≤ 2 * (1 - a * b) * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left hcs (by linarith)
      have hab_xy : 2 * (1 - a * b) * (‖x‖ * ‖y‖) = 2 * ‖x‖ * ‖y‖ - 2 * R ^ 2 := by
        dsimp only [a, b]; field_simp [hx_pos.ne', hy_pos.ne']
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    nlinarith [norm_nonneg (x - y), norm_nonneg (a • x - b • y)]

theorem continuous_radialRetract (R : ℝ) (hR : 0 ≤ R) : Continuous (radialRetract (n := n) R) :=
  LipschitzWith.continuous (K := 1) fun x y ↦ by
    simpa [edist_dist, dist_eq_norm] using
      ENNReal.ofReal_le_ofReal (norm_radialRetract_sub_le hR x y)

/-- Weighted radial retraction on $D_r$:
$\Pi_R(\varphi)(\theta) := e^{-r\theta}\,\pi_R(e^{r\theta}\varphi(\theta))$. -/
noncomputable def pathRetract (R : ℝ) (hR : 0 ≤ R) (φ : ExpCadlagPath n r) : ExpCadlagPath n r where
  toFun θ := Real.exp (-r * (θ : ℝ)) • radialRetract R (Real.exp (r * (θ : ℝ)) • φ θ)
  isCadlag' := by
    have hexp_neg : IsCadlag fun θ : NonposReal ↦ Real.exp (-r * (θ : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).isCadlag
    have hexp_pos : IsCadlag fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).isCadlag
    exact hexp_neg.continuous_comp₂
      ((hexp_pos.continuous_comp₂ φ.isCadlag continuous_smul).continuous_comp
        (continuous_radialRetract R hR))
      continuous_smul
  exists_tendsto_atBot' := by
    obtain ⟨l, hl⟩ := φ.exists_tendsto_atBot
    refine ⟨radialRetract R l, ?_⟩
    have heq : (fun θ : NonposReal ↦ Real.exp (r * (θ : ℝ)) •
        (Real.exp (-r * (θ : ℝ)) • radialRetract R (Real.exp (r * (θ : ℝ)) • φ θ))) =
        fun θ : NonposReal ↦ radialRetract R (Real.exp (r * (θ : ℝ)) • φ θ) := by
      funext θ
      rw [smul_smul, ← Real.exp_add]
      have : r * (θ : ℝ) + -r * (θ : ℝ) = 0 := by ring
      rw [this, Real.exp_zero, one_smul]
    rw [heq]
    exact ((continuous_radialRetract R hR).continuousAt.tendsto).comp hl

theorem norm_pathRetract_le {R : ℝ} (hR : 0 ≤ R) (φ : ExpCadlagPath n r) :
    ‖pathRetract R hR φ‖ ≤ R := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩
  dsimp only [pathRetract, ExpCadlagPath.coe_mk]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  have : r * (θ : ℝ) + -r * (θ : ℝ) = 0 := by ring
  rw [this, Real.exp_zero, one_mul]
  exact norm_radialRetract_le hR _

theorem pathRetract_eq_self {R : ℝ} (hR : 0 ≤ R) {φ : ExpCadlagPath n r} (hφ : ‖φ‖ ≤ R) :
    pathRetract R hR φ = φ := by
  ext θ
  dsimp only [pathRetract, ExpCadlagPath.coe_mk]
  have hn : ‖Real.exp (r * (θ : ℝ)) • φ θ‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (ExpCadlagPath.exp_mul_norm_le_norm φ θ).trans hφ
  rw [radialRetract_eq_self hn, smul_smul, ← Real.exp_add]
  have : -r * (θ : ℝ) + r * (θ : ℝ) = 0 := by ring
  rw [this, Real.exp_zero, one_smul]

theorem norm_pathRetract_sub_le {R : ℝ} (hR : 0 ≤ R) (φ ψ : ExpCadlagPath n r) :
    ‖pathRetract R hR φ - pathRetract R hR ψ‖ ≤ ‖φ - ψ‖ := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨θ, rfl⟩
  dsimp only [ExpCadlagPath.coe_sub, Pi.sub_apply, pathRetract, ExpCadlagPath.coe_mk]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  have : r * (θ : ℝ) + -r * (θ : ℝ) = 0 := by ring
  rw [this, Real.exp_zero, one_mul]
  calc ‖radialRetract R (Real.exp (r * (θ : ℝ)) • φ θ) -
          radialRetract R (Real.exp (r * (θ : ℝ)) • ψ θ)‖
      ≤ ‖Real.exp (r * (θ : ℝ)) • φ θ - Real.exp (r * (θ : ℝ)) • ψ θ‖ :=
        norm_radialRetract_sub_le hR _ _
    _ = Real.exp (r * (θ : ℝ)) * ‖(φ - ψ) θ‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
    _ ≤ ‖φ - ψ‖ := ExpCadlagPath.exp_mul_norm_le_norm (φ - ψ) θ

/-- Radially truncated drift $f_R(\varphi) := f(\Pi_R(\varphi))$, which is globally Lipschitz on
$D_r$ under `(H1)`. -/
noncomputable def truncDrift (f : ExpCadlagPath n r → Euc n) (R : ℝ) (hR : 0 ≤ R)
    (φ : ExpCadlagPath n r) : Euc n :=
  f (pathRetract R hR φ)

/-- Pointwise evaluation of `truncDrift`. -/
theorem truncDrift_apply (f : ExpCadlagPath n r → Euc n) (R : ℝ) (hR : 0 ≤ R)
    (φ : ExpCadlagPath n r) :
    truncDrift f R hR φ = f (pathRetract R hR φ) := rfl

theorem exists_lipschitz_truncDrift {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ≥0, ∀ φ ψ : ExpCadlagPath n r,
      ‖truncDrift f R hR.le φ - truncDrift f R hR.le ψ‖ ≤ (L : ℝ) * ‖φ - ψ‖ := by
  obtain ⟨L_R, hL_nn, hL⟩ := hf.norm_sub_le hR
  refine ⟨⟨L_R, hL_nn⟩, fun φ ψ ↦ ?_⟩
  dsimp only [truncDrift]
  exact (hL _ _ (norm_pathRetract_le hR.le φ) (norm_pathRetract_le hR.le ψ)).trans
    (mul_le_mul_of_nonneg_left (norm_pathRetract_sub_le hR.le φ ψ) hL_nn)

end Retraction

end Papers.arxiv_2509_01519
