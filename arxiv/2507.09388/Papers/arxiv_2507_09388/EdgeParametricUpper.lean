module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09388.EdgeLOOInduction
public import Papers.arxiv_2507_09388.Privacy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Edge-DP Parametric Estimation and Ranking Upper Bounds

Formalizes translation equivariance of the edge-DP perturbed regularized MLE under projection onto
$\mathbf{1}^\perp$ (`edgePerturbedMLE_shift_perpNoise`), Proposition 2.2
(`prop_ranking_mle_accuracy` and `prop_ranking_mle_accuracy_of_ge_one`), Theorem 2.1
(`thm_ranking_upper_bound`), Corollary 2.1 (`cor_parametric_ranking_upper_bound`) together with a
non-vacuity witness (`cor_parametric_ranking_upper_bound_nonvacuous`), and finite-sample and
asymptotic impossibility results for the parametric all-cuts full-ranking separation condition
(`edge_parametric_full_ranking_sep_unsatisfiable`,
`edge_parametric_full_ranking_sep_unsatisfiable_eventually`) for *Optimal Differentially Private
Ranking from Pairwise Comparisons* (`arXiv:2507.09388v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_09388.edgePerturbedMLE_shift_perpNoise`: shift relation between
  `edgePerturbedMLE F γ Y w` and `edgePerturbedMLE F γ Y (perpNoise w)`.
- `Papers.arxiv_2507_09388.prop_ranking_mle_accuracy`,
  `Papers.arxiv_2507_09388.prop_ranking_mle_accuracy_of_ge_one`: Proposition 2.2 $\ell_\infty$
  accuracy of Algorithm 1.
- `Papers.arxiv_2507_09388.thm_ranking_upper_bound`: Theorem 2.1 combined $(\varepsilon, 0)$-edge
  DP and $\ell_\infty$ convergence rate.
- `Papers.arxiv_2507_09388.topKSet_avgWinProb_parametric`,
  `Papers.arxiv_2507_09388.cor_parametric_ranking_upper_bound`,
  `Papers.arxiv_2507_09388.cor_parametric_ranking_upper_bound_nonvacuous`: Corollary 2.1 top-$k$
  recovery and joint intended-domain non-vacuity witness.
- `Papers.arxiv_2507_09388.edge_parametric_full_ranking_sep_unsatisfiable`,
  `Papers.arxiv_2507_09388.edge_parametric_full_ranking_sep_unsatisfiable_eventually`:
  impossibility of the simultaneous all-cuts full-ranking separation condition on `ParamBall n`.

## Source correspondence

From `arXiv:2507.09388v1`:
- `2_Edge_Privacy.tex`: Proposition `\label{prop: ranking MLE accuracy}`, Theorem
  `\label{thm: ranking upper bound}`, Corollary `\label{thm: parametric-ranking-upper-bound}`,
  and full-ranking separation threshold `\eqref{eq: parametric ranking separation threshold}`.
- `6_Proofs_Edge_Privacy.tex`: Section `\label{sec: proof of ranking MLE upper bound}`
  (optimization error bound `\eqref{eq: optimization error bound 1}`).

## Formalization notes

In `2_Edge_Privacy.tex`, requiring the separation condition
$\theta_{(k)} - \theta_{(k+1)} \ge 2 C (\sqrt{\log n / (n p)} + \log n / (n p \varepsilon))$
simultaneously for all $k \in \{1, \dots, n - 1\}$ on `ParamBall n` forces the telescoping sum of
the $n - 1$ gaps to exceed $2$ for every $C \ge 1$ and $n \ge 3$ (and for every $C > 0$ and all
sufficiently large $n$). We therefore prove `edge_parametric_full_ranking_sep_unsatisfiable` and
`edge_parametric_full_ranking_sep_unsatisfiable_eventually` instead of a vacuous full-ranking
union bound, while `cor_parametric_ranking_upper_bound_nonvacuous` witnesses non-vacuity of the
single-cut separation condition in Corollary 2.1.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_09388

/-! ### Private elementary and geometric helpers -/

private lemma le_of_sq_le_sq_nn {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

private lemma norm_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.ofLp x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  refine le_of_sq_le_sq_nn ?_ (norm_nonneg x)
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma norm_le_sqrt_mul_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ Real.sqrt n * ‖WithLp.ofLp x‖ := le_of_sq_le_sq_nn (by
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine (Finset.sum_le_sum (g := fun _ ↦ ‖WithLp.ofLp x‖ ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) i) 2) (by positivity)

private lemma norm_paramBall_le_sqrt {n : ℕ} {θs : EuclideanSpace ℝ (Fin n)}
    (hθs : θs ∈ ParamBall n) : ‖θs‖ ≤ Real.sqrt n := by
  refine le_of_sq_le_sq_nn ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ (sq_abs _).symm.le.trans
    ((pow_le_pow_left₀ (abs_nonneg _) ((mem_paramBall_iff.mp hθs).1 i) 2).trans_eq
      (one_pow 2))).trans_eq (by simp)

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le
    (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)) (by exact_mod_cast hn)
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma sixteen_mul_log_le_self {n : ℕ} (hn : 160 ≤ n) : 16 * Real.log n ≤ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h20 : (20 : ℝ) < Real.exp 3 := by
    have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h3 : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    linarith
  have hlog20 : Real.log 20 < 3 := by
    simpa only [Real.log_exp] using Real.log_lt_log (by norm_num) h20
  have hdiv : Real.log ((n : ℝ) / 20) ≤ (n : ℝ) / 20 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_eq : Real.log n = Real.log ((n : ℝ) / 20) + Real.log 20 := by
    rw [Real.log_div hn_pos.ne' (by norm_num)]; ring
  have hn_ge : (160 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma exp_neg_four_mul_le_inv_eight_pow_five {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(4 * (n : ℝ))) ≤ (8 * (n : ℝ) ^ 5)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow := Real.pow_div_factorial_le_exp (4 * (n : ℝ)) (by positivity) 5
  have hle : 8 * (n : ℝ) ^ 5 ≤ Real.exp (4 * (n : ℝ)) := by
    have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac, mul_pow] at hpow
    have hn5 : 0 ≤ (n : ℝ) ^ 5 := by positivity
    nlinarith
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hle

private lemma mul_zpow_pred {n : ℕ} (hn : 1 ≤ n) (z : ℤ) :
    (n : ℝ) * (n : ℝ) ^ (z - 1) = (n : ℝ) ^ z := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [show z - 1 = -1 + z by ring, zpow_add₀ hn0, zpow_neg_one, ← mul_assoc,
    mul_inv_cancel₀ hn0, one_mul]

private lemma zpow_le_zpow_of_le {n : ℕ} (hn : 1 ≤ n) {a b : ℤ} (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact zpow_le_zpow_right₀ hn1 hab

private lemma gapAt_zero_le_sub_of_mem_not_mem {n k : ℕ} {v : Fin n → ℝ}
    (hk : 0 < k) (hkn : k < n) {a b : Fin n}
    (ha : a ∈ topKSet v k) (hb : b ∉ topKSet v k) :
    gapAt v k 0 hk hkn ≤ v a - v b := by
  have ha' := orderStat_le_of_mem_topKSet v hk (by omega) ha
  have hb' := le_orderStat_of_not_mem_topKSet v hkn hb
  rw [gapAt_def,
    show (⟨k - 1 - 0, by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ from Fin.ext rfl,
    show (⟨k + 0, hkn⟩ : Fin n) = ⟨k, hkn⟩ from Fin.ext rfl]
  linarith

/-! ### 1. Shift equivariance of `edgePerturbedMLE` under `perpNoise` -/

/-- Shifting the Laplace perturbation `w` onto $\mathbf{1}^\perp$ via `perpNoise` shifts the
minimizer `edgePerturbedMLE F γ Y w` by a constant multiple of $\mathbf{1}$. -/
theorem edgePerturbedMLE_shift_perpNoise {n : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (Y : EdgeDataset n) {γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin n)) :
    edgePerturbedMLE F γ Y w =
      edgePerturbedMLE F γ Y (perpNoise w) -
        ((∑ i : Fin n, w i) / ((n : ℝ) * γ)) • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let v : EuclideanSpace ℝ (Fin n) := edgePerturbedMLE F γ Y (perpNoise w)
  let s : ℝ := (∑ i : Fin n, w i) / ((n : ℝ) * γ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdiff := (contDiff_edgeNegLogLik hF Y).differentiable (by norm_num)
  have hconv := convexOn_edgeNegLogLik hF Y
  rw [edgePerturbedMLE_def, objPerturbMinimizer_eq_iff hconv hdiff hγ]
  have hgrad : gradient (edgeNegLogLik F Y) (v - s • ones) = gradient (edgeNegLogLik F Y) v := by
    rw [gradient_edgeNegLogLik hF Y, gradient_edgeNegLogLik hF Y]
    refine Finset.sum_congr rfl fun e _ ↦ congrArg (· • pairDiffVec e) ?_
    have hsub : (v - s • ones) e.fst - (v - s • ones) e.snd = v e.fst - v e.snd := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ones, mul_one]
      ring
    rw [edgeTermScore_def, edgeTermScore_def, hsub]
  have hv_noise : objPerturbNoise (edgeNegLogLik F Y) γ v = perpNoise w := by
    dsimp only [v]
    rw [edgePerturbedMLE_def]
    exact objPerturbNoise_objPerturbMinimizer hconv hdiff hγ (perpNoise w)
  have hgs : γ * s = (∑ i : Fin n, w i) / (n : ℝ) := by
    dsimp only [s]; field_simp [hn_pos.ne', hγ.ne']
  rw [objPerturbNoise_def, hgrad, smul_sub, smul_smul, hgs,
    show -(gradient (edgeNegLogLik F Y) v +
      (γ • v - ((∑ i : Fin n, w i) / (n : ℝ)) • ones)) =
      -(gradient (edgeNegLogLik F Y) v + γ • v) +
        ((∑ i : Fin n, w i) / (n : ℝ)) • ones by module,
    show -(gradient (edgeNegLogLik F Y) v + γ • v) = objPerturbNoise (edgeNegLogLik F Y) γ v by
      rw [objPerturbNoise_def], hv_noise, perpNoise_def]
  change w - ((∑ i : Fin n, w i) / (n : ℝ)) • ones + ((∑ i : Fin n, w i) / (n : ℝ)) • ones = w
  exact sub_add_cancel _ _

/-! ### 2. Proposition 2.2: Edge-DP perturbed MLE $\ell_\infty$ accuracy -/

private lemma sqrt_le_self_of_one_le {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ n :=
  Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, by
    rw [sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg n) (by exact_mod_cast hn)⟩

private lemma edgeRate₂_ge_inv {n : ℕ} (hn3 : 3 ≤ n) {p lam : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hlam : 0 < lam) :
    (n : ℝ)⁻¹ ≤ edgeRate₂ n p lam := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_gt1 : 1 < Real.log n := one_lt_log_of_three_le hn3
  have hS_pos : 0 < (n : ℝ) * p := mul_pos hn_pos hp0
  have hS_le_n : (n : ℝ) * p ≤ n := mul_le_of_le_one_right hn_pos.le hp1
  have h1 : (n : ℝ)⁻¹ ≤ Real.sqrt (Real.log n / ((n : ℝ) * p)) := by
    refine le_of_sq_le_sq_nn ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), inv_pow, le_div_iff₀ hS_pos]
    calc ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * p)
        = (n : ℝ) * p / (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hS_le_n (by positivity)
      _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
      _ ≤ Real.log n := hlog_gt1.le
  rw [edgeRate₂_def]
  exact h1.trans (le_add_of_nonneg_right (by positivity))

private lemma norm_edgeGDIter_sub_perpMLE_le {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : EdgeUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hceil : Nat.ceil (c₀⁻¹ * (3 * κ₁ + 10)) + 1 ≤ n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hlam : 0 < lam)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {Y : EdgeDataset n} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : EdgeBaseEvents F κ₁ p lam θs Y w) :
    ‖WithLp.ofLp
        (edgePerturbedMLE F (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) Y (perpNoise w) -
          edgeGDIter F Y (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
            (edgeEta n p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) consts.Mcoef)
            (perpNoise w) θs
            (Nat.ceil (4 * (1 + consts.Mcoef) / c₀ * (n : ℝ) ^ 2)))‖ ≤
      edgeRate₂ n p lam := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_gt1 : 1 < Real.log n := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_gt1]
  have hS_pos : 0 < (n : ℝ) * p := mul_pos hn_pos hp0
  have hS_le_n : (n : ℝ) * p ≤ n := mul_le_of_le_one_right hn_pos.le hp1
  have hc₁_176 : (176 : ℝ) ≤ consts.c₁_thresh := (le_max_right _ _).trans consts.c₁_ge
  have hc₀_sq_le : c₀ ^ 2 ≤ consts.c₁_thresh := (le_max_left _ _).trans consts.c₁_ge
  have hS1 : consts.c₁_thresh * Real.log n ≤ (n : ℝ) * p :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right consts.c₁_pos.le (le_max_left 1 lam))
      hlog_pos.le).trans hnp
  have hS_ge_176 : 176 ≤ (n : ℝ) * p := by
    have h176 : (176 : ℝ) * 1 ≤ consts.c₁_thresh * Real.log n :=
      mul_le_mul hc₁_176 hlog_gt1.le zero_le_one (by positivity)
    linarith only [h176, hS1]
  have hc₀_le_n : c₀ ≤ n := by
    have hc₀_sq_le_n : c₀ ^ 2 ≤ n :=
      (le_mul_of_one_le_right (sq_nonneg c₀) hlog_gt1.le).trans
        ((mul_le_mul_of_nonneg_right hc₀_sq_le hlog_pos.le).trans (hS1.trans hS_le_n))
    rcases le_or_gt c₀ 1 with h1 | h1
    · exact h1.trans hn1
    · exact (le_self_pow₀ h1.le two_ne_zero).trans hc₀_sq_le_n
  set γ : ℝ := c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((n : ℝ) * p * Real.log n) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * p := by linarith only [hS_ge_176]
    exact Real.sqrt_one ▸ Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le h1 hlog_gt1.le)
  have hγ_ge_c₀ : c₀ ≤ γ := le_mul_of_one_le_right hc₀.le hsqrt_ge1
  have hγ_pos : 0 < γ := hc₀.trans_le hγ_ge_c₀
  set M : ℝ := consts.Mcoef * ((n : ℝ) * p)
  have hM_pos : 0 < M := mul_pos (consts.Mcoef_pos hF) hS_pos
  set T : ℕ := Nat.ceil (4 * (1 + consts.Mcoef) / c₀ * (n : ℝ) ^ 2)
  have hbase' := edgeBaseEvents_iff.mp hbase
  have hdiff_c2 := contDiff_edgeNegLogLik hF Y
  have hconv := convexOn_edgeNegLogLik hF Y
  have hupper : ∀ v u : EuclideanSpace ℝ (Fin n), inner ℝ u (Matrix.toEuclideanLin
      (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
        (edgeNegLogLik F Y) v) u) ≤ M * ‖u‖ ^ 2 := fun v u ↦ by
    refine (edgeNegLogLik_hessian_upper_of_edgeDegreeEvent hF hbase'.1 v u).trans ?_
    have hκ₂ : 3 * κ₂ ≤ consts.Mcoef := by
      rw [consts.Mcoef_eq]; linarith [sq_nonneg κ₁, hF.κ₂_pos]
    rw [show 3 * κ₂ * (n : ℝ) * p * ‖u‖ ^ 2 = (3 * κ₂) * ((n : ℝ) * p) * ‖u‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ₂ hS_pos.le) (sq_nonneg _)
  have hgd := norm_perturbedGDIter_sub_minimizer_le hdiff_c2 hconv hγ_pos hM_pos.le hupper
    (perpNoise w) θs T
  have hη_eq : (γ + M)⁻¹ = edgeEta n p γ consts.Mcoef := by rw [edgeEta_def]
  rw [hη_eq, ← edgeGDIter_def, ← edgePerturbedMLE_def] at hgd
  have hγM_le : γ + M ≤ ((1 + consts.Mcoef) / c₀ * (n : ℝ)) * γ := by
    have h1 : γ ≤ ((n : ℝ) / c₀) * γ :=
      le_mul_of_one_le_left hγ_pos.le ((one_le_div hc₀).mpr hc₀_le_n)
    have h2 : M ≤ (consts.Mcoef * (n : ℝ) / c₀) * γ := by
      calc M ≤ consts.Mcoef * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hS_le_n (consts.Mcoef_pos hF).le
        _ ≤ (consts.Mcoef * (n : ℝ)) * (γ / c₀) :=
            le_mul_of_one_le_right (by positivity [consts.Mcoef_pos hF])
              ((one_le_div hc₀).mpr hγ_ge_c₀)
        _ = (consts.Mcoef * (n : ℝ) / c₀) * γ := by ring
    linarith only [h1, h2, show ((n : ℝ) / c₀) * γ + (consts.Mcoef * (n : ℝ) / c₀) * γ =
      ((1 + consts.Mcoef) / c₀ * (n : ℝ)) * γ by ring]
  have hexp_arg : -(T : ℝ) * γ / (γ + M) ≤ -(4 * (n : ℝ)) := by
    rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc 4 * (n : ℝ) * (γ + M)
        ≤ 4 * (n : ℝ) * (((1 + consts.Mcoef) / c₀ * (n : ℝ)) * γ) :=
          mul_le_mul_of_nonneg_left hγM_le (by positivity)
      _ = (4 * (1 + consts.Mcoef) / c₀ * (n : ℝ) ^ 2) * γ := by ring
      _ ≤ (T : ℝ) * γ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hγ_pos.le
  have hinit : ‖θs - edgePerturbedMLE F γ Y (perpNoise w)‖ ≤ 2 * (n : ℝ) ^ 2 := by
    have h0 := norm_sub_objPerturbMinimizer_le hdiff_c2 hconv hγ_pos (perpNoise w) θs
    rw [← edgePerturbedMLE_def] at h0
    have hgrad_bd : γ⁻¹ * ‖gradient (edgeNegLogLik F Y) θs‖ ≤ (3 * κ₁ / c₀) * (n : ℝ) := by
      have hg := edgeGradEvent_iff.mp hbase'.2.2.1
      have hsq : Real.sqrt ((n : ℝ) ^ 2 * p * Real.log n) =
          Real.sqrt n * Real.sqrt ((n : ℝ) * p * Real.log n) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg n)]; congr 1; ring
      have hrt0 : Real.sqrt ((n : ℝ) * p * Real.log n) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos hS_pos hlog_pos)).ne'
      rw [hsq] at hg
      calc γ⁻¹ * ‖gradient (edgeNegLogLik F Y) θs‖
          ≤ γ⁻¹ * (3 * κ₁ * (Real.sqrt n * Real.sqrt ((n : ℝ) * p * Real.log n))) :=
            mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hγ_pos.le)
        _ = (3 * κ₁ / c₀) * Real.sqrt n := by dsimp only [γ]; field_simp [hc₀.ne', hrt0]
        _ ≤ (3 * κ₁ / c₀) * (n : ℝ) := mul_le_mul_of_nonneg_left
            (sqrt_le_self_of_one_le (by omega)) (by positivity [hF.κ₁_pos])
    have hθ_bd : ‖θs‖ ≤ (n : ℝ) :=
      (norm_paramBall_le_sqrt hθs).trans (sqrt_le_self_of_one_le (by omega))
    have hw_bd : γ⁻¹ * ‖perpNoise w‖ ≤ (9 / c₀) * (n : ℝ) := by
      have hpi : ‖w.ofLp‖ ≤ 9 * lam * Real.log n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
          (Real.norm_eq_abs _).symm ▸ (laplaceEvent_iff.mp hbase'.2.2.2).2 i
      have hpn : ‖perpNoise w‖ ≤ 9 * Real.sqrt n * lam * Real.log n :=
        (norm_perpNoise_le w).trans ((norm_le_sqrt_mul_ofLp w).trans
          ((mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _)).trans_eq (by ring)))
      have hlam_log : lam * Real.log n ≤ (n : ℝ) * p := by
        have h1 : consts.c₁_thresh * lam * Real.log n ≤ (n : ℝ) * p :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right 1 lam)
            consts.c₁_pos.le) hlog_pos.le).trans hnp
        exact (le_mul_of_one_le_left (mul_nonneg hlam.le hlog_pos.le)
          (by linarith only [hc₁_176])).trans (by linarith only [h1])
      have hrt_log : 1 ≤ Real.sqrt (Real.log n) :=
        Real.sqrt_one ▸ Real.sqrt_le_sqrt hlog_gt1.le
      have hrt_S : Real.sqrt ((n : ℝ) * p) ≤ Real.sqrt n := Real.sqrt_le_sqrt hS_le_n
      have hfrac : Real.sqrt n * (lam * Real.log n) /
          Real.sqrt ((n : ℝ) * p * Real.log n) ≤ n := by
        rw [Real.sqrt_mul hS_pos.le,
          div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hS_pos) (Real.sqrt_pos.mpr hlog_pos))]
        calc Real.sqrt n * (lam * Real.log n)
            ≤ Real.sqrt n * ((n : ℝ) * p) :=
              mul_le_mul_of_nonneg_left hlam_log (Real.sqrt_nonneg _)
          _ = Real.sqrt n * (Real.sqrt ((n : ℝ) * p) * Real.sqrt ((n : ℝ) * p)) := by
              rw [Real.mul_self_sqrt hS_pos.le]
          _ ≤ Real.sqrt n * (Real.sqrt n * Real.sqrt ((n : ℝ) * p)) := by gcongr
          _ = (n : ℝ) * Real.sqrt ((n : ℝ) * p) := by
              rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le]
          _ ≤ (n : ℝ) * (Real.sqrt ((n : ℝ) * p) * Real.sqrt (Real.log n)) :=
              mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_right (Real.sqrt_nonneg _) hrt_log) hn_pos.le
      calc γ⁻¹ * ‖perpNoise w‖
          ≤ γ⁻¹ * (9 * Real.sqrt n * lam * Real.log n) :=
            mul_le_mul_of_nonneg_left hpn (inv_nonneg.mpr hγ_pos.le)
        _ = (9 / c₀) * (Real.sqrt n * (lam * Real.log n) /
              Real.sqrt ((n : ℝ) * p * Real.log n)) := by dsimp only [γ]; ring
        _ ≤ (9 / c₀) * (n : ℝ) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    have hκ_ceil : c₀⁻¹ * (3 * κ₁ + 10) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (c₀⁻¹ * (3 * κ₁ + 10)) ≤ n))
    have hlin : (3 * κ₁ / c₀) * (n : ℝ) + (9 / c₀) * (n : ℝ) ≤
        (c₀⁻¹ * (3 * κ₁ + 10)) * (n : ℝ) := by
      rw [show (c₀⁻¹ * (3 * κ₁ + 10)) * (n : ℝ) =
          (3 * κ₁ / c₀) * (n : ℝ) + (9 / c₀) * (n : ℝ) + c₀⁻¹ * (n : ℝ) by ring]
      exact le_add_of_nonneg_right (by positivity)
    have hsq1 : (c₀⁻¹ * (3 * κ₁ + 10)) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hκ_ceil hn_pos.le
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left hn_pos.le hn1
    have hrhs : γ⁻¹ * (‖gradient (edgeNegLogLik F Y) θs‖ + γ * ‖θs‖ + ‖perpNoise w‖) =
        γ⁻¹ * ‖gradient (edgeNegLogLik F Y) θs‖ + ‖θs‖ + γ⁻¹ * ‖perpNoise w‖ := by
      field_simp [hγ_pos.ne']
    calc ‖θs - edgePerturbedMLE F γ Y (perpNoise w)‖
        ≤ γ⁻¹ * (‖gradient (edgeNegLogLik F Y) θs‖ + γ * ‖θs‖ + ‖perpNoise w‖) := h0
      _ = γ⁻¹ * ‖gradient (edgeNegLogLik F Y) θs‖ + ‖θs‖ + γ⁻¹ * ‖perpNoise w‖ := hrhs
      _ ≤ (3 * κ₁ / c₀) * (n : ℝ) + (n : ℝ) + (9 / c₀) * (n : ℝ) :=
          add_le_add (add_le_add hgrad_bd hθ_bd) hw_bd
      _ ≤ 2 * (n : ℝ) ^ 2 := by linarith only [hlin, hsq1, hn_sq]
  calc ‖WithLp.ofLp (edgePerturbedMLE F γ Y (perpNoise w) -
          edgeGDIter F Y γ (edgeEta n p γ consts.Mcoef) (perpNoise w) θs T)‖
      ≤ ‖edgePerturbedMLE F γ Y (perpNoise w) -
          edgeGDIter F Y γ (edgeEta n p γ consts.Mcoef) (perpNoise w) θs T‖ :=
        norm_ofLp_le_norm _
    _ = ‖edgeGDIter F Y γ (edgeEta n p γ consts.Mcoef) (perpNoise w) θs T -
          edgePerturbedMLE F γ Y (perpNoise w)‖ := norm_sub_rev _ _
    _ ≤ Real.exp (-(T : ℝ) * γ / (γ + M)) *
          ‖θs - edgePerturbedMLE F γ Y (perpNoise w)‖ := hgd
    _ ≤ (8 * (n : ℝ) ^ 5)⁻¹ * (2 * (n : ℝ) ^ 2) :=
        mul_le_mul ((Real.exp_le_exp.mpr hexp_arg).trans
          (exp_neg_four_mul_le_inv_eight_pow_five (by omega))) hinit (norm_nonneg _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ := by
        rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ) ^ 5),
          show (8 * (n : ℝ) ^ 5) * (n : ℝ)⁻¹ = 8 * (n : ℝ) ^ 4 by field_simp [hn_pos.ne']]
        exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hn1 (by norm_num : 2 ≤ 4))
          (by positivity) (by positivity)
    _ ≤ edgeRate₂ n p lam := edgeRate₂_ge_inv hn3 hp0 hp1 hlam

private lemma norm_edgePerpShift_le {n : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hn3 : 3 ≤ n)
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hlam : 0 < lam)
    {w : EuclideanSpace ℝ (Fin n)} (hlap : LaplaceEvent lam w) :
    ‖WithLp.ofLp (((∑ i : Fin n, w i) /
        ((n : ℝ) * (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)))) •
        (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))))‖ ≤
      (8 / c₀) * edgeRate₂ n p lam := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_gt1 : 1 < Real.log n := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_gt1]
  set γ : ℝ := c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)
  have hγ_pos : 0 < γ := mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos (mul_pos hn_pos hp0) hlog_pos))
  have hnorm_smul : ‖WithLp.ofLp (((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
      (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))))‖ ≤ |∑ i : Fin n, w i| / ((n : ℝ) * γ) := by
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (abs_nonneg _) (by positivity))).mpr fun i ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      show (WithLp.ofLp (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))) i = 1 from rfl,
      abs_one, mul_one, abs_div, abs_of_pos (mul_pos hn_pos hγ_pos)]
  have hsqrt_eq : Real.sqrt ((n : ℝ) * p * Real.log n) =
      Real.sqrt p * Real.sqrt ((n : ℝ) * Real.log n) := by
    rw [← Real.sqrt_mul hp0.le]; congr 1; ring
  have hrate_div : lam * Real.log n / ((n : ℝ) * p) ≤ edgeRate₂ n p lam := by
    rw [edgeRate₂_def]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  calc ‖WithLp.ofLp (((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
          (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))))‖
      ≤ |∑ i : Fin n, w i| / ((n : ℝ) * γ) := hnorm_smul
    _ ≤ (8 * lam * Real.sqrt ((n : ℝ) * Real.log n)) / ((n : ℝ) * γ) :=
        div_le_div_of_nonneg_right (laplaceEvent_iff.mp hlap).1 (by positivity)
    _ = (8 / c₀) * (lam * Real.sqrt p / ((n : ℝ) * p)) := by
        have h1 : Real.sqrt ((n : ℝ) * Real.log n) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hn_pos hlog_pos)).ne'
        have h2 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
        dsimp only [γ]
        rw [hsqrt_eq]
        field_simp [hc₀.ne', hn_pos.ne', h1, h2]
        rw [Real.sq_sqrt hp0.le]
    _ ≤ (8 / c₀) * (lam * Real.log n / ((n : ℝ) * p)) := by
        have : Real.sqrt p ≤ Real.log n := (Real.sqrt_le_one.mpr hp1).trans hlog_gt1.le
        gcongr
    _ ≤ (8 / c₀) * edgeRate₂ n p lam := by gcongr

/-- **Proposition 2.2 (`prop: ranking MLE accuracy`)**: under regularity conditions (A0)–(A2),
for $\gamma = c_0 \sqrt{n p \log n}$ and $n p \ge c_1 \max(1, \lambda) \log n$, the edge-DP
perturbed regularized MLE achieves the $\ell_\infty$ error bound
$C (\sqrt{\log n / (n p)} + \lambda \log n / (n p))$ with failure probability at most
$C_{\mathrm{prob}} n^{-5}$. -/
theorem prop_ranking_mle_accuracy {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) :
    ∃ C c₁ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < C_prob ∧
      ∀ {n : ℕ}, 3 ≤ n → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {p lam : ℝ}, 0 < p → p ≤ 1 → 0 < lam →
          c₁ * max 1 lam * Real.log n / n ≤ p →
          let γ := c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)
          ((edgeDataMeasure p (parametricProbMatrix F θs)).prod
              (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
            { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
              C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) +
                lam * Real.log n / ((n : ℝ) * p)) <
                ‖WithLp.ofLp (edgePerturbedMLE F γ q.1 q.2 - θs)‖ } ≤
            C_prob * (n : ℝ) ^ (-5 : ℤ) := by
  let consts := edgeUpperConsts hF hc₀
  let c₁ : ℝ := consts.c₁_thresh
  let C : ℝ := 1 + consts.C₄ + 8 / c₀
  let N₀ : ℕ := max 160 (Nat.ceil (c₀⁻¹ * (3 * κ₁ + 10)) + 1)
  let C_prob : ℝ := max ((N₀ : ℝ) ^ 5) (16 * (1 + consts.Mcoef) / c₀ + 12)
  have hC_pos : 0 < C := by have := consts.C₄_pos; dsimp only [C]; positivity
  have hN₀_ge : 160 ≤ N₀ := le_max_left _ _
  have hC_prob_pos : 0 < C_prob := by
    have h1 : (0 : ℝ) < (N₀ : ℝ) ^ 5 := by
      have : (160 : ℝ) ≤ N₀ := by exact_mod_cast hN₀_ge
      positivity
    exact h1.trans_le (le_max_left _ _)
  refine ⟨C, c₁, C_prob, hC_pos, consts.c₁_pos, hC_prob_pos, ?_⟩
  intro n hn3 θs hθs p lam hp0 hp1 hlam hnp_div γ
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 (isPairwiseProbMatrix_parametric hF θs)
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam (0 : EuclideanSpace ℝ (Fin n))
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hn_lt : n < N₀
  · have hn_le_N₀ : (n : ℝ) ^ 5 ≤ (N₀ : ℝ) ^ 5 :=
      pow_le_pow_left₀ hn_pos.le (by exact_mod_cast hn_lt.le) 5
    have hpow1 : (1 : ℝ) ≤ (N₀ : ℝ) ^ 5 * (n : ℝ) ^ (-5 : ℤ) := by
      calc (1 : ℝ) = (n : ℝ) ^ (5 : ℤ) * (n : ℝ) ^ (-5 : ℤ) := by
            rw [← zpow_add₀ hn_pos.ne', add_neg_cancel, zpow_zero]
        _ ≤ (N₀ : ℝ) ^ 5 * (n : ℝ) ^ (-5 : ℤ) := by
            rw [show (n : ℝ) ^ (5 : ℤ) = (n : ℝ) ^ 5 by norm_cast]
            exact mul_le_mul_of_nonneg_right hn_le_N₀ (zpow_nonneg hn_pos.le _)
    exact measureReal_le_one.trans (hpow1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zpow_nonneg hn_pos.le _)))
  · have hn_ge_N₀ : N₀ ≤ n := not_lt.mp hn_lt
    have hn_log : 16 * Real.log n ≤ n := sixteen_mul_log_le_self (hN₀_ge.trans hn_ge_N₀)
    have hceil : Nat.ceil (c₀⁻¹ * (3 * κ₁ + 10)) + 1 ≤ n := (le_max_right _ _).trans hn_ge_N₀
    have hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p :=
      (div_le_iff₀' hn_pos).mp hnp_div
    have hlog_pos : 0 < Real.log n := by linarith only [one_lt_log_of_three_le hn3]
    have hγ_pos : 0 < γ :=
      mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos (mul_pos hn_pos hp0) hlog_pos))
    set T : ℕ := Nat.ceil (4 * (1 + consts.Mcoef) / c₀ * (n : ℝ) ^ 2)
    have hind_prob := edge_indHyp_at_step hF hc₀ consts hn3 hp0 hp1 hn_log hlam hnp hθs T
    have hsub : { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
        C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + lam * Real.log n / ((n : ℝ) * p)) <
          ‖WithLp.ofLp (edgePerturbedMLE F γ q.1 q.2 - θs)‖ } ⊆
        { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
          ¬ (EdgeBaseEvents F κ₁ p lam θs q.1 q.2 ∧
            EdgeIndHyp F p γ consts.Mcoef lam q.1 θs (perpNoise q.2)
              consts.C₁ consts.C₂ consts.C₃ consts.C₄ T) } := by
      rintro ⟨Y, w⟩ hbad ⟨hbase, hind⟩
      rw [Set.mem_ofPred_eq, ← edgeRate₂_def] at hbad
      have hterm1 := norm_edgeGDIter_sub_perpMLE_le hF hc₀ consts hn3 hceil hθs hp0 hp1 hlam hnp
        hbase
      have hterm2 : ‖WithLp.ofLp (edgeGDIter F Y γ (edgeEta n p γ consts.Mcoef) (perpNoise w)
          θs T - θs)‖ ≤ consts.C₄ * edgeRate₂ n p lam := (edgeIndHyp_iff.mp hind).2.1
      have hterm3 := norm_edgePerpShift_le hc₀ hn3 hp0 hp1 hlam (edgeBaseEvents_iff.mp hbase).2.2.2
      have hsub_eq : edgePerturbedMLE F γ Y w - θs =
          (edgePerturbedMLE F γ Y (perpNoise w) -
            edgeGDIter F Y γ (edgeEta n p γ consts.Mcoef) (perpNoise w) θs T) +
          (edgeGDIter F Y γ (edgeEta n p γ consts.Mcoef) (perpNoise w) θs T - θs) -
          ((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
            WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
        rw [edgePerturbedMLE_shift_perpNoise (by omega) hF Y hγ_pos w]; module
      have htri : ‖WithLp.ofLp (edgePerturbedMLE F γ Y w - θs)‖ ≤ C * edgeRate₂ n p lam := by
        calc ‖WithLp.ofLp (edgePerturbedMLE F γ Y w - θs)‖
            ≤ ‖WithLp.ofLp (edgePerturbedMLE F γ Y (perpNoise w) -
                  edgeGDIter F Y γ (edgeEta n p γ consts.Mcoef) (perpNoise w) θs T)‖ +
                ‖WithLp.ofLp (edgeGDIter F Y γ (edgeEta n p γ consts.Mcoef)
                  (perpNoise w) θs T - θs)‖ +
                ‖WithLp.ofLp (((∑ i : Fin n, w i) / ((n : ℝ) * γ)) •
                  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))‖ := by
              rw [hsub_eq, WithLp.ofLp_sub, WithLp.ofLp_add]
              exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ 1 * edgeRate₂ n p lam + consts.C₄ * edgeRate₂ n p lam +
                (8 / c₀) * edgeRate₂ n p lam := by
              rw [one_mul]; exact add_le_add (add_le_add hterm1 hterm2) hterm3
          _ = C * edgeRate₂ n p lam := by dsimp only [C]; ring
      exact not_le_of_gt hbad htri
    have hT_lt : (T : ℝ) < 4 * (1 + consts.Mcoef) / c₀ * (n : ℝ) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity [consts.Mcoef_pos hF])
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
    have h54T : (5 + 4 * (T : ℝ)) * (n : ℝ) ^ (-9 : ℤ) ≤
        (16 * (1 + consts.Mcoef) / c₀ + 9) * (n : ℝ) ^ (-5 : ℤ) := by
      have hM0 : 0 ≤ 16 * (1 + consts.Mcoef) / c₀ := by positivity [consts.Mcoef_pos hF]
      have h1 : 5 + 4 * (T : ℝ) ≤ (16 * (1 + consts.Mcoef) / c₀ + 9) * (n : ℝ) ^ 2 := by
        calc 5 + 4 * (T : ℝ)
            ≤ 5 + 4 * (4 * (1 + consts.Mcoef) / c₀ * (n : ℝ) ^ 2 + 1) := by linarith only [hT_lt]
          _ = 16 * (1 + consts.Mcoef) / c₀ * (n : ℝ) ^ 2 + 9 := by ring
          _ ≤ 16 * (1 + consts.Mcoef) / c₀ * (n : ℝ) ^ 2 + 9 * (n : ℝ) ^ 2 := by
              linarith only [hn_sq]
          _ = (16 * (1 + consts.Mcoef) / c₀ + 9) * (n : ℝ) ^ 2 := by ring
      calc (5 + 4 * (T : ℝ)) * (n : ℝ) ^ (-9 : ℤ)
          ≤ ((16 * (1 + consts.Mcoef) / c₀ + 9) * (n : ℝ) ^ 2) * (n : ℝ) ^ (-9 : ℤ) :=
            mul_le_mul_of_nonneg_right h1 (zpow_nonneg hn_pos.le _)
        _ = (16 * (1 + consts.Mcoef) / c₀ + 9) * ((n : ℝ) ^ (2 : ℤ) * (n : ℝ) ^ (-9 : ℤ)) := by
            norm_cast; ring
        _ = (16 * (1 + consts.Mcoef) / c₀ + 9) * (n : ℝ) ^ (-7 : ℤ) := by
            rw [← zpow_add₀ hn_pos.ne']; norm_num
        _ ≤ (16 * (1 + consts.Mcoef) / c₀ + 9) * (n : ℝ) ^ (-5 : ℤ) :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_of_le (by omega) (by omega)) (by positivity)
    have h3 : 3 * (n : ℝ) ^ (-8 : ℤ) ≤ 3 * (n : ℝ) ^ (-5 : ℤ) :=
      mul_le_mul_of_nonneg_left (zpow_le_zpow_of_le (by omega) (by omega)) (by norm_num)
    calc ((edgeDataMeasure p (parametricProbMatrix F θs)).prod
            (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
          { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
            C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + lam * Real.log n / ((n : ℝ) * p)) <
              ‖WithLp.ofLp (edgePerturbedMLE F γ q.1 q.2 - θs)‖ }
        ≤ ((edgeDataMeasure p (parametricProbMatrix F θs)).prod
              (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
            { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
              ¬ (EdgeBaseEvents F κ₁ p lam θs q.1 q.2 ∧
                EdgeIndHyp F p γ consts.Mcoef lam q.1 θs (perpNoise q.2)
                  consts.C₁ consts.C₂ consts.C₃ consts.C₄ T) } := measureReal_mono hsub
      _ ≤ (5 + 4 * (T : ℝ)) * (n : ℝ) ^ (-9 : ℤ) + 3 * (n : ℝ) ^ (-8 : ℤ) := hind_prob
      _ ≤ (16 * (1 + consts.Mcoef) / c₀ + 12) * (n : ℝ) ^ (-5 : ℤ) := by linarith only [h54T, h3]
      _ ≤ C_prob * (n : ℝ) ^ (-5 : ℤ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg hn_pos.le _)

/-- Literal-hypothesis corollary of `prop_ranking_mle_accuracy` when `1 ≤ lam` and
`c₁ * lam * Real.log n / n ≤ p`. -/
theorem prop_ranking_mle_accuracy_of_ge_one {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) :
    ∃ C c₁ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < C_prob ∧
      ∀ {n : ℕ}, 3 ≤ n → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {p lam : ℝ}, 0 < p → p ≤ 1 → 1 ≤ lam →
          c₁ * lam * Real.log n / n ≤ p →
          let γ := c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)
          ((edgeDataMeasure p (parametricProbMatrix F θs)).prod
              (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
            { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
              C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) +
                lam * Real.log n / ((n : ℝ) * p)) <
                ‖WithLp.ofLp (edgePerturbedMLE F γ q.1 q.2 - θs)‖ } ≤
            C_prob * (n : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨C, c₁, C_prob, hC, hc₁, hCp, hacc⟩ := prop_ranking_mle_accuracy hF hc₀
  refine ⟨C, c₁, C_prob, hC, hc₁, hCp, ?_⟩
  intro n hn θs hθs p lam hp0 hp1 hlam hnp
  exact hacc hn hθs hp0 hp1 (by linarith) (by simpa only [max_eq_right hlam] using hnp)

/-! ### 3. Theorem 2.1: Edge-DP parametric privacy and $\ell_\infty$ upper bound -/

/-- **Theorem 2.1 (`thm: ranking upper bound`)**: under regularity conditions (A0)–(A2), taking
$\gamma = c_0 \sqrt{n p \log n}$ and $\lambda = 8 \kappa_1 / \varepsilon$ with
$c_2 / \sqrt{\log n} < \varepsilon < 1$ and $p \ge c_1 \log n / (n \varepsilon)$, Algorithm 1 is
$(\varepsilon, 0)$-edge differentially private and satisfies the $\ell_\infty$ bound
$\|\widetilde{\theta} - \theta^*\|_\infty \le
C (\sqrt{\log n / (n p)} + \log n / (n p \varepsilon))$
with probability at least $1 - C_{\mathrm{prob}} n^{-5}$. -/
theorem thm_ranking_upper_bound {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) :
    ∃ C c₁ c₂ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < C_prob ∧
      ∀ {n : ℕ}, 3 ≤ n → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {p ε : ℝ}, 0 < p → p ≤ 1 → c₂ / Real.sqrt (Real.log n) < ε → ε < 1 →
          c₁ * Real.log n / ((n : ℝ) * ε) ≤ p →
          IsRelDifferentiallyPrivate EdgeAdjacent
            (edgePerturbedMLELaw (n := n) F (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
              (8 * κ₁ / ε)) ε 0 ∧
            ((edgeDataMeasure p (parametricProbMatrix F θs)).prod
                (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) (8 * κ₁ / ε))).real
              { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
                C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) +
                  Real.log n / ((n : ℝ) * p * ε)) <
                  ‖WithLp.ofLp (edgePerturbedMLE F
                    (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) q.1 q.2 - θs)‖ } ≤
              C_prob * (n : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨C_acc, c₁_acc, C_prob, hC_acc, hc₁_acc, hCp, hacc⟩ := prop_ranking_mle_accuracy hF hc₀
  let c₂ : ℝ := 1
  let c₁ : ℝ := max (c₁_acc * max 1 (8 * κ₁)) ((4 * κ₂ / c₀) ^ 2 + 1)
  let C : ℝ := C_acc * max 1 (8 * κ₁)
  have hmax1 : 1 ≤ max 1 (8 * κ₁) := le_max_left _ _
  have hC_pos : 0 < C := mul_pos hC_acc (by linarith)
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, c₁, c₂, C_prob, hC_pos, hc₁_pos, zero_lt_one, hCp, ?_⟩
  intro n hn3 θs hθs p ε hp0 hp1 hε_lo hε_hi hnp
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_gt1 : 1 < Real.log n := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith
  have hε_pos : 0 < ε := lt_trans (div_pos zero_lt_one (Real.sqrt_pos.mpr hlog_pos)) hε_lo
  let lam : ℝ := 8 * κ₁ / ε
  let γ : ℝ := c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)
  have hlam_pos : 0 < lam := div_pos (mul_pos (by norm_num) hF.κ₁_pos) hε_pos
  have hγ_ge : 4 * κ₂ / ε ≤ γ := by
    have hrt_le : Real.sqrt (Real.log n) ≤ (Real.log n) ^ 2 := by
      have h1 : Real.sqrt (Real.log n) ≤ Real.log n :=
        Real.sqrt_le_iff.mpr ⟨hlog_pos.le, by nlinarith⟩
      nlinarith
    have hε_log2 : 1 < ε * (Real.log n) ^ 2 := by
      have h1 : 1 < ε * Real.sqrt (Real.log n) :=
        (div_lt_iff₀ (Real.sqrt_pos.mpr hlog_pos)).mp (by simpa [c₂] using hε_lo)
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hrt_le hε_pos.le)
    have hinv_le : 1 / ε ^ 2 ≤ (Real.log n) ^ 2 / ε := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hε_pos) hε_pos]
      nlinarith [sq_nonneg ε, hε_pos]
    have hc₁_kap : (4 * κ₂ / c₀) ^ 2 ≤ c₁ :=
      (le_trans (by linarith [sq_nonneg (4 * κ₂ / c₀)]) (le_max_right _ _))
    have hnp_kap : (4 * κ₂ / c₀) ^ 2 * Real.log n / ((n : ℝ) * ε) ≤ p :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁_kap hlog_pos.le)
        (by positivity)).trans hnp
    have hsq_le : (4 * κ₂ / (c₀ * ε)) ^ 2 ≤ (n : ℝ) * p * Real.log n := by
      calc (4 * κ₂ / (c₀ * ε)) ^ 2
          = (4 * κ₂ / c₀) ^ 2 * (1 / ε ^ 2) := by ring
        _ ≤ (4 * κ₂ / c₀) ^ 2 * ((Real.log n) ^ 2 / ε) :=
            mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
        _ = ((4 * κ₂ / c₀) ^ 2 * Real.log n / ((n : ℝ) * ε)) * ((n : ℝ) * Real.log n) := by
            field_simp [hn_pos.ne', hε_pos.ne']
        _ ≤ p * ((n : ℝ) * Real.log n) :=
            mul_le_mul_of_nonneg_right hnp_kap (by positivity)
        _ = (n : ℝ) * p * Real.log n := by ring
    have hrt : 4 * κ₂ / (c₀ * ε) ≤ Real.sqrt ((n : ℝ) * p * Real.log n) :=
      Real.le_sqrt_of_sq_le hsq_le
    calc 4 * κ₂ / ε = c₀ * (4 * κ₂ / (c₀ * ε)) := by field_simp [hc₀.ne', hε_pos.ne']
      _ ≤ c₀ * Real.sqrt ((n : ℝ) * p * Real.log n) := mul_le_mul_of_nonneg_left hrt hc₀.le
  refine ⟨isRelDifferentiallyPrivate_edgePerturbedMLELaw hF hε_pos le_rfl hγ_ge, ?_⟩
  have hmax_le : max 1 lam ≤ max 1 (8 * κ₁) / ε := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ hε_pos]; linarith
    · exact div_le_div_of_nonneg_right (le_max_right _ _) hε_pos.le
  have hnp_acc : c₁_acc * max 1 lam * Real.log n / n ≤ p := by
    calc c₁_acc * max 1 lam * Real.log n / n
        ≤ c₁_acc * (max 1 (8 * κ₁) / ε) * Real.log n / n := by gcongr
      _ = (c₁_acc * max 1 (8 * κ₁)) * Real.log n / ((n : ℝ) * ε) := by
          field_simp [hn_pos.ne', hε_pos.ne']
      _ ≤ c₁ * Real.log n / ((n : ℝ) * ε) := by gcongr; exact le_max_left _ _
      _ ≤ p := hnp
  have hrate_le : C_acc * (Real.sqrt (Real.log n / ((n : ℝ) * p)) +
      lam * Real.log n / ((n : ℝ) * p)) ≤
      C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε)) := by
    have h1 : Real.sqrt (Real.log n / ((n : ℝ) * p)) ≤
        max 1 (8 * κ₁) * Real.sqrt (Real.log n / ((n : ℝ) * p)) :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hmax1
    have h2 : lam * Real.log n / ((n : ℝ) * p) ≤
        max 1 (8 * κ₁) * (Real.log n / ((n : ℝ) * p * ε)) := by
      have heq : lam * Real.log n / ((n : ℝ) * p) =
          (8 * κ₁) * (Real.log n / ((n : ℝ) * p * ε)) := by
        dsimp only [lam]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc C_acc * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + lam * Real.log n / ((n : ℝ) * p))
        ≤ C_acc * (max 1 (8 * κ₁) * Real.sqrt (Real.log n / ((n : ℝ) * p)) +
            max 1 (8 * κ₁) * (Real.log n / ((n : ℝ) * p * ε))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_acc.le
      _ = C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε)) := by
          dsimp only [C]; ring
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 (isPairwiseProbMatrix_parametric hF θs)
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam_pos
    (0 : EuclideanSpace ℝ (Fin n))
  have hsub : { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
      C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε)) <
        ‖WithLp.ofLp (edgePerturbedMLE F γ q.1 q.2 - θs)‖ } ⊆
      { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
        C_acc * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + lam * Real.log n / ((n : ℝ) * p)) <
          ‖WithLp.ofLp (edgePerturbedMLE F γ q.1 q.2 - θs)‖ } :=
    fun _ hq ↦ lt_of_le_of_lt hrate_le hq
  exact (measureReal_mono hsub).trans (hacc hn3 hθs hp0 hp1 hlam_pos hnp_acc)

/-! ### 4. Corollary 2.1: Parametric top-$k$ and full-ranking recovery -/

/-- Under any strictly increasing link `F`, `topKSet` of `avgWinProb (parametricProbMatrix F θ)`
coincides identically with `topKSet θ` for all `k`. -/
theorem topKSet_avgWinProb_parametric {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ} (hF : StrictMono F)
    (θ : Fin n → ℝ) (k : ℕ) :
    topKSet (avgWinProb (parametricProbMatrix F θ)) k = topKSet θ k := by
  let τ : Fin n → ℝ := avgWinProb (parametricProbMatrix F θ)
  have hle : ∀ i j : Fin n, τ i ≤ τ j ↔ θ i ≤ θ j := avgWinProb_parametric_le_iff hn hF θ
  have heq : ∀ i j : Fin n, τ i = τ j ↔ θ i = θ j := fun i j ↦ by
    rw [le_antisymm_iff, le_antisymm_iff, hle i j, hle j i]
  have hsort : Tuple.sortDesc θ = Tuple.sortDesc τ := by
    rw [Tuple.eq_sortDesc_iff]
    refine ⟨fun r s hrs ↦ (hle _ _).mpr (Tuple.antitone_sortDesc θ hrs), ?_⟩
    rw [Tuple.isStable_iff_imp]
    intro i j hij hinv
    exact (Tuple.isStable_iff_imp θ (Tuple.sortDesc θ)).mp
      (Tuple.eq_sortDesc_iff.mp (rfl : Tuple.sortDesc θ = Tuple.sortDesc θ)).2
      ((heq i j).mp hij) hinv
  rw [topKSet_def, topKSet_def, hsort]

/-- **Corollary 2.1 (`thm: parametric-ranking-upper-bound`)**: under the hypotheses of Theorem 2.1,
if `gapAt (WithLp.ofLp θs) k 0 hk hkn` exceeds $2 C_{\mathrm{thm}} (\sqrt{\log n / (n p)} +
\log n / (n p \varepsilon))$, then Algorithm 1 is $(\varepsilon, 0)$-edge differentially private
and recovers the true top-$k$ set `topKSet (avgWinProb (parametricProbMatrix F θs)) k` (which equals
`topKSet (WithLp.ofLp θs) k`) with failure probability at most $C_{\mathrm{prob}} n^{-5}$. -/
theorem cor_parametric_ranking_upper_bound {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) :
    ∃ C c₁ c₂ C_prob : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < C_prob ∧
      ∀ {n : ℕ}, 3 ≤ n → ∀ {θs : EuclideanSpace ℝ (Fin n)}, θs ∈ ParamBall n →
        ∀ {p ε : ℝ}, 0 < p → p ≤ 1 → c₂ / Real.sqrt (Real.log n) < ε → ε < 1 →
          c₁ * Real.log n / ((n : ℝ) * ε) ≤ p →
          let γ := c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)
          let lam := 8 * κ₁ / ε
          IsRelDifferentiallyPrivate EdgeAdjacent (edgePerturbedMLELaw (n := n) F γ lam) ε 0 ∧
            ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
              2 * C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) +
                  Real.log n / ((n : ℝ) * p * ε)) <
                gapAt (WithLp.ofLp θs) k 0 hk hkn →
              topKSet (WithLp.ofLp θs) k =
                  topKSet (avgWinProb (parametricProbMatrix F θs)) k ∧
                ((edgeDataMeasure p (parametricProbMatrix F θs)).prod
                    (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
                  { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
                    topKSet (WithLp.ofLp (edgePerturbedMLE F γ q.1 q.2)) k ≠
                      topKSet (avgWinProb (parametricProbMatrix F θs)) k } ≤
                  C_prob * (n : ℝ) ^ (-5 : ℤ) := by
  obtain ⟨C, c₁, c₂, C_prob, hC, hc₁, hc₂, hCp, hthm⟩ := thm_ranking_upper_bound hF hc₀
  refine ⟨C, c₁, c₂, C_prob, hC, hc₁, hc₂, hCp, ?_⟩
  intro n hn3 θs hθs p ε hp0 hp1 hε_lo hε_hi hnp
  have hlog_pos : 0 < Real.log n := by linarith [one_lt_log_of_three_le hn3]
  have hε_pos : 0 < ε := lt_trans (div_pos hc₂ (Real.sqrt_pos.mpr hlog_pos)) hε_lo
  have hlam_pos : 0 < 8 * κ₁ / ε := div_pos (mul_pos (by norm_num) hF.κ₁_pos) hε_pos
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 (isPairwiseProbMatrix_parametric hF θs)
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam_pos
    (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨hpriv, hacc⟩ := hthm hn3 hθs hp0 hp1 hε_lo hε_hi hnp
  refine ⟨hpriv, fun k hk hkn hgap ↦ ?_⟩
  have htop_eq : topKSet (WithLp.ofLp θs) k =
      topKSet (avgWinProb (parametricProbMatrix F θs)) k :=
    (topKSet_avgWinProb_parametric (by omega) hF.strictMono (WithLp.ofLp θs) k).symm
  refine ⟨htop_eq, ?_⟩
  set R : ℝ := C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε))
  have hsub : { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
      topKSet (WithLp.ofLp (edgePerturbedMLE F (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) q.1 q.2))
        k ≠ topKSet (avgWinProb (parametricProbMatrix F θs)) k } ⊆
      { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
        R < ‖WithLp.ofLp (edgePerturbedMLE F
          (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) q.1 q.2 - θs)‖ } := by
    intro q hbad
    rw [← htop_eq] at hbad
    by_contra hgood
    have hnorm : ‖WithLp.ofLp (edgePerturbedMLE F
        (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) q.1 q.2 - θs)‖ ≤ R := not_lt.mp hgood
    set θhat : Fin n → ℝ :=
      WithLp.ofLp (edgePerturbedMLE F (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) q.1 q.2)
    have hstrict : ∀ a ∈ topKSet (WithLp.ofLp θs) k, ∀ b ∉ topKSet (WithLp.ofLp θs) k,
        θhat b < θhat a := fun a ha b hb ↦ by
      have hgap_ab := gapAt_zero_le_sub_of_mem_not_mem hk hkn ha hb
      have hda : |θhat a - WithLp.ofLp θs a| ≤ R := by
        simpa [Real.norm_eq_abs, θhat] using (norm_le_pi_norm (WithLp.ofLp
          (edgePerturbedMLE F (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) q.1 q.2 - θs))
          a).trans hnorm
      have hdb : |θhat b - WithLp.ofLp θs b| ≤ R := by
        simpa [Real.norm_eq_abs, θhat] using (norm_le_pi_norm (WithLp.ofLp
          (edgePerturbedMLE F (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) q.1 q.2 - θs))
          b).trans hnorm
      have := abs_le.mp hda
      have := abs_le.mp hdb
      linarith
    have his : IsTopKSet θhat k (topKSet (WithLp.ofLp θs) k) :=
      (isTopKSet_iff _ _ _).mpr
        ⟨card_topKSet _ (by omega), fun a ha b hb ↦ (hstrict a ha b hb).le⟩
    exact hbad (eq_of_isTopKSet_of_strict his (isTopKSet_topKSet θhat (by omega)) hstrict)
  exact (measureReal_mono hsub).trans hacc

private lemma sum_range_sub_rev_param (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (f j - f (j + 1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma gap_le_two_div_sub_one_of_all_cuts {n : ℕ} {gap : ℝ}
    {θs : EuclideanSpace ℝ (Fin n)} (hn : 2 ≤ n) (hθs : θs ∈ ParamBall n)
    (hgap : ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
      gap ≤ gapAt (WithLp.ofLp θs) k 0 hk hkn) :
    ((n : ℝ) - 1) * gap ≤ 2 := by
  let f : ℕ → ℝ := fun j ↦
    if hj : j < n then orderStat (WithLp.ofLp θs) ⟨j, hj⟩ else 0
  have hterm : ∀ j ∈ Finset.range (n - 1), gap ≤ f j - f (j + 1) := fun j hj ↦ by
    have hjlt : j < n - 1 := Finset.mem_range.mp hj
    have h := hgap (j + 1) (Nat.succ_pos j) (by omega)
    rw [gapAt_def] at h
    have h1 : f j = orderStat (WithLp.ofLp θs) ⟨j + 1 - 1 - 0, by omega⟩ := by
      simp only [f, show j < n by omega, ↓reduceDIte]
      exact congrArg (orderStat (WithLp.ofLp θs)) (Fin.ext (by dsimp))
    have h2 : f (j + 1) = orderStat (WithLp.ofLp θs) ⟨j + 1 + 0, by omega⟩ := by
      simp only [f, show j + 1 < n by omega, ↓reduceDIte]
    rw [h1, h2]
    exact h
  have hsum_lo : ((n - 1 : ℕ) : ℝ) * gap ≤ ∑ j ∈ Finset.range (n - 1), (f j - f (j + 1)) := by
    calc ((n - 1 : ℕ) : ℝ) * gap = ∑ _j ∈ Finset.range (n - 1), gap := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (n - 1), (f j - f (j + 1)) := Finset.sum_le_sum hterm
  have htele : ∑ j ∈ Finset.range (n - 1), (f j - f (j + 1)) = f 0 - f (n - 1) :=
    sum_range_sub_rev_param f (n - 1)
  have hf0 : f 0 ≤ 1 := by
    simp only [f, show 0 < n by omega, ↓reduceDIte, orderStat_def]
    exact (abs_le.mp ((mem_paramBall_iff.mp hθs).1 _)).2
  have hfn1 : -1 ≤ f (n - 1) := by
    simp only [f, show n - 1 < n by omega, ↓reduceDIte, orderStat_def]
    exact (abs_le.mp ((mem_paramBall_iff.mp hθs).1 _)).1
  have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hsub_cast] at hsum_lo
  linarith [hsum_lo, htele, hf0, hfn1]

/-- **Edge-DP parametric full-ranking separation impossibility**: for every $n \ge 3$,
$0 < p \le 1$, $\varepsilon > 0$, and $C \ge 1$, no parameter vector $\theta^* \in \Theta_0$
satisfies the all-cuts separation condition
$\theta^*_{(k)} - \theta^*_{(k+1)} \ge 2 C (\sqrt{\log n / (n p)} + \log n / (n p \varepsilon))$
for every $k \in \{1, \dots, n - 1\}$, because telescoping the $n - 1$ gaps is bounded by $2$
whereas $2 C (n - 1) \sqrt{\log n / n} > 2$ for all $n \ge 3$ and $C \ge 1$. -/
theorem edge_parametric_full_ranking_sep_unsatisfiable {n : ℕ} {p ε C : ℝ}
    (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (hC : 1 ≤ C) :
    ¬ ∃ θs : EuclideanSpace ℝ (Fin n), θs ∈ ParamBall n ∧
      ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
        2 * C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) +
            Real.log n / ((n : ℝ) * p * ε)) ≤
          gapAt (WithLp.ofLp θs) k 0 hk hkn := by
  rintro ⟨θs, hθs, hgap⟩
  have hbound := gap_le_two_div_sub_one_of_all_cuts (by omega) hθs hgap
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog_gt1 : 1 < Real.log n := one_lt_log_of_three_le hn
  have hlog_pos : 0 < Real.log n := by linarith
  have hdiv_le : Real.log n / (n : ℝ) ≤ Real.log n / ((n : ℝ) * p) :=
    div_le_div_of_nonneg_left hlog_pos.le (mul_pos hn_pos hp0) (by nlinarith)
  have hrt_le : Real.sqrt (Real.log n / (n : ℝ)) ≤ Real.sqrt (Real.log n / ((n : ℝ) * p)) :=
    Real.sqrt_le_sqrt hdiv_le
  have hterm_pos : 0 < Real.log n / ((n : ℝ) * p * ε) := by positivity
  have hsep_gt : 2 * Real.sqrt (Real.log n / (n : ℝ)) <
      2 * C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε)) := by
    nlinarith [Real.sqrt_nonneg (Real.log n / (n : ℝ))]
  have hmul_lt : ((n : ℝ) - 1) * Real.sqrt (Real.log n / (n : ℝ)) < 1 := by
    have h := mul_lt_mul_of_pos_left hsep_gt hn1_pos
    linarith
  have hrt_lt : Real.sqrt (Real.log n / (n : ℝ)) < 1 / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1_pos]
    linarith
  have hsq : Real.log n / (n : ℝ) < (1 / ((n : ℝ) - 1)) ^ 2 :=
    (Real.sqrt_lt' (by positivity)).mp hrt_lt
  have hmul_sq := mul_lt_mul_of_pos_left hsq (mul_pos (sq_pos_of_pos hn1_pos) hn_pos)
  have hL : ((n : ℝ) - 1) ^ 2 * (n : ℝ) * (Real.log n / (n : ℝ)) =
      ((n : ℝ) - 1) ^ 2 * Real.log n := by
    field_simp [hn_pos.ne']
  have hR : ((n : ℝ) - 1) ^ 2 * (n : ℝ) * (1 / ((n : ℝ) - 1)) ^ 2 = (n : ℝ) := by
    field_simp [hn1_pos.ne']
  have hupper : ((n : ℝ) - 1) ^ 2 * Real.log n < (n : ℝ) := by linarith
  have hquad : (n : ℝ) < ((n : ℝ) - 1) ^ 2 := by nlinarith
  nlinarith

/-- **Asymptotic edge-DP parametric full-ranking separation impossibility**: for every $C > 0$,
there exists $N_0 \ge 3$ such that for all $n \ge N_0$, $0 < p \le 1$, and $\varepsilon > 0$, no
parameter vector $\theta^* \in \Theta_0$ satisfies the all-cuts separation condition
$\theta^*_{(k)} - \theta^*_{(k+1)} \ge 2 C (\sqrt{\log n / (n p)} + \log n / (n p \varepsilon))$
for every $k \in \{1, \dots, n - 1\}$. -/
theorem edge_parametric_full_ranking_sep_unsatisfiable_eventually {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → ∀ {p ε : ℝ}, 0 < p → p ≤ 1 → 0 < ε →
      ¬ ∃ θs : EuclideanSpace ℝ (Fin n), θs ∈ ParamBall n ∧
        ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
          2 * C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) +
              Real.log n / ((n : ℝ) * p * ε)) ≤
            gapAt (WithLp.ofLp θs) k 0 hk hkn := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / C ^ 2)
  refine ⟨max 3 M, le_max_left 3 M, fun {n} hn {p ε} hp0 hp1 hε ↦ ?_⟩
  rintro ⟨θs, hθs, hgap⟩
  have hn3 : 3 ≤ n := (le_max_left 3 M).trans hn
  have hbound := gap_le_two_div_sub_one_of_all_cuts (by omega) hθs hgap
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog_gt1 : 1 < Real.log n := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith
  have hdiv_le : Real.log n / (n : ℝ) ≤ Real.log n / ((n : ℝ) * p) :=
    div_le_div_of_nonneg_left hlog_pos.le (mul_pos hn_pos hp0) (by nlinarith)
  have hrt_le : Real.sqrt (Real.log n / (n : ℝ)) ≤ Real.sqrt (Real.log n / ((n : ℝ) * p)) :=
    Real.sqrt_le_sqrt hdiv_le
  have hterm_pos : 0 < Real.log n / ((n : ℝ) * p * ε) := by positivity
  have hsep_gt : 2 * C * Real.sqrt (Real.log n / (n : ℝ)) <
      2 * C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε)) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hmul_lt : C * ((n : ℝ) - 1) * Real.sqrt (Real.log n / (n : ℝ)) < 1 := by
    have h := mul_lt_mul_of_pos_left hsep_gt hn1_pos
    linarith
  have hrt_lt : Real.sqrt (Real.log n / (n : ℝ)) < 1 / (C * ((n : ℝ) - 1)) := by
    rw [lt_div_iff₀ (mul_pos hC hn1_pos)]
    linarith
  have hsq : Real.log n / (n : ℝ) < (1 / (C * ((n : ℝ) - 1))) ^ 2 :=
    (Real.sqrt_lt' (by positivity)).mp hrt_lt
  have hpos_fac : 0 < C ^ 2 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) := by positivity
  have hmul_sq := mul_lt_mul_of_pos_left hsq hpos_fac
  have hL : C ^ 2 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) * (Real.log n / (n : ℝ)) =
      C ^ 2 * ((n : ℝ) - 1) ^ 2 * Real.log n := by
    field_simp [hn_pos.ne']
  have hR : C ^ 2 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) * (1 / (C * ((n : ℝ) - 1))) ^ 2 = (n : ℝ) := by
    field_simp [hC.ne', hn1_pos.ne']
  have hupper : C ^ 2 * ((n : ℝ) - 1) ^ 2 * Real.log n < (n : ℝ) := by linarith
  have hquad : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) - 1) ^ 2 := by nlinarith
  have hM_le_n : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 3 M).trans hn
  have hC2n : 4 < C ^ 2 * (n : ℝ) := by
    have h4 : 4 / C ^ 2 < (n : ℝ) := hM.trans_le hM_le_n
    rwa [div_lt_iff₀ (sq_pos_of_pos hC), mul_comm] at h4
  have hlower_sq : 4 * (n : ℝ) < C ^ 2 * (n : ℝ) ^ 2 := by nlinarith
  have hlower1 : (n : ℝ) < C ^ 2 * ((n : ℝ) - 1) ^ 2 := by
    have hmul4 : C ^ 2 * (n : ℝ) ^ 2 ≤ 4 * (C ^ 2 * ((n : ℝ) - 1) ^ 2) := by
      nlinarith [sq_pos_of_pos hC]
    linarith
  nlinarith

/-- Non-vacuity witness for Corollary 2.1 (`cor_parametric_ranking_upper_bound`): for every
$C, c_1, c_2 > 0$, there exist $n \ge 3$, $\theta^* \in \Theta_0$, $p \in (0, 1]$,
$\varepsilon \in (c_2 / \sqrt{\log n}, 1)$ with $c_1 \log n / (n \varepsilon) \le p$, and a cut
$k \in \{1, \dots, n - 1\}$ satisfying the single-cut separation condition of Corollary 2.1. -/
theorem cor_parametric_ranking_upper_bound_nonvacuous {C c₁ c₂ : ℝ}
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (n : ℕ) (_ : 3 ≤ n) (θs : EuclideanSpace ℝ (Fin n)) (p ε : ℝ),
      θs ∈ ParamBall n ∧ 0 < p ∧ p ≤ 1 ∧ c₂ / Real.sqrt (Real.log n) < ε ∧ ε < 1 ∧
      c₁ * Real.log n / ((n : ℝ) * ε) ≤ p ∧
      ∃ (k : ℕ) (hk : 0 < k) (hkn : k < n),
        2 * C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) +
            Real.log n / ((n : ℝ) * p * ε)) <
          gapAt (WithLp.ofLp θs) k 0 hk hkn := by
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (Real.exp ((2 * c₂) ^ 2))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (4 * c₁)
  obtain ⟨M₃, hM₃⟩ := exists_nat_gt (32 * C ^ 2)
  obtain ⟨M₄, hM₄⟩ := exists_nat_gt (16 * C)
  let K : ℕ := max (max 2 M₁) (max M₂ (max M₃ M₄))
  let n : ℕ := K ^ 2
  have hK2 : 2 ≤ K := (le_max_left 2 M₁).trans (le_max_left _ _)
  have hKM₁ : M₁ ≤ K := (le_max_right 2 M₁).trans (le_max_left _ _)
  have hKM₂ : M₂ ≤ K := (le_max_left M₂ _).trans (le_max_right _ _)
  have hKM₃ : M₃ ≤ K := (le_max_left M₃ M₄).trans ((le_max_right M₂ _).trans (le_max_right _ _))
  have hKM₄ : M₄ ≤ K := (le_max_right M₃ M₄).trans ((le_max_right M₂ _).trans (le_max_right _ _))
  have hn3 : 3 ≤ n := by
    have : 2 * 2 ≤ K * K := Nat.mul_le_mul hK2 hK2
    have hsq : n = K * K := sq K
    omega
  have hn1 : 1 < n := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hn_eq : (n : ℝ) = (K : ℝ) ^ (2 : ℕ) := by push_cast [n]; rfl
  let i₀ : Fin n := ⟨0, by omega⟩
  let θs : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if i = i₀ then (1 : ℝ) else -((n : ℝ) - 1)⁻¹)
  have hθ0 : θs i₀ = 1 := by
    simp [θs]
  have hθ_other : ∀ i : Fin n, i ≠ i₀ → θs i = -((n : ℝ) - 1)⁻¹ := fun i hi ↦ by
    simp [θs, hi]
  have hθs_mem : θs ∈ ParamBall n := by
    rw [mem_paramBall_iff]
    constructor
    · intro i
      by_cases hi : i = i₀
      · subst hi; rw [hθ0]; norm_num
      · rw [hθ_other i hi, abs_neg, abs_of_pos (inv_pos.mpr hn1_pos)]
        have h1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith
        exact inv_le_one_of_one_le₀ h1
    · rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ θs i) (Finset.mem_univ i₀), hθ0]
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, θs i =
          ∑ _i ∈ Finset.univ.erase i₀, (-((n : ℝ) - 1)⁻¹) :=
        Finset.sum_congr rfl fun i hi ↦ hθ_other i (Finset.ne_of_mem_erase hi)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp [hn1_pos.ne']
      ring
  have hord0 : orderStat (WithLp.ofLp θs) ⟨0, by omega⟩ = 1 := by
    have hge : WithLp.ofLp θs i₀ ≤ orderStat (WithLp.ofLp θs) ⟨0, by omega⟩ := by
      have h0le : (⟨0, by omega⟩ : Fin n) ≤ (Tuple.sortDesc (WithLp.ofLp θs)).symm i₀ :=
        Nat.zero_le _
      have hanti := antitone_orderStat (WithLp.ofLp θs) h0le
      simpa only [orderStat_def, Equiv.apply_symm_apply] using hanti
    have hle : orderStat (WithLp.ofLp θs) ⟨0, by omega⟩ ≤ 1 := by
      rw [orderStat_def]
      exact (abs_le.mp ((mem_paramBall_iff.mp hθs_mem).1 _)).2
    have h0val : WithLp.ofLp θs i₀ = 1 := hθ0
    linarith
  have hord1 : orderStat (WithLp.ofLp θs) ⟨1, hn1⟩ = -((n : ℝ) - 1)⁻¹ := by
    have hne : Tuple.sortDesc (WithLp.ofLp θs) ⟨1, hn1⟩ ≠ i₀ := by
      intro hEq
      have h0ne : Tuple.sortDesc (WithLp.ofLp θs) ⟨0, by omega⟩ ≠ i₀ := by
        intro h0
        have hinj := (Tuple.sortDesc (WithLp.ofLp θs)).injective (h0.trans hEq.symm)
        have : (0 : ℕ) = 1 := congrArg Fin.val hinj
        omega
      have hanti : orderStat (WithLp.ofLp θs) ⟨1, hn1⟩ ≤
          orderStat (WithLp.ofLp θs) ⟨0, by omega⟩ :=
        antitone_orderStat (WithLp.ofLp θs)
          (show (⟨0, by omega⟩ : Fin n) ≤ ⟨1, hn1⟩ from Nat.zero_le 1)
      have h1val : WithLp.ofLp θs i₀ = 1 := hθ0
      have h0val : WithLp.ofLp θs (Tuple.sortDesc (WithLp.ofLp θs) ⟨0, by omega⟩) =
          -((n : ℝ) - 1)⁻¹ := hθ_other _ h0ne
      rw [orderStat_def, orderStat_def, hEq, h1val, h0val] at hanti
      have : 0 < ((n : ℝ) - 1)⁻¹ := inv_pos.mpr hn1_pos
      linarith
    rw [orderStat_def]
    exact hθ_other _ hne
  have hgap_gt1 : 1 < gapAt (WithLp.ofLp θs) 1 0 zero_lt_one hn1 := by
    rw [gapAt_def]
    have h0 : orderStat (WithLp.ofLp θs) ⟨1 - 1 - 0, by omega⟩ = 1 := hord0
    have h1 : orderStat (WithLp.ofLp θs) ⟨1 + 0, hn1⟩ = -((n : ℝ) - 1)⁻¹ := hord1
    have hinv : 0 < ((n : ℝ) - 1)⁻¹ := inv_pos.mpr hn1_pos
    linarith
  have hlog_gt_sq : (2 * c₂) ^ 2 < Real.log n := by
    have hK_gt : Real.exp ((2 * c₂) ^ 2) < (K : ℝ) :=
      hM₁.trans_le (by exact_mod_cast hKM₁)
    have hlogK : (2 * c₂) ^ 2 < Real.log K :=
      (Real.lt_log_iff_exp_lt hK_pos).mpr hK_gt
    rw [hn_eq, Real.log_pow]
    push_cast
    nlinarith [sq_nonneg (2 * c₂)]
  have hε_lo : c₂ / Real.sqrt (Real.log n) < (1 / 2 : ℝ) := by
    have hlog_pos : 0 < Real.log n := lt_of_le_of_lt (sq_nonneg _) hlog_gt_sq
    have hrt : 2 * c₂ < Real.sqrt (Real.log n) := by
      rw [Real.lt_sqrt (by positivity)]
      exact hlog_gt_sq
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
    linarith
  have hlog_lt_2K : Real.log n < 2 * (K : ℝ) := by
    rw [hn_eq, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hK_pos]
  have hlog_div_lt : Real.log n / (n : ℝ) < 2 / (K : ℝ) := by
    calc Real.log n / (n : ℝ) < (2 * (K : ℝ)) / (n : ℝ) :=
          div_lt_div_of_pos_right hlog_lt_2K hn_pos
      _ = 2 / (K : ℝ) := by rw [hn_eq]; field_simp [hK_pos.ne']
  have hnp : c₁ * Real.log n / ((n : ℝ) * (1 / 2 : ℝ)) ≤ 1 := by
    have hK_gt : 4 * c₁ < (K : ℝ) := hM₂.trans_le (by exact_mod_cast hKM₂)
    have h1 : c₁ * (2 / (K : ℝ)) < 1 / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hK_pos]
      linarith
    have h2 : c₁ * Real.log n / ((n : ℝ) * (1 / 2 : ℝ)) = 2 * (c₁ * (Real.log n / (n : ℝ))) := by
      field_simp [hn_pos.ne']
    have h3 : c₁ * (Real.log n / (n : ℝ)) < c₁ * (2 / (K : ℝ)) :=
      mul_lt_mul_of_pos_left hlog_div_lt hc₁
    linarith
  have hsep_lt1 : 2 * C * (Real.sqrt (Real.log n / ((n : ℝ) * 1)) +
      Real.log n / ((n : ℝ) * 1 * (1 / 2 : ℝ))) < 1 := by
    have hK_gt3 : 32 * C ^ 2 < (K : ℝ) := hM₃.trans_le (by exact_mod_cast hKM₃)
    have hK_gt4 : 16 * C < (K : ℝ) := hM₄.trans_le (by exact_mod_cast hKM₄)
    have hrt_lt : Real.sqrt (Real.log n / ((n : ℝ) * 1)) < 1 / (4 * C) := by
      rw [mul_one, Real.sqrt_lt' (by positivity)]
      have h2K : 2 / (K : ℝ) < (1 / (4 * C)) ^ 2 := by
        rw [div_pow, one_pow, div_lt_div_iff₀ hK_pos (by positivity)]
        nlinarith
      exact hlog_div_lt.trans h2K
    have hlin_lt : Real.log n / ((n : ℝ) * 1 * (1 / 2 : ℝ)) < 1 / (4 * C) := by
      have heq : Real.log n / ((n : ℝ) * 1 * (1 / 2 : ℝ)) = 2 * (Real.log n / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [heq]
      have h4K : 2 * (2 / (K : ℝ)) < 1 / (4 * C) := by
        have hlt : 4 / (K : ℝ) < 1 / (4 * C) := by
          rw [div_lt_div_iff₀ hK_pos (by positivity)]
          linarith
        linarith [show 2 * (2 / (K : ℝ)) = 4 / (K : ℝ) by ring]
      linarith
    have hsum_lt : Real.sqrt (Real.log n / ((n : ℝ) * 1)) +
        Real.log n / ((n : ℝ) * 1 * (1 / 2 : ℝ)) < 1 / (2 * C) := by
      have hhalf : 1 / (4 * C) + 1 / (4 * C) = 1 / (2 * C) := by field_simp [hC.ne']; ring
      linarith
    have hmul := mul_lt_mul_of_pos_left hsum_lt (show (0 : ℝ) < 2 * C by positivity)
    have hrhs : 2 * C * (1 / (2 * C)) = 1 := by field_simp [hC.ne']
    linarith
  exact ⟨n, hn3, θs, 1, 1 / 2, hθs_mem, zero_lt_one, le_rfl, hε_lo, by norm_num, hnp,
    1, zero_lt_one, hn1, hsep_lt1.trans hgap_gt1⟩

end Papers.arxiv_2507_09388
