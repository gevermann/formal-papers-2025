module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Integer Encoding
   via Integral Balance", arXiv:2505.02259v1, https://arxiv.org/abs/2505.02259. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02259.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2505_02259.SeriesConvergence

/-!
# General Smooth Transition Encoding and Logistic Sigmoid Specialization

Formalizes Section 8.5 and Appendix D of `arXiv:2505.02259v1`: both for a general smooth
transition weight $\sigma : \mathbb{R} \to \mathbb{R}$ (`genSmoothEncodingFun`,
`genSmoothIntegralMap`) and for the Appendix D logistic sigmoid specialization
$\sigma_s(x) = (1 + e^{sx})^{-1}$ (`sigmoid`, `smoothEncodingFun`, `smoothIntegralMap`), proves
uniform series convergence, $C^\infty$ smoothness in both $t$ and $N$, Lebesgue integrability,
the exact series evaluation of $I_{\mathrm{smooth}}(N)$, and asymptotic vanishing
$I_{\mathrm{smooth}}(N) \to 0$ as $N \to \infty$.

## Main declarations

- `Papers.arxiv_2505_02259.sigmoid_pos`, `Papers.arxiv_2505_02259.sigmoid_lt_one`,
  `Papers.arxiv_2505_02259.sigmoid_le_exp_neg`, `Papers.arxiv_2505_02259.sigmoid_antitone`,
  `Papers.arxiv_2505_02259.sigmoid_hasDerivAt`, `Papers.arxiv_2505_02259.contDiff_sigmoid`:
  positivity, exponential tail bound, antitonicity, derivative identity, and $C^\infty$ smoothness
  of $\sigma_s$.
- `Papers.arxiv_2505_02259.contDiff_genSmoothEncodingFun`,
  `Papers.arxiv_2505_02259.integrable_genSmoothEncodingFun`,
  `Papers.arxiv_2505_02259.genSmoothIntegralMap_eq_tsum`,
  `Papers.arxiv_2505_02259.contDiff_genSmoothEncodingFun_param`,
  `Papers.arxiv_2505_02259.contDiff_genSmoothIntegralMap`,
  `Papers.arxiv_2505_02259.tendsto_genSmoothIntegralMap_atTop_zero`: Section 8.5 theorems for
  an arbitrary transition weight $\sigma : \mathbb{R} \to \mathbb{R}$ (covering smoothstep,
  Gaussian tail, and sigmoid weights).
- `Papers.arxiv_2505_02259.summable_sigmoid_mul_coeff`,
  `Papers.arxiv_2505_02259.contDiff_smoothEncodingFun`,
  `Papers.arxiv_2505_02259.integrable_smoothEncodingFun`,
  `Papers.arxiv_2505_02259.smoothIntegralMap_eq_tsum`,
  `Papers.arxiv_2505_02259.contDiff_smoothEncodingFun_param`,
  `Papers.arxiv_2505_02259.contDiff_smoothIntegralMap`,
  `Papers.arxiv_2505_02259.tendsto_smoothIntegralMap_atTop_zero`: Appendix D specializations for
  the logistic sigmoid $\sigma_s$.

## Source correspondence

Source file: `smooth_integer_encoding.tex` (`arXiv:2505.02259v1`):

- Section 8.5 (`lines 669–696`): `contDiff_genSmoothEncodingFun`,
  `integrable_genSmoothEncodingFun`, `genSmoothIntegralMap_eq_tsum`,
  `contDiff_genSmoothEncodingFun_param`, `contDiff_genSmoothIntegralMap`,
  `tendsto_genSmoothIntegralMap_atTop_zero`.
- Appendix D (`lines 1129–1182`): `sigmoid_*`, `summable_sigmoid_mul_coeff`,
  `contDiff_smoothEncodingFun`, `integrable_smoothEncodingFun`, `smoothIntegralMap_eq_tsum`,
  `contDiff_smoothEncodingFun_param`, `contDiff_smoothIntegralMap`,
  `tendsto_smoothIntegralMap_atTop_zero`.

## Formalization Notes

None for Section 8.5 or Appendix D.
-/

public section

namespace Papers.arxiv_2505_02259

open Filter MeasureTheory

open scoped ContDiff Topology

/-! ### Logistic Sigmoid Properties -/

/-- The logistic transition weight `sigmoid s x` is strictly positive for all `s, x : ℝ`. -/
theorem sigmoid_pos (s x : ℝ) : 0 < sigmoid s x := by
  rw [sigmoid_def]
  positivity

/-- The logistic transition weight `sigmoid s x` is strictly less than `1` for all `s, x : ℝ`. -/
theorem sigmoid_lt_one (s x : ℝ) : sigmoid s x < 1 := by
  rw [sigmoid_def]
  have hexp : 1 < 1 + Real.exp (s * x) := by linarith [Real.exp_pos (s * x)]
  simpa using inv_lt_one_of_one_lt₀ hexp

/-- Exponential tail bound `sigmoid s x ≤ exp (-s * x)` for all `s, x : ℝ`. -/
theorem sigmoid_le_exp_neg (s x : ℝ) : sigmoid s x ≤ Real.exp (-s * x) := by
  rw [sigmoid_def, show -s * x = -(s * x) by ring, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith)

/-- For `0 < s`, `sigmoid s` is antitone on `ℝ`. -/
theorem sigmoid_antitone {s : ℝ} (hs : 0 < s) : Antitone (sigmoid s) := by
  intro x y hxy
  rw [sigmoid_def, sigmoid_def]
  exact inv_anti₀ (by positivity) (by gcongr)

/-- Exact derivative formula for the logistic transition weight:
`d/dx sigmoid s x = -s * sigmoid s x * (1 - sigmoid s x)`. -/
theorem sigmoid_hasDerivAt (s x : ℝ) :
    HasDerivAt (sigmoid s) (-s * sigmoid s x * (1 - sigmoid s x)) x := by
  have hfn : sigmoid s = fun y : ℝ ↦ (1 + Real.exp (s * y))⁻¹ := by
    ext y
    rw [sigmoid_def]
  rw [hfn]
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (s * y)) (Real.exp (s * x) * s) x := by
    simpa using (((hasDerivAt_id x).const_mul s).exp).const_add 1
  have hinv := h1.inv (by positivity : 1 + Real.exp (s * x) ≠ 0)
  refine hinv.congr_deriv ?_
  dsimp only
  have hpos : (1 + Real.exp (s * x)) ≠ 0 := by positivity
  field_simp
  ring

/-- The logistic transition weight `sigmoid s` is `C^∞` on `ℝ` for every `s : ℝ`. -/
theorem contDiff_sigmoid (s : ℝ) : ContDiff ℝ ∞ (sigmoid s) := by
  have hfn : sigmoid s = fun x : ℝ ↦ (1 + Real.exp (s * x))⁻¹ := by
    ext x
    rw [sigmoid_def]
  rw [hfn]
  refine ContDiff.inv ?_ (fun x ↦ by positivity)
  exact contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- For `0 < s`, `sigmoid s x → 0` as `x → ∞`. -/
theorem tendsto_sigmoid_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (sigmoid s) atTop (𝓝 0) := by
  have harg : Tendsto (fun x : ℝ ↦ Real.exp (-s * x)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ s * x) atTop atTop :=
      tendsto_id.const_mul_atTop hs
    have hneg : Tendsto (fun x : ℝ ↦ -s * x) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hmul).congr (fun x ↦ by rw [Function.comp_apply, neg_mul])
    exact Real.tendsto_exp_atBot.comp hneg
  exact squeeze_zero (fun x ↦ (sigmoid_pos s x).le) (sigmoid_le_exp_neg s) harg

/-- For `0 < s`, `sigmoid s x → 1` as `x → -∞`. -/
theorem tendsto_sigmoid_atBot {s : ℝ} (hs : 0 < s) :
    Tendsto (sigmoid s) atBot (𝓝 1) := by
  have hfn : sigmoid s = fun x : ℝ ↦ (1 + Real.exp (s * x))⁻¹ := by
    ext x
    rw [sigmoid_def]
  rw [hfn]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (s * x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hs)
  simpa using (tendsto_const_nhds.add hexp).inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)

/-! ### Series Convergence, Smoothness in `t`, and Exact Integral Formula -/

private lemma summable_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ ↦ (Real.exp (-s)) ^ n) :=
  summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))

private lemma abs_coeff_succ_le_two (n : ℕ) : |coeff (n + 1)| ≤ 2 := by
  refine (coeff_abs_upper (by omega : 1 ≤ n + 1)).trans ?_
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  exact (div_le_self (by positivity) hden).trans (by linarith)

private lemma abs_sigmoid_mul_coeff_le {s : ℝ} (N : ℝ) (n : ℕ) :
    |sigmoid s ((n + 1 : ℝ) - N) * coeff (n + 1)| ≤
      (2 * Real.exp (s * N) * Real.exp (-s)) * (Real.exp (-s)) ^ n := by
  have hsig : sigmoid s ((n + 1 : ℝ) - N) ≤ Real.exp (s * N) * (Real.exp (-s)) ^ (n + 1) := by
    refine (sigmoid_le_exp_neg s ((n + 1 : ℝ) - N)).trans_eq ?_
    rw [show -s * ((n + 1 : ℝ) - N) = s * N + ((n + 1 : ℕ) : ℝ) * (-s) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul]
  have hcoeff := abs_coeff_succ_le_two n
  rw [abs_mul, abs_of_pos (sigmoid_pos _ _)]
  calc
    sigmoid s ((n + 1 : ℝ) - N) * |coeff (n + 1)|
        ≤ (Real.exp (s * N) * (Real.exp (-s)) ^ (n + 1)) * 2 :=
      mul_le_mul hsig hcoeff (abs_nonneg _) (by positivity)
    _ = (2 * Real.exp (s * N) * Real.exp (-s)) * (Real.exp (-s)) ^ n := by
      rw [pow_succ']
      ring

/-- For `0 < s` and every `N : ℝ`, the sigmoid-weighted coefficient series converges absolutely. -/
theorem summable_sigmoid_mul_coeff {s : ℝ} (hs : 0 < s) (N : ℝ) :
    Summable (fun n : ℕ ↦ sigmoid s ((n + 1 : ℝ) - N) * coeff (n + 1)) := by
  refine .of_norm_bounded
    ((summable_exp_neg_mul hs).mul_left (2 * Real.exp (s * N) * Real.exp (-s)))
    (fun n ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_sigmoid_mul_coeff_le N n

private lemma bdd_of_tendsto_zero {g : ℝ → ℝ} (hg : Continuous g)
    (htop : Tendsto g atTop (𝓝 0)) (hbot : Tendsto g atBot (𝓝 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, |g u| ≤ B := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds 0 one_pos))
  set R : ℝ := max |R₁| |R₂|
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by simp [R]⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hg.abs.continuousOn
  refine ⟨max |g x₀| 1, by positivity, fun u ↦ ?_⟩
  by_cases hu : u ∈ Set.Icc (-R) R
  · exact (hx₀ hu).trans (le_max_left _ _)
  · rcases not_and_or.mp (Set.mem_Icc.not.mp hu) with hlt | hgt
    · have huR₂ : u ≤ R₂ := by linarith [not_le.mp hlt, neg_le_abs R₂, le_max_right |R₁| |R₂|]
      have hle : |g u| ≤ 1 := by simpa [Real.dist_eq] using (hR₂ u huR₂).le
      exact hle.trans (le_max_right _ _)
    · have huR₁ : R₁ ≤ u := by linarith [not_le.mp hgt, le_abs_self R₁, le_max_left |R₁| |R₂|]
      have hle : |g u| ≤ 1 := by simpa [Real.dist_eq] using (hR₁ u huR₁).le
      exact hle.trans (le_max_right _ _)

private noncomputable def gaussPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => Polynomial.derivative (gaussPoly k) - Polynomial.X * gaussPoly k

private noncomputable def absPoly (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C |p.coeff i| * Polynomial.X ^ i

private lemma abs_eval_le_absPoly_eval {p : Polynomial ℝ} {u : ℝ} (hu : 0 ≤ u) :
    |p.eval u| ≤ (absPoly p).eval u := by
  rw [Polynomial.eval_eq_sum_range, absPoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, abs_mul, abs_pow, abs_of_nonneg hu, le_rfl]

private lemma iteratedDeriv_base_gaussian (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) u =
      (gaussPoly k).eval u * Real.exp (-(u ^ 2 / 2)) := by
  induction k generalizing u with
  | zero => simp [gaussPoly]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =
        fun x : ℝ ↦ (gaussPoly k).eval x * Real.exp (-(x ^ 2 / 2)) := funext ih
    rw [hfun]
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)))
        (Real.exp (-(u ^ 2 / 2)) * (-u)) u := by
      have harg : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-u) u := by
        simpa using (((hasDerivAt_pow 2 u).div_const 2).fun_neg).congr_deriv (by ring)
      exact harg.exp
    have hprod := ((gaussPoly k).hasDerivAt u).mul hexp
    change deriv ((fun x : ℝ ↦ (gaussPoly k).eval x) *
      (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)))) u = _
    rw [hprod.deriv, gaussPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    ring

private lemma tendsto_poly_mul_gaussian_atTop (p : Polynomial ℝ) :
    Tendsto (fun u : ℝ ↦ p.eval u * Real.exp (-(u ^ 2 / 2))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ (absPoly p).eval u / Real.exp u) atTop (𝓝 0) :=
    Polynomial.tendsto_div_exp_atTop (absPoly p)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  have hu0 : 0 ≤ u := by linarith
  have hsq : u ≤ u ^ 2 / 2 := by nlinarith
  have hexp : Real.exp (-(u ^ 2 / 2)) ≤ (Real.exp u)⁻¹ := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), div_eq_mul_inv]
  exact mul_le_mul (abs_eval_le_absPoly_eval hu0) hexp (Real.exp_pos _).le
    ((abs_nonneg _).trans (abs_eval_le_absPoly_eval hu0))

private lemma exists_bound_iteratedDeriv_gaussianBump (δ : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c t : ℝ, |iteratedDeriv k (gaussianBump δ c) t| ≤ B := by
  have hbase_bdd : ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ u : ℝ, |iteratedDeriv k (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) u| ≤ B₀ := by
    have hcont : Continuous (fun u : ℝ ↦ (gaussPoly k).eval u * Real.exp (-(u ^ 2 / 2))) :=
      (gaussPoly k).differentiable.continuous.mul (Real.continuous_exp.comp (by continuity))
    have htop := tendsto_poly_mul_gaussian_atTop (gaussPoly k)
    have hbot : Tendsto (fun u : ℝ ↦ (gaussPoly k).eval u * Real.exp (-(u ^ 2 / 2)))
        atBot (𝓝 0) := by
      have hneg := (tendsto_poly_mul_gaussian_atTop ((gaussPoly k).comp (-Polynomial.X))).comp
        tendsto_neg_atBot_atTop
      refine hneg.congr (fun u ↦ ?_)
      simp [Function.comp_apply, Polynomial.eval_comp]
    obtain ⟨B₀, hB₀, hle⟩ := bdd_of_tendsto_zero hcont htop hbot
    exact ⟨B₀, hB₀, fun u ↦ by rw [iteratedDeriv_base_gaussian]; exact hle u⟩
  obtain ⟨B₀, hB₀, hB₀le⟩ := hbase_bdd
  by_cases hδ : δ = 0
  · refine ⟨1, zero_le_one, fun c t ↦ ?_⟩
    have hconst : gaussianBump δ c = fun _ : ℝ ↦ (1 : ℝ) := by ext z; simp [gaussianBump_def, hδ]
    rw [hconst, iteratedDeriv_const]
    split_ifs <;> norm_num
  · refine ⟨|(δ⁻¹) ^ k| * B₀, by positivity, fun c t ↦ ?_⟩
    have hshift : gaussianBump δ c = fun z : ℝ ↦ gaussianBump δ 0 (z - c) := by
      ext z; simp [gaussianBump_def]
    have hscale : gaussianBump δ 0 = fun z : ℝ ↦ Real.exp (-((δ⁻¹ * z) ^ 2 / 2)) := by
      ext z; rw [gaussianBump_def]; congr 1; field_simp; ring
    have hbase_smooth : ContDiff ℝ k (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) :=
      Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)
    rw [hshift, iteratedDeriv_comp_sub_const, hscale, iteratedDeriv_comp_const_mul hbase_smooth δ⁻¹,
      abs_mul]
    exact mul_le_mul_of_nonneg_left (hB₀le (δ⁻¹ * (t - c))) (abs_nonneg _)

/-- For any transition weight `σ : ℝ → ℝ` with `Summable (fun n ↦ |σ (n + 1 - N) * coeff (n + 1)|)`,
`t ↦ genSmoothEncodingFun σ δ N t` is `C^∞` on `ℝ`. -/
theorem contDiff_genSmoothEncodingFun {σ : ℝ → ℝ} {δ N : ℝ}
    (hsum : Summable (fun n : ℕ ↦ |σ ((n + 1 : ℝ) - N) * coeff (n + 1)|)) :
    ContDiff ℝ ∞ (genSmoothEncodingFun σ δ N) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦
    σ ((n + 1 : ℝ) - N) * coeff (n + 1) * gaussianBump δ ((n + 1 : ℕ) : ℝ) t
  have hfn : genSmoothEncodingFun σ δ N = fun t ↦ ∑' n : ℕ, F n t := by
    ext t; rw [genSmoothEncodingFun_def]
  rw [hfn]
  choose B hB0 hBle using exists_bound_iteratedDeriv_gaussianBump δ
  refine contDiff_tsum (v := fun (k n : ℕ) ↦ |σ ((n + 1 : ℝ) - N) * coeff (n + 1)| * B k)
    (fun n ↦ contDiff_const.mul (contDiff_gaussianBump δ _))
    (fun k _ ↦ hsum.mul_right (B k)) (fun k n t _ ↦ ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
    iteratedDeriv_const_mul_field (σ ((n + 1 : ℝ) - N) * coeff (n + 1))
      (gaussianBump δ ((n + 1 : ℕ) : ℝ)), abs_mul]
  exact mul_le_mul_of_nonneg_left (hBle k ((n + 1 : ℕ) : ℝ) t) (abs_nonneg _)

/-- For `0 < s` and any `δ, N : ℝ`, `t ↦ smoothEncodingFun s δ N t` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothEncodingFun {s : ℝ} (hs : 0 < s) (δ N : ℝ) :
    ContDiff ℝ ∞ (smoothEncodingFun s δ N) := by
  have hfn : smoothEncodingFun s δ N = genSmoothEncodingFun (sigmoid s) δ N :=
    funext (smoothEncodingFun_eq_gen s δ N)
  rw [hfn]
  exact contDiff_genSmoothEncodingFun (summable_sigmoid_mul_coeff hs N).abs

private lemma summable_genSmoothEncodingFun_term_norm {σ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (N : ℝ)
    (hsum : Summable (fun n : ℕ ↦ |σ ((n + 1 : ℝ) - N) * coeff (n + 1)|)) :
    Summable (fun n : ℕ ↦ ∫ t : ℝ,
      ‖σ ((n + 1 : ℝ) - N) * coeff (n + 1) * gaussianBump δ ((n + 1 : ℕ) : ℝ) t‖) := by
  have heq : (fun n : ℕ ↦ ∫ t : ℝ,
      ‖σ ((n + 1 : ℝ) - N) * coeff (n + 1) * gaussianBump δ ((n + 1 : ℕ) : ℝ) t‖) =
      fun n : ℕ ↦ |σ ((n + 1 : ℝ) - N) * coeff (n + 1)| * (δ * √(2 * Real.pi)) := by
    ext n
    have hnorm : (fun t : ℝ ↦
        ‖σ ((n + 1 : ℝ) - N) * coeff (n + 1) * gaussianBump δ ((n + 1 : ℕ) : ℝ) t‖) =
        fun t : ℝ ↦ |σ ((n + 1 : ℝ) - N) * coeff (n + 1)| *
          gaussianBump δ ((n + 1 : ℕ) : ℝ) t := by
      ext t; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianBump_pos _ ((n + 1 : ℕ) : ℝ) t)]
    rw [hnorm, MeasureTheory.integral_const_mul, gaussianBump_integral hδ]
  rw [heq]
  exact hsum.mul_right (δ * √(2 * Real.pi))

/-- For any transition weight `σ : ℝ → ℝ` with `0 < δ` and absolutely summable terms,
`genSmoothEncodingFun σ δ N` is Lebesgue integrable on `ℝ`. -/
theorem integrable_genSmoothEncodingFun {σ : ℝ → ℝ} {δ N : ℝ} (hδ : 0 < δ)
    (hsum : Summable (fun n : ℕ ↦ |σ ((n + 1 : ℝ) - N) * coeff (n + 1)|)) :
    Integrable (genSmoothEncodingFun σ δ N) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦
    σ ((n + 1 : ℝ) - N) * coeff (n + 1) * gaussianBump δ ((n + 1 : ℕ) : ℝ) t
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦
    (integrable_gaussianBump hδ ((n + 1 : ℕ) : ℝ)).const_mul _
  refine ⟨(contDiff_genSmoothEncodingFun hsum).continuous.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmono : ∫⁻ t : ℝ, ‖genSmoothEncodingFun σ δ N t‖ₑ ≤ ∫⁻ t : ℝ, ∑' n : ℕ, ‖F n t‖ₑ :=
    lintegral_mono (fun t ↦ by rw [genSmoothEncodingFun_def]; exact eNorm_tsum_le_tsum_eNorm)
  refine hmono.trans_lt ?_
  rw [lintegral_tsum (fun n ↦ (hF_int n).1.eNorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
    (summable_genSmoothEncodingFun_term_norm hδ N hsum)]
  exact ENNReal.ofReal_lt_top

/-- For `0 < s`, `0 < δ`, and `N : ℝ`, `smoothEncodingFun s δ N` is Lebesgue integrable on `ℝ`. -/
theorem integrable_smoothEncodingFun {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (N : ℝ) :
    Integrable (smoothEncodingFun s δ N) := by
  have hfn : smoothEncodingFun s δ N = genSmoothEncodingFun (sigmoid s) δ N :=
    funext (smoothEncodingFun_eq_gen s δ N)
  rw [hfn]
  exact integrable_genSmoothEncodingFun hδ (summable_sigmoid_mul_coeff hs N).abs

/-- Exact series evaluation of the general smooth integral map for `0 < δ`:
`genSmoothIntegralMap σ δ N = δ * √(2π) * ∑' n, σ ((n + 1 : ℝ) - N) * coeff (n + 1)`. -/
theorem genSmoothIntegralMap_eq_tsum {σ : ℝ → ℝ} {δ N : ℝ} (hδ : 0 < δ)
    (hsum : Summable (fun n : ℕ ↦ |σ ((n + 1 : ℝ) - N) * coeff (n + 1)|)) :
    genSmoothIntegralMap σ δ N =
      δ * √(2 * Real.pi) * ∑' n : ℕ, σ ((n + 1 : ℝ) - N) * coeff (n + 1) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦
    σ ((n + 1 : ℝ) - N) * coeff (n + 1) * gaussianBump δ ((n + 1 : ℕ) : ℝ) t
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦
    (integrable_gaussianBump hδ ((n + 1 : ℕ) : ℝ)).const_mul _
  rw [genSmoothIntegralMap_def]
  simp_rw [genSmoothEncodingFun_def]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (summable_genSmoothEncodingFun_term_norm hδ N hsum)]
  have heval : (fun n : ℕ ↦ ∫ t : ℝ, F n t) =
      fun n : ℕ ↦ (σ ((n + 1 : ℝ) - N) * coeff (n + 1)) * (δ * √(2 * Real.pi)) := by
    ext n; dsimp [F]; rw [MeasureTheory.integral_const_mul, gaussianBump_integral hδ]
  rw [heval, tsum_mul_right, mul_comm]

/-- Exact series evaluation of the smooth integral map for `0 < s`, `0 < δ`, and `N : ℝ`:
`smoothIntegralMap s δ N = δ * √(2π) * ∑' n, sigmoid s ((n + 1 : ℝ) - N) * coeff (n + 1)`. -/
theorem smoothIntegralMap_eq_tsum {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (N : ℝ) :
    smoothIntegralMap s δ N =
      δ * √(2 * Real.pi) * ∑' n : ℕ, sigmoid s ((n + 1 : ℝ) - N) * coeff (n + 1) := by
  rw [smoothIntegralMap_eq_gen]
  exact genSmoothIntegralMap_eq_tsum hδ (summable_sigmoid_mul_coeff hs N).abs

/-! ### Global `C^∞` Smoothness with Respect to `N` -/

private noncomputable def phiPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | k + 1 => Polynomial.derivative (phiPoly k) * (Polynomial.X ^ 2 - Polynomial.X)

private lemma phiPoly_coeff_zero (k : ℕ) : (phiPoly k).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  cases k with
  | zero => simp [phiPoly]
  | succ k =>
    rw [phiPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    ring

private lemma phiPoly_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, |(phiPoly k).eval u| ≤ C * u := by
  refine ⟨∑ i ∈ Finset.range ((phiPoly k).natDegree + 1), |(phiPoly k).coeff i|,
    Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), fun u hu ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  cases i with
  | zero => simp [phiPoly_coeff_zero k]
  | succ j =>
    rw [abs_mul, abs_pow, abs_of_nonneg hu.1, pow_succ', ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hu.1) (pow_le_one₀ hu.1 hu.2)

private lemma iteratedDeriv_sigmoid_one (k : ℕ) (x : ℝ) :
    iteratedDeriv k (sigmoid 1) x = (phiPoly k).eval (sigmoid 1 x) := by
  induction k generalizing x with
  | zero => simp [phiPoly]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (sigmoid 1) = fun y : ℝ ↦ (phiPoly k).eval (sigmoid 1 y) :=
      funext ih
    rw [hfun]
    have hcomp := ((phiPoly k).hasDerivAt (sigmoid 1 x)).comp x (sigmoid_hasDerivAt 1 x)
    change deriv ((fun u : ℝ ↦ (phiPoly k).eval u) ∘ sigmoid 1) x = _
    rw [hcomp.deriv, phiPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

private lemma exists_bound_iteratedDeriv_sigmoid_one (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv k (sigmoid 1) x| ≤ C * Real.exp (-x) := by
  obtain ⟨C, hC0, hCb⟩ := phiPoly_bound k
  refine ⟨C, hC0, fun x ↦ ?_⟩
  rw [iteratedDeriv_sigmoid_one]
  have hmem : sigmoid 1 x ∈ Set.Icc (0 : ℝ) 1 := ⟨(sigmoid_pos 1 x).le, (sigmoid_lt_one 1 x).le⟩
  refine (hCb (sigmoid 1 x) hmem).trans ?_
  have hexp := sigmoid_le_exp_neg 1 x
  rw [neg_one_mul] at hexp
  exact mul_le_mul_of_nonneg_left hexp hC0

private lemma contDiff_tsum_weight_mul {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ_bound : ∀ (k : ℕ) (R : ℝ), ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ N ∈ Set.Ioo (-R) R, |iteratedDeriv k σ ((n + 1 : ℝ) - N)| ≤ u n)
    {c : ℕ → ℝ} {B : ℝ} (hc : ∀ n : ℕ, |c n| ≤ B) :
    ContDiff ℝ ∞ (fun N : ℝ ↦ ∑' n : ℕ, σ ((n + 1 : ℝ) - N) * c n) := by
  let g : ℕ → ℝ → ℝ := fun n N ↦ σ ((n + 1 : ℝ) - N) * c n
  have hg_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (g n) := fun n ↦
    (hσ.comp (contDiff_const.sub contDiff_id)).mul contDiff_const
  refine contDiff_iff_contDiffAt.mpr (fun N₀ ↦ ?_)
  set R : ℝ := |N₀| + 1
  set U : Set ℝ := Set.Ioo (-R) R
  have h0U : (0 : ℝ) ∈ U := ⟨by linarith [abs_nonneg N₀], by positivity⟩
  have hN₀U : N₀ ∈ U := ⟨by linarith [neg_le_abs N₀], by linarith [le_abs_self N₀]⟩
  choose u₀ hu₀_sum hu₀_le using fun k ↦ hσ_bound k R
  let u : ℕ → ℕ → ℝ := fun k n ↦ u₀ k n * max B 0
  have hu_sum : ∀ k : ℕ, Summable (u k) := fun k ↦ (hu₀_sum k).mul_right _
  have hbound : ∀ (k n : ℕ) (N : ℝ), N ∈ U → ‖iteratedDeriv k (g n) N‖ ≤ u k n := by
    intro k n N hNU
    have hderiv : iteratedDeriv k (g n) N =
        (-1 : ℝ) ^ k * iteratedDeriv k σ ((n + 1 : ℝ) - N) * c n := by
      have hfun : g n = fun y : ℝ ↦ σ ((n + 1 : ℝ) - y) * c n := rfl
      rw [hfun, iteratedDeriv_mul_const_field]
      change iteratedDeriv k (fun y : ℝ ↦ σ ((n + 1 : ℝ) - y)) N * c n = _
      rw [iteratedDeriv_comp_const_sub]
      simp [smul_eq_mul]
    rw [Real.norm_eq_abs, hderiv, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_mul (hu₀_le k n N hNU) ((hc n).trans (le_max_left _ _))
      (abs_nonneg _) ((abs_nonneg _).trans (hu₀_le k n N hNU))
  have hhasDeriv : ∀ (k : ℕ) (N : ℝ), N ∈ U →
      HasDerivAt (fun y : ℝ ↦ ∑' n : ℕ, iteratedDeriv k (g n) y)
        (∑' n : ℕ, iteratedDeriv (k + 1) (g n) N) N := by
    intro k N hNU
    refine hasDerivAt_tsum_of_isPreconnected (hu_sum (k + 1)) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ?_) (fun n y hy ↦ hbound (k + 1) n y hy) h0U
      ((hu_sum k).of_norm_bounded (fun n ↦ hbound k n 0 h0U)) hNU
    rw [iteratedDeriv_succ]
    exact ((contDiff_iff_iteratedDeriv.mp (hg_smooth n)).2 k (WithTop.coe_lt_top k) y).hasDerivAt
  have hcont : ∀ k : ℕ, ContinuousOn (fun y : ℝ ↦ ∑' n : ℕ, iteratedDeriv k (g n) y) U :=
    fun k ↦ continuousOn_tsum
      (fun n ↦ ((contDiff_iff_iteratedDeriv.mp (hg_smooth n)).1 k le_top).continuousOn)
      (hu_sum k) (fun n y hy ↦ hbound k n y hy)
  have hiter : ∀ k : ℕ, Set.EqOn
      (iteratedDerivWithin k (fun y : ℝ ↦ ∑' n : ℕ, g n y) U)
      (fun y : ℝ ↦ ∑' n : ℕ, iteratedDeriv k (g n) y) U := by
    intro k
    induction k with
    | zero => intro y _; simp
    | succ k ih =>
      intro y hy
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hy)]
      exact ((hhasDeriv k y hy).hasDerivWithinAt).derivWithin (isOpen_Ioo.uniqueDiffWithinAt hy)
  have hcont_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ ∑' n : ℕ, g n y) U := by
    refine (contDiffOn_iff_continuousOn_differentiableOn_deriv isOpen_Ioo.uniqueDiffOn).mpr ⟨?_, ?_⟩
    · exact fun k _ ↦ (hcont k).congr (hiter k)
    · exact fun k _ y hy ↦ ((hhasDeriv k y hy).hasDerivWithinAt.differentiableWithinAt).congr
        (fun z hz ↦ hiter k hz) (hiter k hy)
  exact hcont_on.contDiffAt (isOpen_Ioo.mem_nhds hN₀U)

/-- Helper showing that `sigmoid s` (`0 < s`) satisfies the local uniform summable derivative
envelope on every bounded interval `(-R, R)`. -/
private lemma sigmoid_deriv_bound {s : ℝ} (hs : 0 < s) (k : ℕ) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ N ∈ Set.Ioo (-R) R, |iteratedDeriv k (sigmoid s) ((n + 1 : ℝ) - N)| ≤ u n := by
  obtain ⟨C, hC0, hCble⟩ := exists_bound_iteratedDeriv_sigmoid_one k
  refine ⟨fun n ↦ (s ^ k * C * Real.exp (s * R) * Real.exp (-s)) * (Real.exp (-s)) ^ n,
    (summable_exp_neg_mul hs).mul_left _, fun n N hNU ↦ ?_⟩
  have hsig_eq : sigmoid s = fun z : ℝ ↦ sigmoid 1 (s * z) := by
    ext z; simp [sigmoid_def]
  have hsig1 : ContDiff ℝ k (sigmoid 1) :=
    (contDiff_sigmoid 1).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [hsig_eq, iteratedDeriv_comp_const_mul hsig1 s, abs_mul, abs_pow, abs_of_pos hs]
  have hexp_le : Real.exp (-(s * ((n + 1 : ℝ) - N))) ≤
      Real.exp (s * R) * Real.exp (-s) * (Real.exp (-s)) ^ n := by
    have hle : -(s * ((n + 1 : ℝ) - N)) ≤ s * R + (-s) + (n : ℝ) * (-s) := by
      linarith [mul_le_mul_of_nonneg_left hNU.2.le hs.le]
    refine (Real.exp_le_exp.mpr hle).trans_eq ?_
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
  calc
    s ^ k * |iteratedDeriv k (sigmoid 1) (s * ((n + 1 : ℝ) - N))|
        ≤ s ^ k * (C * Real.exp (-(s * ((n + 1 : ℝ) - N)))) :=
      mul_le_mul_of_nonneg_left (hCble _) (by positivity)
    _ ≤ s ^ k * (C * (Real.exp (s * R) * Real.exp (-s) * (Real.exp (-s)) ^ n)) := by gcongr
    _ = (s ^ k * C * Real.exp (s * R) * Real.exp (-s)) * (Real.exp (-s)) ^ n := by ring

/-- Any `C^∞` transition function satisfying exponential tail bounds on all iterated derivatives
satisfies the local uniform summable derivative envelope. -/
theorem genSmooth_deriv_bound_of_exp_decay {σ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hdecay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv k σ x| ≤ C * Real.exp (-α * x))
    (k : ℕ) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ N ∈ Set.Ioo (-R) R, |iteratedDeriv k σ ((n + 1 : ℝ) - N)| ≤ u n := by
  obtain ⟨C, hC0, hCle⟩ := hdecay k
  refine ⟨fun n ↦ (C * Real.exp (α * R) * Real.exp (-α)) * (Real.exp (-α)) ^ n,
    (summable_exp_neg_mul hα).mul_left _, fun n N hNU ↦ ?_⟩
  have hle : -α * ((n + 1 : ℝ) - N) ≤ α * R + (-α) + (n : ℝ) * (-α) := by
    linarith [mul_le_mul_of_nonneg_left hNU.2.le hα.le]
  refine (hCle _).trans ?_
  calc
    C * Real.exp (-α * ((n + 1 : ℝ) - N))
        ≤ C * (Real.exp (α * R) * Real.exp (-α) * (Real.exp (-α)) ^ n) := by
      refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hle).trans_eq ?_) hC0
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
    _ = (C * Real.exp (α * R) * Real.exp (-α)) * (Real.exp (-α)) ^ n := by ring

/-- For any `C^∞` transition weight `σ` satisfying the local uniform summable derivative envelope,
`N ↦ genSmoothEncodingFun σ δ N t` is globally `C^∞` on `ℝ`. -/
theorem contDiff_genSmoothEncodingFun_param {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hbound : ∀ (k : ℕ) (R : ℝ), ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ N ∈ Set.Ioo (-R) R, |iteratedDeriv k σ ((n + 1 : ℝ) - N)| ≤ u n)
    (δ t : ℝ) :
    ContDiff ℝ ∞ (fun N : ℝ ↦ genSmoothEncodingFun σ δ N t) := by
  have hfn : (fun N : ℝ ↦ genSmoothEncodingFun σ δ N t) =
      fun N : ℝ ↦ ∑' n : ℕ,
        σ ((n + 1 : ℝ) - N) * (coeff (n + 1) * gaussianBump δ ((n + 1 : ℕ) : ℝ) t) := by
    ext N
    rw [genSmoothEncodingFun_def]
    simp_rw [mul_assoc]
  rw [hfn]
  refine contDiff_tsum_weight_mul hσ hbound (B := 2) (fun n ↦ ?_)
  rw [abs_mul, abs_of_pos (gaussianBump_pos _ _ _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (gaussianBump_le_one _ _ _)).trans
    (abs_coeff_succ_le_two n)

/-- For any `C^∞` transition weight `σ` satisfying the local uniform summable derivative envelope
and `0 < δ`, `N ↦ genSmoothIntegralMap σ δ N` is globally `C^∞` on `ℝ`. -/
theorem contDiff_genSmoothIntegralMap {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hbound : ∀ (k : ℕ) (R : ℝ), ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ N ∈ Set.Ioo (-R) R, |iteratedDeriv k σ ((n + 1 : ℝ) - N)| ≤ u n)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (genSmoothIntegralMap σ δ) := by
  have hsum : ∀ N : ℝ, Summable (fun n : ℕ ↦ |σ ((n + 1 : ℝ) - N) * coeff (n + 1)|) := by
    intro N
    obtain ⟨u, husum, hule⟩ := hbound 0 (|N| + 1)
    have hmem : N ∈ Set.Ioo (-(|N| + 1)) (|N| + 1) :=
      ⟨by linarith [neg_le_abs N], by linarith [le_abs_self N]⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (husum.mul_right 2)
    rw [abs_mul]
    have h0 := hule n N hmem
    rw [iteratedDeriv_zero] at h0
    exact mul_le_mul h0 (abs_coeff_succ_le_two n) (abs_nonneg _)
      ((abs_nonneg _).trans h0)
  have hfn : genSmoothIntegralMap σ δ =
      fun N : ℝ ↦ (δ * √(2 * Real.pi)) * ∑' n : ℕ, σ ((n + 1 : ℝ) - N) * coeff (n + 1) := by
    ext N
    exact genSmoothIntegralMap_eq_tsum hδ (hsum N)
  rw [hfn]
  exact contDiff_const.mul (contDiff_tsum_weight_mul hσ hbound (B := 2) abs_coeff_succ_le_two)

/-- For `0 < s` and any `δ, t : ℝ`, `N ↦ smoothEncodingFun s δ N t` is `C^∞` on `ℝ`. -/
theorem contDiff_smoothEncodingFun_param {s : ℝ} (hs : 0 < s) (δ t : ℝ) :
    ContDiff ℝ ∞ (fun N : ℝ ↦ smoothEncodingFun s δ N t) := by
  have hfn : (fun N : ℝ ↦ smoothEncodingFun s δ N t) =
      fun N : ℝ ↦ genSmoothEncodingFun (sigmoid s) δ N t := by
    ext N; exact smoothEncodingFun_eq_gen s δ N t
  rw [hfn]
  exact contDiff_genSmoothEncodingFun_param (contDiff_sigmoid s) (sigmoid_deriv_bound hs) δ t

/-- For `0 < s` and `0 < δ`, the smooth integral map `N ↦ smoothIntegralMap s δ N` is globally
`C^∞` on `ℝ`. -/
theorem contDiff_smoothIntegralMap {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (smoothIntegralMap s δ) := by
  have hfn : smoothIntegralMap s δ = genSmoothIntegralMap (sigmoid s) δ :=
    funext (smoothIntegralMap_eq_gen s δ)
  rw [hfn]
  exact contDiff_genSmoothIntegralMap (contDiff_sigmoid s) (sigmoid_deriv_bound hs) hδ

/-! ### Asymptotic Vanishing as `N → ∞` -/

private lemma sum_range_succ_mul_coeff_by_parts (w : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), w n * coeff (n + 1) =
      w m * partialSum (m + 1) +
        ∑ n ∈ Finset.range m, (w n - w (n + 1)) * partialSum (n + 1) := by
  induction m with
  | zero => simp [partialSum_succ]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hsuc : coeff (m + 2) = partialSum (m + 2) - partialSum (m + 1) := by
      rw [partialSum_succ (m + 1)]
      ring
    rw [hsuc]
    ring

private lemma abs_partialSum_le_one (n : ℕ) : |partialSum n| ≤ 1 := by
  cases n with
  | zero => simp
  | succ k =>
    refine (abs_partialSum_le (by omega : 1 ≤ k + 1)).trans ?_
    have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hnum : 1 + (1 / 2 : ℝ) ^ (k + 1) ≤ 2 := by linarith
    have hden : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      linarith
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans (by norm_num)

/-- For any antitone transition weight `σ : ℝ → ℝ` with `σ(x) → 0` as `x → ∞`, `σ(x) → 1` as
`x → -∞`, absolutely summable terms, and `0 < δ`, `genSmoothIntegralMap σ δ N → 0` as `N → ∞`. -/
theorem tendsto_genSmoothIntegralMap_atTop_zero {σ : ℝ → ℝ}
    (hanti : Antitone σ) (htop : Tendsto σ atTop (𝓝 0)) (hbot : Tendsto σ atBot (𝓝 1))
    (hsum_abs : ∀ N : ℝ, Summable (fun n : ℕ ↦ |σ ((n + 1 : ℝ) - N) * coeff (n + 1)|))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (genSmoothIntegralMap σ δ) atTop (𝓝 0) := by
  have hσ_nonneg : ∀ x : ℝ, 0 ≤ σ x := fun x ↦
    le_of_tendsto htop ((eventually_ge_atTop x).mono fun _ hy ↦ hanti hy)
  have hσ_le_one : ∀ x : ℝ, σ x ≤ 1 := fun x ↦
    ge_of_tendsto hbot ((eventually_le_atBot x).mono fun _ hy ↦ hanti hy)
  have heq : genSmoothIntegralMap σ δ =
      fun N : ℝ ↦ (δ * √(2 * Real.pi)) * ∑' n : ℕ, σ ((n + 1 : ℝ) - N) * coeff (n + 1) := by
    ext N
    exact genSmoothIntegralMap_eq_tsum hδ (hsum_abs N)
  rw [heq]
  suffices hsum :
      Tendsto (fun N : ℝ ↦ ∑' n : ℕ, σ ((n + 1 : ℝ) - N) * coeff (n + 1)) atTop (𝓝 0) by
    simpa using hsum.const_mul (δ * √(2 * Real.pi))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp tendsto_partialSum_zero (ε / 2) (half_pos hε)
  have hpoint : ∀ N : ℝ,
      |∑' n : ℕ, σ ((n + 1 : ℝ) - N) * coeff (n + 1)| ≤ (1 - σ ((K + 1 : ℝ) - N)) + ε / 2 := by
    intro N
    let w : ℕ → ℝ := fun n ↦ σ ((n + 1 : ℝ) - N)
    have hw_anti : ∀ n : ℕ, 0 ≤ w n - w (n + 1) := fun n ↦
      sub_nonneg.mpr (hanti (by push_cast; linarith))
    have hbound_m : ∀ m : ℕ, K ≤ m →
        |∑ n ∈ Finset.range (m + 1), w n * coeff (n + 1)| ≤ w m + (1 - w K) + ε / 2 := by
      intro m hm
      rw [sum_range_succ_mul_coeff_by_parts w m, ← Finset.sum_range_add_sum_Ico _ hm]
      have h1 : |w m * partialSum (m + 1)| ≤ w m := by
        rw [abs_mul, abs_of_nonneg (hσ_nonneg _)]
        exact mul_le_of_le_one_right (hσ_nonneg _) (abs_partialSum_le_one (m + 1))
      have h2 : |∑ n ∈ Finset.range K, (w n - w (n + 1)) * partialSum (n + 1)| ≤ 1 - w K := by
        have hw0 : w 0 ≤ 1 := hσ_le_one _
        calc
          |∑ n ∈ Finset.range K, (w n - w (n + 1)) * partialSum (n + 1)|
              ≤ ∑ n ∈ Finset.range K, |(w n - w (n + 1)) * partialSum (n + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.range K, (w n - w (n + 1)) := Finset.sum_le_sum (fun n _ ↦ by
            rw [abs_mul, abs_of_nonneg (hw_anti n)]
            exact mul_le_of_le_one_right (hw_anti n) (abs_partialSum_le_one (n + 1)))
          _ = w 0 - w K := Finset.sum_range_sub' w K
          _ ≤ 1 - w K := by linarith
      have h3 : |∑ n ∈ Finset.Ico K m, (w n - w (n + 1)) * partialSum (n + 1)| ≤ ε / 2 := by
        have hsum_Ico : ∑ n ∈ Finset.Ico K m, (w n - w (n + 1)) = w K - w m := by
          have hadd := Finset.sum_range_add_sum_Ico (fun n ↦ w n - w (n + 1)) hm
          rw [Finset.sum_range_sub' w m, Finset.sum_range_sub' w K] at hadd
          linarith
        calc
          |∑ n ∈ Finset.Ico K m, (w n - w (n + 1)) * partialSum (n + 1)|
              ≤ ∑ n ∈ Finset.Ico K m, |(w n - w (n + 1)) * partialSum (n + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.Ico K m, (w n - w (n + 1)) * (ε / 2) :=
            Finset.sum_le_sum (fun n hn ↦ by
              have hnK : K ≤ n + 1 := by have := (Finset.mem_Ico.mp hn).1; omega
              have hS : |partialSum (n + 1)| ≤ ε / 2 := by
                simpa [Real.dist_eq] using (hK (n + 1) hnK).le
              rw [abs_mul, abs_of_nonneg (hw_anti n)]
              exact mul_le_mul_of_nonneg_left hS (hw_anti n))
          _ = (w K - w m) * (ε / 2) := by rw [← Finset.sum_mul, hsum_Ico]
          _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
            (by linarith [hσ_le_one ((K + 1 : ℝ) - N), hσ_nonneg ((m + 1 : ℝ) - N)])
            (half_pos hε).le
          _ = ε / 2 := one_mul _
      have htri := abs_add_le (w m * partialSum (m + 1))
        (∑ n ∈ Finset.range K, (w n - w (n + 1)) * partialSum (n + 1) +
          ∑ n ∈ Finset.Ico K m, (w n - w (n + 1)) * partialSum (n + 1))
      have htri2 := abs_add_le
        (∑ n ∈ Finset.range K, (w n - w (n + 1)) * partialSum (n + 1))
        (∑ n ∈ Finset.Ico K m, (w n - w (n + 1)) * partialSum (n + 1))
      linarith
    have hlhs : Tendsto (fun m : ℕ ↦ |∑ n ∈ Finset.range (m + 1), w n * coeff (n + 1)|)
        atTop (𝓝 |∑' n : ℕ, w n * coeff (n + 1)|) :=
      (((hsum_abs N).of_abs).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).abs
    have hw_lim : Tendsto w atTop (𝓝 0) := htop.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
    have hrhs : Tendsto (fun m : ℕ ↦ w m + (1 - w K) + ε / 2) atTop
        (𝓝 (0 + (1 - w K) + ε / 2)) :=
      (hw_lim.add_const (1 - w K)).add_const (ε / 2)
    simpa [w] using le_of_tendsto_of_tendsto hlhs hrhs (eventually_atTop.mpr ⟨K, hbound_m⟩)
  have hsig_bot : Tendsto (fun N : ℝ ↦ 1 - σ ((K + 1 : ℝ) - N)) atTop (𝓝 0) := by
    have harg : Tendsto (fun N : ℝ ↦ (K + 1 : ℝ) - N) atTop atBot :=
      Filter.tendsto_atBot.mpr (fun b ↦ (eventually_ge_atTop ((K + 1 : ℝ) - b)).mono
        (fun _ h ↦ by linarith))
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hbot.comp harg)
    simpa only [sub_self, Function.comp_apply] using hsub
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsig_bot (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hdiff : 1 - σ ((K + 1 : ℝ) - N) < ε / 2 := by
    simpa [Real.dist_eq] using (le_abs_self _).trans_lt (hN₀ N hN)
  rw [dist_zero_right, Real.norm_eq_abs]
  linarith [hpoint N]

/-- For `0 < s` and `0 < δ`, the smooth integral map vanishes at infinity:
`smoothIntegralMap s δ N → 0` as `N → ∞`. -/
theorem tendsto_smoothIntegralMap_atTop_zero {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    Tendsto (smoothIntegralMap s δ) atTop (𝓝 0) := by
  have hfn : smoothIntegralMap s δ = genSmoothIntegralMap (sigmoid s) δ :=
    funext (smoothIntegralMap_eq_gen s δ)
  rw [hfn]
  exact tendsto_genSmoothIntegralMap_atTop_zero (sigmoid_antitone hs) (tendsto_sigmoid_atTop hs)
    (tendsto_sigmoid_atBot hs) (fun N ↦ (summable_sigmoid_mul_coeff hs N).abs) hδ

end Papers.arxiv_2505_02259
