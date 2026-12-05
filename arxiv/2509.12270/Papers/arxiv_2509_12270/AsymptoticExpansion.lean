module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Octavian Agratini, Radu
   Paltanea, "A complete asymptotic expansion for the semi-exponential Post-Widder operators",
   arXiv:2509.12270, https://arxiv.org/abs/2509.12270. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PeanoTaylor
public import PaperLib.Combinatorics.Enumerative.AssociatedStirlingSeries
public import PaperLib.NumericalAnalysis.Approximation.SikkemaAsymptotic
public import Papers.arxiv_2509_12270.AnalyticProps
public import Papers.arxiv_2509_12270.Moments

import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Complete Asymptotic Expansion for the Semi-Exponential Post--Widder Operators

Exponential limit lemma, localization theorem, main complete asymptotic expansion,
Voronovskaja-type limit formula, classical Post--Widder specialization, intended-domain
non-vacuity witness, and generating-function discrepancy witness, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2509_12270.semiExpPW_expFn`,
  `Papers.arxiv_2509_12270.tendsto_semiExpPW_expFn`: closed form and limit of
  $(P_n^\beta \exp_A)(x)$.
- `Papers.arxiv_2509_12270.semiExpPW_localization`: rapid $O(n^{-m})$ decay for functions in
  $E_A[0, \infty)$ vanishing near $x > 0$.
- `Papers.arxiv_2509_12270.semiExpPW_asymptotic_expansion`: complete asymptotic expansion of
  order $q \ge 1$ for $f \in E[0, \infty)$ admitting $f^{(2q)}(x)$.
- `Papers.arxiv_2509_12270.semiExpPW_asymptotic_expansion_zero`: order-$0$ convergence under
  `ContinuousAt f x`.
- `Papers.arxiv_2509_12270.semiExpPW_voronovskaja`: Voronovskaja-type limit formula for
  $P_n^\beta$.
- `Papers.arxiv_2509_12270.postWidder_asymptotic_expansion`: specialization $\beta = 0$
  recovering the classical Post--Widder asymptotic expansion.
- `Papers.arxiv_2509_12270.exists_semiExpPW_expansion_witness`: joint intended-domain
  non-vacuity witness on a non-polynomial smooth function in $E[0, \infty)$.
- `Papers.arxiv_2509_12270.associatedStirling_gf_discrepancy_at_half`: concrete witness showing
  that Eq. (8) gives the alternating rather than
  unsigned double generating function of $s_2(i, j)$.
- `Papers.arxiv_2509_12270.exists_discontinuous_point_counterexample_q_zero`: sharpness witness
  showing that `ContinuousAt f x` at $q = 0$ cannot be omitted.

## Source correspondence

Source: `semi-exp-type-PW-V12-arXiv.tex` (`arXiv:2509.12270`):

- Section 2 (lines 330--428): Eq. (8), Theorem 1, Voronovskaja corollary (lines 368--376),
  Corollary 2.
- Section 3 (lines 695--793): Lemma 6, Lemma 7, and proof of Theorem 1.

## Formalization Notes

In Eq. (8) (`\label{associated Stirling number-GF}`, line 330), the right-hand side
$e^{-tu}(1 + t)^u$ is the bivariate generating function of the signed numbers
$(-1)^{i+j} s_2(i, j)$, whereas the unsigned $2$-associated Stirling numbers $s_2(i, j)$ used
throughout Eq. (7), Eq. (9), Theorem 1, Corollary 2, and Lemma 5 have bivariate generating
function $e^{-tu}(1 - t)^{-u}$ (`associatedStirling_gf_discrepancy_at_half`). See
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2509_12270

section ExponentialAndLocalization

/-- Explicit closed form of $(P_n^\beta \exp_A)(x)$ for $1 \le n$, $0 < x$, and $A x < n$:
$$(P_n^\beta \exp_A)(x) = \exp\left(\beta x \frac{A x}{n - A x}\right)
  \left(1 - \frac{A x}{n}\right)^{-n}.$$ -/
theorem semiExpPW_expFn (β A : ℝ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x)
    (hAx : A * x < n) :
    semiExpPW β n (expFn A) x =
      Real.exp (β * x * (A * x / ((n : ℝ) - A * x))) * ((1 - A * x / (n : ℝ)) ^ n)⁻¹ := by
  rw [semiExpPW_eq_of_pos β hn]
  have hn_pos : (0 : ℝ) < n := by positivity
  set a : ℝ := 1 - A * x / (n : ℝ)
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hn_pos).mpr hAx)
  have hint (ν : ℕ) :
      ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * expFn A (x * t / n) =
        ((n - 1 + ν).factorial : ℝ) / a ^ (n + ν) := by
    have heq : (fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-t) * expFn A (x * t / n)) =
        fun t : ℝ ↦ t ^ (n - 1 + ν) * Real.exp (-(a * t)) := by
      ext t
      rw [expFn_apply, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [a]
      ring
    rw [heq, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - 1 + ν) ha,
      show n - 1 + ν + 1 = n + ν by omega]
  have hterm (ν : ℕ) :
      ((β * x) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
          (∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * expFn A (x * t / n)) =
        (a ^ n)⁻¹ * ((β * x / a) ^ ν / (ν.factorial : ℝ)) := by
    have hgamma : Real.Gamma ((n : ℝ) + ν) = ((n - 1 + ν).factorial : ℝ) := by
      have hcast : (n : ℝ) + ν = ((n - 1 + ν : ℕ) : ℝ) + 1 := by
        have : n - 1 + ν + 1 = n + ν := by omega
        exact_mod_cast this.symm
      rw [hcast, Real.Gamma_nat_eq_factorial]
    rw [hint ν, hgamma]
    have hfac : ((n - 1 + ν).factorial : ℝ) ≠ 0 := by positivity
    rw [pow_add, div_pow]
    field_simp [hfac, ha.ne']
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hexp : ∑' ν : ℕ, (β * x / a) ^ ν / (ν.factorial : ℝ) = Real.exp (β * x / a) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp]
  have hmul_exp : Real.exp (-β * x) * ((a ^ n)⁻¹ * Real.exp (β * x / a)) =
      (Real.exp (-β * x) * Real.exp (β * x / a)) * (a ^ n)⁻¹ := by ring
  rw [hmul_exp, ← Real.exp_add]
  congr 2
  have hn_sub : (n : ℝ) - A * x = (n : ℝ) * a := by
    dsimp [a]
    field_simp [hn_pos.ne']
  rw [hn_sub]
  field_simp [ha.ne', hn_pos.ne']
  dsimp [a]
  field_simp [hn_pos.ne']
  ring

/-- **Exponential limit lemma**: for $x > 0$ and any $A, \beta \in \mathbb{R}$,
$(P_n^\beta \exp_A)(x) \to \exp_A(x)$ as $n \to \infty$. -/
theorem tendsto_semiExpPW_expFn (β A : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ semiExpPW β n (expFn A) x) atTop (𝓝 (expFn A x)) := by
  have ht_arg : Tendsto (fun n : ℕ ↦ β * x * (A * x / ((n : ℝ) - A * x))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - A * x) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hq : Tendsto (fun n : ℕ ↦ A * x / ((n : ℝ) - A * x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsub
    simpa only [mul_zero] using hq.const_mul (β * x)
  have ht_exp1 : Tendsto (fun n : ℕ ↦ Real.exp (β * x * (A * x / ((n : ℝ) - A * x))))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp ht_arg
  have ht_pow : Tendsto (fun n : ℕ ↦ ((1 - A * x / (n : ℝ)) ^ n)⁻¹) atTop
      (𝓝 (Real.exp (A * x))) := by
    have hbase : Tendsto (fun n : ℕ ↦ (1 + (-(A * x)) / (n : ℝ)) ^ n) atTop
        (𝓝 (Real.exp (-(A * x)))) :=
      Real.tendsto_one_add_div_pow_exp (-(A * x))
    have hinv := hbase.inv₀ (Real.exp_ne_zero _)
    rw [← Real.exp_neg, neg_neg] at hinv
    refine hinv.congr' (Eventually.of_forall fun n ↦ ?_)
    congr 2
    ring
  have hprod := ht_exp1.mul ht_pow
  rw [one_mul, ← expFn_apply] at hprod
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (A * x) 0)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hAx : A * x < (n : ℝ) := by
    have hlt : max (A * x) 0 < (N₀ : ℝ) := hN₀
    have hle : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 1) hn
    exact (le_max_left (A * x) 0).trans_lt (hlt.trans_le hle)
  exact (semiExpPW_expFn β A hn1 hx hAx).symm

/-- **Localization theorem**: let $\beta \ge 0$, $\delta > 0$, and $x > 0$. If
$f \in E_A[0, \infty)$ vanishes on $(x - \delta, x + \delta) \cap (0, \infty)$, then
$(P_n^\beta f)(x) = O(n^{-m})$ as $n \to \infty$ for every $m : \mathbb{N}$. -/
theorem semiExpPW_localization {β : ℝ} (hβ : 0 ≤ β) {A x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule A)
    (hvan : ∀ t ∈ Set.Ioo (x - δ) (x + δ) ∩ Set.Ioi 0, f t = 0) (m : ℕ) :
    (fun n : ℕ ↦ semiExpPW β n f x) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(m : ℝ)) := by
  have hf_mem := hf
  rw [mem_expGrowthSubmodule] at hf_mem
  rcases hf_mem with ⟨_, C, hC, hf_bd⟩
  have hexp_lim := tendsto_semiExpPW_expFn β (2 * A) hx
  have hexp_bigO := hexp_lim.isBigO_one ℝ
  obtain ⟨C₁, hC₁_nn, hC₁_ev⟩ := hexp_bigO.exists_nonneg
  have hpsi_bigO := semiExpPW_psi_pow_two_mul_isBigO β x (2 * m)
  obtain ⟨C₂, hC₂_nn, hC₂_ev⟩ := hpsi_bigO.exists_nonneg
  have hC₁_ev' := Asymptotics.isBigOWith_iff.mp hC₁_ev
  have hC₂_ev' := Asymptotics.isBigOWith_iff.mp hC₂_ev
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (2 * |A| * x) 0)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * δ ^ (-(2 * m : ℤ)) * Real.sqrt (C₁ + 1) * Real.sqrt (C₂ + 1), ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 1), hC₁_ev', hC₂_ev'] with n hn h1 h2
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2Ax_abs : 2 * |A| * x < (n : ℝ) := by
    have hlt : max (2 * |A| * x) 0 < (N₀ : ℝ) := hN₀
    have hle : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 1) hn
    exact (le_max_left _ _).trans_lt (hlt.trans_le hle)
  have hAx : A * x < (n : ℝ) := by
    have : A * x ≤ 2 * |A| * x := by nlinarith [le_abs_self A, abs_nonneg A]
    linarith
  have h2Ax : 2 * A * x < (n : ℝ) := by
    have : 2 * A * x ≤ 2 * |A| * x := by nlinarith [le_abs_self A]
    linarith
  have hker_int_f := integrableOn_semiExpKernel_mul β hn1 hx hf hAx
  have hg_loc : LocallyIntegrableOn (fun t : ℝ ↦ (expFn A t) ^ 2) (Set.Ici 0) := by
    have hcont : Continuous (fun t : ℝ ↦ (expFn A t) ^ 2) := by
      rw [expFn_def]
      fun_prop
    exact hcont.continuousOn.locallyIntegrableOn measurableSet_Ici
  have hh_loc : LocallyIntegrableOn (fun t : ℝ ↦ (psi x t ^ (2 * m)) ^ 2) (Set.Ici 0) := by
    have hcont : Continuous (fun t : ℝ ↦ (psi x t ^ (2 * m)) ^ 2) := by
      rw [psi_def]
      fun_prop
    exact hcont.continuousOn.locallyIntegrableOn measurableSet_Ici
  set ε : ℝ := (n : ℝ) / (4 * x)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have h2εx : 2 * ε * x < (n : ℝ) := by
    have : 2 * ε * x = (n : ℝ) / 2 := by dsimp [ε]; field_simp [hx.ne']; ring
    linarith
  have hpsi_mem := psi_pow_mem_expGrowthSubmodule x (2 * m) hε_pos
  rw [mem_expGrowthSubmodule] at hpsi_mem
  rcases hpsi_mem with ⟨_, Cψ, hCψ, hpsi_bd⟩
  have hprod_mem : (fun t : ℝ ↦ expFn A t * psi x t ^ (2 * m)) ∈ expGrowthSubmodule (A + ε) := by
    rw [mem_expGrowthSubmodule]
    have hcont : Continuous (fun t : ℝ ↦ expFn A t * psi x t ^ (2 * m)) := by
      rw [expFn_def, psi_def]
      fun_prop
    refine ⟨hcont.continuousOn.locallyIntegrableOn measurableSet_Ici, Cψ, hCψ, fun t ht ↦ ?_⟩
    rw [abs_mul, expFn_apply, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (A * t) * |psi x t ^ (2 * m)|
        ≤ Real.exp (A * t) * (Cψ * Real.exp (ε * t)) :=
          mul_le_mul_of_nonneg_left (hpsi_bd t ht) (Real.exp_pos _).le
      _ = Cψ * Real.exp ((A + ε) * t) := by
          rw [← mul_left_comm, ← Real.exp_add]; ring_nf
  have hAεx : (A + ε) * x < (n : ℝ) := by
    have : ε * x = (n : ℝ) / 4 := by dsimp [ε]; field_simp [hx.ne']
    have : A * x ≤ (n : ℝ) / 2 := by
      have : A * x ≤ |A| * x := mul_le_mul_of_nonneg_right (le_abs_self A) hx.le
      linarith
    linarith
  have hdom_int := (integrableOn_semiExpKernel_mul β hn1 hx hprod_mem hAεx).const_mul
    (C * δ ^ (-(2 * m : ℤ)))
  have hint_bound :
      ‖∫ t in Set.Ioi (0 : ℝ), semiExpKernel β n x t * f t‖ ≤
        C * δ ^ (-(2 * m : ℤ)) *
          semiExpPW β n (fun t ↦ expFn A t * psi x t ^ (2 * m)) x := by
    rw [semiExpPW_eq_integral_kernel β hn1 hx hprod_mem hAεx, ← MeasureTheory.integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hker_int_f.norm hdom_int ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := ht.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (semiExpKernel_nonneg hβ n x t)]
    by_cases hnear : t ∈ Set.Ioo (x - δ) (x + δ)
    · rw [hvan t ⟨hnear, ht⟩, abs_zero, mul_zero]
      have hψ_nn : 0 ≤ psi x t ^ (2 * m) := by rw [pow_mul]; positivity
      have hexp_nn : 0 ≤ expFn A t := by rw [expFn_apply]; exact (Real.exp_pos _).le
      exact mul_nonneg (by positivity)
        (mul_nonneg (semiExpKernel_nonneg hβ n x t) (mul_nonneg hexp_nn hψ_nn))
    · have hdist : δ ≤ |t - x| := by
        rw [Set.mem_Ioo, not_and_or] at hnear
        rcases hnear with hle | hge
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hpow_ge : δ ^ (2 * m) ≤ psi x t ^ (2 * m) := by
        rw [psi_apply, show (t - x) ^ (2 * m) = |t - x| ^ (2 * m) by rw [pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ hδ.le hdist (2 * m)
      have h1_le : 1 ≤ δ ^ (-(2 * m : ℤ)) * psi x t ^ (2 * m) := by
        rw [show (-(2 * m : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          inv_mul_eq_div, le_div_iff₀ (pow_pos hδ (2 * m)), one_mul]
        exact hpow_ge
      calc semiExpKernel β n x t * |f t|
          ≤ semiExpKernel β n x t * (C * Real.exp (A * t)) :=
            mul_le_mul_of_nonneg_left (hf_bd t ht0) (semiExpKernel_nonneg hβ n x t)
        _ ≤ semiExpKernel β n x t *
              (C * Real.exp (A * t) * (δ ^ (-(2 * m : ℤ)) * psi x t ^ (2 * m))) := by
            refine mul_le_mul_of_nonneg_left ?_ (semiExpKernel_nonneg hβ n x t)
            exact le_mul_of_one_le_right (by positivity) h1_le
        _ = C * δ ^ (-(2 * m : ℤ)) *
              (semiExpKernel β n x t * (expFn A t * psi x t ^ (2 * m))) := by
            rw [expFn_apply]; ring
  have hcs := sq_semiExpPW_mul_le hβ hn1 hx hg_loc hh_loc
    ⟨1, one_pos, fun t _ ↦ by rw [expFn_apply, abs_of_pos (Real.exp_pos _), one_mul]⟩
    ⟨Cψ, hCψ, hpsi_bd⟩ h2Ax h2εx
  have hexp2 : (fun t : ℝ ↦ (expFn A t) ^ 2) = expFn (2 * A) := by
    ext t
    rw [expFn_apply, expFn_apply, ← Real.exp_nat_mul]
    ring_nf
  have hpsi4 : (fun t : ℝ ↦ (psi x t ^ (2 * m)) ^ 2) = fun t ↦ psi x t ^ (2 * (2 * m)) := by
    ext t
    rw [← pow_mul]
    ring_nf
  rw [hexp2, hpsi4] at hcs
  have hnonneg_prod : 0 ≤ semiExpPW β n (fun t ↦ expFn A t * psi x t ^ (2 * m)) x := by
    refine semiExpPW_nonneg hβ hn1 hx.le hprod_mem hAεx fun t _ ↦ ?_
    have hp : 0 ≤ psi x t ^ (2 * m) := by rw [pow_mul]; positivity
    rw [expFn_apply]
    exact mul_nonneg (Real.exp_pos _).le hp
  have hsqrt_prod :
      semiExpPW β n (fun t ↦ expFn A t * psi x t ^ (2 * m)) x ≤
        Real.sqrt (semiExpPW β n (expFn (2 * A)) x) *
          Real.sqrt (semiExpPW β n (fun t ↦ psi x t ^ (2 * (2 * m))) x) := by
    have hnn1 : 0 ≤ semiExpPW β n (expFn (2 * A)) x :=
      semiExpPW_nonneg hβ hn1 hx.le (expFn_mem_expGrowthSubmodule le_rfl) h2Ax
        fun t _ ↦ by rw [expFn_apply]; exact (Real.exp_pos _).le
    rw [← Real.sqrt_mul hnn1, ← Real.sqrt_sq hnonneg_prod]
    exact Real.sqrt_le_sqrt hcs
  have h1_le : semiExpPW β n (expFn (2 * A)) x ≤ C₁ + 1 := by
    rw [Real.norm_eq_abs, norm_one, mul_one] at h1
    linarith [le_abs_self (semiExpPW β n (expFn (2 * A)) x)]
  have h2_le : semiExpPW β n (fun t ↦ psi x t ^ (2 * (2 * m))) x ≤
      (C₂ + 1) * (n : ℝ) ^ (-(2 * m : ℝ)) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at h2
    have hpos_rpow : 0 < (n : ℝ) ^ (-((2 * m : ℕ) : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    have hle' : semiExpPW β n (fun t ↦ psi x t ^ (2 * (2 * m))) x ≤
        (C₂ + 1) * (n : ℝ) ^ (-((2 * m : ℕ) : ℝ)) := by
      nlinarith [le_abs_self (semiExpPW β n (fun t ↦ psi x t ^ (2 * (2 * m))) x)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle'
  have hsqrt2 : Real.sqrt ((C₂ + 1) * (n : ℝ) ^ (-(2 * m : ℝ))) =
      Real.sqrt (C₂ + 1) * (n : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.sqrt_mul (by positivity),
      show (-(2 * m : ℝ)) = (-(m : ℝ)) * 2 by ring,
      Real.rpow_mul hn_pos.le, Real.rpow_two,
      Real.sqrt_sq (Real.rpow_pos_of_pos hn_pos _).le]
  calc ‖semiExpPW β n f x‖
      = ‖∫ t in Set.Ioi (0 : ℝ), semiExpKernel β n x t * f t‖ := by
        rw [semiExpPW_eq_integral_kernel β hn1 hx hf hAx]
    _ ≤ C * δ ^ (-(2 * m : ℤ)) *
          semiExpPW β n (fun t ↦ expFn A t * psi x t ^ (2 * m)) x := hint_bound
    _ ≤ C * δ ^ (-(2 * m : ℤ)) *
          (Real.sqrt (semiExpPW β n (expFn (2 * A)) x) *
            Real.sqrt (semiExpPW β n (fun t ↦ psi x t ^ (2 * (2 * m))) x)) :=
        mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)
    _ ≤ C * δ ^ (-(2 * m : ℤ)) *
          (Real.sqrt (C₁ + 1) * Real.sqrt ((C₂ + 1) * (n : ℝ) ^ (-(2 * m : ℝ)))) := by
        gcongr
    _ = C * δ ^ (-(2 * m : ℤ)) * Real.sqrt (C₁ + 1) * Real.sqrt (C₂ + 1) *
          ‖(n : ℝ) ^ (-(m : ℝ))‖ := by
        rw [hsqrt2, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
        ring

end ExponentialAndLocalization

section MainTheorem

private lemma rpow_neg_gt_isLittleO {k q : ℕ} (hk : q < k) :
    (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hpos : 0 < k - q := by omega
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (k - q))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by omega : k - q ≠ 0)).comp tendsto_natCast_atTop_atTop)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [one_div, Real.rpow_neg hn_pos.le, Real.rpow_natCast, div_inv_eq_mul]
    have hpow : (n : ℝ) ^ k = (n : ℝ) ^ q * (n : ℝ) ^ (k - q) := by
      rw [← pow_add, Nat.add_sub_of_le hk.le]
    rw [hpow, mul_inv]
    field_simp [(pow_pos hn_pos q).ne']
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn_pos : (0 : ℝ) < n := by positivity
    exact absurd h0 (Real.rpow_pos_of_pos hn_pos _).ne'

private lemma sum_taylor_central_moments_split (β : ℝ) {n q : ℕ} (hn : 1 ≤ n)
    (f : ℝ → ℝ) (x : ℝ) :
    (∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x / (s.factorial : ℝ)) *
          semiExpPW β n (fun t ↦ (t - x) ^ s) x) =
      f x + (∑ k ∈ Finset.Icc 1 q, (1 / (n : ℝ) ^ k) * coeffC β k f x) +
        ∑ k ∈ Finset.Icc (q + 1) (2 * q),
          (1 / (n : ℝ) ^ k) *
            ∑ s ∈ Finset.Icc k (2 * q),
              (iteratedDeriv s f x / (s.factorial : ℝ)) * x ^ s *
                ∑ j ∈ Finset.range (k + 1),
                  (coeffA k s j : ℝ) * ((β * x) ^ j / (j.factorial : ℝ)) := by
  have h0 : (iteratedDeriv 0 f x / ((0 : ℕ).factorial : ℝ)) *
      semiExpPW β n (fun t ↦ (t - x) ^ 0) x = f x := by
    have hp0 : (fun t : ℝ ↦ (t - x) ^ 0) = fun t ↦ psi x t ^ 0 := by ext t; simp
    rw [hp0, semiExpPW_psi_pow_zero β hn x]
    simp
  have hrange : Finset.range (2 * q + 1) = insert 0 (Finset.Icc 1 (2 * q)) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), h0, add_assoc]
  congr 1
  have hterm : ∀ s ∈ Finset.Icc 1 (2 * q),
      (iteratedDeriv s f x / (s.factorial : ℝ)) *
          semiExpPW β n (fun t ↦ (t - x) ^ s) x =
        ∑ k ∈ Finset.Icc 1 (2 * q),
          (1 / (n : ℝ) ^ k) *
            ((iteratedDeriv s f x / (s.factorial : ℝ)) * x ^ s *
              ∑ j ∈ Finset.range (k + 1),
                (coeffA k s j : ℝ) * ((β * x) ^ j / (j.factorial : ℝ))) := by
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2q⟩
    have hpsi_eq : (fun t : ℝ ↦ (t - x) ^ s) = fun t ↦ psi x t ^ s := by ext t; simp
    rw [hpsi_eq, semiExpPW_psi_pow β hn hs1 x, mul_left_comm, Finset.mul_sum]
    have hsub : Finset.Icc ((s + 1) / 2) s ⊆ Finset.Icc 1 (2 * q) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hexpand :
        (∑ x_1 ∈ Finset.Icc ((s + 1) / 2) s,
          (iteratedDeriv s f x / (s.factorial : ℝ)) *
            ((1 / (n : ℝ) ^ x_1) *
              ∑ j ∈ Finset.range (x_1 + 1),
                ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA x_1 s j : ℝ))) =
        ∑ k ∈ Finset.Icc 1 (2 * q),
          (iteratedDeriv s f x / (s.factorial : ℝ)) *
            ((1 / (n : ℝ) ^ k) *
              ∑ j ∈ Finset.range (k + 1),
                ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)) := by
      refine Finset.sum_subset hsub fun k hk2q hknot ↦ ?_
      rw [Finset.mem_Icc] at hk2q hknot
      have hout : s < k ∨ 2 * k < s := by omega
      have hsum0 : (∑ j ∈ Finset.range (k + 1),
          ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rcases hout with hlt | hgt
          · rw [show (coeffA k s j : ℝ) = 0 from mod_cast coeffA_eq_zero_of_lt hlt j, mul_zero]
          · rw [show (coeffA k s j : ℝ) = 0 from mod_cast coeffA_eq_zero_of_two_mul_lt hgt j,
              mul_zero]
      rw [hsum0, mul_zero, mul_zero]
    rw [hexpand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : (∑ j ∈ Finset.range (k + 1),
        ((β * x) ^ j / (j.factorial : ℝ)) * (coeffA k s j : ℝ)) =
        ∑ j ∈ Finset.range (k + 1),
          (coeffA k s j : ℝ) * ((β * x) ^ j / (j.factorial : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hpart : Finset.Icc 1 (2 * q) = Finset.Icc 1 q ∪ Finset.Icc (q + 1) (2 * q) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) (2 * q)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    rcases Finset.mem_Icc.mp ha with ⟨_, ha2⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩
    omega
  nth_rw 1 [hpart]
  rw [Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkq⟩
    rw [← Finset.mul_sum, coeffC_def]
    congr 1
    have hsub_s : Finset.Icc k (2 * k) ⊆ Finset.Icc 1 (2 * q) := by
      intro s hs
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    symm
    refine Finset.sum_subset hsub_s fun s hs2q hsnot ↦ ?_
    rw [Finset.mem_Icc] at hs2q hsnot
    have hout : s < k ∨ 2 * k < s := by omega
    have hsum0 : (∑ j ∈ Finset.range (k + 1),
        (coeffA k s j : ℝ) * ((β * x) ^ j / (j.factorial : ℝ))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rcases hout with hlt | hgt
        · rw [show (coeffA k s j : ℝ) = 0 from mod_cast coeffA_eq_zero_of_lt hlt j, zero_mul]
        · rw [show (coeffA k s j : ℝ) = 0 from mod_cast coeffA_eq_zero_of_two_mul_lt hgt j,
            zero_mul]
    rw [hsum0, mul_zero]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2q⟩
    rw [← Finset.mul_sum]
    congr 1
    have hsub_s : Finset.Icc k (2 * q) ⊆ Finset.Icc 1 (2 * q) := by
      intro s hs
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, hs2⟩
    symm
    refine Finset.sum_subset hsub_s fun s hs2q hsnot ↦ ?_
    rw [Finset.mem_Icc] at hs2q hsnot
    have hlt : s < k := by omega
    have hsum0 : (∑ j ∈ Finset.range (k + 1),
        (coeffA k s j : ℝ) * ((β * x) ^ j / (j.factorial : ℝ))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [show (coeffA k s j : ℝ) = 0 from mod_cast coeffA_eq_zero_of_lt hlt j, zero_mul]
    rw [hsum0, mul_zero]

private lemma semiExpPW_taylor_expansion_core {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx : 0 < x)
    {q : ℕ} {f : ℝ → ℝ} (hf : f ∈ expGrowthSpace)
    (hf_diff : 1 ≤ q → Calculus.HasIteratedDerivAt (2 * q) f x)
    (hf_cont : q = 0 → ContinuousAt f x) :
    (fun n : ℕ ↦ semiExpPW β n f x -
      ∑ s ∈ Finset.range (2 * q + 1),
        (iteratedDeriv s f x / (s.factorial : ℝ)) *
          semiExpPW β n (fun t ↦ (t - x) ^ s) x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
  rw [mem_expGrowthSpace] at hf
  rcases hf with ⟨A, hA, hfA⟩
  have hf_cont_x : ContinuousAt f x := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact hf_cont rfl
    · exact (hf_diff hq).continuousAt (by omega)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf_cont_x.eventually (Metric.ball_mem_nhds (f x) one_pos))
  set δ : ℝ := min δ₁ (x / 2)
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  set U : Set ℝ := Set.Ioo (x - δ) (x + δ) ∩ Set.Ioi 0
  have hU_meas : MeasurableSet U := (measurableSet_Ioo).inter measurableSet_Ioi
  have hU_nhds : U ∈ 𝓝 x := by
    refine Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      (isOpen_Ioi.mem_nhds hx)
  let fTilde : ℝ → ℝ := U.indicator f
  have hfTilde_eq_nhds : f =ᶠ[𝓝 x] fTilde := by
    filter_upwards [hU_nhds] with t ht
    exact (Set.indicator_of_mem ht f).symm
  have hfTilde_bd : ∀ t : ℝ, |fTilde t| ≤ |f x| + 1 := by
    intro t
    dsimp only [fTilde]
    by_cases ht : t ∈ U
    · rw [Set.indicator_of_mem ht]
      have hd : dist t x < δ₁ := by
        rw [Real.dist_eq]
        have h1 := ht.1
        rw [Set.mem_Ioo] at h1
        have hδ_le : δ ≤ δ₁ := min_le_left _ _
        rw [abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hb := Metric.mem_ball.mp (hball hd)
      rw [Real.dist_eq] at hb
      linarith [abs_sub_abs_le_abs_sub (f t) (f x), (abs_lt.mp hb).2]
    · rw [Set.indicator_of_notMem ht, abs_zero]
      positivity
  have hfTilde_mem : fTilde ∈ expGrowthSubmodule A := by
    have hfA' := hfA
    rw [mem_expGrowthSubmodule] at hfA' ⊢
    rcases hfA' with ⟨hf_loc, C, hC, hf_exp⟩
    have hloc_ind : LocallyIntegrableOn fTilde (Set.Ici 0) := by
      rw [MeasureTheory.locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed] at hf_loc ⊢
      intro K hK_sub hK_comp
      exact (hf_loc K hK_sub hK_comp).indicator hU_meas
    refine ⟨hloc_ind, C, hC, fun t ht ↦ ?_⟩
    dsimp only [fTilde]
    by_cases htU : t ∈ U
    · rw [Set.indicator_of_mem htU]
      exact hf_exp t ht
    · rw [Set.indicator_of_notMem htU, abs_zero]
      positivity
  have hrem_mem : f - fTilde ∈ expGrowthSubmodule A :=
    (expGrowthSubmodule A).sub_mem hfA hfTilde_mem
  have hrem_van : ∀ t ∈ U, (f - fTilde) t = 0 := by
    intro t ht
    simp [fTilde, Set.indicator_of_mem ht]
  -- Apply Sikkema's theorem to fTilde on D = expGrowthSubmodule A and I = Ici 0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (A * x)
  have hL_add : ∀ᶠ n in atTop, ∀ g ∈ expGrowthSubmodule A, ∀ h ∈ expGrowthSubmodule A,
      semiExpPW β n (g + h) x = semiExpPW β n g x + semiExpPW β n h x := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn g hg h hh
    have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    have hAx : A * x < (n : ℝ) :=
      hN₀.trans_le (by exact_mod_cast le_trans (le_max_left N₀ 1) hn)
    exact semiExpPW_add β hn1 hx.le hg hh hAx
  have hL_smul : ∀ᶠ n in atTop, ∀ (c : ℝ) g, g ∈ expGrowthSubmodule A →
      semiExpPW β n (c • g) x = c * semiExpPW β n g x := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn c g hg
    have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    have hAx : A * x < (n : ℝ) :=
      hN₀.trans_le (by exact_mod_cast le_trans (le_max_left N₀ 1) hn)
    exact semiExpPW_smul β hn1 c hx.le hg hAx
  have hL_pos : ∀ᶠ n in atTop, ∀ g ∈ expGrowthSubmodule A,
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g t) → 0 ≤ semiExpPW β n g x := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn g hg hnn
    have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    have hAx : A * x < (n : ℝ) :=
      hN₀.trans_le (by exact_mod_cast le_trans (le_max_left N₀ 1) hn)
    exact semiExpPW_nonneg hβ hn1 hx.le hg hAx hnn
  have hmono : ∀ s ≤ 2 * q + 2, (fun t : ℝ ↦ (t - x) ^ s) ∈ expGrowthSubmodule A := by
    intro s _
    have heq : (fun t : ℝ ↦ (t - x) ^ s) = fun t ↦ psi x t ^ s := by ext t; simp
    rw [heq]
    exact psi_pow_mem_expGrowthSubmodule x s hA
  have hfTilde_diff : 1 ≤ q → Calculus.HasIteratedDerivAt (2 * q) fTilde x :=
    fun hq ↦ (hf_diff hq).congr_of_eventuallyEq hfTilde_eq_nhds
  have hfTilde_cont : q = 0 → ContinuousAt fTilde x :=
    fun hq0 ↦ (hf_cont hq0).congr hfTilde_eq_nhds
  have hmom1 : (fun n : ℕ ↦ semiExpPW β n (fun t ↦ (t - x) ^ (2 * q)) x) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
    have heq : (fun t : ℝ ↦ (t - x) ^ (2 * q)) = fun t ↦ psi x t ^ (2 * q) := by ext t; simp
    rw [heq]
    exact semiExpPW_psi_pow_two_mul_isBigO β x q
  have hmom2 : (fun n : ℕ ↦ semiExpPW β n (fun t ↦ (t - x) ^ (2 * q + 2)) x) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ)) := by
    have heq : (fun t : ℝ ↦ (t - x) ^ (2 * q + 2)) = fun t ↦ psi x t ^ (2 * q + 2) := by
      ext t; simp
    rw [heq]
    exact semiExpPW_psi_pow_two_mul_add_two_isBigO β x q
  have hsik := Approximation.sikkema_asymptotic_expansion_of_isBigO
    (I := Set.Ici (0 : ℝ)) (D := expGrowthSubmodule A)
    (L := fun n g ↦ semiExpPW β n g x)
    hL_add hL_smul hL_pos hmono hfTilde_mem
    ⟨|f x| + 1, by positivity, fun t _ ↦ by
      have hp : 0 ≤ (t - x) ^ (2 * q) := by rw [pow_mul]; positivity
      nlinarith [hfTilde_bd t, abs_nonneg (f x)]⟩
    hfTilde_diff hfTilde_cont hmom1 hmom2
  -- Localization on f - fTilde with m = q + 1
  have hloc_bigO := semiExpPW_localization hβ hx hδ hrem_mem hrem_van (q + 1)
  have hloc_lo : (fun n : ℕ ↦ semiExpPW β n (f - fTilde) x) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
    have hstep : (fun n : ℕ ↦ (n : ℝ) ^ (-((q + 1 : ℕ) : ℝ))) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
      have h1 := rpow_neg_gt_isLittleO (q := q) (k := q + 1) (by omega)
      refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [one_div, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    exact hloc_bigO.trans_isLittleO hstep
  have hderiv_eq : ∀ s : ℕ, iteratedDeriv s fTilde x = iteratedDeriv s f x := fun s ↦
    (hfTilde_eq_nhds.symm.iteratedDeriv s).self_of_nhds
  have hcomb := hsik.add hloc_lo
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hAx : A * x < (n : ℝ) :=
    hN₀.trans_le (by exact_mod_cast le_trans (le_max_left N₀ 1) hn)
  rw [semiExpPW_sub β hn1 hx.le hfA hfTilde_mem hAx]
  simp_rw [hderiv_eq]
  ring

/-- **Main Theorem: Complete asymptotic expansion for $P_n^\beta$**:
let $\beta \ge 0$, $q \ge 1$, and $x > 0$. For every $f \in E[0, \infty)$ admitting the
pointwise $(2q)$-th derivative $f^{(2q)}(x)$,
$$(P_n^\beta f)(x) = f(x) + \sum_{k=1}^q \frac{1}{n^k} c_k^\beta(f, x) + o(n^{-q})
  \qquad (n \to \infty).$$ -/
theorem semiExpPW_asymptotic_expansion {β : ℝ} (hβ : 0 ≤ β) {q : ℕ} (hq : 1 ≤ q)
    {x : ℝ} (hx : 0 < x) {f : ℝ → ℝ} (hf : f ∈ expGrowthSpace)
    (hf_diff : Calculus.HasIteratedDerivAt (2 * q) f x) :
    (fun n : ℕ ↦ semiExpPW β n f x -
      (f x + ∑ k ∈ Finset.Icc 1 q, (1 / (n : ℝ) ^ k) * coeffC β k f x)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
  have hcore := semiExpPW_taylor_expansion_core hβ hx hf (fun _ ↦ hf_diff)
    (fun h0 ↦ absurd h0 (by omega))
  let tailTerm (k : ℕ) : ℝ :=
    ∑ s ∈ Finset.Icc k (2 * q),
      (iteratedDeriv s f x / (s.factorial : ℝ)) * x ^ s *
        ∑ j ∈ Finset.range (k + 1), (coeffA k s j : ℝ) * ((β * x) ^ j / (j.factorial : ℝ))
  have htail : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (q + 1) (2 * q),
      (1 / (n : ℝ) ^ k) * tailTerm k) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
    have h1 := Asymptotics.IsLittleO.sum
      (A := fun (k n : ℕ) ↦ (1 / (n : ℝ) ^ k) * tailTerm k)
      (s := Finset.Icc (q + 1) (2 * q)) fun k hk ↦ by
        have hqk : q < k := by
          have := (Finset.mem_Icc.mp hk).1
          omega
        exact (rpow_neg_gt_isLittleO hqk).const_mul_left (tailTerm k) |>.congr'
          (Eventually.of_forall fun _ ↦ mul_comm _ _) (Eventually.of_forall fun _ ↦ rfl)
    exact h1.congr' (Eventually.of_forall fun n ↦ Finset.sum_apply n _ _)
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum := hcore.add htail
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sum_taylor_central_moments_split β hn f x]
  dsimp [tailTerm]
  ring

/-- Order-$0$ convergence of $(P_n^\beta f)(x) \to f(x)$ for $f \in E[0, \infty)$ continuous at
$x > 0$ ($\beta \ge 0$). -/
theorem semiExpPW_asymptotic_expansion_zero {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx : 0 < x)
    {f : ℝ → ℝ} (hf : f ∈ expGrowthSpace) (hf_cont : ContinuousAt f x) :
    Tendsto (fun n : ℕ ↦ semiExpPW β n f x) atTop (𝓝 (f x)) := by
  have hcore := semiExpPW_taylor_expansion_core (q := 0) hβ hx hf (fun h ↦ by omega)
    (fun _ ↦ hf_cont)
  have hlo : (fun n : ℕ ↦ semiExpPW β n f x - f x) =o[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine hcore.congr' ?_ (Eventually.of_forall fun n ↦ by simp)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Finset.sum_range_one]
    have hp0 : (fun t : ℝ ↦ (t - x) ^ 0) = fun t ↦ psi x t ^ 0 := by ext t; simp
    rw [hp0, semiExpPW_psi_pow_zero β hn x]
    simp
  have ht0 : Tendsto (fun n : ℕ ↦ semiExpPW β n f x - f x) atTop (𝓝 0) := by
    simpa [Asymptotics.isLittleO_one_iff] using hlo
  simpa using ht0.add_const (f x)

/-- **Voronovskaja-type formula** for the semi-exponential Post--Widder operators:
for $\beta \ge 0$, $x > 0$, and $f \in E[0, \infty)$ admitting $f''(x)$,
$$\lim_{n \to \infty} n\bigl((P_n^\beta f)(x) - f(x)\bigr) =
  \beta x^2 f'(x) + \frac{1}{2} x^2 f''(x).$$ -/
theorem semiExpPW_voronovskaja {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx : 0 < x)
    {f : ℝ → ℝ} (hf : f ∈ expGrowthSpace) (hf_diff : Calculus.HasIteratedDerivAt 2 f x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (semiExpPW β n f x - f x)) atTop
      (𝓝 (β * x ^ 2 * deriv f x + (1 / 2 : ℝ) * x ^ 2 * iteratedDeriv 2 f x)) := by
  have hexp := semiExpPW_asymptotic_expansion hβ le_rfl hx hf hf_diff
  have hlo : (fun n : ℕ ↦ semiExpPW β n f x -
      (f x + (1 / (n : ℝ)) * coeffC β 1 f x)) =o[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
    refine hexp.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · dsimp only
      rw [Finset.Icc_self, Finset.sum_singleton, pow_one]
    · simp [Real.rpow_neg_one]
  rw [Asymptotics.isLittleO_iff_tendsto'] at hlo
  · have ht0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (semiExpPW β n f x - f x) - coeffC β 1 f x)
        atTop (𝓝 0) := by
      refine hlo.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [div_inv_eq_mul]
      field_simp [hn_pos.ne']
      ring
    have ht1 := ht0.add_const (coeffC β 1 f x)
    rw [zero_add, coeffC_one] at ht1
    exact ht1.congr' (Eventually.of_forall fun n ↦ by ring)
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn_pos : (0 : ℝ) < n := by positivity
    exact absurd h0 (inv_ne_zero hn_pos.ne')

/-- **Complete asymptotic expansion for the classical Post--Widder operators**:
setting $\beta = 0$, for every $q \ge 1$, $x > 0$, and $f \in E[0, \infty)$ admitting
$f^{(2q)}(x)$,
$$(P_n^0 f)(x) = f(x) + \sum_{k=1}^q \frac{1}{n^k} \sum_{s=k}^{2k} s_2(s, s - k)
  \frac{f^{(s)}(x)}{s!} x^s + o(n^{-q}) \qquad (n \to \infty).$$ -/
theorem postWidder_asymptotic_expansion {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 0 < x)
    {f : ℝ → ℝ} (hf : f ∈ expGrowthSpace)
    (hf_diff : Calculus.HasIteratedDerivAt (2 * q) f x) :
    (fun n : ℕ ↦ semiExpPW 0 n f x -
      (f x + ∑ k ∈ Finset.Icc 1 q, (1 / (n : ℝ) ^ k) *
        ∑ s ∈ Finset.Icc k (2 * k),
          (Nat.stirlingFirstAssoc2 s (s - k) : ℝ) *
            (iteratedDeriv s f x / (s.factorial : ℝ)) * x ^ s)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ)) := by
  have hexp := semiExpPW_asymptotic_expansion (β := 0) le_rfl hq hx hf hf_diff
  refine hexp.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [coeffC_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
  have hj0 : (∑ j ∈ Finset.range (k + 1),
      (coeffA k s j : ℝ) * (((0 : ℝ) * x) ^ j / (j.factorial : ℝ))) =
      (Nat.stirlingFirstAssoc2 s (s - k) : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp [coeffA_zero_right hs1 hs2]
    · intro j _ hj
      simp [zero_pow hj]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
  rw [hj0]
  ring

end MainTheorem

section WitnessesAndErrata

/-- Joint non-vacuity witness on intended-domain objects: for $\beta = 1$, $x = 1$, and every
$q \ge 1$, the non-polynomial smooth exponential-growth function $f(t) = e^t + \sin t$ belongs
to $E[0, \infty)$ (yet has unbounded polynomial growth on $[0, \infty)$), satisfies
`HasIteratedDerivAt (2 * q) f 1`, and jointly inhabits all hypotheses of
`semiExpPW_asymptotic_expansion` and `semiExpPW_voronovskaja` with strictly positive leading
coefficient $c_1^1(f, 1) > 0$. -/
theorem exists_semiExpPW_expansion_witness (q : ℕ) (hq : 1 ≤ q) :
    ∃ f : ℝ → ℝ,
      f ∈ expGrowthSpace ∧
      (∀ M : ℝ, ∃ t ≥ 0, M < f t) ∧
      Calculus.HasIteratedDerivAt (2 * q) f 1 ∧
      0 < coeffC 1 1 f 1 ∧
      ((fun n : ℕ ↦ semiExpPW 1 n f 1 -
        (f 1 + ∑ k ∈ Finset.Icc 1 q, (1 / (n : ℝ) ^ k) * coeffC 1 k f 1)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(q : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (semiExpPW 1 n f 1 - f 1)) atTop
        (𝓝 (coeffC 1 1 f 1)) := by
  let f : ℝ → ℝ := fun t ↦ expFn 1 t + Real.sin t
  have hsin_mem : Real.sin ∈ expGrowthSubmodule 1 := by
    rw [mem_expGrowthSubmodule]
    refine ⟨Real.continuous_sin.continuousOn.locallyIntegrableOn measurableSet_Ici,
      1, one_pos, fun t ht ↦ ?_⟩
    calc |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
      _ = 1 * 1 := by ring
      _ ≤ 1 * Real.exp (1 * t) := by
        gcongr
        exact Real.one_le_exp (by positivity)
  have hf_sub : f ∈ expGrowthSubmodule 1 :=
    (expGrowthSubmodule 1).add_mem (expFn_mem_expGrowthSubmodule le_rfl) hsin_mem
  have hf_space : f ∈ expGrowthSpace := expGrowthSubmodule_le_expGrowthSpace one_pos hf_sub
  have hf_unbd : ∀ M : ℝ, ∃ t ≥ 0, M < f t := by
    intro M
    refine ⟨max (|M| + 2) 0, le_max_right _ _, ?_⟩
    set t₀ := max (|M| + 2) 0
    have ht₀ : |M| + 2 ≤ t₀ := le_max_left _ _
    have hexp : t₀ + 1 ≤ Real.exp (1 * t₀) := by
      simpa only [one_mul] using Real.add_one_le_exp t₀
    have hsin : -1 ≤ Real.sin t₀ := Real.neg_one_le_sin t₀
    have hM_le : M ≤ |M| := le_abs_self M
    dsimp [f]
    rw [expFn_apply]
    linarith
  have hf_smooth : ContDiff ℝ (2 * q : ℕ) f := by
    have hexp_cd : ContDiff ℝ (2 * q : ℕ) (expFn 1) := by
      rw [expFn_def]
      exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact hexp_cd.add Real.contDiff_sin
  have hf_diff : Calculus.HasIteratedDerivAt (2 * q) f 1 :=
    Calculus.contDiffAt_hasIteratedDerivAt hf_smooth.contDiffAt
  have hf_diff2 : Calculus.HasIteratedDerivAt 2 f 1 :=
    hf_diff.of_le (by omega)
  have hc1_pos : 0 < coeffC 1 1 f 1 := by
    rw [coeffC_one]
    have hd1 : HasDerivAt f (Real.exp 1 + Real.cos 1) 1 := by
      have he1 : HasDerivAt (expFn 1) (Real.exp 1) 1 := by
        rw [expFn_def]
        simpa only [one_mul] using Real.hasDerivAt_exp 1
      exact he1.add (Real.hasDerivAt_sin 1)
    have hderiv_fn : deriv f = fun t ↦ Real.exp t + Real.cos t := by
      ext t
      have he : HasDerivAt (expFn 1) (Real.exp t) t := by
        rw [expFn_def]
        simpa only [one_mul] using Real.hasDerivAt_exp t
      exact (he.add (Real.hasDerivAt_sin t)).deriv
    have hd2 : iteratedDeriv 2 f 1 = Real.exp 1 - Real.sin 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_fn]
      exact ((Real.hasDerivAt_exp 1).add (Real.hasDerivAt_cos 1)).deriv
    rw [hd1.deriv, hd2]
    have he_gt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hcos : -1 ≤ Real.cos 1 := Real.neg_one_le_cos 1
    have hsin : Real.sin 1 ≤ 1 := Real.sin_le_one 1
    linarith
  refine ⟨f, hf_space, hf_unbd, hf_diff, hc1_pos,
    semiExpPW_asymptotic_expansion (β := 1) zero_le_one hq one_pos hf_space hf_diff, ?_⟩
  rw [coeffC_one]
  exact semiExpPW_voronovskaja (β := 1) zero_le_one one_pos hf_space hf_diff2

/-- Evaluation of the signed and unsigned bivariate generating functions of $s_2(i, j)$ at
$(t, u) = (1/2, 1)$ inside $|t| < 1$: the unsigned series converges to
$e^{-1/2}(1 - 1/2)^{-1} = 2 e^{-1/2} > 1$, whereas $e^{-tu}(1 + t)^u$ evaluates to
$\frac{3}{2} e^{-1/2} < 1$ (the sum of the alternating series with sign $(-1)^{i+j}$). -/
theorem associatedStirling_gf_discrepancy_at_half :
    |(1 / 2 : ℝ)| < 1 ∧
      HasSum (fun p : ℕ × ℕ ↦
        (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 /
          (p.1.factorial : ℝ) * (1 : ℝ) ^ p.2)
        (Real.exp (-(1 / 2 : ℝ) * 1) * (1 - (1 / 2 : ℝ)) ^ (-(1 : ℝ))) ∧
      HasSum (fun p : ℕ × ℕ ↦
        (-1 : ℝ) ^ (p.1 + p.2) * (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 /
          (p.1.factorial : ℝ) * (1 : ℝ) ^ p.2)
        (Real.exp (-(1 / 2 : ℝ) * 1) * (1 + (1 / 2 : ℝ)) ^ (1 : ℝ)) ∧
      ∑' p : ℕ × ℕ,
        (Nat.stirlingFirstAssoc2 p.1 p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 /
          (p.1.factorial : ℝ) * (1 : ℝ) ^ p.2 ≠
        Real.exp (-(1 / 2 : ℝ) * 1) * (1 + (1 / 2 : ℝ)) ^ (1 : ℝ) := by
  have ht : |(1 / 2 : ℝ)| < 1 := by norm_num
  have h_unsigned := Real.hasSum_stirlingFirstAssoc2_double 1 ht
  have h_signed := Real.hasSum_signedStirlingFirstAssoc2_double 1 ht
  refine ⟨ht, h_unsigned, h_signed, ?_⟩
  rw [h_unsigned.tsum_eq]
  have hlt1 : Real.exp (-(1 / 2 : ℝ) * 1) * (1 + (1 / 2 : ℝ)) ^ (1 : ℝ) < 1 := by
    rw [Real.rpow_one]
    have hexp : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hmul : Real.exp (-(1 / 2 : ℝ) * 1) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * 1)]
  have hgt1 : 1 < Real.exp (-(1 / 2 : ℝ) * 1) * (1 - (1 / 2 : ℝ)) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    have hexp : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
    norm_num at hexp ⊢
    linarith
  linarith

/-- Sharpness of `ContinuousAt f x` for order-$0$ convergence
(`semiExpPW_asymptotic_expansion_zero`): the indicator function $\mathbf{1}_{\{1\}}$ belongs to
$E[0, \infty)$ and satisfies `HasIteratedDerivAt 0 f 1`, yet $(P_n^0 \mathbf{1}_{\{1\}})(1) = 0$
for all $n \ge 1$ while $f(1) = 1$. -/
theorem exists_discontinuous_point_counterexample_q_zero :
    ∃ f : ℝ → ℝ,
      f ∈ expGrowthSpace ∧
      Calculus.HasIteratedDerivAt 0 f 1 ∧
      ¬ Tendsto (fun n : ℕ ↦ semiExpPW 0 n f 1) atTop (𝓝 (f 1)) := by
  let f : ℝ → ℝ := Set.indicator {1} (fun _ ↦ (1 : ℝ))
  have hf_ae : f =ᵐ[volume] (0 : ℝ → ℝ) := by
    have hnull : volume ({1} : Set ℝ) = 0 := Real.volume_singleton
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    by_contra hnot
    exact ht (Set.indicator_of_notMem hnot _)
  have hf_loc : LocallyIntegrableOn f (Set.Ici 0) :=
    (locallyIntegrableOn_zero : LocallyIntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0)).congr
      (ae_restrict_of_ae hf_ae.symm)
  have hf_sub : f ∈ expGrowthSubmodule 1 := by
    rw [mem_expGrowthSubmodule]
    refine ⟨hf_loc, 1, one_pos, fun t _ ↦ ?_⟩
    dsimp only [f]
    by_cases ht1 : t = 1
    · subst ht1
      rw [Set.indicator_of_mem (Set.mem_singleton 1), abs_one, one_mul]
      exact Real.one_le_exp (by norm_num)
    · rw [Set.indicator_of_notMem (by simpa using ht1), abs_zero, one_mul]
      exact (Real.exp_pos _).le
  refine ⟨f, expGrowthSubmodule_le_expGrowthSpace one_pos hf_sub,
    (Calculus.hasIteratedDerivAt_zero f 1).mpr trivial, ?_⟩
  have hf1 : f 1 = 1 := by simp [f]
  have hzero : ∀ n ≥ 1, semiExpPW 0 n f 1 = 0 := by
    intro n hn
    rw [semiExpPW_eq_of_pos 0 hn]
    have hfun : (fun ν : ℕ ↦ (((0 : ℝ) * 1) ^ ν / ((ν.factorial : ℝ) * Real.Gamma (n + ν))) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1 + ν) * Real.exp (-t) * f (1 * t / n)) =
        fun _ ↦ (0 : ℝ) := by
      ext ν
      have hint0 : (∫ t in Set.Ioi (0 : ℝ),
          t ^ (n - 1 + ν) * Real.exp (-t) * f (1 * t / n)) = 0 := by
        refine MeasureTheory.integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
        have hnull : volume ({(n : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
        rw [ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) hnull
        by_contra htn
        have hdiv : 1 * t / (n : ℝ) ≠ 1 := by
          intro heq
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          rw [one_mul, div_eq_one_iff_eq hn_ne] at heq
          exact htn heq
        have hf0 : f (1 * t / (n : ℝ)) = 0 :=
          Set.indicator_of_notMem (by simpa using hdiv) _
        apply ht
        dsimp only [Pi.zero_apply]
        rw [hf0, mul_zero]
      rw [hint0, mul_zero]
    rw [hfun, tsum_zero, mul_zero]
  rw [hf1]
  intro hlim
  have hlim0 : Tendsto (fun n : ℕ ↦ semiExpPW 0 n f 1) atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hzero n hn).symm)
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim
  norm_num at heq

end WitnessesAndErrata

end Papers.arxiv_2509_12270

end
