module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhao, "Proof of Existence of Integers
   Excluding Two Residue Values in a Specific Range", arXiv:2501.15707v1,
   https://arxiv.org/abs/2501.15707v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15707.TelescopingDifference

import TauCeti.NumberTheory.PrimeCounting

/-!
# Counterexamples for Telescoping Differences and Logarithmic Big-$O$ Claims

This module constructs compiling counterexamples for two proof discrepancies in Section 2 of
`main.tex` (`arXiv:2501.15707`):
* **Invalid combination of $O(1 / \ln p)$ relative errors across a difference (lines 284--302)**:
  - `Papers.arxiv_2501_15707.exists_perturbed_real_diff_not_isBigO`: for every integer step $h
    \ge 1$,
    exhibits $f(x) = \widetilde{R}(x)(1 + O(1 / \ln x))$ whose difference $f(x + h) - f(x)$ is not
    $O(x / (\ln x)^2)$;
  - `Papers.arxiv_2501_15707.perturbedTwoResidueProd`,
    `Papers.arxiv_2501_15707.perturbedTwoResidueProd_asymptotic`,
    `Papers.arxiv_2501_15707.not_isBigO_perturbed_delta_on_gap`, and
    `Papers.arxiv_2501_15707.not_perturbed_delta_asymptotic_on_gap`: constructs a perturbed product
    $P^*(x)$ satisfying the exact Theorem 1 asymptotic $C_2 (\ln x)^{-2}(1 + O(1 / \ln x))$ while
    failing Theorem 2's $O(p_k / (\ln p_k)^2)$ and $[1 + O(1 / \ln p_k)]$ conclusions along every
    infinite prime-gap set $\{k \mid p_{k+1} - p_k = h\}$.
* **False Big-$O$ remainder comparisons (lines 388--389)**:
  - `Papers.arxiv_2501_15707.not_log_div_self_isBigO_inv`:
    $\frac{\ln x}{x} \notin O\bigl(\frac{1}{x}\bigr)$;
  - `Papers.arxiv_2501_15707.not_log_add_sq_sub_log_sq_isBigO_inv`:
    $(\ln(x + h))^2 - (\ln x)^2 \notin O(1 / x)$ for every $h \ge 1$, refuting the parenthetical
    premise $(\ln(p + h))^2 = (\ln p)^2 + O(1 / p)$;
  - `Papers.arxiv_2501_15707.not_inv_mul_log_sq_isBigO_inv_mul_log_cube`:
    $\frac{1}{x (\ln x)^2} \notin O\bigl(\frac{1}{x (\ln x)^3}\bigr)$.

## Main declarations

- `Papers.arxiv_2501_15707.exists_perturbed_real_diff_not_isBigO`
- `Papers.arxiv_2501_15707.perturbedTwoResidueProd`,
  `Papers.arxiv_2501_15707.perturbedTwoResidueProd_def`,
  `Papers.arxiv_2501_15707.perturbedTwoResidueProd_apply`,
  `Papers.arxiv_2501_15707.perturbedTwoResidueProd_asymptotic`,
  `Papers.arxiv_2501_15707.not_isBigO_perturbed_delta_on_gap`,
  `Papers.arxiv_2501_15707.not_perturbed_delta_asymptotic_on_gap`
- `Papers.arxiv_2501_15707.not_log_div_self_isBigO_inv`,
  `Papers.arxiv_2501_15707.not_log_add_sq_sub_log_sq_isBigO_inv`,
  `Papers.arxiv_2501_15707.not_inv_mul_log_sq_isBigO_inv_mul_log_cube`

## Source correspondence

`main.tex` (`arXiv:2501.15707`):
- Lines 284--302 (combining $O(1 / \ln p)$ relative errors across $\Delta_k$):
  `Papers.arxiv_2501_15707.exists_perturbed_real_diff_not_isBigO`,
  `Papers.arxiv_2501_15707.perturbedTwoResidueProd`,
  `Papers.arxiv_2501_15707.perturbedTwoResidueProd_asymptotic`,
  `Papers.arxiv_2501_15707.not_isBigO_perturbed_delta_on_gap`,
  `Papers.arxiv_2501_15707.not_perturbed_delta_asymptotic_on_gap`.
- Lines 388--389 (parenthetical expansion $(\ln(p+h))^2 = (\ln p)^2 + O(1/p)$ and Big-$O$
  inclusion $O(1/(p (\ln p)^2)) \subseteq O(1/(p (\ln p)^3))$):
  `Papers.arxiv_2501_15707.not_log_div_self_isBigO_inv`,
  `Papers.arxiv_2501_15707.not_log_add_sq_sub_log_sq_isBigO_inv`,
  `Papers.arxiv_2501_15707.not_inv_mul_log_sq_isBigO_inv_mul_log_cube`.
-/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace Papers.arxiv_2501_15707

/-! ### Counterexamples to Combining `O(1 / ln p)` Relative Errors Across Differences -/

section DifferenceCombinationErrata

private lemma log_le_two_mul_sqrt_local {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

private lemma tendsto_self_div_log_atTop :
    Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 2 ((2 * max b 0) ^ 2), fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_ge : 2 * max b 0 ≤ Real.sqrt x := by
    have hsq_le : (2 * max b 0) ^ 2 ≤ x := (le_max_right _ _).trans hx
    calc 2 * max b 0 = Real.sqrt ((2 * max b 0) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hsq_le
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := log_le_two_mul_sqrt_local hx_pos
  have hb_le_sqrt : b ≤ Real.sqrt x / 2 := by
    have := le_max_left b 0
    linarith
  have hsqrt_div_le : Real.sqrt x / 2 ≤ x / Real.log x := by
    rw [le_div_iff₀ hlog_pos]
    calc (Real.sqrt x / 2) * Real.log x
        ≤ (Real.sqrt x / 2) * (2 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = Real.sqrt x * Real.sqrt x := by ring
      _ = x := Real.mul_self_sqrt hx_pos.le
  exact hb_le_sqrt.trans hsqrt_div_le

private lemma exists_even_floor_div_succ_flip {h : ℕ} (hh : 1 ≤ h) (x : ℝ) :
    (if Even ⌊(x + (h : ℝ)) / (h : ℝ)⌋ then (1 : ℝ) else -1) =
      -(if Even ⌊x / (h : ℝ)⌋ then (1 : ℝ) else -1) := by
  have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hdiv : (x + (h : ℝ)) / (h : ℝ) = x / (h : ℝ) + 1 := by field_simp
  rw [hdiv, Int.floor_add_one]
  by_cases he : Even ⌊x / (h : ℝ)⌋
  · have hno : ¬ Even (⌊x / (h : ℝ)⌋ + 1) := by
      intro h2
      have h1 : Even (1 : ℤ) := (Int.even_add.mp h2).mp he
      exact (by decide : ¬ Even (1 : ℤ)) h1
    rw [ite_eq_left he, ite_eq_right hno]
  · have hyes : Even (⌊x / (h : ℝ)⌋ + 1) := Int.even_add.mpr (iff_of_false he (by decide))
    rw [ite_eq_right he, ite_eq_left hyes]
    ring

/-- **Real-variable obstruction to subtracting $O(1 / \ln x)$ relative errors**: for every integer
$h \ge 1$, there exists $f : \mathbb{R} \to \mathbb{R}$ satisfying the exact relative asymptotic
$f(x) = \widetilde{R}(x)(1 + O(1 / \ln x))$ whose discrete difference $f(x + h) - f(x)$ fails to
satisfy $O(x / (\ln x)^2)$ (and hence cannot equal
$[\widetilde{R}(x + h) - \widetilde{R}(x)](1 + O(1 / \ln x))$). -/
theorem exists_perturbed_real_diff_not_isBigO {h : ℕ} (hh : 1 ≤ h) :
    ∃ f : ℝ → ℝ, ∃ err : ℝ → ℝ,
      (err =O[atTop] fun x : ℝ ↦ 1 / Real.log x) ∧
      (∀ᶠ x : ℝ in atTop, f x = mainApprox 2 x * (1 + err x)) ∧
      ¬ ((fun x : ℝ ↦ f (x + (h : ℝ)) - f x) =O[atTop]
          fun x : ℝ ↦ x / (Real.log x) ^ 2) := by
  let s : ℝ → ℝ := fun x ↦ if Even ⌊x / (h : ℝ)⌋ then 1 else -1
  let err : ℝ → ℝ := fun x ↦ s x / Real.log x
  let f : ℝ → ℝ := fun x ↦ mainApprox 2 x * (1 + err x)
  refine ⟨f, err, ?_, Eventually.of_forall fun _ ↦ rfl, ?_⟩
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hs_abs : |s x| = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    dsimp only [err]
    rw [abs_div, hs_abs, abs_of_pos (one_div_pos.mpr hlog_pos), abs_of_pos hlog_pos, one_div]
  · intro hO
    obtain ⟨C, hC⟩ := hO.bound
    obtain ⟨C_d, _, hC_d⟩ := exists_abs_mainApprox_add_sub_le zero_lt_two
    let K : ℝ := 4 / twoResidueConst *
      (C + twoResidueConst / 2 * (h : ℝ) + C_d * ((h : ℝ) + (h : ℝ) ^ 2))
    have hev_big : ∀ᶠ x : ℝ in atTop, K < x / Real.log x :=
      tendsto_self_div_log_atTop (eventually_gt_atTop K)
    have hev_all : ∀ᶠ x : ℝ in atTop,
        3 ≤ x ∧ K < x / Real.log x ∧
          ‖f (x + (h : ℝ)) - f x‖ ≤ C * ‖x / (Real.log x) ^ 2‖ :=
      (eventually_ge_atTop (3 : ℝ)).and (hev_big.and hC)
    obtain ⟨x, hx3, hx_big, hCx⟩ := hev_all.exists
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog_ge1 : 1 ≤ Real.log x := by
      have he_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (he_le3.trans hx3)
    have hlogxh_pos : 0 < Real.log (x + (h : ℝ)) :=
      Real.log_pos (by linarith [show (0 : ℝ) ≤ (h : ℝ) by positivity])
    have hCx_abs : |f (x + (h : ℝ)) - f x| ≤ C * (x / (Real.log x) ^ 2) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hx_pos.le (sq_nonneg _))] at hCx
      exact hCx
    have hdiff_R :
        |mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x| ≤
          (twoResidueConst / 2 * (h : ℝ) + C_d * ((h : ℝ) + (h : ℝ) ^ 2)) *
            (x / (Real.log x) ^ 2) := by
      have hraw := hC_d x hx3 (h : ℝ) (by positivity)
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      have h23 : (2 : ℝ) + 1 = (3 : ℝ) := by norm_num
      rw [h21, Real.rpow_one, Real.rpow_ofNat, h23, Real.rpow_ofNat, ← twoResidueConst_def]
        at hraw
      have h3 : (Real.log x) ^ (3 : ℝ) = (Real.log x) ^ (3 : ℕ) := Real.rpow_ofNat _ 3
      have hM : twoResidueConst / 2 * ((h : ℝ) * x / (Real.log x) ^ 2) =
          (twoResidueConst / 2 * (h : ℝ)) * (x / (Real.log x) ^ 2) := by ring
      rw [h3, hM] at hraw
      have hrem_le : C_d * ((h : ℝ) + (h : ℝ) ^ 2) * (x / (Real.log x) ^ 3) ≤
          (C_d * ((h : ℝ) + (h : ℝ) ^ 2)) * (x / (Real.log x) ^ 2) := by
        have hr : x / (Real.log x) ^ 3 ≤ x / (Real.log x) ^ 2 := by
          have hpow : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by
            calc (Real.log x) ^ 2 = (Real.log x) ^ 2 * 1 := (mul_one _).symm
              _ ≤ (Real.log x) ^ 2 * Real.log x :=
                  mul_le_mul_of_nonneg_left hlog_ge1 (sq_nonneg _)
              _ = (Real.log x) ^ 3 := by ring
          exact div_le_div_of_nonneg_left hx_pos.le (sq_pos_of_pos hlog_pos) hpow
        have hc_nn : 0 ≤ C_d * ((h : ℝ) + (h : ℝ) ^ 2) := by positivity
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr hc_nn
      have htri := abs_sub_abs_le_abs_sub (mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x)
        ((twoResidueConst / 2 * (h : ℝ)) * (x / (Real.log x) ^ 2))
      have hM_nn : 0 ≤ (twoResidueConst / 2 * (h : ℝ)) * (x / (Real.log x) ^ 2) := by
        positivity [twoResidueConst_pos]
      rw [abs_of_nonneg hM_nn] at htri
      calc |mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x|
          ≤ |mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x -
              (twoResidueConst / 2 * (h : ℝ)) * (x / (Real.log x) ^ 2)| +
              (twoResidueConst / 2 * (h : ℝ)) * (x / (Real.log x) ^ 2) := by linarith [htri]
        _ ≤ C_d * ((h : ℝ) + (h : ℝ) ^ 2) * (x / (Real.log x) ^ (3 : ℕ)) +
              (twoResidueConst / 2 * (h : ℝ)) * (x / (Real.log x) ^ 2) :=
            add_le_add hraw le_rfl
        _ ≤ (C_d * ((h : ℝ) + (h : ℝ) ^ 2)) * (x / (Real.log x) ^ 2) +
              (twoResidueConst / 2 * (h : ℝ)) * (x / (Real.log x) ^ 2) :=
            add_le_add hrem_le le_rfl
        _ = (twoResidueConst / 2 * (h : ℝ) + C_d * ((h : ℝ) + (h : ℝ) ^ 2)) *
              (x / (Real.log x) ^ 2) := by ring
    have hs_flip : s (x + (h : ℝ)) = -s x := exists_even_floor_div_succ_flip hh x
    have hf_split :
        f (x + (h : ℝ)) - f x =
          (mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x) -
            s x * (mainApprox 2 (x + (h : ℝ)) / Real.log (x + (h : ℝ)) +
              mainApprox 2 x / Real.log x) := by
      dsimp only [f, err]
      rw [hs_flip]
      ring
    have hjump_lb :
        mainApprox 2 x / Real.log x ≤
          |s x * (mainApprox 2 (x + (h : ℝ)) / Real.log (x + (h : ℝ)) +
            mainApprox 2 x / Real.log x)| := by
      have hs_abs : |s x| = 1 := by
        dsimp only [s]
        split_ifs <;> norm_num
      have hpos1 : 0 < mainApprox 2 (x + (h : ℝ)) / Real.log (x + (h : ℝ)) :=
        div_pos (mainApprox_pos 2 (by linarith [show (0 : ℝ) ≤ (h : ℝ) by positivity])) hlogxh_pos
      have hpos2 : 0 < mainApprox 2 x / Real.log x :=
        div_pos (mainApprox_pos 2 (by linarith)) hlog_pos
      rw [abs_mul, hs_abs, one_mul, abs_of_pos (add_pos hpos1 hpos2)]
      linarith
    have hrev :
        |s x * (mainApprox 2 (x + (h : ℝ)) / Real.log (x + (h : ℝ)) +
            mainApprox 2 x / Real.log x)| -
          |mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x| ≤ |f (x + (h : ℝ)) - f x| := by
      have h1 := abs_sub_abs_le_abs_sub
        (s x * (mainApprox 2 (x + (h : ℝ)) / Real.log (x + (h : ℝ)) +
          mainApprox 2 x / Real.log x))
        (mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x)
      have heq : s x * (mainApprox 2 (x + (h : ℝ)) / Real.log (x + (h : ℝ)) +
            mainApprox 2 x / Real.log x) -
          (mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x) =
          -(f (x + (h : ℝ)) - f x) := by
        rw [hf_split]
        ring
      rwa [heq, abs_neg] at h1
    have hmain_eq : mainApprox 2 x / Real.log x =
        (twoResidueConst / 4) * (x / Real.log x) * (x / (Real.log x) ^ 2) := by
      rw [mainApprox_two_eq, ← twoResidueConst_def]
      ring
    have hcomb :
        (twoResidueConst / 4) * (x / Real.log x) * (x / (Real.log x) ^ 2) ≤
          (C + twoResidueConst / 2 * (h : ℝ) + C_d * ((h : ℝ) + (h : ℝ) ^ 2)) *
            (x / (Real.log x) ^ 2) := by
      have hadd :
          mainApprox 2 x / Real.log x ≤
            C * (x / (Real.log x) ^ 2) +
              (twoResidueConst / 2 * (h : ℝ) + C_d * ((h : ℝ) + (h : ℝ) ^ 2)) *
                (x / (Real.log x) ^ 2) := by
        linarith
      rw [← hmain_eq]
      simpa only [← add_mul, ← add_assoc] using hadd
    have hxr_pos : 0 < x / (Real.log x) ^ 2 := div_pos hx_pos (sq_pos_of_pos hlog_pos)
    have hle_div := le_of_mul_le_mul_right hcomb hxr_pos
    have hc_pos : 0 < twoResidueConst / 4 := by positivity [twoResidueConst_pos]
    have h_div := div_le_div_of_nonneg_right hle_div hc_pos.le
    rw [mul_div_cancel_left₀ _ hc_pos.ne'] at h_div
    have h_eq :
        (C + twoResidueConst / 2 * (h : ℝ) + C_d * ((h : ℝ) + (h : ℝ) ^ 2)) /
            (twoResidueConst / 4) = K := by
      dsimp only [K]
      ring
    linarith

/-- Perturbed product $P^*(x) := P(x) \bigl(1 + (-1)^{\pi(\lfloor \sqrt{x} \rfloor)} /
\ln x\bigr)$: $P^*(x)$ satisfies the same $C_2 (\ln x)^{-2}(1 + O(1 / \ln x))$ asymptotic as
$P(x)$, while its difference across consecutive prime squares oscillates with magnitude
$\asymp p_k^2 / (\ln p_k)^3$. -/
noncomputable def perturbedTwoResidueProd (x : ℝ) : ℝ :=
  twoResidueProd x *
    (1 + (if Even (Nat.primeCounting ⌊Real.sqrt x⌋₊) then (1 : ℝ) else -1) / Real.log x)

/-- Function-level defining equation for `Papers.arxiv_2501_15707.perturbedTwoResidueProd`. -/
lemma perturbedTwoResidueProd_def :
    perturbedTwoResidueProd = fun x : ℝ ↦
      twoResidueProd x *
        (1 + (if Even (Nat.primeCounting ⌊Real.sqrt x⌋₊) then (1 : ℝ) else -1) / Real.log x) :=
  rfl

/-- Evaluation equation for `Papers.arxiv_2501_15707.perturbedTwoResidueProd`. -/
@[simp, grind =]
lemma perturbedTwoResidueProd_apply (x : ℝ) :
    perturbedTwoResidueProd x =
      twoResidueProd x *
        (1 + (if Even (Nat.primeCounting ⌊Real.sqrt x⌋₊) then (1 : ℝ) else -1) / Real.log x) :=
  rfl

/-- `Papers.arxiv_2501_15707.perturbedTwoResidueProd` satisfies the multiplicative asymptotic
`twoResidueConst * (1 / (log x)^2) * (1 + O(1 / log x))` as $x \to \infty$. -/
theorem perturbedTwoResidueProd_asymptotic :
    ∃ err : ℝ → ℝ,
      (err =O[atTop] fun x : ℝ ↦ 1 / Real.log x) ∧
        ∀ᶠ x : ℝ in atTop,
          perturbedTwoResidueProd x =
            twoResidueConst * (1 / (Real.log x) ^ 2) * (1 + err x) := by
  obtain ⟨err₁, herr₁, heq₁⟩ := twoResidueProd_asymptotic
  let s : ℝ → ℝ := fun x ↦ if Even (Nat.primeCounting ⌊Real.sqrt x⌋₊) then 1 else -1
  let err : ℝ → ℝ := fun x ↦ err₁ x + s x / Real.log x + err₁ x * (s x / Real.log x)
  have hs_abs : ∀ x : ℝ, |s x| = 1 := fun x ↦ by
    dsimp only [s]
    split_ifs <;> norm_num
  have hs_div_O : (fun x : ℝ ↦ s x / Real.log x) =O[atTop] fun x : ℝ ↦ 1 / Real.log x := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_div, hs_abs x,
      abs_of_pos (one_div_pos.mpr hlog_pos), abs_of_pos hlog_pos, one_div]
  have hs_div_bdd : (fun x : ℝ ↦ s x / Real.log x) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    have hlog_ge1 : 1 ≤ Real.log x := by
      have he_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (he_le3.trans hx3)
    have hlog_pos : 0 < Real.log x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_div, hs_abs x,
      abs_of_pos hlog_pos]
    exact (div_le_one hlog_pos).mpr hlog_ge1
  have hprod_O : (fun x : ℝ ↦ err₁ x * (s x / Real.log x)) =O[atTop]
      fun x : ℝ ↦ 1 / Real.log x := by
    simpa only [mul_one] using herr₁.mul hs_div_bdd
  refine ⟨err, (herr₁.add hs_div_O).add hprod_O, ?_⟩
  refine heq₁.mono fun x hx ↦ ?_
  rw [perturbedTwoResidueProd_apply, hx]
  dsimp only [err, s]
  ring

private lemma perturbed_sign_sq_nth_prime (k : ℕ) :
    (if Even (Nat.primeCounting ⌊Real.sqrt ((Nat.nth Nat.Prime k : ℝ) ^ 2)⌋₊)
      then (1 : ℝ) else -1) =
      if Even (k + 1) then 1 else -1 := by
  have hp_nn : (0 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_sq hp_nn, Nat.floor_natCast, Nat.primeCounting_nth_prime]

private lemma perturbed_sign_succ_flip (k : ℕ) :
    (if Even (k + 1 + 1) then (1 : ℝ) else -1) =
      -(if Even (k + 1) then (1 : ℝ) else -1) := by
  by_cases he : Even (k + 1)
  · have hno : ¬ Even (k + 1 + 1) := Nat.even_add_one.not.mpr (not_not.mpr he)
    rw [ite_eq_left he, ite_eq_right hno]
  · have hyes : Even (k + 1 + 1) := Nat.even_add_one.mpr he
    rw [ite_eq_right he, ite_eq_left hyes]
    ring

/-- **Prime-sequence obstruction to combining $O(1 / \ln p)$ relative errors**: although
`Papers.arxiv_2501_15707.perturbedTwoResidueProd` satisfies the same
$C_2 (\ln x)^{-2}(1 + O(1 / \ln x))$ asymptotic as `Papers.arxiv_2501_15707.twoResidueProd`,
whenever $S_h = \{k \mid p_{k+1} - p_k = h\}$ is
infinite, the difference $p_{k+1}^2 P^*(p_{k+1}^2) - p_k^2 P^*(p_k^2)$ fails to be
$O(p_k / (\ln p_k)^2)$ along $S_h$. -/
theorem not_isBigO_perturbed_delta_on_gap {h : ℕ}
    (hInf : {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}.Infinite) :
    ¬ ((fun k : ℕ ↦
        (Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 *
            perturbedTwoResidueProd ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
          (Nat.nth Nat.Prime k : ℝ) ^ 2 *
            perturbedTwoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2))
        =O[atTop ⊓ Filter.principal
            {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}]
        fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) := by
  intro hO
  let S : Set ℕ := {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}
  let F : Filter ℕ := atTop ⊓ Filter.principal S
  have hne : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    rw [Filter.mem_atTop_sets] at hU
    obtain ⟨a, ha⟩ := hU
    obtain ⟨b, hbS, hba⟩ := hInf.exists_gt a
    exact ⟨b, ha b hba.le, hbS⟩
  obtain ⟨k₁, hk₁_mem, hk₁_gt⟩ := hInf.exists_gt 1
  have hh_ge2 : 2 ≤ h := by
    have hk₁_gap : Nat.nth Nat.Prime (k₁ + 1) - Nat.nth Nat.Prime k₁ = h := hk₁_mem
    have hp1 : 3 ≤ Nat.nth Nat.Prime k₁ :=
      (Nat.add_le_add_right (by omega : 1 ≤ k₁) 2).trans (Nat.add_two_le_nth_prime k₁)
    have hp_lt_q : Nat.nth Nat.Prime k₁ < Nat.nth Nat.Prime (k₁ + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k₁)
    have hq_odd : Odd (Nat.nth Nat.Prime (k₁ + 1)) :=
      (Nat.prime_nth_prime (k₁ + 1)).odd_of_ne_two (by omega)
    have hp_odd : Odd (Nat.nth Nat.Prime k₁) :=
      (Nat.prime_nth_prime k₁).odd_of_ne_two (by omega)
    rcases hp_odd with ⟨a, ha⟩
    rcases hq_odd with ⟨b, hb⟩
    omega
  obtain ⟨C_d, hC_d_pos, hC_d⟩ := exists_abs_deltaTwoResidue_sub_le hh_ge2
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨C₀, _, hC₀⟩ := exists_abs_twoResidueProd_mul_log_sq_sub_le
  have hp_atTop : Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ)) F atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop).mono_left inf_le_left
  have hp_div_log_atTop :
      Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ))
        F atTop := tendsto_self_div_log_atTop.comp hp_atTop
  have hev_p_big : ∀ᶠ k : ℕ in F,
      2 * C₀ / twoResidueConst ≤ Real.log ((Nat.nth Nat.Prime k : ℝ) ^ 2) :=
    (Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp_atTop))
      (eventually_ge_atTop (2 * C₀ / twoResidueConst))
  let B : ℝ := 16 / twoResidueConst *
    (C + twoResidueConst * (h : ℝ) / 2 + C_d)
  have hev_S : ∀ᶠ k : ℕ in F, k ∈ S :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hk ↦ hk)
  have hev_k1 : ∀ᶠ k : ℕ in F, 1 ≤ k :=
    (inf_le_left : F ≤ atTop) (eventually_ge_atTop 1)
  have hev_p3 : ∀ᶠ k : ℕ in F, (3 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) :=
    hp_atTop (eventually_ge_atTop (3 : ℝ))
  have hev_log1 : ∀ᶠ k : ℕ in F, 1 ≤ Real.log (Nat.nth Nat.Prime k : ℝ) :=
    (Real.tendsto_log_atTop.comp hp_atTop) (eventually_ge_atTop (1 : ℝ))
  have hev_div : ∀ᶠ k : ℕ in F,
      B < (Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ) :=
    hp_div_log_atTop (eventually_gt_atTop B)
  have hev_all : ∀ᶠ k : ℕ in F,
      k ∈ S ∧ 1 ≤ k ∧ (3 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) ∧
        1 ≤ Real.log (Nat.nth Nat.Prime k : ℝ) ∧
        2 * C₀ / twoResidueConst ≤ Real.log ((Nat.nth Nat.Prime k : ℝ) ^ 2) ∧
        B < (Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ) ∧
        ‖(Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 *
            perturbedTwoResidueProd ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
          (Nat.nth Nat.Prime k : ℝ) ^ 2 *
            perturbedTwoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2)‖ ≤
          C * ‖(Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2‖ :=
    hev_S.and (hev_k1.and (hev_p3.and (hev_log1.and (hev_p_big.and (hev_div.and hC)))))
  obtain ⟨k, hgap, _, hp3, hlog1, hlog_sq_big, hk_div_big, hCk⟩ := hev_all.exists
  set p : ℕ := Nat.nth Nat.Prime k
  set q : ℕ := Nat.nth Nat.Prime (k + 1)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime (k + 1)).pos
  have hgap_eq : Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h := hgap
  have hCk_abs :
      |(q : ℝ) ^ 2 * perturbedTwoResidueProd ((q : ℝ) ^ 2) -
          (p : ℝ) ^ 2 * perturbedTwoResidueProd ((p : ℝ) ^ 2)| ≤
        C * ((p : ℝ) / (Real.log (p : ℝ)) ^ 2) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hp_pos.le (sq_nonneg _))] at hCk
    exact hCk
  have hdelta_le :
      |deltaTwoResidue k| ≤
        (twoResidueConst * (h : ℝ) / 2 + C_d) * ((p : ℝ) / (Real.log (p : ℝ)) ^ 2) := by
    have hraw := hC_d k hgap_eq
    have htri := abs_sub_abs_le_abs_sub (deltaTwoResidue k)
      (twoResidueConst * (h : ℝ) / 2 * ((p : ℝ) / (Real.log (p : ℝ)) ^ 2))
    have hM_nn : 0 ≤ twoResidueConst * (h : ℝ) / 2 * ((p : ℝ) / (Real.log (p : ℝ)) ^ 2) := by
      positivity [twoResidueConst_pos]
    rw [abs_of_nonneg hM_nn] at htri
    have hpow : (p : ℝ) / (Real.log (p : ℝ)) ^ 3 ≤ (p : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      refine div_le_div_of_nonneg_left hp_pos.le (sq_pos_of_pos hlogp_pos) ?_
      calc (Real.log (p : ℝ)) ^ 2 = (Real.log (p : ℝ)) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (Real.log (p : ℝ)) ^ 2 * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left hlog1 (sq_nonneg _)
        _ = (Real.log (p : ℝ)) ^ 3 := by ring
    linarith [mul_le_mul_of_nonneg_left hpow hC_d_pos.le]
  let sk : ℝ := if Even (k + 1) then 1 else -1
  have hpert_split :
      (q : ℝ) ^ 2 * perturbedTwoResidueProd ((q : ℝ) ^ 2) -
          (p : ℝ) ^ 2 * perturbedTwoResidueProd ((p : ℝ) ^ 2) =
        deltaTwoResidue k -
          sk * ((q : ℝ) ^ 2 * twoResidueProd ((q : ℝ) ^ 2) / Real.log ((q : ℝ) ^ 2) +
            (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / Real.log ((p : ℝ) ^ 2)) := by
    rw [perturbedTwoResidueProd_apply, perturbedTwoResidueProd_apply, deltaTwoResidue_eq,
      perturbed_sign_sq_nth_prime (k + 1), perturbed_sign_sq_nth_prime k,
      perturbed_sign_succ_flip k]
    dsimp only [sk]
    ring
  have hjump_lb :
      (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / Real.log ((p : ℝ) ^ 2) ≤
        |sk * ((q : ℝ) ^ 2 * twoResidueProd ((q : ℝ) ^ 2) / Real.log ((q : ℝ) ^ 2) +
          (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / Real.log ((p : ℝ) ^ 2))| := by
    have hsk_abs : |sk| = 1 := by
      dsimp only [sk]
      split_ifs <;> norm_num
    have hlog_sq_q_pos : 0 < Real.log ((q : ℝ) ^ 2) := by
      have hq3 : (3 : ℝ) < (q : ℝ) := by
        have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
        have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hlt
        linarith
      rw [Real.log_pow]
      have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
      positivity
    have hlog_sq_p_pos : 0 < Real.log ((p : ℝ) ^ 2) := by
      rw [Real.log_pow]
      positivity
    have hpos1 : 0 < (q : ℝ) ^ 2 * twoResidueProd ((q : ℝ) ^ 2) / Real.log ((q : ℝ) ^ 2) :=
      div_pos (mul_pos (sq_pos_of_pos hq_pos) (twoResidueProd_pos _)) hlog_sq_q_pos
    have hpos2 : 0 < (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / Real.log ((p : ℝ) ^ 2) :=
      div_pos (mul_pos (sq_pos_of_pos hp_pos) (twoResidueProd_pos _)) hlog_sq_p_pos
    rw [abs_mul, hsk_abs, one_mul, abs_of_pos (add_pos hpos1 hpos2)]
    linarith
  have hP_lb : twoResidueConst / 2 ≤
      twoResidueProd ((p : ℝ) ^ 2) * (Real.log ((p : ℝ) ^ 2)) ^ 2 := by
    have hsq_ge3 : (3 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hraw := hC₀ ((p : ℝ) ^ 2) hsq_ge3
    have h1 : twoResidueConst - C₀ / Real.log ((p : ℝ) ^ 2) ≤
        twoResidueProd ((p : ℝ) ^ 2) * (Real.log ((p : ℝ) ^ 2)) ^ 2 := by
      linarith [(abs_le.mp hraw).1]
    have hlog_sq_p_pos : 0 < Real.log ((p : ℝ) ^ 2) := by
      rw [Real.log_pow]
      positivity
    have h2 : C₀ / Real.log ((p : ℝ) ^ 2) ≤ twoResidueConst / 2 := by
      rw [div_le_iff₀ hlog_sq_p_pos]
      have hmul := mul_le_mul_of_nonneg_left hlog_sq_big (half_pos twoResidueConst_pos).le
      have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
      linarith [show twoResidueConst / 2 * (2 * C₀ / twoResidueConst) = C₀ by field_simp]
    linarith
  have hlog_sq : Real.log ((p : ℝ) ^ 2) = 2 * Real.log (p : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have hmain_lb :
      (twoResidueConst / 16) * ((p : ℝ) / Real.log (p : ℝ)) * ((p : ℝ) / (Real.log (p : ℝ)) ^ 2) ≤
        (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / Real.log ((p : ℝ) ^ 2) := by
    have hP_prod_lb :
        (twoResidueConst / 2) / (4 * (Real.log (p : ℝ)) ^ 2) ≤ twoResidueProd ((p : ℝ) ^ 2) := by
      rw [hlog_sq] at hP_lb
      have h4l : (2 * Real.log (p : ℝ)) ^ 2 = 4 * (Real.log (p : ℝ)) ^ 2 := by ring
      rw [h4l] at hP_lb
      exact (div_le_iff₀ (by positivity)).mpr hP_lb
    calc (twoResidueConst / 16) * ((p : ℝ) / Real.log (p : ℝ)) *
            ((p : ℝ) / (Real.log (p : ℝ)) ^ 2)
        = (p : ℝ) ^ 2 * ((twoResidueConst / 2) / (4 * (Real.log (p : ℝ)) ^ 2)) /
            (2 * Real.log (p : ℝ)) := by
          have hlog_ne : Real.log (p : ℝ) ≠ 0 := hlogp_pos.ne'
          field_simp
          ring
      _ ≤ (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / (2 * Real.log (p : ℝ)) := by
          gcongr
      _ = (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / Real.log ((p : ℝ) ^ 2) := by rw [hlog_sq]
  have hrev :
      |sk * ((q : ℝ) ^ 2 * twoResidueProd ((q : ℝ) ^ 2) / Real.log ((q : ℝ) ^ 2) +
          (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / Real.log ((p : ℝ) ^ 2))| -
        |deltaTwoResidue k| ≤
        |(q : ℝ) ^ 2 * perturbedTwoResidueProd ((q : ℝ) ^ 2) -
          (p : ℝ) ^ 2 * perturbedTwoResidueProd ((p : ℝ) ^ 2)| := by
    have h1 := abs_sub_abs_le_abs_sub
      (sk * ((q : ℝ) ^ 2 * twoResidueProd ((q : ℝ) ^ 2) / Real.log ((q : ℝ) ^ 2) +
        (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / Real.log ((p : ℝ) ^ 2)))
      (deltaTwoResidue k)
    have heq : sk * ((q : ℝ) ^ 2 * twoResidueProd ((q : ℝ) ^ 2) / Real.log ((q : ℝ) ^ 2) +
          (p : ℝ) ^ 2 * twoResidueProd ((p : ℝ) ^ 2) / Real.log ((p : ℝ) ^ 2)) -
        deltaTwoResidue k =
        -((q : ℝ) ^ 2 * perturbedTwoResidueProd ((q : ℝ) ^ 2) -
          (p : ℝ) ^ 2 * perturbedTwoResidueProd ((p : ℝ) ^ 2)) := by
      rw [hpert_split]
      ring
    rwa [heq, abs_neg] at h1
  have hcomb :
      (twoResidueConst / 16) * ((p : ℝ) / Real.log (p : ℝ)) * ((p : ℝ) / (Real.log (p : ℝ)) ^ 2) ≤
        (C + twoResidueConst * (h : ℝ) / 2 + C_d) * ((p : ℝ) / (Real.log (p : ℝ)) ^ 2) := by
    linarith [hmain_lb, hjump_lb, hrev, hCk_abs, hdelta_le]
  have hpr_pos : 0 < (p : ℝ) / (Real.log (p : ℝ)) ^ 2 := div_pos hp_pos (sq_pos_of_pos hlogp_pos)
  have hdiv_le := le_of_mul_le_mul_right hcomb hpr_pos
  have hc16_pos : 0 < twoResidueConst / 16 := by positivity [twoResidueConst_pos]
  have h_div := div_le_div_of_nonneg_right hdiv_le hc16_pos.le
  rw [mul_div_cancel_left₀ _ hc16_pos.ne'] at h_div
  have h_eq : (C + twoResidueConst * (h : ℝ) / 2 + C_d) / (twoResidueConst / 16) = B := by
    dsimp only [B]
    ring
  linarith

/-- Whenever $S_h = \{k \mid p_{k+1} - p_k = h\}$ is infinite, the difference
$p_{k+1}^2 P^*(p_{k+1}^2) - p_k^2 P^*(p_k^2)$ of `Papers.arxiv_2501_15707.perturbedTwoResidueProd`
fails to
satisfy $\frac{C_2 h}{2} \frac{p_k}{(\ln p_k)^2} [1 + O(1 / \ln p_k)]$ along $S_h$. -/
theorem not_perturbed_delta_asymptotic_on_gap {h : ℕ}
    (hInf : {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}.Infinite) :
    ¬ ∃ err : ℕ → ℝ,
        (err =O[atTop ⊓ Filter.principal
            {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}]
          fun k : ℕ ↦ 1 / Real.log (Nat.nth Nat.Prime k : ℝ)) ∧
          ∀ᶠ k : ℕ in atTop ⊓ Filter.principal
              {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h},
            (Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 *
                perturbedTwoResidueProd ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
              (Nat.nth Nat.Prime k : ℝ) ^ 2 *
                perturbedTwoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2) =
              twoResidueConst * (h : ℝ) / 2 *
                ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) *
                (1 + err k) := by
  rintro ⟨err, herr, heq⟩
  let S : Set ℕ := {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}
  let F : Filter ℕ := atTop ⊓ Filter.principal S
  have hp_atTop : Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ)) F atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop).mono_left inf_le_left
  have hinv_tend : Tendsto (fun k : ℕ ↦ 1 / Real.log (Nat.nth Nat.Prime k : ℝ)) F (𝓝 0) :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).comp hp_atTop
  have herr_bdd : ∀ᶠ k : ℕ in F, |1 + err k| ≤ 2 := by
    have herr_lim : Tendsto err F (𝓝 0) := herr.trans_tendsto hinv_tend
    filter_upwards [herr_lim (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1))] with k hk
    rw [abs_le]
    rcases hk with ⟨hlo, hhi⟩
    constructor <;> linarith
  have hev_p2 : ∀ᶠ k : ℕ in F, (2 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) :=
    hp_atTop (eventually_ge_atTop (2 : ℝ))
  have hO :
      (fun k : ℕ ↦
        (Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 *
            perturbedTwoResidueProd ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
          (Nat.nth Nat.Prime k : ℝ) ^ 2 *
            perturbedTwoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2))
        =O[F]
        fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2 := by
    refine IsBigO.of_bound (twoResidueConst * (h : ℝ)) ?_
    filter_upwards [heq, herr_bdd, hev_p2] with k hk herr2 hp2
    have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) := Real.log_pos (by linarith)
    have hpr_nn : 0 ≤ (Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    have hcoef_nn : 0 ≤ twoResidueConst * (h : ℝ) / 2 := by positivity [twoResidueConst_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hk, abs_mul, abs_mul,
      abs_of_nonneg hcoef_nn, abs_of_nonneg hpr_nn]
    calc twoResidueConst * (h : ℝ) / 2 *
          ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) * |1 + err k|
        ≤ twoResidueConst * (h : ℝ) / 2 *
            ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left herr2 (mul_nonneg hcoef_nn hpr_nn)
      _ = twoResidueConst * (h : ℝ) *
            ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) := by ring
  exact not_isBigO_perturbed_delta_on_gap hInf hO

end DifferenceCombinationErrata

/-! ### Counterexamples to Parenthetical Big-$O$ Claims (`main.tex` lines 388--389) -/

section ParentheticalBigOErrata

/-- The ratio $\frac{\ln x}{x}$ is not $O\bigl(\frac{1}{x}\bigr)$ as $x \to \infty$. -/
theorem not_log_div_self_isBigO_inv :
    ¬ ((fun x : ℝ ↦ Real.log x / x) =O[atTop] fun x : ℝ ↦ 1 / x) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have hev_log : ∀ᶠ x : ℝ in atTop, C + 1 ≤ Real.log x :=
    Real.tendsto_log_atTop (eventually_ge_atTop (C + 1))
  have hev : ∀ᶠ x : ℝ in atTop,
      1 < x ∧ C + 1 ≤ Real.log x ∧ ‖Real.log x / x‖ ≤ C * ‖(1 : ℝ) / x‖ :=
    (eventually_gt_atTop (1 : ℝ)).and (hev_log.and hC)
  obtain ⟨x, hx1, hlog_big, hCx⟩ := hev.exists
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hlog_pos hx_pos),
    abs_of_pos (one_div_pos.mpr hx_pos)] at hCx
  have hle : Real.log x ≤ C := by
    have hx_ne : x ≠ 0 := hx_pos.ne'
    calc Real.log x = (Real.log x / x) * x := by field_simp
      _ ≤ (C * (1 / x)) * x := mul_le_mul_of_nonneg_right hCx hx_pos.le
      _ = C := by field_simp
  linarith

/-- For every integer shift $h \ge 1$, the difference $(\ln(x + h))^2 - (\ln x)^2$ is not
$O(1 / x)$ as $x \to \infty$. -/
theorem not_log_add_sq_sub_log_sq_isBigO_inv {h : ℕ} (hh : 1 ≤ h) :
    ¬ ((fun x : ℝ ↦ (Real.log (x + (h : ℝ))) ^ 2 - (Real.log x) ^ 2) =O[atTop]
        fun x : ℝ ↦ 1 / x) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hev_log : ∀ᶠ x : ℝ in atTop, (C + 1) / (h : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop (eventually_ge_atTop ((C + 1) / (h : ℝ)))
  have hev : ∀ᶠ x : ℝ in atTop,
      max (2 : ℝ) (h : ℝ) ≤ x ∧
        (C + 1) / (h : ℝ) ≤ Real.log x ∧
        ‖(Real.log (x + (h : ℝ))) ^ 2 - (Real.log x) ^ 2‖ ≤ C * ‖(1 : ℝ) / x‖ :=
    (eventually_ge_atTop (max (2 : ℝ) (h : ℝ))).and (hev_log.and hC)
  obtain ⟨x, hx_max, hlog_big', hCx⟩ := hev.exists
  have hlog_big : C + 1 ≤ (h : ℝ) * Real.log x := by
    calc C + 1 = (h : ℝ) * ((C + 1) / (h : ℝ)) := by field_simp [hh_pos.ne']
      _ ≤ (h : ℝ) * Real.log x := mul_le_mul_of_nonneg_left hlog_big' hh_pos.le
  have hx2 : 2 ≤ x := (le_max_left 2 (h : ℝ)).trans hx_max
  have hxh : (h : ℝ) ≤ x := (le_max_right 2 (h : ℝ)).trans hx_max
  have hx_pos : 0 < x := by linarith
  have hxh_pos : 0 < x + (h : ℝ) := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_lt : Real.log x ≤ Real.log (x + (h : ℝ)) :=
    Real.log_le_log hx_pos (by linarith)
  have hdiff_lb : (h : ℝ) / (2 * x) ≤ Real.log (x + (h : ℝ)) - Real.log x := by
    have hlog_div : Real.log (x + (h : ℝ)) - Real.log x = Real.log (1 + (h : ℝ) / x) := by
      have hx_ne : x ≠ 0 := hx_pos.ne'
      rw [← Real.log_div hxh_pos.ne' hx_pos.ne',
        show (x + (h : ℝ)) / x = 1 + (h : ℝ) / x by field_simp]
    have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + (h : ℝ) / x)
    have hid : 1 - (1 + (h : ℝ) / x)⁻¹ = ((h : ℝ) / x) / (1 + (h : ℝ) / x) := by
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hden_ne : 1 + (h : ℝ) / x ≠ 0 := by positivity
      field_simp
      ring
    have hden_le2 : 1 + (h : ℝ) / x ≤ 2 := by
      have : (h : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hxh
      linarith
    have hlow : (h : ℝ) / (2 * x) ≤ ((h : ℝ) / x) / (1 + (h : ℝ) / x) := by
      calc (h : ℝ) / (2 * x) = ((h : ℝ) / x) / 2 := by ring
        _ ≤ ((h : ℝ) / x) / (1 + (h : ℝ) / x) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le2
    rw [hlog_div]
    linarith
  have hsq_lb : (h : ℝ) * Real.log x / x ≤ (Real.log (x + (h : ℝ))) ^ 2 - (Real.log x) ^ 2 := by
    have hfac : (Real.log (x + (h : ℝ))) ^ 2 - (Real.log x) ^ 2 =
        (Real.log (x + (h : ℝ)) - Real.log x) * (Real.log (x + (h : ℝ)) + Real.log x) := by ring
    have hsum_ge : 2 * Real.log x ≤ Real.log (x + (h : ℝ)) + Real.log x := by linarith
    rw [hfac]
    calc (h : ℝ) * Real.log x / x = ((h : ℝ) / (2 * x)) * (2 * Real.log x) := by ring
      _ ≤ (Real.log (x + (h : ℝ)) - Real.log x) * (Real.log (x + (h : ℝ)) + Real.log x) :=
          mul_le_mul hdiff_lb hsum_ge (by positivity) (by positivity)
  have hsq_nn : 0 ≤ (Real.log (x + (h : ℝ))) ^ 2 - (Real.log x) ^ 2 :=
    hsq_lb.trans' (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsq_nn,
    abs_of_pos (one_div_pos.mpr hx_pos)] at hCx
  have hle : (h : ℝ) * Real.log x ≤ C := by
    have hx_ne : x ≠ 0 := hx_pos.ne'
    calc (h : ℝ) * Real.log x = ((h : ℝ) * Real.log x / x) * x := by field_simp
      _ ≤ (C * (1 / x)) * x := mul_le_mul_of_nonneg_right (hsq_lb.trans hCx) hx_pos.le
      _ = C := by field_simp
  linarith

/-- The function $\frac{1}{x (\ln x)^2}$ is not $O\bigl(\frac{1}{x (\ln x)^3}\bigr)$ as
$x \to \infty$. -/
theorem not_inv_mul_log_sq_isBigO_inv_mul_log_cube :
    ¬ ((fun x : ℝ ↦ 1 / (x * (Real.log x) ^ 2)) =O[atTop]
        fun x : ℝ ↦ 1 / (x * (Real.log x) ^ 3)) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have hev_log : ∀ᶠ x : ℝ in atTop, C + 1 ≤ Real.log x :=
    Real.tendsto_log_atTop (eventually_ge_atTop (C + 1))
  have hev : ∀ᶠ x : ℝ in atTop,
      1 < x ∧ C + 1 ≤ Real.log x ∧
        ‖(1 : ℝ) / (x * (Real.log x) ^ 2)‖ ≤ C * ‖(1 : ℝ) / (x * (Real.log x) ^ 3)‖ :=
    (eventually_gt_atTop (1 : ℝ)).and (hev_log.and hC)
  obtain ⟨x, hx1, hlog_big, hCx⟩ := hev.exists
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hden2_pos : 0 < x * (Real.log x) ^ 2 := by positivity
  have hden3_pos : 0 < x * (Real.log x) ^ 3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden2_pos),
    abs_of_pos (one_div_pos.mpr hden3_pos)] at hCx
  have hle : Real.log x ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right hCx hden3_pos.le
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
    have hlhs : 1 / (x * (Real.log x) ^ 2) * (x * (Real.log x) ^ 3) = Real.log x := by
      field_simp
    have hrhs : C * (1 / (x * (Real.log x) ^ 3)) * (x * (Real.log x) ^ 3) = C := by
      field_simp
    linarith
  linarith

end ParentheticalBigOErrata

end Papers.arxiv_2501_15707
