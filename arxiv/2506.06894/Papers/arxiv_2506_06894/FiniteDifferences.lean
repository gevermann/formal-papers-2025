module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.MainTheorems

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 6 Finite-Difference Asymptotics for Starr's Formula

This module formalizes the finite-difference analysis from Section 6 of Abdelmalek Abdesselam,
*Proof of a conjecture by Starr and log-concavity for random commuting permutations*
(`arXiv:2506.06894v1`), proved under standard Lean axioms. Specifically, it establishes the leading
second difference $\Upsilon_{n,\mathrm{main}} \sim s^{-1} n^{-(\ell-1)/\ell}$, the general
second-difference estimate $L(k) = 2f(k) - f(k-1) - f(k+1) = O(k^{a-1}(\ln k)^d)$ for
$f(k) = k^{a+1}(\ln k)^d$ ($a \ge 1$), and the vanishing of $n^{(\ell-1)/\ell}
\Upsilon_{n,\mathrm{err}}$.

## Main declarations

- `Papers.arxiv_2506_06894.upsilonMain`, `Papers.arxiv_2506_06894.upsilonErr`: the leading and
  correction second-difference terms $\Upsilon_{n,\mathrm{main}}$ and $\Upsilon_{n,\mathrm{err}}$.
- `Papers.arxiv_2506_06894.starrMainTerm_secondDiff`: exact cancellation of linear terms in the
  second difference of `starrMainTerm`.
- `Papers.arxiv_2506_06894.tendsto_mul_upsilonMain`,
  `Papers.arxiv_2506_06894.tendsto_rpow_mul_upsilonMain`: asymptotics
  $k_n \Upsilon_{n,\mathrm{main}} \to 1$ and $n^{(\ell-1)/\ell} \Upsilon_{n,\mathrm{main}} \to
  s^{-1}$.
- `Papers.arxiv_2506_06894.secondDiffPowLog`,
  `Papers.arxiv_2506_06894.secondDiffPowLog_isBigO`: finite-difference bound
  $2f(k) - f(k-1) - f(k+1) = O(k^{a-1}(\ln k)^d)$ for $a \ge 1$.
- `Papers.arxiv_2506_06894.tendsto_rpow_mul_upsilonErr_zero`,
  `Papers.arxiv_2506_06894.tendsto_rpow_mul_starrSecondDiff`: error decay and full second
  difference asymptotic of Starr's formula.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 1612--1679 (Section 6): all declarations in this module.

## Formalization Notes

None for the finite-difference claims in Section 6 (which prove the asymptotic of the second
difference of Starr's formula). As noted in `ContourLogConcavity.lean`, deducing the exact
asymptotic of $2\ln A(\ell,n,k_n) - \ln A(\ell,n,k_n-1) - \ln A(\ell,n,k_n+1)$ from Theorems
1.1--1.3 alone leaves an $o(1)$ error exceeding $n^{-(\ell-1)/\ell}$, which is closed via a
common-contour saddle-point analysis in `ContourLogConcavity.lean`.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Filter Topology

/-! ### Shifted sequences and main second-difference term $\Upsilon_{n,\mathrm{main}}$ -/

/-- Main second-difference term $\Upsilon_{\mathrm{main}}(k) := -2k\ln k + (k-1)\ln(k-1) +
(k+1)\ln(k+1)$ arising from the non-linear part of $\mathscr{S}_\ell(n, k)$. -/
noncomputable def upsilonMain (k : ℕ) : ℝ :=
  -2 * (k : ℝ) * Real.log (k : ℝ) + ((k - 1 : ℕ) : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) +
    ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)

theorem upsilonMain_def (k : ℕ) :
    upsilonMain k =
      -2 * (k : ℝ) * Real.log (k : ℝ) + ((k - 1 : ℕ) : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) +
        ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by rfl

@[simp]
theorem upsilonMain_apply (k : ℕ) :
    upsilonMain k =
      -2 * (k : ℝ) * Real.log (k : ℝ) + ((k - 1 : ℕ) : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) +
        ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by rfl

/-- Exact second-difference identity for $\mathscr{S}_\ell(n, k)$ when $k \ge 1$: all terms linear
in $k$ cancel, leaving $\ell\,\Upsilon_{\mathrm{main}}(k)$. -/
theorem starrMainTerm_secondDiff (ℓ n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    2 * starrMainTerm ℓ n k - starrMainTerm ℓ n (k - 1) - starrMainTerm ℓ n (k + 1) =
      (ℓ : ℝ) * upsilonMain k := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hk2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  simp only [starrMainTerm_apply, upsilonMain_apply, hk1, hk2]
  ring

/-- Along $k_n \sim s\,n^{(\ell - 1)/\ell}$ with $\ell \ge 2$ and $s > 0$, we have
$k_n \to \infty$. -/
theorem tendsto_kn_natCast_atTop {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := by
  have hℓ1 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hexp_pos : (0 : ℝ) < ((ℓ : ℝ) - 1) / (ℓ : ℝ) := div_pos (by linarith) (by positivity)
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hmul := hk.pos_mul_atTop hs0 hpow
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  exact div_mul_cancel₀ _ hden

/-- Shifted sequence $k_n - 1$ satisfies $(k_n - 1) / n^{(\ell - 1)/\ell} \to s$. -/
theorem tendsto_kn_pred_div_rpow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ ((k n - 1 : ℕ) : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))
      atTop (𝓝 s) := by
  have hℓ1 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hexp_pos : (0 : ℝ) < ((ℓ : ℝ) - 1) / (ℓ : ℝ) := div_pos (by linarith) (by positivity)
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hkn_top := tendsto_kn_natCast_atTop hℓ hs0 hk
  have hsub := hk.sub (tendsto_inv_atTop_zero.comp hpow)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [hkn_top.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hk1 _
  have hkn_ge : 1 ≤ k n := by exact_mod_cast hk1
  dsimp only [Function.comp_def]
  rw [Nat.cast_sub hkn_ge, Nat.cast_one, inv_eq_one_div, ← sub_div]

/-- Shifted sequence $k_n + 1$ satisfies $(k_n + 1) / n^{(\ell - 1)/\ell} \to s$. -/
theorem tendsto_kn_succ_div_rpow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ ((k n + 1 : ℕ) : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))
      atTop (𝓝 s) := by
  have hℓ1 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hexp_pos : (0 : ℝ) < ((ℓ : ℝ) - 1) / (ℓ : ℝ) := div_pos (by linarith) (by positivity)
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hadd := hk.add (tendsto_inv_atTop_zero.comp hpow)
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards with n
  dsimp only [Function.comp_def]
  rw [Nat.cast_add, Nat.cast_one, inv_eq_one_div, ← add_div]

private lemma abs_symm_xlogx_sub_sq_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |(1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) - x ^ 2| ≤ x ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) - t ^ 2
  let g' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  let g'' : ℝ → ℝ := fun t ↦ 2 * t ^ 2 / (1 - t ^ 2)
  have hg'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have h1_d : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have h2_d : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hd := ((h1_d.log h1.ne').sub (h2_d.log h2.ne')).sub hlin
    refine hd.congr_deriv ?_
    dsimp only [g'']
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [h1.ne', h2.ne', hsq]
    ring
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have h1_d : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have h2_d : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
    have hp1 := h2_d.mul (h2_d.log h2.ne')
    have hp2 := h1_d.mul (h1_d.log h1.ne')
    have hp3 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    have hd := (hp1.add hp2).sub hp3
    refine hd.congr_deriv ?_
    dsimp only [g']
    field_simp [h1.ne', h2.ne']
    ring
  have hg'_mono : MonotoneOn g' (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have htm := interior_subset ht
    rw [(hg'_deriv t htm).deriv]
    have hden : 0 < 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
    dsimp only [g'']
    positivity
  have hg'_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g' t := fun t ht ↦ by
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [← hg'0]
    exact hg'_mono (Set.left_mem_Icc.mpr (by norm_num)) ht ht.1
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        exact hg'_nn t (interior_subset ht)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nn : 0 ≤ g x := by
    rw [← hg0]
    exact hg_mono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx1⟩ hx0
  let h : ℝ → ℝ := fun t ↦ t ^ 3 - g t
  let h' : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - g' t
  let h'' : ℝ → ℝ := fun t ↦ 6 * t - g'' t
  have hh'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have h3 : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2) (6 * t) t := by
      refine (((hasDerivAt_id' t).fun_pow 2).const_mul 3).congr_deriv ?_
      ring
    exact h3.sub (hg'_deriv t ht)
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt h (h' t) t := fun t ht ↦
    ((hasDerivAt_id' t).fun_pow 3).sub (hg_deriv t ht) |>.congr_deriv (by ring)
  have hh'_mono : MonotoneOn h' (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hh'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have htm := interior_subset ht
    rw [(hh'_deriv t htm).deriv]
    have hden : (3 / 4 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
    have hg''_le : g'' t ≤ (8 / 3 : ℝ) * t ^ 2 := by
      dsimp only [g'']
      calc 2 * t ^ 2 / (1 - t ^ 2)
          ≤ 2 * t ^ 2 / (3 / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (8 / 3 : ℝ) * t ^ 2 := by ring
    have ht_sq : (8 / 3 : ℝ) * t ^ 2 ≤ 6 * t := by nlinarith [htm.1, htm.2]
    dsimp only [h'']; linarith
  have hh'_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ h' t := fun t ht ↦ by
    have hh'0 : h' 0 = 0 := by simp [h', g']
    rw [← hh'0]
    exact hh'_mono (Set.left_mem_Icc.mpr (by norm_num)) ht ht.1
  have hh_mono : MonotoneOn h (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hh_deriv t (interior_subset ht)).deriv]
        exact hh'_nn t (interior_subset ht)
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hh_nn : 0 ≤ h x := by
    rw [← hh0]
    exact hh_mono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx1⟩ hx0
  have hg_le : g x ≤ x ^ 3 := by dsimp only [h] at hh_nn; linarith
  exact abs_le.mpr ⟨by linarith [pow_nonneg hx0 3], hg_le⟩

/-- Leading asymptotic $k\,\Upsilon_{\mathrm{main}}(k) \to 1$ as $k \to \infty$. -/
theorem tendsto_mul_upsilonMain :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * upsilonMain k) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (ε⁻¹))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_gt : max 2 (ε⁻¹) < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hk)
  have hk2 : 2 ≤ k := by exact_mod_cast ((le_max_left (2 : ℝ) (ε⁻¹)).trans_lt hk_gt).le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hx0 : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
  have hx1 : (k : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hk2)
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk_add : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have h1m : (k : ℝ) - 1 = (k : ℝ) * (1 - (k : ℝ)⁻¹) := by field_simp [hk_pos.ne']
  have h1p : (k : ℝ) + 1 = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by field_simp [hk_pos.ne']
  have h1m_pos : 0 < 1 - (k : ℝ)⁻¹ := by linarith
  have h1p_pos : 0 < 1 + (k : ℝ)⁻¹ := by linarith
  have hu_eq : (k : ℝ) * upsilonMain k - 1 =
      (k : ℝ) ^ 2 * ((1 - (k : ℝ)⁻¹) * Real.log (1 - (k : ℝ)⁻¹) +
        (1 + (k : ℝ)⁻¹) * Real.log (1 + (k : ℝ)⁻¹) - (k : ℝ)⁻¹ ^ 2) := by
    rw [upsilonMain_apply, hk_sub, hk_add, h1m, h1p,
      Real.log_mul hk_pos.ne' h1m_pos.ne', Real.log_mul hk_pos.ne' h1p_pos.ne']
    field_simp [hk_pos.ne']
    ring
  rw [Real.dist_eq, hu_eq, abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ))]
  have hbd := mul_le_mul_of_nonneg_left (abs_symm_xlogx_sub_sq_le hx0 hx1) (sq_nonneg (k : ℝ))
  have hinv_eq : (k : ℝ) ^ 2 * (k : ℝ)⁻¹ ^ 3 = (k : ℝ)⁻¹ := by
    field_simp [hk_pos.ne']
  rw [hinv_eq] at hbd
  have hlt : (k : ℝ)⁻¹ < ε := by
    have hK_inv : ε⁻¹ < (k : ℝ) := lt_of_le_of_lt (le_max_right 2 _)
      (lt_of_lt_of_le hK (by exact_mod_cast hk))
    exact inv_lt_of_inv_lt₀ hε hK_inv
  exact hbd.trans_lt hlt

/-- Leading asymptotic $n^{(\ell - 1)/\ell} \Upsilon_{n,\mathrm{main}} \to s^{-1}$ as
$n \to \infty$ along $k_n \sim s\,n^{(\ell - 1)/\ell}$. -/
theorem tendsto_rpow_mul_upsilonMain {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * upsilonMain (k n))
      atTop (𝓝 s⁻¹) := by
  have hk_top : Tendsto k atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_kn_natCast_atTop hℓ hs0 hk).eventually_ge_atTop (M : ℝ))
      exact ⟨N, fun n hn ↦ by exact_mod_cast hN n hn⟩
  have hdiv := (tendsto_mul_upsilonMain.comp hk_top).div hk hs0.ne'
  rw [one_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(tendsto_kn_natCast_atTop hℓ hs0 hk).eventually_gt_atTop 0,
    eventually_ge_atTop 1] with n hk_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn_ne : (k n : ℝ) ≠ 0 := hk_pos.ne'
  have hrpow_ne : (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hn_pos _).ne'
  dsimp only [Pi.div_apply, Function.comp_def]
  field_simp [hkn_ne, hrpow_ne]

/-! ### General second-order finite difference $L(k) = O(k^{a-1}(\ln k)^d)$ -/

/-- Second-order finite difference $L_{a,d}(k) := 2f(k) - f(k-1) - f(k+1)$ for
$f(k) = k^{a+1} (\ln k)^d$. -/
noncomputable def secondDiffPowLog (a d k : ℕ) : ℝ :=
  2 * ((k : ℝ) ^ (a + 1) * (Real.log (k : ℝ)) ^ d) -
    (((k - 1 : ℕ) : ℝ) ^ (a + 1) * (Real.log ((k - 1 : ℕ) : ℝ)) ^ d) -
    (((k + 1 : ℕ) : ℝ) ^ (a + 1) * (Real.log ((k + 1 : ℕ) : ℝ)) ^ d)

theorem secondDiffPowLog_def (a d k : ℕ) :
    secondDiffPowLog a d k =
      2 * ((k : ℝ) ^ (a + 1) * (Real.log (k : ℝ)) ^ d) -
        (((k - 1 : ℕ) : ℝ) ^ (a + 1) * (Real.log ((k - 1 : ℕ) : ℝ)) ^ d) -
        (((k + 1 : ℕ) : ℝ) ^ (a + 1) * (Real.log ((k + 1 : ℕ) : ℝ)) ^ d) := by rfl

private lemma powLog_hasDerivAt {m r : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ u ^ m * (Real.log u) ^ r)
      ((m : ℝ) * x ^ (m - 1) * (Real.log x) ^ r +
        (r : ℝ) * x ^ (m - 1) * (Real.log x) ^ (r - 1)) x := by
  have hp : HasDerivAt (fun u : ℝ ↦ u ^ m) ((m : ℝ) * x ^ (m - 1)) x := by
    simpa using (hasDerivAt_id' x).fun_pow m
  have hl : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ r)
      ((r : ℝ) * (Real.log x) ^ (r - 1) * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').fun_pow r
  refine (hp.fun_mul hl).congr_deriv ?_
  have hxpow : x ^ m * x⁻¹ = x ^ (m - 1) := by
    calc x ^ m * x⁻¹ = x ^ ((m - 1) + 1) * x⁻¹ := by congr 2; omega
      _ = x ^ (m - 1) * (x * x⁻¹) := by rw [pow_succ]; ring
      _ = x ^ (m - 1) := by rw [mul_inv_cancel₀ hx.ne', mul_one]
  calc (m : ℝ) * x ^ (m - 1) * (Real.log x) ^ r +
        x ^ m * ((r : ℝ) * (Real.log x) ^ (r - 1) * x⁻¹)
      = (m : ℝ) * x ^ (m - 1) * (Real.log x) ^ r +
          (r : ℝ) * (x ^ m * x⁻¹) * (Real.log x) ^ (r - 1) := by ring
    _ = (m : ℝ) * x ^ (m - 1) * (Real.log x) ^ r +
          (r : ℝ) * x ^ (m - 1) * (Real.log x) ^ (r - 1) := by rw [hxpow]

private lemma secondDiffPowLog_bound_of_ge_four {a d k : ℕ} (ha : 1 ≤ a) (hk : 4 ≤ k) :
    ‖secondDiffPowLog a d k‖ ≤
      (2 * ((a + 1 : ℝ) * a + (d : ℝ) * (2 * a + 1) + (d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
        2 ^ (a - 1) * 2 ^ d) * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) := by
  let F : ℝ → ℝ := fun u ↦ u ^ (a + 1) * (Real.log u) ^ d
  let F' : ℝ → ℝ := fun u ↦
    ((a : ℝ) + 1) * (u ^ a * (Real.log u) ^ d) + (d : ℝ) * (u ^ a * (Real.log u) ^ (d - 1))
  let F'' : ℝ → ℝ := fun u ↦
    ((a : ℝ) + 1) * (a : ℝ) * u ^ (a - 1) * (Real.log u) ^ d +
      (d : ℝ) * (2 * (a : ℝ) + 1) * u ^ (a - 1) * (Real.log u) ^ (d - 1) +
      (d : ℝ) * ((d - 1 : ℕ) : ℝ) * u ^ (a - 1) * (Real.log u) ^ (d - 2)
  have hF_deriv : ∀ u : ℝ, 0 < u → HasDerivAt F (F' u) u := fun u hu ↦ by
    simpa [F', Nat.cast_add, Nat.cast_one, mul_assoc] using
      powLog_hasDerivAt (m := a + 1) (by omega) hu
  have hF'_deriv : ∀ u : ℝ, 0 < u → HasDerivAt F' (F'' u) u := fun u hu ↦ by
    have h1 := (powLog_hasDerivAt (m := a) (r := d) ha hu).const_mul ((a : ℝ) + 1)
    have h2 := (powLog_hasDerivAt (m := a) (r := d - 1) ha hu).const_mul (d : ℝ)
    refine (h1.fun_add h2).congr_deriv ?_
    have hd_sub : ((d - 1 : ℕ) : ℝ) = if d = 0 then 0 else (d : ℝ) - 1 := by
      cases d <;> simp
    have hpow_sub : d - 1 - 1 = d - 2 := by omega
    rw [hpow_sub]
    by_cases hd0 : d = 0
    · subst hd0; simp [F'']; ring
    · dsimp only [F'']; simp only [hd_sub, hd0, ↓reduceIte]; ring
  set C0 : ℝ := ((a + 1 : ℝ) * a + (d : ℝ) * (2 * a + 1) + (d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
    2 ^ (a - 1) * 2 ^ d
  have hF''_bd : ∀ u ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1),
      ‖F'' u‖ ≤ C0 * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) := fun u hu ↦ by
    have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hu_ge3 : (3 : ℝ) ≤ u := by linarith [hu.1]
    have hu_pos : 0 < u := by linarith
    have hu_le_2k : u ≤ 2 * (k : ℝ) := by linarith [hu.2]
    have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog_ge1 : 1 ≤ Real.log u := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (he_lt3.le.trans hu_ge3)
    have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (he_lt3.le.trans (by linarith))
    have hlog2_le : Real.log 2 ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog_le_2k : Real.log u ≤ 2 * Real.log (k : ℝ) := by
      calc Real.log u ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log hu_pos hu_le_2k
        _ = Real.log 2 + Real.log (k : ℝ) := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 * Real.log (k : ℝ) := by linarith
    have hlog_pow_le : ∀ m : ℕ, m ≤ d → (Real.log u) ^ m ≤ 2 ^ d * (Real.log (k : ℝ)) ^ d :=
      fun m hm ↦ by
        calc (Real.log u) ^ m ≤ (Real.log u) ^ d := pow_le_pow_right₀ hlog_ge1 hm
          _ ≤ (2 * Real.log (k : ℝ)) ^ d := pow_le_pow_left₀ (by linarith) hlog_le_2k d
          _ = 2 ^ d * (Real.log (k : ℝ)) ^ d := mul_pow 2 (Real.log (k : ℝ)) d
    have hupow_le : u ^ (a - 1) ≤ 2 ^ (a - 1) * (k : ℝ) ^ (a - 1) := by
      calc u ^ (a - 1) ≤ (2 * (k : ℝ)) ^ (a - 1) := pow_le_pow_left₀ hu_pos.le hu_le_2k (a - 1)
        _ = 2 ^ (a - 1) * (k : ℝ) ^ (a - 1) := mul_pow 2 (k : ℝ) (a - 1)
    have hnn : 0 ≤ F'' u := by
      dsimp only [F'']
      have := hu_pos.le
      have := hlog_ge1
      positivity
    rw [Real.norm_of_nonneg hnn]
    have hp0 := hlog_pow_le d le_rfl
    have hp1 := hlog_pow_le (d - 1) (by omega)
    have hp2 := hlog_pow_le (d - 2) (by omega)
    have hB : u ^ (a - 1) * (Real.log u) ^ d ≤
        2 ^ (a - 1) * 2 ^ d * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) := by
      have := mul_le_mul hupow_le hp0 (by positivity) (by positivity)
      linarith [this]
    have hB1 : u ^ (a - 1) * (Real.log u) ^ (d - 1) ≤
        2 ^ (a - 1) * 2 ^ d * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) := by
      have := mul_le_mul hupow_le hp1 (by positivity) (by positivity)
      linarith [this]
    have hB2 : u ^ (a - 1) * (Real.log u) ^ (d - 2) ≤
        2 ^ (a - 1) * 2 ^ d * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) := by
      have := mul_le_mul hupow_le hp2 (by positivity) (by positivity)
      linarith [this]
    dsimp only [F'', C0]
    nlinarith [show (0 : ℝ) ≤ ((a : ℝ) + 1) * (a : ℝ) by positivity,
      show (0 : ℝ) ≤ (d : ℝ) * (2 * (a : ℝ) + 1) by positivity,
      show (0 : ℝ) ≤ (d : ℝ) * ((d - 1 : ℕ) : ℝ) by positivity]
  let G : ℝ → ℝ := fun h ↦ F ((k : ℝ) + h) + F ((k : ℝ) - h) - 2 * F (k : ℝ)
  let G' : ℝ → ℝ := fun h ↦ F' ((k : ℝ) + h) - F' ((k : ℝ) - h)
  have hG_deriv : ∀ h ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (G' h) h := fun h hh ↦ by
    have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hp_pos : 0 < (k : ℝ) + h := by linarith [hh.1]
    have hm_pos : 0 < (k : ℝ) - h := by linarith [hh.2]
    have hdp := (hF_deriv ((k : ℝ) + h) hp_pos).comp h ((hasDerivAt_id h).const_add (k : ℝ))
    have hdm := (hF_deriv ((k : ℝ) - h) hm_pos).comp h ((hasDerivAt_id h).const_sub (k : ℝ))
    have hdc := hasDerivAt_const h (2 * F (k : ℝ))
    refine ((hdp.add hdm).sub hdc).congr_deriv ?_
    dsimp only [G']; ring
  have hG'_bd : ∀ h ∈ Set.Icc (0 : ℝ) 1,
      ‖G' h‖ ≤ (2 * C0) * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) := fun h hh ↦ by
    have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiff : ∀ u ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1), DifferentiableAt ℝ F' u :=
      fun u hu ↦ (hF'_deriv u (by linarith [hu.1])).differentiableAt
    have hbd : ∀ u ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1),
        ‖deriv F' u‖ ≤ C0 * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) := fun u hu ↦ by
      rw [(hF'_deriv u (by linarith [hu.1])).deriv]
      exact hF''_bd u hu
    have hmvt := (convex_Icc ((k : ℝ) - 1) ((k : ℝ) + 1)).norm_image_sub_le_of_norm_deriv_le
      hdiff hbd
      (⟨by linarith [hh.2], by linarith [hh.1]⟩ : (k : ℝ) - h ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1))
      (⟨by linarith [hh.1], by linarith [hh.2]⟩ : (k : ℝ) + h ∈ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1))
    rw [show ‖((k : ℝ) + h) - ((k : ℝ) - h)‖ = 2 * h by
      rw [show ((k : ℝ) + h) - ((k : ℝ) - h) = 2 * h by ring,
        Real.norm_of_nonneg (by linarith [hh.1])]] at hmvt
    have hnn : 0 ≤ C0 * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) := by
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ (k : ℝ))
      dsimp only [C0]; positivity
    calc ‖G' h‖ ≤ C0 * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) * (2 * h) := hmvt
      _ ≤ C0 * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) * (2 * 1) := by
        gcongr; exact hh.2
      _ = (2 * C0) * ((k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d) := by ring
  have hmvtG := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun h hh ↦ (hG_deriv h hh).differentiableAt)
    (fun h hh ↦ by rw [(hG_deriv h hh).deriv]; exact hG'_bd h hh)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hG0 : G 0 = 0 := by simp only [G, add_zero, sub_zero]; ring
  have hG1 : G 1 = -secondDiffPowLog a d k := by
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk_add : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    dsimp only [G, F, secondDiffPowLog]
    rw [hk_sub, hk_add]
    ring
  rw [hG0, sub_zero, hG1, norm_neg, sub_zero, norm_one, mul_one] at hmvtG
  exact hmvtG.trans_eq (by dsimp only [C0]; ring)

/-- Section 6 finite-difference bound (`BivariateAsymptoticsV1.tex:1644`):
for $a \ge 1$ and $d \in \mathbb{N}$,
$$2 f(k) - f(k-1) - f(k+1) = O\bigl(k^{a-1}(\ln k)^d\bigr)$$
as $k \to \infty$, where $f(k) = k^{a+1}(\ln k)^d$. -/
theorem secondDiffPowLog_isBigO {a d : ℕ} (ha : 1 ≤ a) :
    secondDiffPowLog a d =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d := by
  set C : ℝ :=
    2 * ((a + 1 : ℝ) * a + (d : ℝ) * (2 * a + 1) + (d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
      2 ^ (a - 1) * 2 ^ d
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 4] with k hk
  have hbd := secondDiffPowLog_bound_of_ge_four (d := d) ha hk
  have hnn : 0 ≤ (k : ℝ) ^ (a - 1) * (Real.log (k : ℝ)) ^ d := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ (k : ℝ))
    positivity
  rwa [Real.norm_of_nonneg hnn]

/-! ### Vanishing of $n^{(\ell - 1)/\ell} \Upsilon_{n,\mathrm{err}}$ and Section 6 asymptotic -/

/-- Correction second-difference term $\Upsilon_{n,\mathrm{err}}$ arising from
$k\,\mathscr{E}_\ell(k / n)$. -/
noncomputable def upsilonErr (ℓ n k : ℕ) : ℝ :=
  2 * ((k : ℝ) * starrCorr ℓ ((k : ℝ) / (n : ℝ))) -
    ((k - 1 : ℕ) : ℝ) * starrCorr ℓ (((k - 1 : ℕ) : ℝ) / (n : ℝ)) -
    ((k + 1 : ℕ) : ℝ) * starrCorr ℓ (((k + 1 : ℕ) : ℝ) / (n : ℝ))

theorem upsilonErr_def (ℓ n k : ℕ) :
    upsilonErr ℓ n k =
      2 * ((k : ℝ) * starrCorr ℓ ((k : ℝ) / (n : ℝ))) -
        ((k - 1 : ℕ) : ℝ) * starrCorr ℓ (((k - 1 : ℕ) : ℝ) / (n : ℝ)) -
        ((k + 1 : ℕ) : ℝ) * starrCorr ℓ (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by rfl

@[simp]
theorem upsilonErr_apply (ℓ n k : ℕ) :
    upsilonErr ℓ n k =
      2 * ((k : ℝ) * starrCorr ℓ ((k : ℝ) / (n : ℝ))) -
        ((k - 1 : ℕ) : ℝ) * starrCorr ℓ (((k - 1 : ℕ) : ℝ) / (n : ℝ)) -
        ((k + 1 : ℕ) : ℝ) * starrCorr ℓ (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by rfl

private lemma tendsto_log_pow_mul_rpow_neg_zero (m : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-r)) atTop (𝓝 0) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [Function.comp_def] using (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
  have hlog : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x ^ (r / ((m : ℝ) + 1))) :=
    isLittleO_log_rpow_atTop (by positivity)
  have hpow : (fun x : ℝ ↦ (Real.log x) ^ m) =o[atTop]
      (fun x : ℝ ↦ (x ^ (r / ((m : ℝ) + 1))) ^ m) :=
    hlog.pow (Nat.pos_of_ne_zero hm)
  have hcomp : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (r * ((m : ℝ) / ((m : ℝ) + 1)))) := by
    refine (hpow.comp_tendsto tendsto_natCast_atTop_atTop).congr'
      (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    dsimp only [Function.comp_def]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (r / ((m : ℝ) + 1))) m, ← Real.rpow_mul hn_nn]
    congr 1; ring
  have hrpow : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-r)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(r / ((m : ℝ) + 1)))) := by
    have hm' := hcomp.mul_isBigO (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-r)) atTop)
    refine hm'.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_add hn_pos]
    congr 1; field_simp; ring
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(r / ((m : ℝ) + 1)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  exact (isLittleO_one_iff (F := ℝ)).mp (hrpow.trans ((isLittleO_one_iff (F := ℝ)).mpr hlim))

private lemma tendsto_rpow_mul_log_pow_mul_secondDiff_zero {ℓ a d e : ℕ} (hℓ : 2 ≤ ℓ)
    (ha : 1 ≤ a) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (Real.log (n : ℝ)) ^ e *
        ((n : ℝ) ^ (-(a : ℤ)) * secondDiffPowLog a d (k n))) atTop (𝓝 0) := by
  have hk_top : Tendsto k atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_kn_natCast_atTop hℓ hs0 hk).eventually_ge_atTop (M : ℝ))
      exact ⟨N, fun n hn ↦ by exact_mod_cast hN n hn⟩
  obtain ⟨C₀, hC₀⟩ := isBigO_iff.mp ((secondDiffPowLog_isBigO (d := d) ha).comp_tendsto hk_top)
  set C : ℝ := max C₀ 1
  have hC : ∀ᶠ n : ℕ in atTop,
      ‖secondDiffPowLog a d (k n)‖ ≤ C * ‖(k n : ℝ) ^ (a - 1) * (Real.log (k n : ℝ)) ^ d‖ := by
    filter_upwards [hC₀] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hk_le_rpow : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hk.eventually (Iio_mem_nhds hs1)] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : 0 < (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) :=
      Real.rpow_pos_of_pos hn_pos _
    exact ((div_lt_one hrpow_pos).mp hlt).le
  have hbd : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (Real.log (n : ℝ)) ^ e *
        ((n : ℝ) ^ (-(a : ℤ)) * secondDiffPowLog a d (k n))‖ ≤
      C * ((Real.log (n : ℝ)) ^ (e + d) * (n : ℝ) ^ (-((a : ℝ) / (ℓ : ℝ)))) := by
    have hkn_bd := eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk
    filter_upwards [eventually_ge_atTop 3, hkn_bd, hk_le_rpow, hC] with
      n hn3 ⟨hk_pos, hkn⟩ hk_rpow hL
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk_pos
    have hk_le_n : (k n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      exact Real.log_le_log (Real.exp_pos 1)
        ((lt_trans Real.exp_one_lt_d9 (by norm_num)).le.trans h3)
    have hlogk_nn : 0 ≤ Real.log (k n : ℝ) := Real.log_nonneg hk_ge1
    have hlogk_le : Real.log (k n : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hk_le_n
    have hpow_kn : (k n : ℝ) ^ (a - 1) ≤ ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) ^ (a - 1) :=
      pow_le_pow_left₀ (by positivity) hk_rpow (a - 1)
    have hlogk_pow : (Real.log (k n : ℝ)) ^ d ≤ (Real.log (n : ℝ)) ^ d :=
      pow_le_pow_left₀ hlogk_nn hlogk_le d
    have hL_abs : |secondDiffPowLog a d (k n)| ≤
        C * ((k n : ℝ) ^ (a - 1) * (Real.log (k n : ℝ)) ^ d) := by
      have hkn_pow_nn : 0 ≤ (k n : ℝ) ^ (a - 1) := by positivity
      have hlog_pow_nn : 0 ≤ (Real.log (k n : ℝ)) ^ d := pow_nonneg hlogk_nn d
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn_pow_nn,
        abs_of_nonneg hlog_pow_nn] at hL
    have hrpow_prod :
        (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (n : ℝ) ^ (-(a : ℤ)) *
          ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) ^ (a - 1) =
          (n : ℝ) ^ (-((a : ℝ) / (ℓ : ℝ))) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) (a - 1),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_intCast (n : ℝ) (-(a : ℤ)),
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1
      have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
      rw [Int.cast_neg, Int.cast_natCast, ha_sub]
      field_simp [hℓ_pos.ne']; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      abs_of_nonneg (pow_nonneg (by linarith) e),
      abs_of_nonneg (zpow_nonneg hn_pos.le _)]
    calc (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (Real.log (n : ℝ)) ^ e *
          ((n : ℝ) ^ (-(a : ℤ)) * |secondDiffPowLog a d (k n)|)
        ≤ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (Real.log (n : ℝ)) ^ e *
            ((n : ℝ) ^ (-(a : ℤ)) * (C * ((k n : ℝ) ^ (a - 1) * (Real.log (k n : ℝ)) ^ d))) := by
          gcongr
      _ ≤ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (Real.log (n : ℝ)) ^ e *
            ((n : ℝ) ^ (-(a : ℤ)) * (C * (((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) ^ (a - 1) *
              (Real.log (n : ℝ)) ^ d))) := by gcongr
      _ = C * (((Real.log (n : ℝ)) ^ e * (Real.log (n : ℝ)) ^ d) *
            ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (n : ℝ) ^ (-(a : ℤ)) *
              ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) ^ (a - 1))) := by ring
      _ = C * ((Real.log (n : ℝ)) ^ (e + d) * (n : ℝ) ^ (-((a : ℝ) / (ℓ : ℝ)))) := by
          rw [← pow_add, hrpow_prod]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlim := (tendsto_log_pow_mul_rpow_neg_zero (e + d) (div_pos ha_pos hℓ_pos)).const_mul C
  rw [mul_zero] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd

/-- Error second-difference vanishing $\lim_{n \to \infty} n^{(\ell - 1)/\ell}
\Upsilon_{n,\mathrm{err}} = 0$ for all $\ell \ge 2$ along $k_n \sim s\,n^{(\ell - 1)/\ell}$. -/
theorem tendsto_rpow_mul_upsilonErr_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * upsilonErr ℓ n (k n))
      atTop (𝓝 0) := by
  have hk_top := tendsto_kn_natCast_atTop hℓ hs0 hk
  rcases Nat.lt_or_ge ℓ 4 with hlt4 | hℓ4
  · have h23 : ℓ = 2 ∨ ℓ = 3 := by omega
    rcases h23 with rfl | rfl
    · have ht1 := (tendsto_rpow_mul_log_pow_mul_secondDiff_zero (ℓ := 2) (a := 1) (d := 1)
        (e := 0) hℓ (by decide) hs0 hs1 hk).const_mul constI1Log
      have ht2 := (tendsto_rpow_mul_log_pow_mul_secondDiff_zero (ℓ := 2) (a := 1) (d := 0)
        (e := 1) hℓ (by decide) hs0 hs1 hk).const_mul constI1Log
      have ht3 := (tendsto_rpow_mul_log_pow_mul_secondDiff_zero (ℓ := 2) (a := 1) (d := 0)
        (e := 0) hℓ (by decide) hs0 hs1 hk).const_mul constI1
      have htot := (ht1.sub ht2).add ht3
      simp only [mul_zero, sub_zero, add_zero] at htot
      refine htot.congr' ?_
      filter_upwards [hk_top.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hk2 hn1
      have hkn_ge2 : 2 ≤ k n := by exact_mod_cast hk2
      have hkp : (0 : ℝ) < (k n : ℝ) := by positivity
      have hkm : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k n - 1)
      have hks : (0 : ℝ) < ((k n + 1 : ℕ) : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [upsilonErr_apply, starrCorr_two, starrCorrTwo_apply,
        Real.log_div hkp.ne' hn_pos.ne', Real.log_div hkm.ne' hn_pos.ne',
        Real.log_div hks.ne' hn_pos.ne', secondDiffPowLog_def, pow_zero, pow_one, mul_one,
        zpow_neg, zpow_natCast, Nat.cast_ofNat]
      field_simp [hn_pos.ne']
      ring
    · have hk3 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((3 : ℝ) - 1) / (3 : ℝ)))
          atTop (𝓝 s) := hk
      have ht1 := (tendsto_rpow_mul_log_pow_mul_secondDiff_zero (ℓ := 3) (a := 1) (d := 0)
        (e := 0) hℓ (by decide) hs0 hs1 hk3).const_mul constJ1
      have ht2 := (tendsto_rpow_mul_log_pow_mul_secondDiff_zero (ℓ := 3) (a := 2) (d := 1)
        (e := 0) hℓ (by decide) hs0 hs1 hk3).const_mul constJ2Log
      have ht3 := (tendsto_rpow_mul_log_pow_mul_secondDiff_zero (ℓ := 3) (a := 2) (d := 0)
        (e := 1) hℓ (by decide) hs0 hs1 hk3).const_mul constJ2Log
      have ht4 := (tendsto_rpow_mul_log_pow_mul_secondDiff_zero (ℓ := 3) (a := 2) (d := 0)
        (e := 0) hℓ (by decide) hs0 hs1 hk3).const_mul constJ2
      have htot := ((ht1.add ht2).sub ht3).add ht4
      simp only [mul_zero, add_zero, sub_zero] at htot
      refine htot.congr' ?_
      filter_upwards [hk_top.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hk2 hn1
      have hkn_ge2 : 2 ≤ k n := by exact_mod_cast hk2
      have hkp : (0 : ℝ) < (k n : ℝ) := by positivity
      have hkm : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k n - 1)
      have hks : (0 : ℝ) < ((k n + 1 : ℕ) : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [upsilonErr_apply, starrCorr_three, starrCorrThree_apply,
        Real.log_div hkp.ne' hn_pos.ne', Real.log_div hkm.ne' hn_pos.ne',
        Real.log_div hks.ne' hn_pos.ne', secondDiffPowLog_def, pow_zero, pow_one, mul_one,
        zpow_neg, zpow_natCast, Nat.cast_ofNat]
      field_simp [hn_pos.ne']
      ring
  · have hsum : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (ℓ - 1),
        constH ℓ j * ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
          ((n : ℝ) ^ (-(j : ℤ)) * secondDiffPowLog j 0 (k n)))) atTop (𝓝 0) := by
      have hz : (∑ _j ∈ Finset.Icc 1 (ℓ - 1), (0 : ℝ)) = 0 := by simp
      rw [← hz]
      refine tendsto_finsetSum _ fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      simpa only [pow_zero, mul_one, mul_zero] using
        (tendsto_rpow_mul_log_pow_mul_secondDiff_zero hℓ hj1 hs0 hs1 hk (d := 0)
          (e := 0)).const_mul (constH ℓ j)
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [upsilonErr_apply, starrCorr_of_four_le hℓ4, starrCorrHigh_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, secondDiffPowLog_def, pow_zero, mul_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zpow_neg, zpow_natCast, div_pow, div_pow, div_pow]
    simp only [pow_succ]
    field_simp [hn_ne]

/-- Exact second-difference formula for Starr's logarithmic asymptotic approximation when
$k \ge 1$. -/
theorem starrAsympSecondDiff_eq (ℓ n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    let F : ℕ → ℝ := fun m ↦
      Real.log (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) + Real.log ((n - 1).factorial : ℝ) +
        starrMainTerm ℓ n m + (m : ℝ) * starrCorr ℓ ((m : ℝ) / (n : ℝ))
    2 * F k - F (k - 1) - F (k + 1) = (ℓ : ℝ) * upsilonMain k + upsilonErr ℓ n k := by
  intro F
  have hmain := starrMainTerm_secondDiff ℓ n hk
  dsimp only [F, upsilonErr]
  linarith

/-- Full Section 6 asymptotic for the second difference of Starr's logarithmic approximation:
$$n^{(\ell - 1)/\ell} \bigl(\ell\,\Upsilon_{n,\mathrm{main}} + \Upsilon_{n,\mathrm{err}}\bigr)
\longrightarrow \ell s^{-1}$$
as $n \to \infty$. -/
theorem tendsto_rpow_mul_starrSecondDiff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
      ((ℓ : ℝ) * upsilonMain (k n) + upsilonErr ℓ n (k n))) atTop (𝓝 ((ℓ : ℝ) * s⁻¹)) := by
  have h1 := (tendsto_rpow_mul_upsilonMain hℓ hs0 hk).const_mul (ℓ : ℝ)
  have h2 := tendsto_rpow_mul_upsilonErr_zero hℓ hs0 hs1 hk
  have htot := h1.add h2
  rw [add_zero] at htot
  refine htot.congr fun n ↦ by ring

end Papers.arxiv_2506_06894
