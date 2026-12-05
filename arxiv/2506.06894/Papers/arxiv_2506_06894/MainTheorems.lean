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

public import PaperLib.Combinatorics.Enumerative.CommutingPermutations
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.DeltaExpansions
public import Papers.arxiv_2506_06894.LogConvexity
public import Papers.arxiv_2506_06894.SaddleParams
public import Papers.arxiv_2506_06894.SaddlePoint

/-!
# Main Asymptotic Theorems for Commuting Permutation Orbit Counts

This module proves the three main asymptotic theorems of Abdelmalek Abdesselam, *Proof of a
conjecture by Starr and log-concavity
for random commuting permutations* (`arXiv:2506.06894v1`), under standard Lean axioms. Combining the
double Cauchy contour decomposition with the saddle-point integral
asymptotic $n \mathscr{I}_n \to \frac{\sqrt{\ell - 1}}{2\pi}$ (`SaddlePoint.lean`) and the
explicit $\Delta_n$ remainder expansions for $\ell \ge 4$, $\ell = 2$, and $\ell = 3$
(`DeltaExpansions.lean`), we establish both the ratio limits and `Asymptotics.IsEquivalent` forms,
together with logarithmic asymptotic expansions and eventual positivity for all $\ell \ge 2$.

## Main declarations

- `Papers.arxiv_2506_06894.eventually_one_le_le_of_tendsto`,
  `Papers.arxiv_2506_06894.tendsto_commutingOrbitCount_div_starr_of_delta`,
  `Papers.arxiv_2506_06894.tendsto_log_commutingOrbitCount_sub_starr_of_delta`: master assembly
  lemmas for any correction $\mathrm{corr}$ with $k_n(\Delta_n - \mathrm{corr}(k_n / n)) \to 0$.
- `Papers.arxiv_2506_06894.tendsto_commutingOrbitCount_div_starrHigh`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_isEquivalent_starrHigh`,
  `Papers.arxiv_2506_06894.tendsto_log_commutingOrbitCount_sub_starrHigh`: $\ell \ge 4$.
- `Papers.arxiv_2506_06894.tendsto_commutingOrbitCount_div_starrTwo`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_isEquivalent_starrTwo`,
  `Papers.arxiv_2506_06894.tendsto_log_commutingOrbitCount_sub_starrTwo`: $\ell = 2$.
- `Papers.arxiv_2506_06894.tendsto_commutingOrbitCount_div_starrThree`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_isEquivalent_starrThree`,
  `Papers.arxiv_2506_06894.tendsto_log_commutingOrbitCount_sub_starrThree`: $\ell = 3$.
- `Papers.arxiv_2506_06894.starrCorr`,
  `Papers.arxiv_2506_06894.tendsto_kn_mul_starrDelta_sub_starrCorr`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_eventually_pos`,
  `Papers.arxiv_2506_06894.tendsto_commutingOrbitCount_div_starr`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_isEquivalent_starr`,
  `Papers.arxiv_2506_06894.tendsto_log_commutingOrbitCount_sub_starr`: unified $\ell \ge 2$
  correction, eventual positivity, and asymptotic expansions.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 43--75:
  `Papers.arxiv_2506_06894.tendsto_commutingOrbitCount_div_starrHigh`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_isEquivalent_starrHigh`,
  `Papers.arxiv_2506_06894.tendsto_log_commutingOrbitCount_sub_starrHigh`.
- Lines 81--96:
  `Papers.arxiv_2506_06894.tendsto_commutingOrbitCount_div_starrTwo`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_isEquivalent_starrTwo`,
  `Papers.arxiv_2506_06894.tendsto_log_commutingOrbitCount_sub_starrTwo`.
- Lines 101--117:
  `Papers.arxiv_2506_06894.tendsto_commutingOrbitCount_div_starrThree`,
  `Papers.arxiv_2506_06894.commutingOrbitCount_isEquivalent_starrThree`,
  `Papers.arxiv_2506_06894.tendsto_log_commutingOrbitCount_sub_starrThree`.
- Lines 384--390 and 1310--1601: master assembly lemmas.

## Formalization Notes

As recorded in `Defs.lean` and `DeltaExpansions.lean`, the $\ell = 3$ asymptotic formula
(`starrCorrThree`) uses the repaired $+ J_2 u^2$ term and $-4(\ln 2)$ coefficient matching the
asymptotic iteration of $\Delta_n$, rather than the printed $+ J_2 u$ on line 115 and
$-2(\ln 2)$ on line 267 of `BivariateAsymptoticsV1.tex`.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Filter Topology

/-! ### Master assembly lemmas -/

/-- Along $k_n \sim s\, n^{(\ell - 1)/\ell}$ with $\ell \ge 2$ and $s \in (0, 1)$, we have
$1 \le k_n \le n$ for all sufficiently large $n$. -/
theorem eventually_one_le_le_of_tendsto {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ)))
      atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ k n ≤ n :=
  (eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk).mono fun _ ⟨hk0, hkn⟩ ↦ ⟨hk0, hkn.le⟩

/-- Master asymptotic ratio for $A(\ell, n, k_n)$ given a correction function $\mathrm{corr}$
satisfying $k_n (\Delta_n - \mathrm{corr}(k_n / n)) \to 0$. -/
theorem tendsto_commutingOrbitCount_div_starr_of_delta {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s))
    (corr : ℝ → ℝ)
    (hDelta : Tendsto (fun n : ℕ ↦
      (k n : ℝ) * (starrDelta ℓ n (k n) - corr ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) /
        ((Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm ℓ n (k n) + (k n : ℝ) * corr ((k n : ℝ) / (n : ℝ)))))
      atTop (𝓝 1) := by
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < ℓ))
  have hc_pos : 0 < Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) :=
    div_pos (Real.sqrt_pos.mpr hℓ1_pos) (by positivity)
  have hexp : Tendsto (fun n : ℕ ↦
      Real.exp ((k n : ℝ) * (starrDelta ℓ n (k n) - corr ((k n : ℝ) / (n : ℝ)))))
      atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hDelta
    rwa [Real.exp_zero] at h
  have hI : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * (saddleIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))).re) /
        (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi))) atTop (𝓝 1) := by
    have h := (tendsto_n_mul_saddleIntegral hℓ hs0 hs1 hk).div_const
      (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi))
    rwa [div_self hc_pos.ne'] at h
  have hprod := hexp.mul hI
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have hn_pos : 0 < n := lt_trans hk_pos hkn
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hρ_pos : 0 < saddleRho ℓ n (k n) := saddleRho_pos hℓ hk_pos hkn
  have hcauchy := congrArg Complex.re
    (commutingOrbitCount_div_factorial_eq_mul_saddleIntegral (by omega : 1 ≤ ℓ) hkn.le
      ht_pos hρ_pos)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re, Complex.re_ofReal_mul] at hcauchy
  have hM_pos : 0 < contourMaxModulus ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) := by
    rw [contourMaxModulus_eq ℓ n (k n) ht_pos hρ_pos]
    exact Real.exp_pos _
  have hM_eq :
      contourMaxModulus ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n)) =
        Real.exp (starrMainTerm ℓ n (k n) + (k n : ℝ) * starrDelta ℓ n (k n)) := by
    rw [← log_contourMaxModulus_eq_starrMainTerm_add hℓ hk_pos hkn, Real.exp_log hM_pos]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn_pos.ne').symm
  have hfac_pred_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))).ne'
  set C : ℝ := Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)
  set F : ℝ := ((n - 1).factorial : ℝ)
  set E₁ : ℝ := starrMainTerm ℓ n (k n) + (k n : ℝ) * starrDelta ℓ n (k n)
  set E₂ : ℝ := starrMainTerm ℓ n (k n) + (k n : ℝ) * corr ((k n : ℝ) / (n : ℝ))
  set I : ℝ :=
    (n : ℝ) * (saddleIntegral ℓ n (k n) (saddleT ℓ n (k n)) (saddleRho ℓ n (k n))).re
  have hA_eq : (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) = F * Real.exp E₁ * I := by
    rw [hM_eq] at hcauchy
    have hmul := congrArg (· * (n.factorial : ℝ)) hcauchy
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
    rw [div_mul_cancel₀ _ hfac_ne, hfac] at hmul
    dsimp only [F, E₁, I]
    linear_combination hmul
  have hexp_sub : Real.exp E₁ / Real.exp E₂ =
      Real.exp ((k n : ℝ) * (starrDelta ℓ n (k n) - corr ((k n : ℝ) / (n : ℝ)))) := by
    rw [← Real.exp_sub]
    dsimp only [E₁, E₂]
    congr 1; ring
  change Real.exp ((k n : ℝ) * (starrDelta ℓ n (k n) - corr ((k n : ℝ) / (n : ℝ)))) * (I / C) =
    (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) / (C * F * Real.exp E₂)
  rw [hA_eq, ← hexp_sub, div_mul_div_comm,
    show F * Real.exp E₁ * I = Real.exp E₁ * I * F by ring,
    show C * F * Real.exp E₂ = Real.exp E₂ * C * F by ring, mul_div_mul_right _ _ hfac_pred_ne]

private lemma commutingOrbitCount_eventually_pos_of_delta {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s))
    (corr : ℝ → ℝ)
    (hDelta : Tendsto (fun n : ℕ ↦
      (k n : ℝ) * (starrDelta ℓ n (k n) - corr ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 0 < Equiv.Perm.commutingOrbitCount ℓ n (k n) := by
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < ℓ))
  have hdiv := (tendsto_commutingOrbitCount_div_starr_of_delta hℓ hs0 hs1 hk corr hDelta).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hdiv] with n hn
  have hden_pos : 0 < (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
      Real.exp (starrMainTerm ℓ n (k n) + (k n : ℝ) * corr ((k n : ℝ) / (n : ℝ))) :=
    mul_pos (mul_pos (div_pos (Real.sqrt_pos.mpr hℓ1_pos) (by positivity))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _)
  exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right hden_pos).mp hn)

/-- Logarithmic asymptotic for $A(\ell, n, k_n)$ given a correction function $\mathrm{corr}$
satisfying $k_n (\Delta_n - \mathrm{corr}(k_n / n)) \to 0$. -/
theorem tendsto_log_commutingOrbitCount_sub_starr_of_delta {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s))
    (corr : ℝ → ℝ)
    (hDelta : Tendsto (fun n : ℕ ↦
      (k n : ℝ) * (starrDelta ℓ n (k n) - corr ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      Real.log (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) -
        (Real.log (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) +
          Real.log ((n - 1).factorial : ℝ) + starrMainTerm ℓ n (k n) +
          (k n : ℝ) * corr ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0) := by
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_commutingOrbitCount_div_starr_of_delta hℓ hs0 hs1 hk corr hDelta)
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < ℓ))
  filter_upwards [commutingOrbitCount_eventually_pos_of_delta hℓ hs0 hs1 hk corr hDelta] with
    n hpos
  have hA_ne : (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  have hc_ne : Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi) ≠ 0 :=
    (div_pos (Real.sqrt_pos.mpr hℓ1_pos) (by positivity)).ne'
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))).ne'
  have hexp_ne : Real.exp (starrMainTerm ℓ n (k n) +
      (k n : ℝ) * corr ((k n : ℝ) / (n : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [Function.comp_def]
  rw [Real.log_div hA_ne (mul_ne_zero (mul_ne_zero hc_ne hfac_ne) hexp_ne),
    Real.log_mul (mul_ne_zero hc_ne hfac_ne) hexp_ne, Real.log_mul hc_ne hfac_ne, Real.log_exp]
  ring

/-! ### Main asymptotic theorems for $\ell \ge 4$, $\ell = 2$, and $\ell = 3$ -/

/-- Ratio asymptotic of Starr's conjecture for $\ell \ge 4$. -/
theorem tendsto_commutingOrbitCount_div_starrHigh {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) /
        ((Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm ℓ n (k n) +
            (k n : ℝ) * starrCorrHigh ℓ ((k n : ℝ) / (n : ℝ))))) atTop (𝓝 1) :=
  tendsto_commutingOrbitCount_div_starr_of_delta (by omega) hs0 hs1 hk (starrCorrHigh ℓ)
    (tendsto_kn_mul_starrDelta_sub_starrCorrHigh hℓ hs0 hs1 hk)

/-- Asymptotic equivalence of Starr's conjecture for $\ell \ge 4$. -/
theorem commutingOrbitCount_isEquivalent_starrHigh {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    (fun n : ℕ ↦ (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm ℓ n (k n) +
            (k n : ℝ) * starrCorrHigh ℓ ((k n : ℝ) / (n : ℝ)))) :=
  isEquivalent_of_tendsto_one (tendsto_commutingOrbitCount_div_starrHigh hℓ hs0 hs1 hk)

/-- Logarithmic asymptotic of Starr's conjecture for $\ell \ge 4$. -/
theorem tendsto_log_commutingOrbitCount_sub_starrHigh {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      Real.log (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) -
        (Real.log (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) +
          Real.log ((n - 1).factorial : ℝ) + starrMainTerm ℓ n (k n) +
          (k n : ℝ) * starrCorrHigh ℓ ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0) :=
  tendsto_log_commutingOrbitCount_sub_starr_of_delta (by omega) hs0 hs1 hk (starrCorrHigh ℓ)
    (tendsto_kn_mul_starrDelta_sub_starrCorrHigh hℓ hs0 hs1 hk)

private lemma prefactor_two_eq :
    Real.sqrt (((2 : ℕ) : ℝ) - 1) / (2 * Real.pi) = 1 / (2 * Real.pi) := by norm_num

private lemma tendsto_rpow_two_cast {s : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ))) atTop (𝓝 s) := by
  simp only [show ((2 : ℝ) - 1) / (2 : ℝ) = (1 / 2 : ℝ) by norm_num]; exact hk

/-- Ratio asymptotic for pairs of commuting permutations, $\ell = 2$. -/
theorem tendsto_commutingOrbitCount_div_starrTwo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      (Equiv.Perm.commutingOrbitCount 2 n (k n) : ℝ) /
        ((1 / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm 2 n (k n) +
            (k n : ℝ) * starrCorrTwo ((k n : ℝ) / (n : ℝ))))) atTop (𝓝 1) := by
  have h := tendsto_commutingOrbitCount_div_starr_of_delta (by decide : 2 ≤ 2) hs0 hs1
    (tendsto_rpow_two_cast hk) starrCorrTwo
    (tendsto_kn_mul_starrDelta_sub_starrCorrTwo hs0 hs1 hk)
  simp_rw [prefactor_two_eq] at h; exact h

/-- Asymptotic equivalence for pairs of commuting permutations, $\ell = 2$. -/
theorem commutingOrbitCount_isEquivalent_starrTwo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 s)) :
    (fun n : ℕ ↦ (Equiv.Perm.commutingOrbitCount 2 n (k n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (1 / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm 2 n (k n) +
            (k n : ℝ) * starrCorrTwo ((k n : ℝ) / (n : ℝ)))) :=
  isEquivalent_of_tendsto_one (tendsto_commutingOrbitCount_div_starrTwo hs0 hs1 hk)

/-- Logarithmic asymptotic for pairs of commuting permutations, $\ell = 2$. -/
theorem tendsto_log_commutingOrbitCount_sub_starrTwo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      Real.log (Equiv.Perm.commutingOrbitCount 2 n (k n) : ℝ) -
        (Real.log (1 / (2 * Real.pi)) + Real.log ((n - 1).factorial : ℝ) +
          starrMainTerm 2 n (k n) + (k n : ℝ) * starrCorrTwo ((k n : ℝ) / (n : ℝ))))
      atTop (𝓝 0) := by
  have h := tendsto_log_commutingOrbitCount_sub_starr_of_delta (by decide : 2 ≤ 2) hs0 hs1
    (tendsto_rpow_two_cast hk) starrCorrTwo
    (tendsto_kn_mul_starrDelta_sub_starrCorrTwo hs0 hs1 hk)
  simp_rw [prefactor_two_eq] at h; exact h

private lemma prefactor_three_eq :
    Real.sqrt (((3 : ℕ) : ℝ) - 1) / (2 * Real.pi) = 1 / (Real.pi * Real.sqrt 2) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination Real.pi * hsq

private lemma tendsto_rpow_three_cast {s : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((3 : ℝ) - 1) / (3 : ℝ))) atTop (𝓝 s) := by
  simp only [show ((3 : ℝ) - 1) / (3 : ℝ) = (2 / 3 : ℝ) by norm_num]; exact hk

/-- Ratio asymptotic for triples of commuting permutations, $\ell = 3$. -/
theorem tendsto_commutingOrbitCount_div_starrThree {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      (Equiv.Perm.commutingOrbitCount 3 n (k n) : ℝ) /
        ((1 / (Real.pi * Real.sqrt 2)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm 3 n (k n) +
            (k n : ℝ) * starrCorrThree ((k n : ℝ) / (n : ℝ))))) atTop (𝓝 1) := by
  have h := tendsto_commutingOrbitCount_div_starr_of_delta (by decide : 2 ≤ 3) hs0 hs1
    (tendsto_rpow_three_cast hk) starrCorrThree
    (tendsto_kn_mul_starrDelta_sub_starrCorrThree hs0 hs1 hk)
  simp_rw [prefactor_three_eq] at h; exact h

/-- Asymptotic equivalence for commuting permutation triples, $\ell = 3$. -/
theorem commutingOrbitCount_isEquivalent_starrThree {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) :
    (fun n : ℕ ↦ (Equiv.Perm.commutingOrbitCount 3 n (k n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (1 / (Real.pi * Real.sqrt 2)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm 3 n (k n) +
            (k n : ℝ) * starrCorrThree ((k n : ℝ) / (n : ℝ)))) :=
  isEquivalent_of_tendsto_one (tendsto_commutingOrbitCount_div_starrThree hs0 hs1 hk)

/-- Logarithmic asymptotic for triples of commuting permutations, $\ell = 3$. -/
theorem tendsto_log_commutingOrbitCount_sub_starrThree {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      Real.log (Equiv.Perm.commutingOrbitCount 3 n (k n) : ℝ) -
        (Real.log (1 / (Real.pi * Real.sqrt 2)) + Real.log ((n - 1).factorial : ℝ) +
          starrMainTerm 3 n (k n) + (k n : ℝ) * starrCorrThree ((k n : ℝ) / (n : ℝ))))
      atTop (𝓝 0) := by
  have h := tendsto_log_commutingOrbitCount_sub_starr_of_delta (by decide : 2 ≤ 3) hs0 hs1
    (tendsto_rpow_three_cast hk) starrCorrThree
    (tendsto_kn_mul_starrDelta_sub_starrCorrThree hs0 hs1 hk)
  simp_rw [prefactor_three_eq] at h; exact h

/-! ### Unified $\ell \ge 2$ correction function and logarithmic asymptotic -/

/-- Unified Starr correction $\mathscr{E}_\ell(u)$ for $\ell \ge 2$
(`starrCorrTwo`, `starrCorrThree`, `starrCorrHigh ℓ`). -/
noncomputable def starrCorr (ℓ : ℕ) (u : ℝ) : ℝ :=
  if ℓ = 2 then starrCorrTwo u else if ℓ = 3 then starrCorrThree u else starrCorrHigh ℓ u

/-- Definitional expansion of `starrCorr`. -/
theorem starrCorr_def (ℓ : ℕ) (u : ℝ) : starrCorr ℓ u =
    if ℓ = 2 then starrCorrTwo u else if ℓ = 3 then starrCorrThree u else starrCorrHigh ℓ u := by
  rfl

@[simp]
theorem starrCorr_two (u : ℝ) : starrCorr 2 u = starrCorrTwo u := by simp [starrCorr]

@[simp]
theorem starrCorr_three (u : ℝ) : starrCorr 3 u = starrCorrThree u := by simp [starrCorr]

@[simp]
theorem starrCorr_of_four_le {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (u : ℝ) :
    starrCorr ℓ u = starrCorrHigh ℓ u := by
  rw [starrCorr, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Unified remainder vanishing $\lim_{n \to \infty} k_n \bigl(\Delta_n - \mathscr{E}_\ell(k_n /
n)\bigr) = 0$ for all $\ell \ge 2$. -/
theorem tendsto_kn_mul_starrDelta_sub_starrCorr {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      (k n : ℝ) * (starrDelta ℓ n (k n) - starrCorr ℓ ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0) := by
  rcases Nat.lt_or_ge ℓ 4 with hlt4 | hℓ4
  · have h23 : ℓ = 2 ∨ ℓ = 3 := by omega
    rcases h23 with rfl | rfl
    · simp_rw [starrCorr_two]
      refine tendsto_kn_mul_starrDelta_sub_starrCorrTwo hs0 hs1 ?_
      simpa only [show (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num] using hk
    · simp_rw [starrCorr_three]
      refine tendsto_kn_mul_starrDelta_sub_starrCorrThree hs0 hs1 ?_
      simpa only [show (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = (2 / 3 : ℝ) by norm_num] using hk
  · simp_rw [starrCorr_of_four_le hℓ4]
    exact tendsto_kn_mul_starrDelta_sub_starrCorrHigh hℓ4 hs0 hs1 hk

/-- Eventual strict positivity $A(\ell, n, k_n) > 0$ along $k_n \sim s\, n^{(\ell - 1)/\ell}$
for every $\ell \ge 2$ and $s \in (0, 1)$. -/
theorem commutingOrbitCount_eventually_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop, 0 < Equiv.Perm.commutingOrbitCount ℓ n (k n) :=
  commutingOrbitCount_eventually_pos_of_delta hℓ hs0 hs1 hk (starrCorr ℓ)
    (tendsto_kn_mul_starrDelta_sub_starrCorr hℓ hs0 hs1 hk)

/-- Unified ratio asymptotic of Starr's conjecture for all $\ell \ge 2$. -/
theorem tendsto_commutingOrbitCount_div_starr {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) /
        ((Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm ℓ n (k n) +
            (k n : ℝ) * starrCorr ℓ ((k n : ℝ) / (n : ℝ))))) atTop (𝓝 1) :=
  tendsto_commutingOrbitCount_div_starr_of_delta hℓ hs0 hs1 hk (starrCorr ℓ)
    (tendsto_kn_mul_starrDelta_sub_starrCorr hℓ hs0 hs1 hk)

/-- Unified asymptotic equivalence of Starr's conjecture for all $\ell \ge 2$. -/
theorem commutingOrbitCount_isEquivalent_starr {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    (fun n : ℕ ↦ (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) * ((n - 1).factorial : ℝ) *
          Real.exp (starrMainTerm ℓ n (k n) +
            (k n : ℝ) * starrCorr ℓ ((k n : ℝ) / (n : ℝ)))) :=
  isEquivalent_of_tendsto_one (tendsto_commutingOrbitCount_div_starr hℓ hs0 hs1 hk)

/-- Unified logarithmic asymptotic of $A(\ell, n, k_n)$ for all $\ell \ge 2$. -/
theorem tendsto_log_commutingOrbitCount_sub_starr {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦
      Real.log (Equiv.Perm.commutingOrbitCount ℓ n (k n) : ℝ) -
        (Real.log (Real.sqrt ((ℓ : ℝ) - 1) / (2 * Real.pi)) +
          Real.log ((n - 1).factorial : ℝ) + starrMainTerm ℓ n (k n) +
          (k n : ℝ) * starrCorr ℓ ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0) :=
  tendsto_log_commutingOrbitCount_sub_starr_of_delta hℓ hs0 hs1 hk (starrCorr ℓ)
    (tendsto_kn_mul_starrDelta_sub_starrCorr hℓ hs0 hs1 hk)

end Papers.arxiv_2506_06894
