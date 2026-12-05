module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Maarten V. de Hoop, Youjun
   Deng, Ching-Lung Lin, Gen Nakamura, "Clustered Eigenvalue Problem for Glassy State Relaxation
   and Its Inverse Problem", arXiv:2509.16714, https://arxiv.org/abs/2509.16714v1, DOI:
   https://doi.org/10.1137/25m1767315. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2509_16714.ExplicitBounds

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.Polynomial

/-!
# Explicit Asymptotic Mode Threshold for Characteristic Roots

Explicit mode threshold $k_0 = R^{(N+2)/2} / \sqrt{m} + R^{(N+1)/2} / \sqrt{\epsilon} + 1$,
perturbation bounds $|(2k - 1)^{-2} f(\lambda)| \le m$ and
$|(2k - 1)^{-2} f'(\lambda)| \le \epsilon$ for $f(\lambda) = \lambda^2 \prod_{j=1}^N (\lambda +
r_j)$, and complete Rouché/Rolle root localization and bare-set inverse uniqueness for all spatial
modes $k \ge k_0$ (`arXiv:2509.16714v1`, `Loreti_problem_submitted_version.tex`).

## Main declarations

* `ebmExplicitThreshold`: explicit mode threshold
  $k_0 = R^{(N+2)/2} / \sqrt{m} + R^{(N+1)/2} / \sqrt{\epsilon} + 1$.
* `abs_eval_ebmPerturbPoly_and_derivative_le`: polynomial and derivative bounds
  $|f(\lambda)| \le R^{N+2}$ and $|f'(\lambda)| \le (N + 2) R^{N+1}$ on $[-r_N, a_1 + 1]$.
* `ebm_explicit_perturbation_bounds`: uniform bounds $|(2k - 1)^{-2} f(\lambda)| \le m$ and
  $|(2k - 1)^{-2} f'(\lambda)| \le \epsilon$ for $k \ge k_0$.
* `ebm_explicit_threshold_realization`: complete realization of mode-$k$ real and complex-conjugate
  root localization and simple spectrum for all $k \ge k_0$.
* `ebm_benchmark_explicit_threshold_unique`: benchmark specialization of two-mode bare-set inverse
  uniqueness for $k_1, k_2 \ge k_0$.

## Source correspondence

* Perturbation bounds and explicit mode threshold $k_0$ (`\label{lem6.4}`, `\eqref{n5.4}`):
  `ebmExplicitThreshold`, `abs_eval_ebmPerturbPoly_and_derivative_le`,
  `ebm_explicit_perturbation_bounds`.
* Explicit $k_0$ realization of mode-$k$ root localization (`\label{lem5.1}`, `\eqref{n5.5}`--
  `\eqref{n5.8}`): `ebm_explicit_threshold_realization`,
  `ebm_benchmark_explicit_threshold_unique`.

## Formalization Notes

None. (In the proof of `\label{lem6.4}`, line 800 writes $(N + 1) R^{N+1}$ for the degree-$(N + 2)$
derivative bound $(N + 2) R^{N+1}$; the stated formula for $k_0$ holds unmodified since
$(2 k_0 - 1)^2 > (16 N + 4) R^{N+1} / \epsilon \ge (N + 2) R^{N+1} / \epsilon$ for $N \ge 2$.)
-/

public section

namespace Papers.arxiv_2509_16714

section
open Polynomial

private lemma one_le_nat_of_one_lt_cast {k : ℕ} (h : (1 : ℝ) < (k : ℝ)) : 1 ≤ k := by
  by_contra! hk
  interval_cases k
  norm_num at h

/-- Explicit mode threshold
$k_0 = R^{(N+2)/2} / \sqrt{m} + R^{(N+1)/2} / \sqrt{\epsilon} + 1$ for $N \ge 2$. -/
noncomputable def ebmExplicitThreshold (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) : ℝ :=
  let R := ebmOuterBound D (by omega) r b
  let m := ebmValLowerConst D hN₂ r b
  let ε := ebmDerivLowerConst D hN₂ r b
  R ^ (((N : ℝ) + 2) / 2) / Real.sqrt m + R ^ (((N : ℝ) + 1) / 2) / Real.sqrt ε + 1

theorem ebmExplicitThreshold_def (D : ℝ) {N : ℕ} (hN₂ : 2 ≤ N) (r b : Fin N → ℝ) :
    ebmExplicitThreshold D hN₂ r b =
      (ebmOuterBound D (by omega) r b) ^ (((N : ℝ) + 2) / 2) /
          Real.sqrt (ebmValLowerConst D hN₂ r b) +
        (ebmOuterBound D (by omega) r b) ^ (((N : ℝ) + 1) / 2) /
          Real.sqrt (ebmDerivLowerConst D hN₂ r b) + 1 := by rfl

/-- Under $D > 0$, `StrictMono r`, $r_i > 0$, and $b_i > 0$, `1 < ebmExplicitThreshold D hN₂ r b`.
-/
theorem one_lt_ebmExplicitThreshold {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N) {r b : Fin N → ℝ}
    (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    1 < ebmExplicitThreshold D hN₂ r b := by
  have hR := (one_lt_ebmOuterBound (by omega) hD hr_pos hb).trans' zero_lt_one
  have hεm := ebmDerivLowerConst_and_ebmValLowerConst_pos hN₂ hD hr hr_pos hb
  rw [ebmExplicitThreshold_def]
  have h1 : 0 < (ebmOuterBound D (by omega) r b) ^ (((N : ℝ) + 2) / 2) /
      Real.sqrt (ebmValLowerConst D hN₂ r b) :=
    div_pos (Real.rpow_pos_of_pos hR _) (Real.sqrt_pos.mpr hεm.2)
  have h2 : 0 < (ebmOuterBound D (by omega) r b) ^ (((N : ℝ) + 1) / 2) /
      Real.sqrt (ebmDerivLowerConst D hN₂ r b) :=
    div_pos (Real.rpow_pos_of_pos hR _) (Real.sqrt_pos.mpr hεm.1)
  linarith

/-- Polynomial and derivative bounds $|f(\lambda)| \le R^{N+2}$ and
$|f'(\lambda)| \le (N + 2) R^{N+1}$ on $[-r_N, a_1 + 1]$. -/
theorem abs_eval_ebmPerturbPoly_and_derivative_le {D : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {r b : Fin N → ℝ} (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i)
    (hb : ∀ i, 0 < b i) {x : ℝ}
    (hx : x ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (ebmLimitRoot D r b ⟨0, hN⟩ + 1)) :
    |(ebmPerturbPoly r).eval x| ≤ (ebmOuterBound D hN r b) ^ (N + 2) ∧
      |(ebmPerturbPoly r).derivative.eval x| ≤
        ((N : ℝ) + 2) * (ebmOuterBound D hN r b) ^ (N + 1) := by
  set R := ebmOuterBound D hN r b
  have hR_pos := (one_lt_ebmOuterBound hN hD hr_pos hb).trans' zero_lt_one
  have ha0_le := ebmLimitRoot_zero_le_maxCoupling_div hN hD hr hr_pos hb
  have hrN_pos := hr_pos ⟨N - 1, by omega⟩
  have hB_pos := ebmMaxCoupling_pos hN hb
  have hdiv_pos : 0 < (N : ℝ) * ebmMaxCoupling hN b / D := div_pos (by positivity) hD
  have hx_le_R : |x| ≤ R := by
    dsimp [R]; rw [ebmOuterBound_def]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxr_le_R : ∀ j : Fin N, |x + r j| ≤ R := fun j ↦ by
    have hrj_pos := hr_pos j
    have hrj_le : r j ≤ r ⟨N - 1, by omega⟩ :=
      hr.monotone (show j ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
    dsimp [R]; rw [ebmOuterBound_def]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hprod : (∏ j : Fin N, |x + r j|) ≤ R ^ N :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hxr_le_R j).trans (by simp)
  refine ⟨?_, ?_⟩
  · rw [eval_ebmPerturbPoly, abs_mul, abs_sq, Finset.abs_prod]
    have hx2 : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx_le_R 2
    calc
      x ^ 2 * (∏ j : Fin N, |x + r j|) ≤ R ^ 2 * R ^ N :=
        mul_le_mul hx2 hprod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg R)
      _ = R ^ (N + 2) := by rw [← pow_add, add_comm]
  · rw [eval_derivative_ebmPerturbPoly]
    have h1 : |2 * x * ∏ j : Fin N, (x + r j)| ≤ 2 * R ^ (N + 1) := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, Finset.abs_prod]
      calc
        2 * |x| * (∏ j : Fin N, |x + r j|) ≤ (2 * R) * R ^ N :=
          mul_le_mul (by linarith) hprod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg zero_le_two hR_pos.le)
        _ = 2 * R ^ (N + 1) := by rw [pow_succ]; ring
    have h2 : |x ^ 2 * ∑ i : Fin N, ∏ j ∈ Finset.univ.erase i, (x + r j)| ≤
        (N : ℝ) * R ^ (N + 1) := by
      rw [abs_mul, abs_sq]
      have hx2 : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx_le_R 2
      have hsum : |∑ i : Fin N, ∏ j ∈ Finset.univ.erase i, (x + r j)| ≤
          (N : ℝ) * R ^ (N - 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have heach : ∀ i : Fin N, |∏ j ∈ Finset.univ.erase i, (x + r j)| ≤ R ^ (N - 1) :=
          fun i ↦ by
            rw [Finset.abs_prod]
            have hcard : (Finset.univ.erase i : Finset (Fin N)).card = N - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
            rw [← hcard, ← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hxr_le_R j
        exact (Finset.sum_le_sum fun i _ ↦ heach i).trans (by simp)
      calc
        x ^ 2 * |∑ i : Fin N, ∏ j ∈ Finset.univ.erase i, (x + r j)| ≤
            R ^ 2 * ((N : ℝ) * R ^ (N - 1)) :=
          mul_le_mul hx2 hsum (abs_nonneg _) (sq_nonneg R)
        _ = (N : ℝ) * R ^ (N + 1) := by
          rw [mul_left_comm, ← pow_add, show 2 + (N - 1) = N + 1 by omega]
    linarith [abs_add_le (2 * x * ∏ j : Fin N, (x + r j))
      (x ^ 2 * ∑ i : Fin N, ∏ j ∈ Finset.univ.erase i, (x + r j))]

private lemma sq_rpow_div_two {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (R ^ ((n : ℝ) / 2)) ^ 2 = R ^ n := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR]
  push_cast
  rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]

/-- Explicit perturbation bounds: for every mode index $k \in \mathbb{N}$ with $k \ge k_0$ and
every $\lambda \in [-r_N, a_1 + 1]$, $|(2k - 1)^{-2} f(\lambda)| \le m$ and
$|(2k - 1)^{-2} f'(\lambda)| \le \epsilon$. -/
theorem ebm_explicit_perturbation_bounds {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N) {r b : Fin N → ℝ}
    (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i)
    {k : ℕ} (hk : ebmExplicitThreshold D hN₂ r b ≤ (k : ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (ebmLimitRoot D r b ⟨0, by omega⟩ + 1)) :
    |((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).eval x| ≤ ebmValLowerConst D hN₂ r b ∧
      |((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).derivative.eval x| ≤
        ebmDerivLowerConst D hN₂ r b := by
  set hN : 1 ≤ N := by omega
  set R := ebmOuterBound D hN r b
  set δ := ebmRootRadius D hN₂ r b
  set ε := ebmDerivLowerConst D hN₂ r b
  set m := ebmValLowerConst D hN₂ r b
  have hk1 : 1 ≤ k :=
    one_le_nat_of_one_lt_cast ((one_lt_ebmExplicitThreshold hN₂ hD hr hr_pos hb).trans_le hk)
  have hω_pos := ebmModeFreq_pos hk1
  have hR_pos := (one_lt_ebmOuterBound hN hD hr_pos hb).trans' zero_lt_one
  have hεm := ebmDerivLowerConst_and_ebmValLowerConst_pos hN₂ hD hr hr_pos hb
  have hδ_props := ebmRootRadius_pos_and_le_div hN₂ hD hr hr_pos hb
  have hfb := abs_eval_ebmPerturbPoly_and_derivative_le hN hD hr hr_pos hb hx
  set A := R ^ (((N : ℝ) + 2) / 2) / Real.sqrt m
  set B_t := R ^ (((N : ℝ) + 1) / 2) / Real.sqrt ε
  have hA_pos : 0 < A := div_pos (Real.rpow_pos_of_pos hR_pos _) (Real.sqrt_pos.mpr hεm.2)
  have hB_pos : 0 < B_t := div_pos (Real.rpow_pos_of_pos hR_pos _) (Real.sqrt_pos.mpr hεm.1)
  have hω_ge : 2 * A + 2 * B_t + 1 ≤ ebmModeFreq k := by
    rw [ebmModeFreq_def]; rw [ebmExplicitThreshold_def] at hk; linarith
  have hA_sq : A ^ 2 = R ^ (N + 2) / m := by
    dsimp [A]
    rw [div_pow, Real.sq_sqrt hεm.2.le,
      show ((N : ℝ) + 2) = ((N + 2 : ℕ) : ℝ) by push_cast; ring,
      sq_rpow_div_two hR_pos.le (N + 2)]
  have hB_sq : B_t ^ 2 = R ^ (N + 1) / ε := by
    dsimp [B_t]
    rw [div_pow, Real.sq_sqrt hεm.1.le,
      show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; ring,
      sq_rpow_div_two hR_pos.le (N + 1)]
  have hm_eq : m = 2 * δ * ε := by
    dsimp [m, ε, δ]; rw [ebmValLowerConst_def, ebmDerivLowerConst_def]; ring
  have h2δ_le : 2 * δ < R / (4 * (N : ℝ)) := by
    have hμ_le := ebmSepRadius_le_div_four_gap D hN₂ r b
    have hgap_lt := ebmMinRateGap_lt_ebmOuterBound hN₂ hD hr hr_pos hb
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    calc
      2 * δ ≤ 2 * (ebmSepRadius D hN₂ r b / (2 * (N : ℝ))) := by linarith [hδ_props.2.1]
      _ = ebmSepRadius D hN₂ r b / (N : ℝ) := by field_simp
      _ ≤ (ebmMinRateGap hN₂ r / 4) / (N : ℝ) :=
        div_le_div_of_nonneg_right hμ_le hN_pos.le
      _ < (R / 4) / (N : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hN_pos
      _ = R / (4 * (N : ℝ)) := by ring
  have hA_sq_gt : 4 * (N : ℝ) * B_t ^ 2 < A ^ 2 := by
    rw [hA_sq, hB_sq, hm_eq]
    have hpow_split : R ^ (N + 2) = R * R ^ (N + 1) := by rw [pow_succ']
    rw [hpow_split, show R * R ^ (N + 1) / (2 * δ * ε) = (R / (2 * δ)) * (R ^ (N + 1) / ε) by
      field_simp]
    refine mul_lt_mul_of_pos_right ?_ (div_pos (pow_pos hR_pos _) hεm.1)
    rw [lt_div_iff₀ (mul_pos two_pos hδ_props.1)]
    have hN_pos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
    have := (lt_div_iff₀ hN_pos).mp h2δ_le
    linarith
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hω_pos)), inv_mul_le_iff₀
      (sq_pos_of_pos hω_pos)]
    have hω_sq : R ^ (N + 2) / m ≤ (ebmModeFreq k) ^ 2 := by
      rw [← hA_sq]; nlinarith
    have := (div_le_iff₀ hεm.2).mp hω_sq
    linarith [hfb.1]
  · rw [abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hω_pos)), inv_mul_le_iff₀
      (sq_pos_of_pos hω_pos)]
    have hω_sq : ((N : ℝ) + 2) * (R ^ (N + 1) / ε) ≤ (ebmModeFreq k) ^ 2 := by
      rw [← hB_sq]
      have h1 : 4 * A ^ 2 + 4 * B_t ^ 2 ≤ (ebmModeFreq k) ^ 2 := by nlinarith
      have h2 : (16 * (N : ℝ) + 4) * B_t ^ 2 < 4 * A ^ 2 + 4 * B_t ^ 2 := by linarith
      have hN_ge : (N : ℝ) + 2 ≤ 16 * (N : ℝ) + 4 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₂
        linarith
      exact (mul_le_mul_of_nonneg_right hN_ge (sq_nonneg B_t)).trans (h2.le.trans h1)
    have hmul : ((N : ℝ) + 2) * R ^ (N + 1) ≤ (ebmModeFreq k) ^ 2 * ε := by
      rw [← mul_div_assoc] at hω_sq
      exact (div_le_iff₀ hεm.1).mp hω_sq
    linarith [hfb.2]

/-- Complete explicit-threshold realization of the asymptotic root structure: for every mode index
$k \in \mathbb{N}$ with $k \ge k_0 = \mathrm{ebmExplicitThreshold}\,D\,hN_2\,r\,b$, the mode-$k$
characteristic polynomial $P_N^k$ satisfies the Rouché-type off-ball, derivative, and endpoint
sign-change inequalities, has `N` simple real roots `ebmCharRealRoot D r b k j ∈ (a_j - δ, a_j]`,
and has simple complex-conjugate non-real roots $p^k \pm i q^k$ in `ebmRootStrip`. -/
theorem ebm_explicit_threshold_realization {D : ℝ} {N : ℕ} (hN₂ : 2 ≤ N) {r b : Fin N → ℝ}
    (hD : 0 < D) (hr : StrictMono r) (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i)
    {k : ℕ} (hk : ebmExplicitThreshold D hN₂ r b ≤ (k : ℝ)) :
    let hN : 1 ≤ N := by omega
    let δ := ebmRootRadius D hN₂ r b
    let ε := ebmDerivLowerConst D hN₂ r b
    let m := ebmValLowerConst D hN₂ r b
    (∀ x ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (ebmLimitRoot D r b ⟨0, hN⟩ + 1) \
        ⋃ j : Fin N, Set.Icc (ebmLimitRoot D r b j - δ) (ebmLimitRoot D r b j + δ),
      m ≤ |(ebmCharPoly D r b k).eval x|) ∧
    (∀ j : Fin N,
      (ebmCharPoly D r b k).eval (ebmLimitRoot D r b j - δ) *
        (ebmCharPoly D r b k).eval (ebmLimitRoot D r b j + δ) < 0) ∧
    (∀ j : Fin N, ebmLimitRoot D r b j - δ < ebmCharRealRoot D r b k j ∧
      ebmCharRealRoot D r b k j ≤ ebmLimitRoot D r b j ∧
      ε ≤ |(ebmCharPoly D r b k).derivative.eval (ebmCharRealRoot D r b k j)|) ∧
    (ebmCharPoly D r b k).roots.Nodup ∧
    (ebmCharPoly D r b k).roots.card = N ∧
    (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k ∧
    0 < ebmCharImagPart D r b k ∧
    (ebmEigenvalueCluster D r b k).Nodup ∧
    ebmEigenvalueCluster D r b k =
      Finset.univ.val.map (fun j ↦ (ebmCharRealRoot D r b k j : ℂ)) +
        {(ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I,
          (ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I} ∧
    ((ebmCharRealPart D r b k : ℂ) + (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
      ebmRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
    ((ebmCharRealPart D r b k : ℂ) - (ebmCharImagPart D r b k : ℂ) * Complex.I) ∈
      ebmRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) := by
  dsimp only
  set hN : 1 ≤ N := by omega
  set a := ebmLimitRoot D r b
  set δ := ebmRootRadius D hN₂ r b
  set ε := ebmDerivLowerConst D hN₂ r b
  set m := ebmValLowerConst D hN₂ r b
  have hk1 : 1 ≤ k :=
    one_le_nat_of_one_lt_cast ((one_lt_ebmExplicitThreshold hN₂ hD hr hr_pos hb).trans_le hk)
  obtain ⟨hδ_pos, hε_pos, hm_pos, hδ_gap, hderiv_lim, hoff_open, _⟩ :=
    ebm_explicit_limit_bounds hN₂ hD hr hr_pos hb
  have ha_gt_neg_r : ∀ j : Fin N, -r j < a j - δ := fun j ↦ by
    have hlt := (ebmRootRadius_pos_and_le_div hN₂ hD hr hr_pos hb).2.2
    linarith [neg_rate_add_ebmSepRadius_lt_ebmLimitRoot hN₂ hD hr hr_pos hb j]
  have ha_lt_neg_r : ∀ ⦃i j : Fin N⦄, i < j → a j + δ < -r i := fun i j hij ↦ by
    have hlt := (ebmRootRadius_pos_and_le_div hN₂ hD hr hr_pos hb).2.2
    linarith [ebmLimitRoot_lt_neg_rate_sub_ebmSepRadius hN₂ hD hr hr_pos hb hij]
  have hoff_char : ∀ x ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (a ⟨0, hN⟩ + 1),
      (∀ j : Fin N, x ∉ Set.Ioo (a j - δ) (a j + δ)) →
      m ≤ |(ebmCharPoly D r b k).eval x| := fun x hxI hx_out ↦ by
    have hlim := hoff_open x hx_out
    have hpert := (ebm_explicit_perturbation_bounds hN₂ hD hr hr_pos hb hk hxI).1
    have hsum : (ebmLimitPoly D r b).eval x = (ebmCharPoly D r b k).eval x -
        ((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).eval x := by
      rw [ebmCharPoly_eq_ebmLimitPoly_add_ebmPerturbPoly]; simp
    have htri := abs_sub_le ((ebmCharPoly D r b k).eval x) 0
      (((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).eval x)
    rw [sub_zero, zero_sub, abs_neg, ← hsum] at htri
    linarith
  have hderiv_char : ∀ j : Fin N, ∀ x ∈ Set.Icc (a j - δ) (a j + δ),
      x ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (a ⟨0, hN⟩ + 1) →
      ε ≤ |(ebmCharPoly D r b k).derivative.eval x| := fun j x hxB hxI ↦ by
    have hlim := hderiv_lim x (Set.mem_iUnion.mpr ⟨j, hxB⟩)
    have hpert := (ebm_explicit_perturbation_bounds hN₂ hD hr hr_pos hb hk hxI).2
    have hsum : (ebmLimitPoly D r b).derivative.eval x =
        (ebmCharPoly D r b k).derivative.eval x -
          ((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).derivative.eval x := by
      rw [ebmCharPoly_eq_ebmLimitPoly_add_ebmPerturbPoly, derivative_add, derivative_C_mul]
      simp
    have htri := abs_sub_le ((ebmCharPoly D r b k).derivative.eval x) 0
      (((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).derivative.eval x)
    rw [sub_zero, zero_sub, abs_neg, ← hsum] at htri
    linarith
  have hroot_in_ball : ∀ x : ℝ, (ebmCharPoly D r b k).eval x = 0 →
      x ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (a ⟨0, hN⟩) ∧
        ∃ j : Fin N, x ∈ Set.Ioo (a j - δ) (a j + δ) := fun x hx0 ↦ by
    have hIoc := mem_Ioc_of_eval_ebmCharPoly_eq_zero hN hD.le hk1 hr hb hx0
    have ha0_le := ebmCharRealRoot_le_ebmLimitRoot hD hk1 hr hb ⟨0, hN⟩
    have hxI : x ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (a ⟨0, hN⟩ + 1) :=
      ⟨hIoc.1.le, by linarith [hIoc.2]⟩
    refine ⟨⟨hIoc.1.le, hIoc.2.trans ha0_le⟩, ?_⟩
    by_contra hnone; push Not at hnone
    have hm_le := hoff_char x hxI hnone
    rw [hx0, abs_zero] at hm_le; linarith
  have hreal_loc : ∀ j : Fin N, a j - δ < ebmCharRealRoot D r b k j ∧
      ebmCharRealRoot D r b k j ≤ a j := fun j ↦ by
    have hle := ebmCharRealRoot_le_ebmLimitRoot hD hk1 hr hb j
    obtain ⟨_, m₀, hm₀⟩ := hroot_in_ball (ebmCharRealRoot D r b k j)
      (eval_ebmCharPoly_ebmCharRealRoot D hk1 hr hb j)
    have hjm : m₀ = j := by
      rcases lt_trichotomy m₀ j with hlt | heq | hgt
      · linarith [hm₀.1, ha_gt_neg_r m₀, ebmCharRealRoot_lt_neg_rate D hk1 hr hb hlt]
      · exact heq
      · linarith [hm₀.2, ha_lt_neg_r hgt, neg_rate_lt_ebmCharRealRoot D hk1 hr hb j]
    subst hjm; exact ⟨hm₀.1, hle⟩
  have hunique_root : ∀ x : ℝ, (ebmCharPoly D r b k).eval x = 0 →
      ∃ j : Fin N, x = ebmCharRealRoot D r b k j := fun x hx0 ↦ by
    obtain ⟨hx_Icc, j, hxj⟩ := hroot_in_ball x hx0
    refine ⟨j, ?_⟩
    set y := ebmCharRealRoot D r b k j
    have hy0 := eval_ebmCharPoly_ebmCharRealRoot D hk1 hr hb j
    have hy_loc := hreal_loc j
    by_contra hne
    have hrolle : ∃ c ∈ Set.Ioo (min x y) (max x y),
        deriv (fun t ↦ (ebmCharPoly D r b k).eval t) c = 0 :=
      exists_deriv_eq_zero (min_lt_max.mpr hne) (ebmCharPoly D r b k).continuous.continuousOn
        (by rcases lt_or_gt_of_ne hne with h | h
            · rw [min_eq_left h.le, max_eq_right h.le, hx0, hy0]
            · rw [min_eq_right h.le, max_eq_left h.le, hy0, hx0])
    obtain ⟨c, hc, hc0⟩ := hrolle
    rw [((ebmCharPoly D r b k).hasDerivAt c).deriv] at hc0
    have hc_ball : c ∈ Set.Icc (a j - δ) (a j + δ) :=
      ⟨(lt_min hxj.1 hy_loc.1).le.trans hc.1.le,
        hc.2.le.trans (max_le hxj.2.le (by linarith [hy_loc.2]))⟩
    have ha_le_0 : a j ≤ a ⟨0, hN⟩ :=
      (ebmLimitRoot_strictAnti hD hr hb).antitone (Nat.zero_le j.val)
    have haj_gt : -r ⟨N - 1, by omega⟩ < a j - δ :=
      (neg_le_neg (hr.monotone
        (show j ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega)))).trans_lt
        (ha_gt_neg_r j)
    have hc_I : c ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (a ⟨0, hN⟩ + 1) :=
      ⟨haj_gt.le.trans hc_ball.1,
        (hc.2.le.trans (max_le hx_Icc.2 (hy_loc.2.trans ha_le_0))).trans (by linarith)⟩
    have hge := hderiv_char j c hc_ball hc_I
    rw [hc0, abs_zero] at hge; linarith
  have hderiv_at_root : ∀ j : Fin N,
      ε ≤ |(ebmCharPoly D r b k).derivative.eval (ebmCharRealRoot D r b k j)| := fun j ↦ by
    have hloc := hreal_loc j
    have ha_le_0 : a j ≤ a ⟨0, hN⟩ :=
      (ebmLimitRoot_strictAnti hD hr hb).antitone (Nat.zero_le j.val)
    have haj_gt : -r ⟨N - 1, by omega⟩ < a j - δ :=
      (neg_le_neg (hr.monotone
        (show j ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega)))).trans_lt
        (ha_gt_neg_r j)
    exact hderiv_char j _ ⟨hloc.1.le, by linarith [hloc.2]⟩
      ⟨haj_gt.le.trans hloc.1.le, (hloc.2.trans ha_le_0).trans (by linarith)⟩
  have hΔ : (ebmCharRealPart D r b k) ^ 2 < ebmCharQuadConst D r b k := by
    by_contra hle; push Not at hle
    let Δ := (ebmCharRealPart D r b k) ^ 2 - ebmCharQuadConst D r b k
    have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hle
    let x₁ : ℝ := ebmCharRealPart D r b k + Real.sqrt Δ
    have hquad0 : (ebmCharResidualQuad D r b k).eval x₁ = 0 := by
      rw [ebmCharResidualQuad_eq D hk1 hr hb]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      dsimp [x₁, Δ]; nlinarith [Real.sq_sqrt hΔ0]
    have hx₁0 : (ebmCharPoly D r b k).eval x₁ = 0 := by
      rw [ebmCharPoly_eq_C_mul_prod_mul_ebmCharResidualQuad D hk1 hr hb, eval_mul, eval_mul,
        hquad0, mul_zero, mul_zero]
    obtain ⟨j₀, hj₀⟩ := hunique_root x₁ hx₁0
    rw [hj₀] at hquad0
    obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hquad0
    have hprod_split :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (ebmCharRealRoot D r b k j))
        (Finset.mem_univ j₀)).symm
    have hfac := ebmCharPoly_eq_C_mul_prod_mul_ebmCharResidualQuad D hk1 hr hb
    rw [hprod_split, hQ₁] at hfac
    set G : ℝ[X] := C (((ebmModeFreq k) ^ 2)⁻¹) *
      ((∏ j ∈ Finset.univ.erase j₀, (X - C (ebmCharRealRoot D r b k j))) * Q₁)
    have hsq_fac : ebmCharPoly D r b k = (X - C (ebmCharRealRoot D r b k j₀)) ^ 2 * G := by
      rw [hfac]; dsimp [G]; ring
    have hd0 : (ebmCharPoly D r b k).derivative.eval (ebmCharRealRoot D r b k j₀) = 0 := by
      rw [hsq_fac, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one]
      simp
    have hge := hderiv_at_root j₀
    rw [hd0, abs_zero] at hge; linarith
  have hsign_change : ∀ j : Fin N,
      (ebmCharPoly D r b k).eval (a j - δ) * (ebmCharPoly D r b k).eval (a j + δ) < 0 := fun j ↦ by
    have hsign_lim : ∀ u : ℝ, (∀ m₀ : Fin N, m₀ < j → u < a m₀) →
        (∀ m₀ : Fin N, j < m₀ → a m₀ < u) →
        (u < a j → (-1 : ℝ) ^ (j.val + 1) * (ebmLimitPoly D r b).eval u > 0) ∧
          (a j < u → (-1 : ℝ) ^ j.val * (ebmLimitPoly D r b).eval u > 0) :=
      fun u hlt_above hgt_below ↦ by
        have hpow_j : (-1 : ℝ) ^ j.val =
            ∏ m₀ ∈ Finset.univ.erase j, if m₀ < j then (-1 : ℝ) else 1 := by
          have hcard : ((Finset.univ.erase j).filter fun m₀ : Fin N ↦ m₀ < j).card = j.val := by
            have himg : ((Finset.univ.erase j).filter fun m₀ : Fin N ↦ m₀ < j).image Fin.val =
                Finset.range j.val := by
              ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase,
                Finset.mem_univ, and_true, Finset.mem_range, Fin.lt_def]
              exact ⟨fun ⟨w, ⟨_, hw⟩, hwn⟩ ↦ hwn ▸ hw, fun hn ↦ ⟨⟨n, hn.trans j.isLt⟩,
                ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, hn⟩, rfl⟩⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard]
        have hpos_erase : 0 < ∏ m₀ ∈ Finset.univ.erase j,
            ((if m₀ < j then (-1 : ℝ) else 1) * (u - a m₀)) := by
          refine Finset.prod_pos fun m₀ hm₀ ↦ ?_
          split_ifs with hlt
          · linarith [hlt_above m₀ hlt]
          · have hgt : j < m₀ := lt_of_le_of_ne (le_of_not_gt hlt) (Finset.mem_erase.mp hm₀).1.symm
            linarith [hgt_below m₀ hgt]
        rw [ebmLimitPoly_eq_C_mul_prod hD hr hb, eval_mul, eval_C, eval_prod]
        simp only [eval_sub, eval_X, eval_C]
        rw [← Finset.mul_prod_erase Finset.univ (fun m₀ ↦ u - a m₀) (Finset.mem_univ j)]
        constructor
        · intro hu_lt
          have hrew : (-1 : ℝ) ^ (j.val + 1) *
              (D * ((u - a j) * ∏ m₀ ∈ Finset.univ.erase j, (u - a m₀))) =
              D * (a j - u) * ∏ m₀ ∈ Finset.univ.erase j,
                ((if m₀ < j then (-1 : ℝ) else 1) * (u - a m₀)) := by
            rw [pow_succ, hpow_j, Finset.prod_mul_distrib]; ring
          rw [hrew]; exact mul_pos (mul_pos hD (by linarith)) hpos_erase
        · intro hu_gt
          have hrew : (-1 : ℝ) ^ j.val *
              (D * ((u - a j) * ∏ m₀ ∈ Finset.univ.erase j, (u - a m₀))) =
              D * (u - a j) * ∏ m₀ ∈ Finset.univ.erase j,
                ((if m₀ < j then (-1 : ℝ) else 1) * (u - a m₀)) := by
            rw [hpow_j, Finset.prod_mul_distrib]; ring
          rw [hrew]; exact mul_pos (mul_pos hD (by linarith)) hpos_erase
    have hleft_out : ∀ m₀ : Fin N, a j - δ ∉ Set.Ioo (a m₀ - δ) (a m₀ + δ) := fun m₀ hm₀ ↦ by
      rcases lt_trichotomy m₀ j with hlt | rfl | hgt
      · linarith [hm₀.1, hδ_gap hlt]
      · linarith [hm₀.1]
      · linarith [hm₀.2, hδ_gap hgt]
    have hleft_I : a j - δ ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (a ⟨0, hN⟩ + 1) := by
      have haj_gt : -r ⟨N - 1, by omega⟩ < a j - δ :=
        (neg_le_neg (hr.monotone
          (show j ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega)))).trans_lt
          (ha_gt_neg_r j)
      have ha_le_0 : a j ≤ a ⟨0, hN⟩ :=
        (ebmLimitRoot_strictAnti hD hr hb).antitone (Nat.zero_le j.val)
      exact ⟨haj_gt.le, by linarith⟩
    have hleft_sign : 0 < (-1 : ℝ) ^ (j.val + 1) * (ebmCharPoly D r b k).eval (a j - δ) := by
      have hlim_s := (hsign_lim (a j - δ)
        (fun m₀ hlt ↦ by linarith [hδ_gap hlt])
        (fun m₀ hgt ↦ by linarith [hδ_gap hgt])).1 (by linarith)
      have hlim_abs := hoff_open (a j - δ) hleft_out
      have hpert := (ebm_explicit_perturbation_bounds hN₂ hD hr hr_pos hb hk hleft_I).1
      have hlim_val : (-1 : ℝ) ^ (j.val + 1) * (ebmLimitPoly D r b).eval (a j - δ) =
          |(ebmLimitPoly D r b).eval (a j - δ)| := by
        have habs : |(-1 : ℝ) ^ (j.val + 1) * (ebmLimitPoly D r b).eval (a j - δ)| =
            |(ebmLimitPoly D r b).eval (a j - δ)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [← habs, abs_of_pos hlim_s]
      have hpert_sign : |(-1 : ℝ) ^ (j.val + 1) *
          (((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).eval (a j - δ))| ≤ m := by
        rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [ebmCharPoly_eq_ebmLimitPoly_add_ebmPerturbPoly, eval_add, eval_mul, eval_C, mul_add]
      linarith [neg_abs_le ((-1 : ℝ) ^ (j.val + 1) *
        (((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).eval (a j - δ)))]
    have hright_sign : 0 < (-1 : ℝ) ^ j.val * (ebmCharPoly D r b k).eval (a j + δ) := by
      have hlim_s := (hsign_lim (a j + δ)
        (fun m₀ hlt ↦ by linarith [hδ_gap hlt])
        (fun m₀ hgt ↦ by linarith [hδ_gap hgt])).2 (by linarith)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, hN⟩ := Fin.ext hj0
        have haj0 : a j = ebmLimitRoot D r b ⟨0, hN⟩ := congrArg a hj_eq
        rw [hj0, pow_zero, one_mul, ebmCharPoly_eq_ebmLimitPoly_add_ebmPerturbPoly, eval_add,
          eval_mul, eval_C]
        rw [hj0, pow_zero, one_mul] at hlim_s
        have hpert_nonneg : 0 ≤ ((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).eval (a j + δ) := by
          rw [eval_ebmPerturbPoly]
          refine mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg (sq_nonneg _) ?_)
          refine Finset.prod_nonneg fun m₀ _ ↦ ?_
          have hrm : r ⟨0, hN⟩ ≤ r m₀ := hr.monotone (Nat.zero_le m₀.val)
          linarith [neg_rate_lt_ebmLimitRoot hD hr hb ⟨0, hN⟩, haj0]
        linarith
      · have hj_pos : (⟨0, hN⟩ : Fin N) < j := Fin.lt_def.mpr (by dsimp; omega)
        have hright_I : a j + δ ∈ Set.Icc (-r ⟨N - 1, by omega⟩) (a ⟨0, hN⟩ + 1) := by
          have haj_gt : -r ⟨N - 1, by omega⟩ < a j - δ :=
            (neg_le_neg (hr.monotone
              (show j ≤ ⟨N - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega)))).trans_lt
              (ha_gt_neg_r j)
          have hlt0 := ha_lt_neg_r hj_pos
          exact ⟨by linarith, by linarith [neg_rate_lt_ebmLimitRoot hD hr hb ⟨0, hN⟩]⟩
        have hright_out : ∀ m₀ : Fin N, a j + δ ∉ Set.Ioo (a m₀ - δ) (a m₀ + δ) :=
          fun m₀ hm₀ ↦ by
            rcases lt_trichotomy m₀ j with hlt | rfl | hgt
            · linarith [hm₀.1, hδ_gap hlt]
            · linarith [hm₀.2]
            · linarith [hm₀.2, hδ_gap hgt]
        have hlim_abs := hoff_open (a j + δ) hright_out
        have hpert := (ebm_explicit_perturbation_bounds hN₂ hD hr hr_pos hb hk hright_I).1
        have hlim_val : (-1 : ℝ) ^ j.val * (ebmLimitPoly D r b).eval (a j + δ) =
            |(ebmLimitPoly D r b).eval (a j + δ)| := by
          have habs : |(-1 : ℝ) ^ j.val * (ebmLimitPoly D r b).eval (a j + δ)| =
              |(ebmLimitPoly D r b).eval (a j + δ)| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [← habs, abs_of_pos hlim_s]
        have hpert_sign : |(-1 : ℝ) ^ j.val *
            (((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).eval (a j + δ))| ≤ m := by
          rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [ebmCharPoly_eq_ebmLimitPoly_add_ebmPerturbPoly, eval_add, eval_mul, eval_C, mul_add]
        linarith [neg_abs_le ((-1 : ℝ) ^ j.val *
          (((ebmModeFreq k) ^ 2)⁻¹ * (ebmPerturbPoly r).eval (a j + δ)))]
    have hprod_pos := mul_pos hleft_sign hright_sign
    have hpow_neg : (-1 : ℝ) ^ (j.val + 1) * (-1 : ℝ) ^ j.val = -1 := by
      rw [← pow_add, show j.val + 1 + j.val = 2 * j.val + 1 by omega, pow_succ, pow_mul]
      norm_num
    nlinarith
  have hIoo := ebmCharRealPart_mem_Ioo D hN₂ hk1 hr hb
  refine ⟨fun x hx ↦ hoff_char x hx.1 fun j hj ↦ hx.2 (Set.mem_iUnion.mpr ⟨j, ⟨hj.1.le, hj.2.le⟩⟩),
    hsign_change, fun j ↦ ⟨(hreal_loc j).1, (hreal_loc j).2, hderiv_at_root j⟩,
    nodup_roots_ebmCharPoly_of_sq_lt D hk1 hr hb hΔ,
    card_roots_ebmCharPoly_of_sq_lt D hk1 hr hb hΔ,
    hΔ, (ebmCharImagPart_pos_iff D r b k).mpr hΔ,
    nodup_ebmEigenvalueCluster_of_sq_lt D hk1 hr hb hΔ,
    ebmEigenvalueCluster_eq_of_sq_le D hk1 hr hb hΔ.le,
    by rw [mem_ebmRootStrip_iff]; simpa using hIoo,
    by rw [mem_ebmRootStrip_iff]; simpa using hIoo⟩

/-- Explicit benchmark threshold realization: for any $N \ge 2$ and $D > 0$, the explicit threshold
`ebmExplicitThreshold D hN₂ ebmBenchmarkRate ebmBenchmarkCoupling` guarantees simple spectrum and
two-mode bare-set uniqueness for all distinct spatial modes $k_1, k_2 \ge k_0$. -/
theorem ebm_benchmark_explicit_threshold_unique {N : ℕ} (hN₂ : 2 ≤ N) {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) {k₁ k₂ : ℕ}
    (hk₁ : max (ebmExplicitThreshold D₁ hN₂ ebmBenchmarkRate ebmBenchmarkCoupling)
      (ebmExplicitThreshold D₂ hN₂ ebmBenchmarkRate ebmBenchmarkCoupling) ≤ (k₁ : ℝ))
    (hk₂ : max (ebmExplicitThreshold D₁ hN₂ ebmBenchmarkRate ebmBenchmarkCoupling)
      (ebmExplicitThreshold D₂ hN₂ ebmBenchmarkRate ebmBenchmarkCoupling) ≤ (k₂ : ℝ))
    (hne : k₁ ≠ k₂)
    (hE₁ : ebmEigenvalueSet D₁ (ebmBenchmarkRate (N := N)) (ebmBenchmarkCoupling (N := N)) k₁ =
      ebmEigenvalueSet D₂ (ebmBenchmarkRate (N := N)) (ebmBenchmarkCoupling (N := N)) k₁)
    (hE₂ : ebmEigenvalueSet D₁ (ebmBenchmarkRate (N := N)) (ebmBenchmarkCoupling (N := N)) k₂ =
      ebmEigenvalueSet D₂ (ebmBenchmarkRate (N := N)) (ebmBenchmarkCoupling (N := N)) k₂) :
    D₁ = D₂ := by
  have hr : StrictMono (ebmBenchmarkRate (N := N)) := ebmBenchmarkRate_strictMono
  have hr_pos : ∀ i : Fin N, 0 < ebmBenchmarkRate i := ebmBenchmarkRate_pos
  have hb_pos : ∀ i : Fin N, 0 < ebmBenchmarkCoupling i := ebmBenchmarkCoupling_pos
  have hk₁_1 : 1 ≤ k₁ :=
    one_le_nat_of_one_lt_cast ((one_lt_ebmExplicitThreshold hN₂ hD₁ hr hr_pos hb_pos).trans_le
      ((le_max_left _ _).trans hk₁))
  have hk₂_1 : 1 ≤ k₂ :=
    one_le_nat_of_one_lt_cast ((one_lt_ebmExplicitThreshold hN₂ hD₁ hr hr_pos hb_pos).trans_le
      ((le_max_left _ _).trans hk₂))
  have hnd₁₁ := (ebm_explicit_threshold_realization hN₂ hD₁ hr hr_pos hb_pos
    ((le_max_left _ _).trans hk₁)).2.2.2.2.2.2.2.1
  have hnd₂₁ := (ebm_explicit_threshold_realization hN₂ hD₂ hr hr_pos hb_pos
    ((le_max_right _ _).trans hk₁)).2.2.2.2.2.2.2.1
  have hnd₁₂ := (ebm_explicit_threshold_realization hN₂ hD₁ hr hr_pos hb_pos
    ((le_max_left _ _).trans hk₂)).2.2.2.2.2.2.2.1
  have hnd₂₂ := (ebm_explicit_threshold_realization hN₂ hD₂ hr hr_pos hb_pos
    ((le_max_right _ _).trans hk₂)).2.2.2.2.2.2.2.1
  exact ((ebmEigenvalueSet_two_modes_eq_iff hr hr (fun i ↦ (hb_pos i).ne')
    (fun i ↦ (hb_pos i).ne') hk₁_1 hk₂_1 hne hnd₁₁ hnd₂₁ hnd₁₂ hnd₂₂).mp ⟨hE₁, hE₂⟩).1

end

end Papers.arxiv_2509_16714

end
