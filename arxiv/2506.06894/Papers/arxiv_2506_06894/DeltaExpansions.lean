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

public import PaperLib.Analysis.Asymptotics.PoincareComposition
public import PaperLib.Analysis.Asymptotics.PoincareScale
public import Papers.arxiv_2506_06894.Defs
public import Papers.arxiv_2506_06894.LogConvexity
public import Papers.arxiv_2506_06894.ReversionFormula
public import Papers.arxiv_2506_06894.SaddleParams
public import Papers.arxiv_2506_06894.StaircaseExpansions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2506_06894.StaircaseZ
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Asymptotic Expansion of the Saddle Remainder $\Delta_n$ for $\ell \ge 4$ and $\ell \in \{2, 3\}$

This module formalizes Sections 4 and 5 of Abdelmalek Abdesselam, *Proof of a conjecture by
Starr and log-concavity for random commuting permutations* (`arXiv:2506.06894v1`), proved under
standard Lean axioms. It introduces the saddle remainder quantities $\varepsilon_n$, $\eta_n$,
and $\Delta_n$, establishes the exact contour-maximum splitting $\ln\mathscr{M}_\ell(t_n,\rho_n)
= \mathscr{S}_\ell(n,k) + k\Delta_n$, derives the all-orders Poincaré expansion of $\Delta_n$ for
$\ell \ge 4$, and carries out the explicit asymptotic iterations for $\ell = 2$ and $\ell = 3$.

## Main declarations

- `Papers.arxiv_2506_06894.starrEps`, `Papers.arxiv_2506_06894.starrEta`,
  `Papers.arxiv_2506_06894.starrDelta`: saddle-point remainder quantities $\varepsilon_n$,
  $\eta_n$, and $\Delta_n$, with positivity and contour-maximum splitting identities.
- `Papers.arxiv_2506_06894.tendsto_ratio_kn_n_zero`,
  `Papers.arxiv_2506_06894.hasAllOrdersPoincareExpansion_saddleT_high`,
  `Papers.arxiv_2506_06894.hasAllOrdersPoincareExpansion_starrEps_high`,
  `Papers.arxiv_2506_06894.constE_zero`,
  `Papers.arxiv_2506_06894.coeff_mk_constA_mul_pow_constC`,
  `Papers.arxiv_2506_06894.hasAllOrdersPoincareExpansion_neg_log_one_add_starrEta_high`,
  `Papers.arxiv_2506_06894.hasAllOrdersPoincareExpansion_starrDelta_high`,
  `Papers.arxiv_2506_06894.tendsto_kn_mul_starrDelta_sub_starrCorrHigh`: Section 4 all-orders
  Poincaré expansion and remainder vanishing for $\ell \ge 4$.
- `Papers.arxiv_2506_06894.hasSmallT_two_expansion_ratio`,
  `Papers.arxiv_2506_06894.starrDelta_two_sub_starrCorrTwo_isLittleO`,
  `Papers.arxiv_2506_06894.tendsto_kn_mul_starrDelta_sub_starrCorrTwo`,
  `Papers.arxiv_2506_06894.constC_three`,
  `Papers.arxiv_2506_06894.saddleRatio_three_expansion`,
  `Papers.arxiv_2506_06894.starrDelta_three_sub_starrCorrThree_isLittleO`,
  `Papers.arxiv_2506_06894.tendsto_kn_mul_starrDelta_sub_starrCorrThree`: Section 5 asymptotic
  iterations for $\ell = 2$ and $\ell = 3$.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 1320--1343: `starrEps`, `starrEta`, `starrDelta`, `one_add_starrEta_pos`,
  `log_contourMaxModulus_eq_starrMainTerm_add`.
- Lines 1362--1477: `neg_log_one_add_starrEta_eq`, `hasAllOrdersPoincareExpansion_saddleT_high`,
  `hasAllOrdersPoincareExpansion_starrEps_high`, `coeff_mk_constA_mul_pow_constC`,
  `hasAllOrdersPoincareExpansion_neg_log_one_add_starrEta_high`,
  `hasAllOrdersPoincareExpansion_starrDelta_high`, `tendsto_kn_mul_starrDelta_sub_starrCorrHigh`.
- Lines 1485--1554: `hasSmallT_two_expansion_ratio`,
  `starrDelta_two_sub_starrCorrTwo_isLittleO`, `tendsto_kn_mul_starrDelta_sub_starrCorrTwo`.
- Lines 1557--1601: `constC_three`, `saddleRatio_three_expansion`,
  `starrDelta_three_sub_starrCorrThree_isLittleO`, `tendsto_kn_mul_starrDelta_sub_starrCorrThree`.

## Formalization Notes

As recorded in `Defs.lean`, `starrCorrThree` and `constJ2` incorporate the repaired $+ J_2 u^2$
term and the $-4(\ln 2)$ coefficient matching the substitution $v_n = 2 u_n$ in Section 5;
`starrDelta_three_sub_starrCorrThree_isLittleO` confirms these repaired constants match the
asymptotic iteration of $\Delta_n$ for $\ell = 3$.
-/

public section

namespace Papers.arxiv_2506_06894

open Asymptotics Filter Finset Topology

/-! ### Prefactor remainder quantities and contour-modulus splitting -/

/-- Relative saddle-time deviation $\varepsilon_n := n t_n / ((\ell - 1) k) - 1$. -/
noncomputable def starrEps (ℓ n k : ℕ) : ℝ :=
  (n : ℝ) * saddleT ℓ n k / (((ℓ : ℝ) - 1) * (k : ℝ)) - 1

theorem starrEps_def :
    starrEps = fun ℓ n k : ℕ ↦ (n : ℝ) * saddleT ℓ n k / (((ℓ : ℝ) - 1) * (k : ℝ)) - 1 := by
  rfl

@[simp]
theorem starrEps_apply (ℓ n k : ℕ) :
    starrEps ℓ n k = (n : ℝ) * saddleT ℓ n k / (((ℓ : ℝ) - 1) * (k : ℝ)) - 1 := by rfl

/-- Relative saddle-radius deviation
$\eta_n := \rho_n \mathcal{K}_\ell n^{\ell - 1} / ((\ell - 1)^\ell k^\ell) - 1$. -/
noncomputable def starrEta (ℓ n k : ℕ) : ℝ :=
  saddleRho ℓ n k * zetaProdConst ℓ * (n : ℝ) ^ (ℓ - 1) / (((ℓ : ℝ) - 1) ^ ℓ * (k : ℝ) ^ ℓ) - 1

theorem starrEta_def :
    starrEta = fun ℓ n k : ℕ ↦
      saddleRho ℓ n k * zetaProdConst ℓ * (n : ℝ) ^ (ℓ - 1) /
        (((ℓ : ℝ) - 1) ^ ℓ * (k : ℝ) ^ ℓ) - 1 := by rfl

@[simp]
theorem starrEta_apply (ℓ n k : ℕ) :
    starrEta ℓ n k =
      saddleRho ℓ n k * zetaProdConst ℓ * (n : ℝ) ^ (ℓ - 1) /
        (((ℓ : ℝ) - 1) ^ ℓ * (k : ℝ) ^ ℓ) - 1 := by rfl

/-- Combined saddle remainder $\Delta_n := (\ell - 1)\varepsilon_n - \ln(1 + \eta_n)$. -/
noncomputable def starrDelta (ℓ n k : ℕ) : ℝ :=
  ((ℓ : ℝ) - 1) * starrEps ℓ n k - Real.log (1 + starrEta ℓ n k)

theorem starrDelta_def :
    starrDelta = fun ℓ n k : ℕ ↦
      ((ℓ : ℝ) - 1) * starrEps ℓ n k - Real.log (1 + starrEta ℓ n k) := by rfl

@[simp]
theorem starrDelta_apply (ℓ n k : ℕ) :
    starrDelta ℓ n k = ((ℓ : ℝ) - 1) * starrEps ℓ n k - Real.log (1 + starrEta ℓ n k) := by rfl

private lemma sub_one_pos_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : (0 : ℝ) < (ℓ : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  linarith

/-- Strict positivity $1 + \eta_n > 0$ for $\ell \ge 2$ and $0 < k < n$. -/
theorem one_add_starrEta_pos {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    0 < 1 + starrEta ℓ n k := by
  have hρ : 0 < saddleRho ℓ n k := saddleRho_pos hℓ hk hkn
  have hK : 0 < zetaProdConst ℓ := zetaProdConst_pos ℓ
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk hkn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_one_pos_of_two_le hℓ
  rw [starrEta_apply, add_sub_cancel]
  positivity

/-- Exact logarithmic identity $-\ln(1 + \eta_n) = \ln\bigl(U_\ell(t_n)(h_\ell(t_n)/t_n)^\ell\bigr)$
for $\ell \ge 2$ and $0 < k < n$. -/
theorem neg_log_one_add_starrEta_eq {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    -Real.log (1 + starrEta ℓ n k) =
      Real.log (scaledZSelf ℓ (saddleT ℓ n k) *
        (saddleRatio ℓ (saddleT ℓ n k) / saddleT ℓ n k) ^ ℓ) := by
  set t : ℝ := saddleT ℓ n k
  have ht : 0 < t := saddleT_pos hℓ hk hkn
  have hZ : staircaseZ ℓ (ℓ : ℤ) t ≠ 0 := (staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) ht).ne'
  have hK : zetaProdConst ℓ ≠ 0 := zetaProdConst_ne_zero ℓ
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hℓ).ne'
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk hkn)).ne'
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hnpow : (n : ℝ) * (n : ℝ) ^ (ℓ - 1) = (n : ℝ) ^ ℓ := by
    rw [← pow_succ' (n : ℝ) (ℓ - 1), show ℓ - 1 + 1 = ℓ by omega]
  have heq : scaledZSelf ℓ t * (saddleRatio ℓ t / t) ^ ℓ = (1 + starrEta ℓ n k)⁻¹ := by
    dsimp only [t] at ht ⊢
    rw [scaledZSelf_apply, saddleRatio_saddleT hℓ hk hkn, starrEta_apply, saddleRho_apply,
      add_sub_cancel, div_pow, div_pow, mul_pow, ← hnpow]
    field_simp [ht.ne', hZ, hK, hℓ1, hn, hk_ne]
  rw [heq, Real.log_inv]

/-- Exact contour-maximum splitting $\ln \mathscr{M}_\ell(t_n, \rho_n) = \mathscr{S}_\ell(n, k) +
k\Delta_n$ for $\ell \ge 2$ and $0 < k < n$. -/
theorem log_contourMaxModulus_eq_starrMainTerm_add {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k)
    (hkn : k < n) :
    Real.log (contourMaxModulus ℓ n k (saddleT ℓ n k) (saddleRho ℓ n k)) =
      starrMainTerm ℓ n k + (k : ℝ) * starrDelta ℓ n k := by
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := sub_one_pos_of_two_le hℓ
  have hK_pos : 0 < zetaProdConst ℓ := zetaProdConst_pos ℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk hkn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1eta_pos : 0 < 1 + starrEta ℓ n k := one_add_starrEta_pos hℓ hk hkn
  have hnt : (n : ℝ) * saddleT ℓ n k = ((ℓ : ℝ) - 1) * (k : ℝ) * (1 + starrEps ℓ n k) := by
    rw [starrEps_apply]; field_simp [hℓ1_pos.ne', hk_pos.ne']; ring
  have hrho : saddleRho ℓ n k =
      ((ℓ : ℝ) - 1) ^ ℓ * (k : ℝ) ^ ℓ / (zetaProdConst ℓ * (n : ℝ) ^ (ℓ - 1)) *
        (1 + starrEta ℓ n k) := by
    rw [starrEta_apply]; field_simp [hK_pos.ne', hn_pos.ne', hℓ1_pos.ne', hk_pos.ne']; ring
  have hnum_pos : 0 < ((ℓ : ℝ) - 1) ^ ℓ * (k : ℝ) ^ ℓ :=
    mul_pos (pow_pos hℓ1_pos ℓ) (pow_pos hk_pos ℓ)
  have hden_pos : 0 < zetaProdConst ℓ * (n : ℝ) ^ (ℓ - 1) :=
    mul_pos hK_pos (pow_pos hn_pos (ℓ - 1))
  have hlog_rho : Real.log (saddleRho ℓ n k) =
      (ℓ : ℝ) * Real.log ((ℓ : ℝ) - 1) + (ℓ : ℝ) * Real.log (k : ℝ) -
        Real.log (zetaProdConst ℓ) - ((ℓ : ℝ) - 1) * Real.log (n : ℝ) +
        Real.log (1 + starrEta ℓ n k) := by
    rw [hrho, Real.log_mul (div_pos hnum_pos hden_pos).ne' h1eta_pos.ne',
      Real.log_div hnum_pos.ne' hden_pos.ne',
      Real.log_mul (pow_pos hℓ1_pos ℓ).ne' (pow_pos hk_pos ℓ).ne',
      Real.log_mul hK_pos.ne' (pow_pos hn_pos (ℓ - 1)).ne',
      Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    ring
  rw [log_contourMaxModulus_saddle hℓ hk hkn, hnt, hlog_rho, starrMainTerm_apply, starrDelta_apply]
  ring

/-! ### Section 4: All-orders Poincaré expansion of $\Delta_n$ for $\ell \ge 4$ -/

private lemma isLittleO_id_nhdsGT_zero :
    (id : ℝ → ℝ) =o[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  rw [isLittleO_one_iff]; exact tendsto_id.mono_left nhdsWithin_le_nhds

private lemma tendsto_isBigO_one {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 c)) : f =O[l] (fun _ ↦ (1 : ℝ)) :=
  isBigO_of_div_tendsto_nhds (Eventually.of_forall fun _ h ↦ absurd h one_ne_zero) c
    (hf.congr fun x ↦ (div_one (f x)).symm)

/-- Limit $k_n / n \to 0$ along $k_n \sim s\, n^{(\ell - 1)/\ell}$ for $\ell \ge 2$ and
$s \in (0, 1)$. -/
theorem tendsto_ratio_kn_n_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hℓ).ne'
  have ht := (tendsto_saddleT_nhdsGT_zero hℓ hs0 hs1 hk).mono_right nhdsWithin_le_nhds
  have hdiv := (ht.div (tendsto_saddleT_div_ratio hℓ hs0 hs1 hk) one_ne_zero).div_const
    ((ℓ : ℝ) - 1)
  rw [zero_div, zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have ht_pos : 0 < saddleT ℓ n (k n) := saddleT_pos hℓ hk_pos hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk_pos hkn)
  have hk_ne : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
  simp only [Pi.div_apply]
  field_simp [ht_pos.ne', hn_pos.ne', hk_ne, hℓ1]

private lemma ratio_isLittleO_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) =o[atTop] (fun _ ↦ (1 : ℝ)) :=
  (isLittleO_one_iff ℝ).mpr (tendsto_ratio_kn_n_zero hℓ hs0 hs1 hk)

private lemma tendsto_kn_mul_ratio_pow_pred {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) * ((k n : ℝ) / (n : ℝ)) ^ (ℓ - 1)) atTop (𝓝 (s ^ ℓ)) := by
  refine (hk.pow ℓ).congr' ?_
  filter_upwards [eventually_pos_lt_of_tendsto hℓ hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk_pos hkn)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
  have hrpow : ((n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) ^ ℓ = (n : ℝ) ^ (ℓ - 1) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
      show (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]; field_simp [hℓ_ne],
      Real.rpow_natCast]
  rw [div_pow, hrpow, show (k n : ℝ) ^ ℓ = (k n : ℝ) * (k n : ℝ) ^ (ℓ - 1) by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ'], div_pow]
  ring

private lemma subst_poincare_atTop {f t u : ℕ → ℝ} {c d : ℕ → ℝ}
    (hu : u =o[atTop] (fun _ ↦ (1 : ℝ)))
    (hf : HasAllOrdersPoincareExpansion atTop (fun m n ↦ t n ^ m) f c)
    (ht : HasAllOrdersPoincareExpansion atTop (fun j n ↦ u n ^ j) t d) (hd0 : d 0 = 0) :
    HasAllOrdersPoincareExpansion atTop (fun j n ↦ u n ^ j) f
      (fun j ↦ PowerSeries.coeff j ((PowerSeries.mk c).subst (PowerSeries.mk d))) := by
  let P : PowerSeries ℝ := PowerSeries.mk c
  let D : PowerSeries ℝ := PowerSeries.mk d
  have hD0 : PowerSeries.constantCoeff D = 0 := by simp [D, hd0]
  have ht_O : t =O[atTop] u := ht.isBigO_self_of_coeff_zero hd0
  intro N
  have houter : (fun n ↦ f n - ∑ m ∈ range N, t n ^ m • c m) =O[atTop] (fun n ↦ u n ^ N) :=
    (hf N).trans (ht_O.pow N)
  have hpoly : HasPoincareExpansion atTop (fun j n ↦ u n ^ j)
      (fun n ↦ ∑ m ∈ range N, c m • t n ^ m) (fun j ↦ PowerSeries.coeff j (P.subst D)) N := by
    refine (HasPoincareExpansion.sum (s := range N) fun m _ ↦
      ((ht N).pow_pow hu m).const_smul (c m)).congr_coeff fun j hj ↦ ?_
    simp only [smul_eq_mul]
    rw [PowerSeries.coeff_subst_eq_sum_range P hD0 j]
    simp only [P, PowerSeries.coeff_mk, smul_eq_mul]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hj)) fun m _ hm ↦ ?_
    have hjm : j < m := not_lt.mp (hm ∘ mem_range.mpr)
    have hdm : PowerSeries.coeff j (D ^ m) = 0 := by
      rw [show D = PowerSeries.mk d from rfl, coeff_pow_eq_sum_piFinset hd0 m j]
      refine Finset.sum_eq_zero fun idx hidx ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      have hge : m ≤ ∑ i : Fin m, idx i :=
        (by simp : m = ∑ _ : Fin m, (1 : ℕ)).trans_le
          (Finset.sum_le_sum fun i _ ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hidx i)).1)
      omega
    rw [hdm, mul_zero]
  refine (houter.add hpoly).congr_left fun n ↦ ?_
  have hcomm : ∑ m ∈ range N, t n ^ m • c m = ∑ m ∈ range N, c m • t n ^ m :=
    sum_congr rfl fun m _ ↦ mul_comm (t n ^ m) (c m)
  rw [hcomm]; abel

/-- All-orders Poincaré expansion of $t_n$ in powers of $(\ell - 1) k_n / n$ for $\ell \ge 4$. -/
theorem hasAllOrdersPoincareExpansion_saddleT_high {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    HasAllOrdersPoincareExpansion atTop
      (fun p n ↦ (((ℓ : ℝ) - 1) * ((k n : ℝ) / (n : ℝ))) ^ p)
      (fun n ↦ saddleT ℓ n (k n)) (constD ℓ) := by
  have ht0 : Tendsto (fun n ↦ saddleT ℓ n (k n)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_saddleT_nhdsGT_zero (by omega) hs0 hs1 hk
  have ht_o1 : (fun n ↦ saddleT ℓ n (k n)) =o[atTop] (fun _ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (ht0.mono_right nhdsWithin_le_nhds)
  have hcomp := (hasAllOrdersPoincareExpansion_saddleRatio hℓ).comp_tendsto ht0
  have hev : (fun n ↦ saddleRatio ℓ (saddleT ℓ n (k n))) =ᶠ[atTop]
      (fun n ↦ ((ℓ : ℝ) - 1) * ((k n : ℝ) / (n : ℝ))) := by
    filter_upwards [eventually_pos_lt_of_tendsto (by omega) hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    rw [saddleRatio_saddleT (by omega) hk_pos hkn, mul_div_assoc]
  have hrev := ((hcomp.congr_left hev).substInvOfIsUnit_pow ht_o1 (constC_zero ℓ) (by simp))
  exact fun N ↦ (hrev N).congr_coeff fun p _ ↦ coeff_substInvOfIsUnit_constC ℓ p

private lemma hasAllOrdersPoincareExpansion_saddleT_in_u {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    HasAllOrdersPoincareExpansion atTop (fun p n ↦ ((k n : ℝ) / (n : ℝ)) ^ p)
      (fun n ↦ saddleT ℓ n (k n)) (fun p ↦ ((ℓ : ℝ) - 1) ^ p * constD ℓ p) := by
  have hT := hasAllOrdersPoincareExpansion_saddleT_high hℓ hs0 hs1 hk
  intro N
  have hscale : (fun n : ℕ ↦ (((ℓ : ℝ) - 1) * ((k n : ℝ) / (n : ℝ))) ^ N) =O[atTop]
      (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) ^ N) := by
    simp_rw [mul_pow]
    exact (isBigO_refl _ atTop).const_mul_left (((ℓ : ℝ) - 1) ^ N)
  refine ((hT N).trans hscale).congr_left fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [smul_eq_mul, mul_pow]; ring

/-- All-orders Poincaré expansion of $(\ell - 1)\varepsilon_n$ in powers of $k_n / n$ for
$\ell \ge 4$. -/
theorem hasAllOrdersPoincareExpansion_starrEps_high {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    HasAllOrdersPoincareExpansion atTop (fun j n ↦ ((k n : ℝ) / (n : ℝ)) ^ j)
      (fun n ↦ ((ℓ : ℝ) - 1) * starrEps ℓ n (k n))
      (fun j ↦ if j = 0 then 0 else ((ℓ : ℝ) - 1) ^ (j + 1) * constD ℓ (j + 1)) := by
  have hu_o1 := ratio_isLittleO_one (by omega) hs0 hs1 hk
  have hsub := (hasAllOrdersPoincareExpansion_saddleT_in_u hℓ hs0 hs1 hk).sub
    ((hasAllOrdersPoincareExpansion_pow_self hu_o1 1).const_smul ((ℓ : ℝ) - 1))
  have hmul : (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) * (((ℓ : ℝ) - 1) * starrEps ℓ n (k n))) =ᶠ[atTop]
      (fun n ↦ saddleT ℓ n (k n) - ((ℓ : ℝ) - 1) • (((k n : ℝ) / (n : ℝ)) ^ 1)) := by
    filter_upwards [eventually_pos_lt_of_tendsto (by omega) hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk_pos hkn)).ne'
    have hk_ne : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
    have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le (by omega)).ne'
    rw [starrEps_apply, pow_one, smul_eq_mul]
    field_simp [hn_ne, hk_ne, hℓ1]
  have hne : ∀ᶠ n : ℕ in atTop, (k n : ℝ) / (n : ℝ) ≠ 0 :=
    (eventually_pos_lt_of_tendsto (by omega) hs0 hs1 hk).mono fun n ⟨hk_pos, hkn⟩ ↦
      div_ne_zero (Nat.cast_pos.mpr hk_pos).ne' (Nat.cast_pos.mpr (lt_trans hk_pos hkn)).ne'
  have hof := (hsub.congr_left hmul.symm).of_mul_psi hne (by simp)
  refine fun N ↦ (hof N).congr_coeff fun j _ ↦ ?_
  rcases j with _ | m
  · simp [constD_one]
  · simp

/-- Normalization $E_0 = 1$ for every $\ell \in \mathbb{N}$. -/
@[simp]
theorem constE_zero (ℓ : ℕ) : constE ℓ 0 = 1 := by
  simp [constE_def]

/-- Power-series coefficient identity identifying `coeff j (mk (constA ℓ) * mk (fun r ↦
constC ℓ (r + 1)) ^ ℓ)` with `constE ℓ j`. -/
theorem coeff_mk_constA_mul_pow_constC (ℓ j : ℕ) :
    PowerSeries.coeff j
      (PowerSeries.mk (constA ℓ) * PowerSeries.mk (fun r ↦ constC ℓ (r + 1)) ^ ℓ) =
      constE ℓ j := by
  let Q : PowerSeries ℝ := PowerSeries.mk (fun r ↦ constC ℓ (r + 1))
  have hC : PowerSeries.mk (constC ℓ) = PowerSeries.X * Q := by
    ext (_ | r) <;> simp [Q]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one, constE_def]
  dsimp only
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ j := Finset.mem_range_succ_iff.mp hk
  rw [PowerSeries.coeff_mk]
  conv_rhs =>
    arg 2; ext idx
    rw [show (if k + ∑ i, idx i = j then constA ℓ k * ∏ i, constC ℓ (idx i + 1) else 0) =
      constA ℓ k * (if k + ∑ i, idx i = j then ∏ i, constC ℓ (idx i + 1) else 0) by
      split_ifs <;> simp]
  rw [← Finset.mul_sum]
  congr 1
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range (j + 1)) = {Fin.elim0} := by
      ext idx; exact iff_of_true (Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i)
        (Finset.mem_singleton.mpr (Subsingleton.elim idx Fin.elim0))
    rw [pow_zero, PowerSeries.coeff_one, hpi, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Finset.prod_empty]
    simp [show j - k = 0 ↔ k = j by omega]
  · have hpow_shift : PowerSeries.coeff (j - k) (Q ^ ℓ) =
        PowerSeries.coeff (j - k + ℓ) (PowerSeries.mk (constC ℓ) ^ ℓ) := by
      rw [hC, mul_pow, mul_comm (PowerSeries.X ^ ℓ), PowerSeries.coeff_mul_X_pow]
    rw [hpow_shift, coeff_pow_eq_sum_piFinset (constC_zero ℓ) ℓ (j - k + ℓ)]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun idx _ i ↦ idx i + 1) ?_ ?_ ?_ ?_).symm
    · intro idx hidx
      obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hidx
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
      · have hle : idx i ≤ j - k := by
          have := Finset.single_le_sum (f := fun r : Fin ℓ ↦ idx r)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        omega
    · intro _ _ _ _ heq
      exact funext fun i ↦ Nat.succ.inj (congr_fun heq i)
    · intro idx' hidx'
      obtain ⟨hpi', hsum'⟩ := Finset.mem_filter.mp hidx'
      have h1 : ∀ i : Fin ℓ, 1 ≤ idx' i := fun i ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi' i)).1
      refine ⟨fun i ↦ idx' i - 1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩,
        funext fun i ↦ Nat.sub_add_cancel (h1 i)⟩
      · have hrest : ℓ - 1 ≤ ∑ r ∈ Finset.univ.erase i, idx' r := by
          have hc : (Finset.univ.erase i).card = ℓ - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          calc ℓ - 1 = ∑ _ ∈ Finset.univ.erase i, (1 : ℕ) := by
                rw [Finset.sum_const, hc, smul_eq_mul, mul_one]
            _ ≤ ∑ r ∈ Finset.univ.erase i, idx' r := Finset.sum_le_sum fun r _ ↦ h1 r
        have hsplit := Finset.add_sum_erase Finset.univ idx' (Finset.mem_univ i)
        exact Finset.mem_range.mpr (by omega)
      · have hsum_add : (∑ i : Fin ℓ, (idx' i - 1)) + ℓ = ∑ i : Fin ℓ, idx' i := by
          calc (∑ i : Fin ℓ, (idx' i - 1)) + ℓ
              = ∑ i : Fin ℓ, ((idx' i - 1) + 1) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul, mul_one]
            _ = ∑ i : Fin ℓ, idx' i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (h1 i)
        dsimp only; omega
    · intro _ _; rfl

/-- All-orders Poincaré expansion of $-\ln(1 + \eta_n)$ in powers of $k_n / n$ for
$\ell \ge 4$. -/
theorem hasAllOrdersPoincareExpansion_neg_log_one_add_starrEta_high {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    HasAllOrdersPoincareExpansion atTop (fun j n ↦ ((k n : ℝ) / (n : ℝ)) ^ j)
      (fun n ↦ -Real.log (1 + starrEta ℓ n (k n))) (constG ℓ) := by
  have hh_div : HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun j t ↦ t ^ j)
      (fun t ↦ saddleRatio ℓ t / t) (fun r ↦ constC ℓ (r + 1)) := by
    have hcongr : (fun t : ℝ ↦ t * (saddleRatio ℓ t / t)) =ᶠ[𝓝[>] (0 : ℝ)] saddleRatio ℓ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_div_cancel₀ _ ht.ne'
    exact ((hasAllOrdersPoincareExpansion_saddleRatio hℓ).congr_left hcongr.symm).of_mul_psi
      (eventually_nhdsWithin_of_forall fun _ ht ↦ ne_of_gt ht) (constC_zero ℓ)
  have hprod_t : HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun j t ↦ t ^ j)
      (fun t ↦ scaledZSelf ℓ t * (saddleRatio ℓ t / t) ^ ℓ) (constE ℓ) := by
    have hm := (hasAllOrdersPoincareExpansion_scaledZSelf hℓ).mul_pow isLittleO_id_nhdsGT_zero
      (hh_div.pow_pow isLittleO_id_nhdsGT_zero ℓ)
    refine fun N ↦ (hm N).congr_coeff fun j _ ↦ ?_
    rw [← coeff_mk_constA_mul_pow_constC ℓ j, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun ij _ ↦ by rw [PowerSeries.coeff_mk]
  have ht0 := tendsto_saddleT_nhdsGT_zero (by omega) hs0 hs1 hk
  let c₁ : ℕ → ℝ := fun j ↦ if j = 0 then 0 else constE ℓ j
  let d₁ : ℕ → ℝ := fun p ↦ ((ℓ : ℝ) - 1) ^ p * constD ℓ p
  have hsub1 : HasAllOrdersPoincareExpansion atTop (fun m n ↦ saddleT ℓ n (k n) ^ m)
      (fun n ↦ scaledZSelf ℓ (saddleT ℓ n (k n)) *
        (saddleRatio ℓ (saddleT ℓ n (k n)) / saddleT ℓ n (k n)) ^ ℓ - 1) c₁ := by
    have hs := (hprod_t.comp_tendsto ht0).sub
      (hasAllOrdersPoincareExpansion_const_pow atTop (fun n ↦ saddleT ℓ n (k n)) 1)
    refine fun N ↦ (hs N).congr_coeff fun j _ ↦ ?_
    rcases j with _ | j <;> simp [c₁]
  have hu_o1 := ratio_isLittleO_one (by omega) hs0 hs1 hk
  have hcomp := subst_poincare_atTop hu_o1 hsub1
    (hasAllOrdersPoincareExpansion_saddleT_in_u hℓ hs0 hs1 hk) (by simp)
  have hF : HasAllOrdersPoincareExpansion atTop (fun j n ↦ ((k n : ℝ) / (n : ℝ)) ^ j)
      (fun n ↦ scaledZSelf ℓ (saddleT ℓ n (k n)) *
        (saddleRatio ℓ (saddleT ℓ n (k n)) / saddleT ℓ n (k n)) ^ ℓ - 1) (constF ℓ) := by
    refine fun N ↦ (hcomp N).congr_coeff fun j _ ↦ ?_
    have hD₁0 : PowerSeries.constantCoeff (PowerSeries.mk d₁) = 0 := by simp [d₁]
    have hd₁0 : d₁ 0 = 0 := by simp [d₁]
    rcases j with _ | m
    · rw [PowerSeries.coeff_subst_eq_sum_range _ hD₁0 0]
      simp [c₁]
    · rw [PowerSeries.coeff_subst_eq_sum_range _ hD₁0 (m + 1), constF_def]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show Finset.range (m + 1 + 1) = insert 0 (Finset.Icc 1 (m + 1)) by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (m + 1)), PowerSeries.coeff_mk,
        show c₁ 0 = 0 by simp [c₁], smul_eq_mul, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [show c₁ r = constE ℓ r by simp [c₁, hr0], coeff_pow_eq_sum_piFinset hd₁0 r (m + 1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      split_ifs with hsum
      · have hprod : ∏ i : Fin r, d₁ (idx i) =
            ((ℓ : ℝ) - 1) ^ (m + 1) * ∏ i : Fin r, constD ℓ (idx i) := by
          simp only [d₁, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
        rw [hprod]; ring
      · simp
  have hlog := hF.log_one_add_pow hu_o1 (constF_zero ℓ)
  have hev : (fun n : ℕ ↦ Real.log (1 + (scaledZSelf ℓ (saddleT ℓ n (k n)) *
        (saddleRatio ℓ (saddleT ℓ n (k n)) / saddleT ℓ n (k n)) ^ ℓ - 1))) =ᶠ[atTop]
      (fun n : ℕ ↦ -Real.log (1 + starrEta ℓ n (k n))) := by
    filter_upwards [eventually_pos_lt_of_tendsto (by omega) hs0 hs1 hk] with n ⟨hk_pos, hkn⟩
    rw [add_sub_cancel, neg_log_one_add_starrEta_eq (by omega) hk_pos hkn]
  refine fun N ↦ ((hlog.congr_left hev) N).congr_coeff fun j _ ↦ ?_
  rcases j with _ | m
  · simp
  · rw [constG_def]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coeff_pow_eq_sum_piFinset (constF_zero ℓ) r (m + 1)]

/-- All-orders Poincaré expansion of $\Delta_n$ in powers of $k_n / n$ for $\ell \ge 4$. -/
theorem hasAllOrdersPoincareExpansion_starrDelta_high {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    HasAllOrdersPoincareExpansion atTop (fun j n ↦ ((k n : ℝ) / (n : ℝ)) ^ j)
      (fun n ↦ starrDelta ℓ n (k n)) (constH ℓ) := by
  have hadd := (hasAllOrdersPoincareExpansion_starrEps_high hℓ hs0 hs1 hk).add
    (hasAllOrdersPoincareExpansion_neg_log_one_add_starrEta_high hℓ hs0 hs1 hk)
  refine fun N ↦ (hadd N).congr_coeff fun j _ ↦ ?_
  rcases j with _ | m
  · simp
  · simp [constH_of_pos ℓ (by omega : 1 ≤ m + 1)]

/-- Remainder vanishing $\lim_{n \to \infty} k_n \bigl(\Delta_n - \mathscr{E}_\ell(k_n / n)\bigr)
= 0$ for $\ell \ge 4$. -/
theorem tendsto_kn_mul_starrDelta_sub_starrCorrHigh {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((ℓ : ℝ) - 1) / (ℓ : ℝ))) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) * (starrDelta ℓ n (k n) -
      starrCorrHigh ℓ ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0) := by
  have hexp := hasAllOrdersPoincareExpansion_starrDelta_high hℓ hs0 hs1 hk ℓ
  rw [hasPoincareExpansion_iff] at hexp
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range ℓ, ((k n : ℝ) / (n : ℝ)) ^ j • constH ℓ j) =
      starrCorrHigh ℓ ((k n : ℝ) / (n : ℝ)) := fun n ↦ by
    rw [show Finset.range ℓ = insert 0 (Finset.Icc 1 (ℓ - 1)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (ℓ - 1)), constH_zero, smul_zero,
      zero_add, starrCorrHigh_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
  have hbig : (fun n : ℕ ↦ (k n : ℝ) *
        (starrDelta ℓ n (k n) - starrCorrHigh ℓ ((k n : ℝ) / (n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ (k n : ℝ) * ((k n : ℝ) / (n : ℝ)) ^ ℓ) :=
    (isBigO_refl (fun n : ℕ ↦ (k n : ℝ)) atTop).mul
      (hexp.congr_left fun n ↦ by rw [hsum n])
  have hzero : Tendsto (fun n : ℕ ↦ (k n : ℝ) * ((k n : ℝ) / (n : ℝ)) ^ ℓ) atTop (𝓝 0) := by
    have hmul := (tendsto_kn_mul_ratio_pow_pred (by omega) hs0 hs1 hk).mul
      (tendsto_ratio_kn_n_zero (by omega) hs0 hs1 hk)
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [mul_assoc, ← pow_succ ((k n : ℝ) / (n : ℝ)) (ℓ - 1), show ℓ - 1 + 1 = ℓ by omega]
  exact (isLittleO_one_iff ℝ).mp (hbig.trans_isLittleO ((isLittleO_one_iff ℝ).mpr hzero))

/-! ### Section 5: Asymptotic iteration helpers and $\ell = 2$, $\ell = 3$ expansions -/

private lemma starrDelta_eq_add_logs {ℓ n k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 0 < k) (hkn : k < n) :
    starrDelta ℓ n k = ((ℓ : ℝ) - 1) * starrEps ℓ n k +
      Real.log (scaledZSelf ℓ (saddleT ℓ n k)) +
      (ℓ : ℝ) * Real.log (saddleRatio ℓ (saddleT ℓ n k) / saddleT ℓ n k) := by
  have ht := saddleT_pos hℓ hk hkn
  have hU : 0 < scaledZSelf ℓ (saddleT ℓ n k) := by
    rw [scaledZSelf_apply]
    exact mul_pos (mul_pos (inv_pos.mpr (zetaProdConst_pos ℓ)) (pow_pos ht ℓ))
      (staircaseZ_pos (ℓ := ℓ) (ℓ : ℤ) ht)
  have hr : 0 < saddleRatio ℓ (saddleT ℓ n k) / saddleT ℓ n k :=
    div_pos (saddleRatio_mem_Ioo hℓ ht).1 ht
  rw [starrDelta_apply, sub_eq_add_neg, neg_log_one_add_starrEta_eq hℓ hk hkn,
    Real.log_mul hU.ne' (pow_pos hr ℓ).ne', Real.log_pow, add_assoc]

private lemma isLittleO_pow_mul_half_nhdsGT_zero {f : ℝ → ℝ} (m j : ℕ) (hjm : j ≤ m)
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (((0 : ℕ) : ℝ) + 1 - 1 / 2))) :
    (fun t : ℝ ↦ t ^ m * f t) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ j) := by
  have hm := (isBigO_refl (fun t : ℝ ↦ t ^ m) (𝓝[>] (0 : ℝ))).mul hf
  refine hm.trans_isLittleO ((isLittleO_iff_tendsto' ?_).mpr ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
    exact absurd h0 (pow_ne_zero j ht.ne')
  · have hpos : (0 : ℝ) < ((m - j : ℕ) : ℝ) + 1 / 2 := by positivity
    have htend0 : Tendsto (fun t : ℝ ↦ t ^ (((m - j : ℕ) : ℝ) + 1 / 2)) (𝓝 0) (𝓝 0) := by
      have h1 := (Real.continuousAt_rpow_const 0 (((m - j : ℕ) : ℝ) + 1 / 2)
        (Or.inr hpos.le)).tendsto
      rwa [Real.zero_rpow hpos.ne'] at h1
    refine (htend0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_natCast t m, ← Real.rpow_natCast t j, ← Real.rpow_add ht,
      ← Real.rpow_sub ht, Nat.cast_sub hjm]
    congr 1; simp; ring

private lemma isLittleO_mul_log_rpow_half_nhdsGT_zero :
    (fun t : ℝ ↦ t * Real.log t) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) := by
  have h := (isBigO_refl id (𝓝[>] (0 : ℝ))).mul_isLittleO
    (isLittleO_log_rpow_nhdsGT_zero (r := -1 / 2) (by norm_num))
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [id_eq]
  conv_lhs => lhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht]; congr 1; norm_num

private lemma tendsto_rpow_half_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto
  exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp (isLittleO_mul_log_rpow_half_nhdsGT_zero.trans
    ((isLittleO_one_iff ℝ).mpr tendsto_rpow_half_nhdsGT_zero))

private lemma isLittleO_self_rpow_half_nhdsGT_zero :
    (id : ℝ → ℝ) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
    exact absurd h0 (Real.rpow_pos_of_pos ht _).ne'
  · refine tendsto_rpow_half_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [id_eq]
    conv_rhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_sub ht]; norm_num

private lemma log_one_add_first_order {y v : ℕ → ℝ}
    (hv_gt : Tendsto v atTop (𝓝[>] (0 : ℝ)))
    (hy : y =o[atTop] (fun n ↦ v n ^ (1 / 2 : ℝ))) :
    (fun n ↦ Real.log (1 + y n) - y n) =o[atTop] v := by
  have hrpow0 : Tendsto (fun n ↦ v n ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_half_nhdsGT_zero.comp hv_gt
  have hy0 : Tendsto y atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (hy.trans ((isLittleO_one_iff ℝ).mpr hrpow0))
  have hlog : (fun y : ℝ ↦ Real.log (1 + y) - y) =O[𝓝 (0 : ℝ)] (fun y : ℝ ↦ y ^ 2) := by
    simpa [hasPoincareExpansion_iff, Finset.sum_range_succ, Finset.sum_range_one] using
      hasAllOrdersPoincareExpansion_log_one_add 2
  have hy_sq : (fun n ↦ y n ^ 2) =o[atTop] v := by
    refine (hy.mul hy).congr' (Eventually.of_forall fun n ↦ (sq (y n)).symm) ?_
    filter_upwards [hv_gt.eventually self_mem_nhdsWithin] with n (hn : 0 < v n)
    rw [← Real.rpow_add hn]; norm_num
  exact (hlog.comp_tendsto hy0).trans_isLittleO hy_sq

private lemma log_one_add_second_order {y v : ℕ → ℝ} (hv0 : Tendsto v atTop (𝓝 0))
    (hy : y =O[atTop] v) :
    (fun n ↦ Real.log (1 + y n) - (y n - y n ^ 2 / 2)) =o[atTop] (fun n ↦ v n ^ 2) := by
  have hy0 : Tendsto y atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (hy.trans_isLittleO ((isLittleO_one_iff ℝ).mpr hv0))
  have hlog : (fun y : ℝ ↦ Real.log (1 + y) - (y - y ^ 2 / 2)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 3) := by
    have h := hasAllOrdersPoincareExpansion_log_one_add 3
    rw [hasPoincareExpansion_iff] at h
    refine h.congr_left fun y ↦ ?_
    rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ,
      show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, smul_eq_mul, mul_zero, zero_add]; ring
  have hcomp : (fun n ↦ Real.log (1 + y n) - (y n - y n ^ 2 / 2)) =O[atTop] (fun n ↦ y n ^ 3) :=
    hlog.comp_tendsto hy0
  have hcube : (fun n ↦ v n ^ 3) =o[atTop] (fun n ↦ v n ^ 2) :=
    ((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)).comp_tendsto hv0).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
  exact hcomp.trans_isLittleO ((hy.pow 3).trans_isLittleO hcube)

private lemma inv_one_add_sub_lin_isBigO :
    (fun y : ℝ ↦ (1 + y)⁻¹ - (1 - y)) =O[𝓝 (0 : ℝ)] (fun y : ℝ ↦ y ^ 2) := by
  have h := hasAllOrdersPoincareExpansion_inv_one_add (𝕜 := ℝ) 2
  rw [hasPoincareExpansion_iff] at h
  refine h.congr_left fun y ↦ ?_
  rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp [smul_eq_mul]; ring

private lemma inv_one_add_sub_quad_isBigO :
    (fun y : ℝ ↦ (1 + y)⁻¹ - (1 - y + y ^ 2)) =O[𝓝 (0 : ℝ)] (fun y : ℝ ↦ y ^ 3) := by
  have h := hasAllOrdersPoincareExpansion_inv_one_add (𝕜 := ℝ) 3
  rw [hasPoincareExpansion_iff] at h
  refine h.congr_left fun y ↦ ?_
  rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ,
    show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp [smul_eq_mul]; ring

private lemma pow_sub_pow_isLittleO {t v : ℕ → ℝ} (m : ℕ)
    (hν0 : Tendsto (fun n ↦ t n / v n - 1) atTop (𝓝 0))
    (hv_pos : ∀ᶠ n in atTop, 0 < v n) :
    (fun n ↦ t n ^ m - v n ^ m) =o[atTop] (fun n ↦ v n ^ m) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [hv_pos] with n hn h0
    exact absurd h0 (pow_pos hn m).ne'
  · have hratio : Tendsto (fun n ↦ t n / v n) atTop (𝓝 1) := by
      simpa using hν0.add (tendsto_const_nhds (x := (1 : ℝ)))
    have htend : Tendsto (fun n ↦ (t n / v n) ^ m - 1) atTop (𝓝 0) := by
      simpa using (hratio.pow m).sub (tendsto_const_nhds (x := (1 : ℝ)))
    refine htend.congr' ?_
    filter_upwards [hv_pos] with n hn
    rw [div_pow, div_sub_one (pow_pos hn m).ne']

private lemma pow_mul_log_sub_isLittleO {t v : ℕ → ℝ} (m : ℕ)
    (hv_pos : ∀ᶠ n in atTop, 0 < v n) (hv0 : Tendsto v atTop (𝓝 0))
    (hν : (fun n ↦ t n / v n - 1) =o[atTop] (fun n ↦ (v n) ^ (1 / 2 : ℝ))) :
    (fun n ↦ t n ^ m * Real.log (t n) - v n ^ m * Real.log (v n)) =o[atTop]
      (fun n ↦ v n ^ m) := by
  have hrpow0 : Tendsto (fun n ↦ (v n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_half_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hv0, hv_pos⟩)
  have hν0 : Tendsto (fun n ↦ t n / v n - 1) atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (hν.trans ((isLittleO_one_iff ℝ).mpr hrpow0))
  have hv_gt : Tendsto v atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hv0, hv_pos⟩
  have hlogv : (fun n ↦ Real.log (v n)) =o[atTop] (fun n ↦ (v n) ^ (-1 / 2 : ℝ)) :=
    (isLittleO_log_rpow_nhdsGT_zero (r := -1 / 2) (by norm_num)).comp_tendsto hv_gt
  have hprod0 : Tendsto (fun n ↦ (t n / v n - 1) * Real.log (v n)) atTop (𝓝 0) := by
    have ho := hν.mul hlogv
    have h1 : (fun n ↦ (v n) ^ (1 / 2 : ℝ) * (v n) ^ (-1 / 2 : ℝ)) =ᶠ[atTop]
        (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hv_pos] with n hn
      rw [← Real.rpow_add hn, show (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero]
    exact (isLittleO_one_iff ℝ).mp (ho.congr' EventuallyEq.rfl h1)
  have hgeom0 : Tendsto (fun n ↦ ((t n / v n) ^ m - 1) * Real.log (v n)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n ↦ t n / v n) atTop (𝓝 1) := by
      simpa using hν0.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hsum : Tendsto (fun n ↦ ∑ i ∈ Finset.range m, (t n / v n) ^ i) atTop
        (𝓝 (∑ _ ∈ Finset.range m, (1 : ℝ))) :=
      tendsto_finsetSum _ fun i _ ↦ by simpa using hratio.pow i
    have hmul : Tendsto (fun n ↦ (∑ i ∈ Finset.range m, (t n / v n) ^ i) *
          ((t n / v n - 1) * Real.log (v n))) atTop
        (𝓝 ((∑ _ ∈ Finset.range m, (1 : ℝ)) * 0)) := hsum.mul hprod0
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [← mul_assoc, geom_sum_mul]
  have hlog1 : Tendsto (fun n ↦ (t n / v n) ^ m * Real.log (t n / v n)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n ↦ t n / v n) atTop (𝓝 1) := by
      simpa using hν0.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (hratio.pow m).mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio)
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [hv_pos] with n hn h0
    exact absurd h0 (pow_pos hn m).ne'
  · have hadd := hgeom0.add hlog1
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [hv_pos, hν0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn hball
    have hratio_pos : 0 < t n / v n := by
      rw [Real.dist_eq, sub_zero] at hball
      linarith [abs_lt.mp hball]
    have ht_eq : t n = v n * (t n / v n) := (mul_div_cancel₀ (t n) hn.ne').symm
    have hlogt : Real.log (t n) = Real.log (v n) + Real.log (t n / v n) := by
      conv_lhs => rw [ht_eq]
      exact Real.log_mul hn.ne' hratio_pos.ne'
    have hdiv : (t n ^ m * Real.log (t n) - v n ^ m * Real.log (v n)) / v n ^ m =
        (t n / v n) ^ m * Real.log (t n) - Real.log (v n) := by
      rw [div_pow]; field_simp [(pow_pos hn m).ne']
    rw [hdiv, hlogt]
    ring

/-! ### Explicit asymptotic iteration for $\ell = 2$ -/

private lemma scaledZSelf_two_sub_isLittleO :
    (fun t : ℝ ↦ scaledZSelf 2 t - (1 + (realZeta 0 / realZeta 2) * t)) =o[𝓝[>] (0 : ℝ)] id := by
  have hz2 : realZeta 2 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  have hrem := (isLittleO_pow_mul_half_nhdsGT_zero 2 1 (by decide)
    (staircaseZ_two_self_expansion 0 (ε := 1 / 2) (by norm_num))).const_mul_left (realZeta 2)⁻¹
  have hp : (fun t : ℝ ↦ t ^ 2) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ 1) :=
    (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hsq : (fun t : ℝ ↦ (realZeta (-1) * realZeta 0 / realZeta 2) * t ^ 2) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 1) :=
    hp.const_mul_left (realZeta (-1) * realZeta 0 / realZeta 2)
  refine (hrem.add hsq).congr' ?_ (Eventually.of_forall fun t ↦ pow_one t)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [scaledZSelf_apply, zetaProdConst_two]
  have hp2 : t ^ 2 * t ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 ht.ne')]
  have hp1 : t ^ 2 * t ^ (-1 : ℤ) = t := by
    rw [zpow_neg, zpow_one, show t ^ 2 * t⁻¹ = t * (t * t⁻¹) by ring,
      mul_inv_cancel₀ ht.ne', mul_one]
  have hinv : (realZeta 2)⁻¹ * realZeta 2 = 1 := inv_mul_cancel₀ hz2
  linear_combination -(realZeta 2)⁻¹ * (realZeta 2 * hp2 + realZeta 0 * hp1) - hinv

private lemma scaledZPred_two_sub_isLittleO :
    (fun t : ℝ ↦ scaledZPred 2 t -
      (1 - (realZeta 0 / realZeta 2) * t * Real.log t + (deriv realZeta 0 / realZeta 2) * t))
      =o[𝓝[>] (0 : ℝ)] id := by
  have hz2 : realZeta 2 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  have hrem := (isLittleO_pow_mul_half_nhdsGT_zero 1 1 le_rfl
    (staircaseZ_two_one_expansion 0 (ε := 1 / 2) (by norm_num))).const_mul_left (realZeta 2)⁻¹
  have hp : (fun t : ℝ ↦ t ^ 2) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ 1) :=
    (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)).mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hsq : (fun t : ℝ ↦ (realZeta (-1) * realZeta 0 / realZeta 2) * t ^ 2) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ t ^ 1) :=
    hp.const_mul_left (realZeta (-1) * realZeta 0 / realZeta 2)
  refine (hrem.sub hsq).congr' ?_ (Eventually.of_forall fun t ↦ pow_one t)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [scaledZPred_apply, zetaProdConst_two, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
    show 2 - 1 = 1 by decide, show ((2 : ℕ) : ℤ) - 1 = 1 by decide, pow_one, one_mul]
  have hp1 : t * t ^ (-1 : ℤ) = 1 := by rw [zpow_neg, zpow_one, mul_inv_cancel₀ ht.ne']
  have hinv : (realZeta 2)⁻¹ * realZeta 2 = 1 := inv_mul_cancel₀ hz2
  linear_combination -(realZeta 2)⁻¹ * (realZeta 2 * hp1) - hinv

private lemma hasSmallT_two_expansion_ratio_isLittleO :
    (fun t : ℝ ↦ saddleRatio 2 t / t -
      (1 - (realZeta 0 / realZeta 2) * t * Real.log t +
        ((deriv realZeta 0 - realZeta 0) / realZeta 2) * t)) =o[𝓝[>] (0 : ℝ)] id := by
  let a : ℝ := realZeta 0 / realZeta 2
  let b : ℝ := deriv realZeta 0 / realZeta 2
  let A : ℝ → ℝ := fun t ↦ -a * t * Real.log t + b * t
  let B : ℝ → ℝ := fun t ↦ a * t
  let yU : ℝ → ℝ := fun t ↦ scaledZSelf 2 t - 1
  have hid0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hyU_sub : (fun t ↦ yU t - B t) =o[𝓝[>] (0 : ℝ)] id := by
    simpa [yU, B, a, sub_sub] using scaledZSelf_two_sub_isLittleO
  have hyU_O : yU =O[𝓝[>] (0 : ℝ)] id :=
    (hyU_sub.isBigO.add ((isBigO_refl id _).const_mul_left a)).congr_left fun t ↦ by simp [B]
  have hyU_lim : Tendsto yU (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (hyU_O.trans_isLittleO isLittleO_id_nhdsGT_zero)
  have hinv_yU : (fun t ↦ (1 + yU t)⁻¹ - (1 - yU t)) =o[𝓝[>] (0 : ℝ)] id :=
    ((inv_one_add_sub_lin_isBigO.comp_tendsto hyU_lim).trans (hyU_O.pow 2)).trans_isLittleO
      (((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)).mono nhdsWithin_le_nhds).congr_right
        fun t ↦ pow_one t)
  have hinv_U : (fun t ↦ (scaledZSelf 2 t)⁻¹ - (1 - B t)) =o[𝓝[>] (0 : ℝ)] id := by
    refine (hinv_yU.sub hyU_sub).congr_left fun t ↦ ?_
    simp [yU]; ring
  have hV_sub : (fun t ↦ scaledZPred 2 t - (1 + A t)) =o[𝓝[>] (0 : ℝ)] id := by
    refine scaledZPred_two_sub_isLittleO.congr_left fun t ↦ ?_
    simp only [A, a, b]; ring
  have hA0 : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := (tendsto_mul_log_nhdsGT_zero.const_mul (-a)).add (hid0.const_mul b)
    rw [mul_zero, mul_zero, add_zero] at h1
    refine h1.congr fun t ↦ by simp [A]; ring
  have hU_inv_O : (fun t ↦ (scaledZSelf 2 t)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    have h1B : Tendsto (fun t ↦ 1 - B t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hid0.const_mul a)
      rw [mul_zero, sub_zero] at h
      exact h.congr fun _ ↦ rfl
    exact ((hinv_U.trans isLittleO_id_nhdsGT_zero).isBigO.add
      (tendsto_isBigO_one h1B)).congr_left fun t ↦ sub_add_cancel _ _
  have h1A_O : (fun t ↦ 1 + A t) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    tendsto_isBigO_one (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hA0)
  have hAB : (fun t ↦ A t * B t) =o[𝓝[>] (0 : ℝ)] id := by
    have hlim : Tendsto (fun t : ℝ ↦ (-a * (t * Real.log t) + b * t) * a) (𝓝[>] (0 : ℝ))
        (𝓝 0) := by
      have h := ((tendsto_mul_log_nhdsGT_zero.const_mul (-a)).add (hid0.const_mul b)).mul_const a
      simpa using h
    exact (((isBigO_refl id _).mul_isLittleO ((isLittleO_one_iff ℝ).mpr hlim)).congr_left
      fun t ↦ by simp only [A, B, id_eq]; ring).congr_right fun t ↦ mul_one t
  have h1 := (hV_sub.mul_isBigO hU_inv_O).congr_right fun t ↦ mul_one t
  have h2 := (h1A_O.mul_isLittleO hinv_U).congr_right fun t ↦ one_mul t
  refine ((h1.add h2).sub hAB).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hrat : saddleRatio 2 t / t = scaledZPred 2 t * (scaledZSelf 2 t)⁻¹ := by
    rw [saddleRatio_apply, scaledZPred_apply, scaledZSelf_apply, zetaProdConst_two]
    have hz2 : realZeta 2 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
    have hZ2 : staircaseZ 2 2 t ≠ 0 := (staircaseZ_pos (ℓ := 2) 2 ht).ne'
    rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, show 2 - 1 = 1 by decide,
      show ((2 : ℕ) : ℤ) - 1 = 1 by decide, pow_one, one_mul, ← div_eq_mul_inv]
    field_simp [ht.ne', hz2, hZ2]
  rw [hrat]
  simp only [A, B, a, b]
  ring

/-- Small-$t$ expansion of $h_2(t)/t$ (`hasSmallT_two_expansion_ratio`):
$h_2(t)/t = 1 - \frac{\zeta(0)}{\zeta(2)} t \ln t + \frac{\zeta'(0) - \zeta(0)}{\zeta(2)} t
+ o(t)$ as $t \to 0^+$. -/
theorem hasSmallT_two_expansion_ratio :
    Tendsto (fun t : ℝ ↦
      (saddleRatio 2 t / t -
        (1 - (realZeta 0 / realZeta 2) * t * Real.log t +
          ((deriv realZeta 0 - realZeta 0) / realZeta 2) * t)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  hasSmallT_two_expansion_ratio_isLittleO.tendsto_div_nhds_zero

/-- Remainder bound $\Delta_n - \mathscr{E}_2(k_n / n) = o(k_n / n)$ for $\ell = 2$. -/
theorem starrDelta_two_sub_starrCorrTwo_isLittleO {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 s)) :
    (fun n : ℕ ↦ starrDelta 2 n (k n) - starrCorrTwo ((k n : ℝ) / (n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) := by
  have hk' : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)))
      atTop (𝓝 s) := by
    simpa [show ((2 : ℝ) - 1) / (2 : ℝ) = (1 / 2 : ℝ) by norm_num] using hk
  let v : ℕ → ℝ := fun n ↦ (k n : ℝ) / (n : ℝ)
  let t : ℕ → ℝ := fun n ↦ saddleT 2 n (k n)
  let a : ℝ := realZeta 0 / realZeta 2
  let b : ℝ := (deriv realZeta 0 - realZeta 0) / realZeta 2
  have hev_kn := eventually_pos_lt_of_tendsto (by decide : 2 ≤ 2) hs0 hs1 hk'
  have hv_pos : ∀ᶠ n in atTop, 0 < v n := hev_kn.mono fun _ ⟨hk_pos, hkn⟩ ↦
    div_pos (Nat.cast_pos.mpr hk_pos) (Nat.cast_pos.mpr (lt_trans hk_pos hkn))
  have ht_pos : ∀ᶠ n in atTop, 0 < t n := hev_kn.mono fun _ ⟨hk_pos, hkn⟩ ↦
    saddleT_pos (by decide) hk_pos hkn
  have hv0 : Tendsto v atTop (𝓝 0) := tendsto_ratio_kn_n_zero (by decide) hs0 hs1 hk'
  have hv_gt : Tendsto v atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hv0, hv_pos⟩
  have ht0 : Tendsto t atTop (𝓝[>] (0 : ℝ)) := tendsto_saddleT_nhdsGT_zero (by decide) hs0 hs1 hk'
  have ht_div : Tendsto (fun n ↦ t n / v n) atTop (𝓝 1) := by
    refine (tendsto_saddleT_div_ratio (by decide) hs0 hs1 hk').congr fun n ↦ ?_
    simp only [t, v]; norm_num
  have ht_O_v : t =O[atTop] v :=
    isBigO_of_div_tendsto_nhds (hv_pos.mono fun _ hn h0 ↦ absurd h0 hn.ne') 1 ht_div
  have hcomp_ratio :
      (fun n ↦ v n / t n - (1 - a * t n * Real.log (t n) + b * t n)) =o[atTop] t := by
    refine (hasSmallT_two_expansion_ratio_isLittleO.comp_tendsto ht0).congr' ?_ EventuallyEq.rfl
    filter_upwards [hev_kn] with n ⟨hk_pos, hkn⟩
    have hsat := saddleRatio_saddleT (ℓ := 2) (by decide) hk_pos hkn
    simp only [Function.comp_def, t, v, a, b] at hsat ⊢
    rw [hsat]; norm_num
  have hvn_eq :
      (fun n ↦ t n - v n - (a * t n ^ 2 * Real.log (t n) - b * t n ^ 2)) =o[atTop]
        (fun n ↦ v n ^ 2) := by
    have hm := (((isBigO_refl t atTop).mul_isLittleO hcomp_ratio).trans_isBigO
      ((ht_O_v.pow 2).congr_left fun n ↦ sq (t n))).neg_left
    refine hm.congr' ?_ EventuallyEq.rfl
    filter_upwards [ht_pos] with n hn
    field_simp [hn.ne']; ring
  have hν_half : (fun n ↦ t n / v n - 1) =o[atTop] (fun n ↦ v n ^ (1 / 2 : ℝ)) := by
    have htl : (fun n ↦ t n * Real.log (t n)) =o[atTop] (fun n ↦ t n ^ (1 / 2 : ℝ)) :=
      isLittleO_mul_log_rpow_half_nhdsGT_zero.comp_tendsto ht0
    have htid : t =o[atTop] (fun n ↦ t n ^ (1 / 2 : ℝ)) :=
      isLittleO_self_rpow_half_nhdsGT_zero.comp_tendsto ht0
    have hsub_t : (fun n ↦ (t n - v n) / t n) =o[atTop] (fun n ↦ t n ^ (1 / 2 : ℝ)) := by
      have hc := ((htl.const_mul_left a).sub (htid.const_mul_left b)).sub
        (hcomp_ratio.trans htid)
      refine hc.congr' ?_ EventuallyEq.rfl
      filter_upwards [ht_pos] with n hn
      field_simp [hn.ne']; ring
    have ht_half_O : (fun n ↦ t n ^ (1 / 2 : ℝ)) =O[atTop] (fun n ↦ v n ^ (1 / 2 : ℝ)) := by
      have hdiv_rpow : Tendsto (fun n ↦ t n ^ (1 / 2 : ℝ) / v n ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n ↦ (t n / v n) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
          simpa [Function.comp_def] using ((Real.continuousAt_rpow_const 1 (1 / 2 : ℝ)
            (Or.inl one_ne_zero)).tendsto.comp ht_div)
        refine h1.congr' ?_
        filter_upwards [ht_pos, hv_pos] with n htn hvn
        exact Real.div_rpow htn.le hvn.le _
      exact isBigO_of_div_tendsto_nhds
        (hv_pos.mono fun _ hn h0 ↦ absurd h0 (Real.rpow_pos_of_pos hn _).ne') 1 hdiv_rpow
    have hmul := (((tendsto_isBigO_one ht_div).mul_isLittleO hsub_t).congr_right
      fun _ ↦ one_mul _).trans_isBigO ht_half_O
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [ht_pos, hv_pos] with n htn hvn
    field_simp [htn.ne', hvn.ne']
  have hν0 : Tendsto (fun n ↦ t n / v n - 1) atTop (𝓝 0) := by
    simpa using ht_div.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlog2 := pow_mul_log_sub_isLittleO 2 hv_pos hv0 hν_half
  have hlog1 := pow_mul_log_sub_isLittleO 1 hv_pos hv0 hν_half
  have hpow2 := pow_sub_pow_isLittleO 2 hν0 hv_pos
  have hpow1 := pow_sub_pow_isLittleO 1 hν0 hv_pos
  have heps : (fun n ↦ starrEps 2 n (k n) - (a * v n * Real.log (v n) - b * v n)) =o[atTop] v := by
    have hvn_v : (fun n ↦ t n - v n - (a * v n ^ 2 * Real.log (v n) - b * v n ^ 2)) =o[atTop]
        (fun n ↦ v n ^ 2) :=
      ((hvn_eq.add (hlog2.const_mul_left a)).sub (hpow2.const_mul_left b)).congr_left
        fun n ↦ by ring
    refine ((isBigO_refl (fun n ↦ (v n)⁻¹) atTop).mul_isLittleO hvn_v).congr' ?_ ?_
    · filter_upwards [hev_kn, hv_pos] with n ⟨hk_pos, hkn⟩ hvn
      have hk_ne : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk_pos hkn)).ne'
      rw [starrEps_apply]; dsimp only [t, v]
      field_simp [hvn.ne', hk_ne, hn_ne]; ring
    · filter_upwards [hv_pos] with n hn
      rw [inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hn.ne']
  have hlogU : (fun n ↦ Real.log (scaledZSelf 2 (t n)) - a * v n) =o[atTop] v := by
    let yU : ℕ → ℝ := fun n ↦ scaledZSelf 2 (t n) - 1
    have hyU_sub : (fun n ↦ yU n - a * t n) =o[atTop] v :=
      (((scaledZSelf_two_sub_isLittleO.comp_tendsto ht0).congr_right fun _ ↦ rfl).trans_isBigO
        ht_O_v).congr_left fun n ↦ by simp only [Function.comp_def, yU, a]; ring
    have hyU_O : yU =O[atTop] v :=
      (hyU_sub.isBigO.add (ht_O_v.const_mul_left a)).congr_left fun n ↦ by simp
    have hyU_half : yU =o[atTop] (fun n ↦ v n ^ (1 / 2 : ℝ)) :=
      hyU_O.trans_isLittleO (isLittleO_self_rpow_half_nhdsGT_zero.comp_tendsto hv_gt)
    have hlog_err : (fun n ↦ Real.log (scaledZSelf 2 (t n)) - yU n) =o[atTop] v :=
      (log_one_add_first_order hv_gt hyU_half).congr_left fun n ↦ by
        dsimp only [yU]; rw [add_sub_cancel]
    have hpow1' : (fun n ↦ t n - v n) =o[atTop] v := by simpa using hpow1
    exact ((hlog_err.add hyU_sub).add (hpow1'.const_mul_left a)).congr_left fun n ↦ by ring
  have hlogh :
      (fun n ↦ Real.log (saddleRatio 2 (t n) / t n) - (-a * v n * Real.log (v n) + b * v n))
        =o[atTop] v := by
    let z : ℕ → ℝ := fun n ↦ saddleRatio 2 (t n) / t n - 1
    have hz_sub : (fun n ↦ z n - (-a * t n * Real.log (t n) + b * t n)) =o[atTop] v := by
      refine (hcomp_ratio.trans_isBigO ht_O_v).congr' ?_ EventuallyEq.rfl
      filter_upwards [hev_kn] with n ⟨hk_pos, hkn⟩
      have hsat := saddleRatio_saddleT (ℓ := 2) (by decide) hk_pos hkn
      simp only [z, t, v, a, b, hsat]; ring
    have hz_half : z =o[atTop] (fun n ↦ v n ^ (1 / 2 : ℝ)) := by
      have hv_t_O : (fun n ↦ v n / t n) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
        tendsto_isBigO_one (by simpa using (ht_div.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _)
      refine ((hν_half.mul_isBigO hv_t_O).neg_left).congr' ?_
        (Eventually.of_forall fun n ↦ mul_one _)
      filter_upwards [hev_kn, ht_pos, hv_pos] with n ⟨hk_pos, hkn⟩ htn hvn
      have hsat := saddleRatio_saddleT (ℓ := 2) (by decide) hk_pos hkn
      dsimp only [z, t, v] at htn hvn ⊢
      rw [hsat]
      have hk_ne : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk_pos hkn)).ne'
      field_simp [htn.ne', hvn.ne', hk_ne, hn_ne]; ring
    have hlog_err : (fun n ↦ Real.log (saddleRatio 2 (t n) / t n) - z n) =o[atTop] v :=
      (log_one_add_first_order hv_gt hz_half).congr_left fun n ↦ by
        dsimp only [z]; rw [add_sub_cancel]
    have hlog1' : (fun n ↦ t n * Real.log (t n) - v n * Real.log (v n)) =o[atTop] v := by
      simpa using hlog1
    have hpow1' : (fun n ↦ t n - v n) =o[atTop] v := by simpa using hpow1
    refine (((hlog_err.add hz_sub).sub (hlog1'.const_mul_left a)).add
      (hpow1'.const_mul_left b)).congr_left fun n ↦ ?_
    ring
  refine ((heps.add hlogU).add (hlogh.const_mul_left 2)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_kn] with n ⟨hk_pos, hkn⟩
  rw [starrDelta_eq_add_logs (by decide) hk_pos hkn, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
    one_mul, Nat.cast_ofNat, starrCorrTwo_apply, constI1Log_def, constI1_def]
  simp only [t, v, a, b]; ring

/-- Remainder vanishing $\lim_{n \to \infty} k_n \bigl(\Delta_n - \mathscr{E}_2(k_n / n)\bigr)
= 0$ for $\ell = 2$. -/
theorem tendsto_kn_mul_starrDelta_sub_starrCorrTwo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) * (starrDelta 2 n (k n) -
      starrCorrTwo ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0) := by
  have hk' : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)))
      atTop (𝓝 s) := by
    simpa [show ((2 : ℝ) - 1) / (2 : ℝ) = (1 / 2 : ℝ) by norm_num] using hk
  have hmul := (isBigO_refl (fun n : ℕ ↦ (k n : ℝ)) atTop).mul_isLittleO
    (starrDelta_two_sub_starrCorrTwo_isLittleO hs0 hs1 hk)
  have hprod := tendsto_kn_mul_ratio_pow_pred (ℓ := 2) (by decide) hs0 hs1 hk'
  simp only [show 2 - 1 = 1 by decide, pow_one] at hprod
  exact (isLittleO_one_iff ℝ).mp (hmul.trans_isBigO (tendsto_isBigO_one hprod))

/-! ### Explicit asymptotic iteration for $\ell = 3$ -/

/-- Explicit cubic coefficient $C$ in the small-$t$ expansion of $h_3(t)$. -/
noncomputable def constC_three : ℝ :=
  (-(realZeta 0 ^ 2 * realZeta 2) - 2 * realZeta (-1) * realZeta 0 * realZeta 3 +
    4 * deriv realZeta (-1) * realZeta 0 * realZeta 3 +
    4 * realZeta (-1) * deriv realZeta 0 * realZeta 3) / (4 * realZeta 2 * realZeta 3 ^ 2)

theorem constC_three_def :
    constC_three =
      (-(realZeta 0 ^ 2 * realZeta 2) - 2 * realZeta (-1) * realZeta 0 * realZeta 3 +
        4 * deriv realZeta (-1) * realZeta 0 * realZeta 3 +
        4 * realZeta (-1) * deriv realZeta 0 * realZeta 3) / (4 * realZeta 2 * realZeta 3 ^ 2) := by
  rfl

private lemma scaledZSelf_three_sub_isLittleO :
    (fun t : ℝ ↦ scaledZSelf 3 t -
      (1 + (realZeta 0 / (2 * realZeta 3)) * t +
        (realZeta (-1) * realZeta 0 / (2 * realZeta 2 * realZeta 3)) * t ^ 2))
      =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  have hz2 : realZeta 2 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  have hz3 : realZeta 3 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  have hrem := (isLittleO_pow_mul_half_nhdsGT_zero 3 2 (by decide)
    (staircaseZ_self_expansion_high (ℓ := 3) (by decide) 0 (ε := 1 / 2)
      (by norm_num))).const_mul_left (zetaProdConst 3)⁻¹
  refine hrem.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [scaledZSelf_apply, zetaProdConst_three, zetaProdConst_two, zetaProdConst_one]
  have hp3 : t ^ 3 * t ^ (-(3 : ℕ) : ℤ) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero 3 ht.ne')]
  have hp2 : t ^ 3 * t ^ (-(3 : ℕ) + 1 : ℤ) = t := by
    rw [← zpow_natCast t 3, ← zpow_add₀ ht.ne',
      show ((3 : ℕ) : ℤ) + (-(3 : ℕ) + 1) = 1 by decide, zpow_one]
  have hp1 : t ^ 3 * t ^ (-(3 : ℕ) + 2 : ℤ) = t ^ 2 := by
    rw [← zpow_natCast t 3, ← zpow_add₀ ht.ne',
      show ((3 : ℕ) : ℤ) + (-(3 : ℕ) + 2) = ((2 : ℕ) : ℤ) by decide, zpow_natCast]
  have hinv : (2 * realZeta 2 * realZeta 3)⁻¹ * (2 * realZeta 2 * realZeta 3) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hz2) hz3)
  have h1 : (2 * realZeta 2 * realZeta 3)⁻¹ * (realZeta 0 * realZeta 2) =
      realZeta 0 / (2 * realZeta 3) := by field_simp [hz2, hz3]
  have h2 : (2 * realZeta 2 * realZeta 3)⁻¹ * (realZeta (-1) * realZeta 0) =
      realZeta (-1) * realZeta 0 / (2 * realZeta 2 * realZeta 3) := by field_simp [hz2, hz3]
  linear_combination -(2 * realZeta 2 * realZeta 3)⁻¹ *
      (2 * realZeta 2 * realZeta 3 * hp3 + realZeta 0 * realZeta 2 * hp2 +
        realZeta (-1) * realZeta 0 * hp1) - hinv - t * h1 - t ^ 2 * h2

private lemma scaledZPred_three_sub_isLittleO :
    (fun t : ℝ ↦ scaledZPred 3 t -
      (1 + (realZeta 0 / realZeta 3) * t -
        (realZeta (-1) * realZeta 0 / (realZeta 2 * realZeta 3)) * t ^ 2 * Real.log t +
        ((deriv realZeta (-1) * realZeta 0 + realZeta (-1) * deriv realZeta 0) /
          (realZeta 2 * realZeta 3)) * t ^ 2))
      =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  have hz2 : realZeta 2 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  have hz3 : realZeta 3 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  have hrem := (isLittleO_pow_mul_half_nhdsGT_zero 2 2 le_rfl
    (staircaseZ_three_two_expansion 0 (ε := 1 / 2) (by norm_num))).const_mul_left
    (2 * (zetaProdConst 3)⁻¹)
  refine hrem.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [scaledZPred_apply, zetaProdConst_three, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num,
    show 3 - 1 = 2 by decide, show ((3 : ℕ) : ℤ) - 1 = 2 by decide]
  have hp2 : t ^ 2 * t ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 ht.ne')]
  have hp1 : t ^ 2 * t ^ (-1 : ℤ) = t := by
    rw [zpow_neg, zpow_one, show t ^ 2 * t⁻¹ = t * (t * t⁻¹) by ring,
      mul_inv_cancel₀ ht.ne', mul_one]
  have hinv : 2 * (2 * realZeta 2 * realZeta 3)⁻¹ * (realZeta 2 * realZeta 3) = 1 := by
    field_simp [hz2, hz3]
  have h1 : 2 * (2 * realZeta 2 * realZeta 3)⁻¹ * (realZeta 0 * realZeta 2) =
      realZeta 0 / realZeta 3 := by field_simp [hz2, hz3]
  have h2log : 2 * (2 * realZeta 2 * realZeta 3)⁻¹ * (realZeta (-1) * realZeta 0) =
      realZeta (-1) * realZeta 0 / (realZeta 2 * realZeta 3) := by field_simp [hz2, hz3]
  have h2 : 2 * (2 * realZeta 2 * realZeta 3)⁻¹ *
      (deriv realZeta (-1) * realZeta 0 + realZeta (-1) * deriv realZeta 0) =
      (deriv realZeta (-1) * realZeta 0 + realZeta (-1) * deriv realZeta 0) /
        (realZeta 2 * realZeta 3) := by field_simp [hz2, hz3]
  linear_combination -2 * (2 * realZeta 2 * realZeta 3)⁻¹ *
      (realZeta 2 * realZeta 3 * hp2 + realZeta 0 * realZeta 2 * hp1) -
    hinv - t * h1 + t ^ 2 * Real.log t * h2log - t ^ 2 * h2

private lemma saddleRatio_three_div_expansion :
    (fun t : ℝ ↦ saddleRatio 3 t / t -
      (1 + realZeta 0 / (2 * realZeta 3) * t -
        realZeta (-1) * realZeta 0 / (realZeta 2 * realZeta 3) * t ^ 2 * Real.log t +
        constC_three * t ^ 2)) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  have hz2 : realZeta 2 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  have hz3 : realZeta 3 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  let a₁ : ℝ := realZeta 0 / (2 * realZeta 3)
  let a₂ : ℝ := realZeta (-1) * realZeta 0 / (2 * realZeta 2 * realZeta 3)
  let b₁ : ℝ := realZeta 0 / realZeta 3
  let b₂log : ℝ := -(realZeta (-1) * realZeta 0 / (realZeta 2 * realZeta 3))
  let b₂ : ℝ := (deriv realZeta (-1) * realZeta 0 + realZeta (-1) * deriv realZeta 0) /
    (realZeta 2 * realZeta 3)
  let P : ℝ → ℝ := fun t ↦ 1 + b₁ * t + b₂log * t ^ 2 * Real.log t + b₂ * t ^ 2
  let Q : ℝ → ℝ := fun t ↦ 1 - a₁ * t + (a₁ ^ 2 - a₂) * t ^ 2
  let yU : ℝ → ℝ := fun t ↦ scaledZSelf 3 t - 1
  have hid0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsq0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid0.pow 2
  have hyU_sub : (fun t ↦ yU t - (a₁ * t + a₂ * t ^ 2)) =o[𝓝[>] (0 : ℝ)] (fun t ↦ t ^ 2) := by
    refine scaledZSelf_three_sub_isLittleO.congr_left fun t ↦ ?_
    simp only [yU, a₁, a₂]; ring
  have hsq_id : (fun t : ℝ ↦ t ^ 2) =O[𝓝[>] (0 : ℝ)] id :=
    (((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)).mono nhdsWithin_le_nhds).congr_right
      fun t ↦ pow_one t).isBigO
  have hyU_lin : (fun t ↦ yU t - a₁ * t) =O[𝓝[>] (0 : ℝ)] (fun t ↦ t ^ 2) :=
    (hyU_sub.isBigO.add ((isBigO_refl (fun t : ℝ ↦ t ^ 2) _).const_mul_left a₂)).congr_left
      fun t ↦ by ring
  have hyU_O : yU =O[𝓝[>] (0 : ℝ)] id :=
    ((hyU_lin.trans hsq_id).add ((isBigO_refl id _).const_mul_left a₁)).congr_left
      fun t ↦ by simp
  have hyU0 : Tendsto yU (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (hyU_O.trans_isLittleO isLittleO_id_nhdsGT_zero)
  have hyU_sq : (fun t ↦ yU t ^ 2 - a₁ ^ 2 * t ^ 2) =o[𝓝[>] (0 : ℝ)] (fun t ↦ t ^ 2) := by
    have hsum_O : (fun t ↦ yU t + a₁ * t) =O[𝓝[>] (0 : ℝ)] id :=
      (hyU_O.add ((isBigO_refl id _).const_mul_left a₁)).congr_left fun _ ↦ rfl
    have hmul := (hyU_lin.mul hsum_O).trans_isLittleO
      (((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)).mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).congr'
        (Eventually.of_forall fun t ↦ by dsimp only [id_eq]; ring)
        (Eventually.of_forall fun _ ↦ rfl))
    exact hmul.congr_left fun t ↦ by ring
  have hcube_o : (fun t : ℝ ↦ yU t ^ 3) =o[𝓝[>] (0 : ℝ)] (fun t ↦ t ^ 2) :=
    (hyU_O.pow 3).trans_isLittleO
      ((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)).mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have hinv_U : (fun t ↦ (scaledZSelf 3 t)⁻¹ - Q t) =o[𝓝[>] (0 : ℝ)] (fun t ↦ t ^ 2) := by
    have hinv := (inv_one_add_sub_quad_isBigO.comp_tendsto hyU0).trans_isLittleO hcube_o
    refine ((hinv.sub hyU_sub).add hyU_sq).congr_left fun t ↦ ?_
    dsimp only [Function.comp_def, yU, Q]; ring
  have hV_sub : (fun t ↦ scaledZPred 3 t - P t) =o[𝓝[>] (0 : ℝ)] (fun t ↦ t ^ 2) := by
    refine scaledZPred_three_sub_isLittleO.congr_left fun t ↦ ?_
    simp only [P, b₁, b₂log, b₂]; ring
  have hQ_lim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 - a₁ * t + (a₁ ^ 2 - a₂) * t ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (1 - a₁ * 0 + (a₁ ^ 2 - a₂) * 0)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hid0.const_mul a₁)).add
        (hsq0.const_mul (a₁ ^ 2 - a₂))
    simpa [Q] using h0
  have hP_lim : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have htlog : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [sq, mul_assoc] using hid0.mul tendsto_mul_log_nhdsGT_zero
    have h0 : Tendsto (fun t : ℝ ↦ 1 + b₁ * t + b₂log * (t ^ 2 * Real.log t) + b₂ * t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + b₁ * 0 + b₂log * 0 + b₂ * 0)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).add (hid0.const_mul b₁)).add
        (htlog.const_mul b₂log)).add (hsq0.const_mul b₂)
    simpa [P, mul_assoc] using h0
  have hU_inv_O : (fun t ↦ (scaledZSelf 3 t)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    ((hinv_U.trans ((isLittleO_one_iff ℝ).mpr hsq0)).isBigO.add
      (tendsto_isBigO_one hQ_lim)).congr_left fun t ↦ sub_add_cancel _ _
  have hP_O : P =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := tendsto_isBigO_one hP_lim
  have hPQ :
      (fun t ↦ P t * Q t - (1 + a₁ * t + b₂log * t ^ 2 * Real.log t + constC_three * t ^ 2))
        =o[𝓝[>] (0 : ℝ)] (fun t ↦ t ^ 2) := by
    have hb1 : b₁ - a₁ = a₁ := by dsimp only [a₁, b₁]; field_simp [hz3]; ring
    have hCeq : b₂ - b₁ * a₁ + a₁ ^ 2 - a₂ = constC_three := by
      rw [constC_three_def]; dsimp only [a₁, a₂, b₁, b₂]; field_simp [hz2, hz3]; ring
    have hlim : Tendsto (fun t : ℝ ↦ b₁ * (a₁ ^ 2 - a₂) * t +
          (b₂log * (t * Real.log t) + b₂ * t) * (-a₁ + (a₁ ^ 2 - a₂) * t))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 := hid0.const_mul (b₁ * (a₁ ^ 2 - a₂))
      have h2 := ((tendsto_mul_log_nhdsGT_zero.const_mul b₂log).add (hid0.const_mul b₂)).mul
        ((tendsto_const_nhds (x := (-a₁))).add (hid0.const_mul (a₁ ^ 2 - a₂)))
      simpa using h1.add h2
    have hrem := ((isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝[>] (0 : ℝ))).mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr hlim)).congr_right fun t ↦ mul_one (t ^ 2)
    refine hrem.congr_left fun t ↦ ?_
    rw [← hCeq, ← hb1]
    simp only [P, Q]; ring
  have h1 := (hV_sub.mul_isBigO hU_inv_O).congr_right fun t ↦ mul_one (t ^ 2)
  have h2 := (hP_O.mul_isLittleO hinv_U).congr_right fun t ↦ one_mul (t ^ 2)
  refine ((h1.add h2).add hPQ).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hrat : saddleRatio 3 t / t = scaledZPred 3 t * (scaledZSelf 3 t)⁻¹ := by
    rw [saddleRatio_apply, scaledZPred_apply, scaledZSelf_apply, zetaProdConst_three]
    have hZ3 : staircaseZ 3 3 t ≠ 0 := (staircaseZ_pos (ℓ := 3) 3 ht).ne'
    rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, show 3 - 1 = 2 by decide,
      show ((3 : ℕ) : ℤ) - 1 = 2 by decide, ← div_eq_mul_inv]
    field_simp [ht.ne', hz2, hz3, hZ3]
  rw [hrat]
  simp only [a₁, b₂log]; ring

/-- Small-$t$ expansion of $h_3(t)$:
$h_3(t) = t + \frac{\zeta(0)}{2\zeta(3)} t^2 - \frac{\zeta(-1)\zeta(0)}{\zeta(2)\zeta(3)}
t^3 \ln t + C t^3 + o(t^3)$ as $t \to 0^+$. -/
theorem saddleRatio_three_expansion :
    (fun t : ℝ ↦ saddleRatio 3 t -
      (t + realZeta 0 / (2 * realZeta 3) * t ^ 2 -
        realZeta (-1) * realZeta 0 / (realZeta 2 * realZeta 3) * t ^ 3 * Real.log t +
        constC_three * t ^ 3)) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ 3) := by
  have hm := (isBigO_refl id (𝓝[>] (0 : ℝ))).mul_isLittleO saddleRatio_three_div_expansion
  refine hm.congr' ?_ (Eventually.of_forall fun t ↦ by simp [pow_succ'])
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [id_eq]; field_simp [ht.ne']

/-- Remainder bound $\Delta_n - \mathscr{E}_3(k_n / n) = o\bigl((k_n / n)^2\bigr)$ for
$\ell = 3$. -/
theorem starrDelta_three_sub_starrCorrThree_isLittleO {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) :
    (fun n : ℕ ↦ starrDelta 3 n (k n) - starrCorrThree ((k n : ℝ) / (n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) ^ 2) := by
  have hk' : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((3 : ℝ) - 1) / (3 : ℝ)))
      atTop (𝓝 s) := by
    simpa [show ((3 : ℝ) - 1) / (3 : ℝ) = (2 / 3 : ℝ) by norm_num] using hk
  let u : ℕ → ℝ := fun n ↦ (k n : ℝ) / (n : ℝ)
  let v : ℕ → ℝ := fun n ↦ 2 * u n
  let t : ℕ → ℝ := fun n ↦ saddleT 3 n (k n)
  let a₁ : ℝ := realZeta 0 / (2 * realZeta 3)
  let a₂ : ℝ := realZeta (-1) * realZeta 0 / (2 * realZeta 2 * realZeta 3)
  let b₂log : ℝ := -(realZeta (-1) * realZeta 0 / (realZeta 2 * realZeta 3))
  let C : ℝ := constC_three
  have hev_kn := eventually_pos_lt_of_tendsto (by decide : 2 ≤ 3) hs0 hs1 hk'
  have hu_pos : ∀ᶠ n in atTop, 0 < u n := hev_kn.mono fun _ ⟨hk_pos, hkn⟩ ↦
    div_pos (Nat.cast_pos.mpr hk_pos) (Nat.cast_pos.mpr (lt_trans hk_pos hkn))
  have hv_pos : ∀ᶠ n in atTop, 0 < v n := hu_pos.mono fun _ hu ↦ by positivity
  have ht_pos : ∀ᶠ n in atTop, 0 < t n := hev_kn.mono fun _ ⟨hk_pos, hkn⟩ ↦
    saddleT_pos (by decide) hk_pos hkn
  have hv0 : Tendsto v atTop (𝓝 0) := by
    simpa [v, u] using (tendsto_ratio_kn_n_zero (by decide) hs0 hs1 hk').const_mul 2
  have hv_gt : Tendsto v atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hv0, hv_pos⟩
  have ht0 : Tendsto t atTop (𝓝[>] (0 : ℝ)) := tendsto_saddleT_nhdsGT_zero (by decide) hs0 hs1 hk'
  have ht_div : Tendsto (fun n ↦ t n / v n) atTop (𝓝 1) := by
    refine (tendsto_saddleT_div_ratio (by decide) hs0 hs1 hk').congr fun n ↦ ?_
    simp only [t, v, u]; norm_num; ring
  have ht_O_v : t =O[atTop] v :=
    isBigO_of_div_tendsto_nhds (hv_pos.mono fun _ hn h0 ↦ absurd h0 hn.ne') 1 ht_div
  have hcomp_h3 : (fun n ↦ v n - (t n + a₁ * t n ^ 2 + b₂log * t n ^ 3 * Real.log (t n) +
        C * t n ^ 3)) =o[atTop] (fun n ↦ v n ^ 3) := by
    refine (saddleRatio_three_expansion.comp_tendsto ht0).trans_isBigO
      (ht_O_v.pow 3) |>.congr' ?_ EventuallyEq.rfl
    filter_upwards [hev_kn] with n ⟨hk_pos, hkn⟩
    have hsat := saddleRatio_saddleT (ℓ := 3) (by decide) hk_pos hkn
    simp only [Function.comp_def, t, v, u, a₁, b₂log, C] at hsat ⊢
    rw [hsat]; norm_num; ring
  have hcomp_div : (fun n ↦ v n / t n - (1 + a₁ * t n + b₂log * t n ^ 2 * Real.log (t n) +
        C * t n ^ 2)) =o[atTop] (fun n ↦ v n ^ 2) := by
    refine (saddleRatio_three_div_expansion.comp_tendsto ht0).trans_isBigO
      (ht_O_v.pow 2) |>.congr' ?_ EventuallyEq.rfl
    filter_upwards [hev_kn] with n ⟨hk_pos, hkn⟩
    have hsat := saddleRatio_saddleT (ℓ := 3) (by decide) hk_pos hkn
    simp only [Function.comp_def, t, v, u, a₁, b₂log, C] at hsat ⊢
    rw [hsat]; norm_num; ring
  have hv3_o_v2 : (fun n ↦ v n ^ 3) =o[atTop] (fun n ↦ v n ^ 2) :=
    ((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)).comp_tendsto hv0).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
  have hv2_o_v : (fun n ↦ v n ^ 2) =o[atTop] v :=
    ((isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)).comp_tendsto hv0).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun n ↦ pow_one (v n))
  have ht3log_o : (fun n ↦ t n ^ 3 * Real.log (t n)) =o[atTop] (fun n ↦ v n ^ 2) := by
    have hm := (ht_O_v.pow 2).mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr (tendsto_mul_log_nhdsGT_zero.comp ht0))
    exact hm.congr' (Eventually.of_forall fun n ↦ by dsimp only [Function.comp_def]; ring)
      (Eventually.of_forall fun n ↦ mul_one _)
  have ht_sub_v_quad : (fun n ↦ t n - v n + a₁ * t n ^ 2) =o[atTop] (fun n ↦ v n ^ 2) := by
    have hc := ((hcomp_h3.neg_left.trans hv3_o_v2).sub (ht3log_o.const_mul_left b₂log)).sub
      (((ht_O_v.pow 3).trans_isLittleO hv3_o_v2).const_mul_left C)
    exact hc.congr_left fun n ↦ by ring
  have ht_sub_v_O : (fun n ↦ t n - v n) =O[atTop] (fun n ↦ v n ^ 2) :=
    (ht_sub_v_quad.isBigO.sub ((ht_O_v.pow 2).const_mul_left a₁)).congr_left fun n ↦ by ring
  have hν_O : (fun n ↦ t n / v n - 1) =O[atTop] v := by
    refine ((isBigO_refl (fun n ↦ (v n)⁻¹) atTop).mul ht_sub_v_O).congr' ?_ ?_
    · filter_upwards [hv_pos] with n hn; field_simp [hn.ne']
    · filter_upwards [hv_pos] with n hn; rw [inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hn.ne']
  have hν_half : (fun n ↦ t n / v n - 1) =o[atTop] (fun n ↦ v n ^ (1 / 2 : ℝ)) :=
    hν_O.trans_isLittleO (isLittleO_self_rpow_half_nhdsGT_zero.comp_tendsto hv_gt)
  have hν0 : Tendsto (fun n ↦ t n / v n - 1) atTop (𝓝 0) := by
    simpa using ht_div.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlog3 := pow_mul_log_sub_isLittleO 3 hv_pos hv0 hν_half
  have hlog2 := pow_mul_log_sub_isLittleO 2 hv_pos hv0 hν_half
  have hpow3 := pow_sub_pow_isLittleO 3 hν0 hv_pos
  have hpow2 := pow_sub_pow_isLittleO 2 hν0 hv_pos
  have ht_lin2 : (fun n ↦ t n - (v n - a₁ * v n ^ 2)) =o[atTop] (fun n ↦ v n ^ 2) :=
    (ht_sub_v_quad.sub (hpow2.const_mul_left a₁)).congr_left fun n ↦ by ring
  have ht_sq_v : (fun n ↦ t n ^ 2 - (v n ^ 2 - 2 * a₁ * v n ^ 3)) =o[atTop] (fun n ↦ v n ^ 3) := by
    have hsum_O : (fun n ↦ t n + (v n - a₁ * v n ^ 2)) =O[atTop] v :=
      (ht_O_v.add ((isBigO_refl v atTop).sub (hv2_o_v.isBigO.const_mul_left a₁))).congr_left
        fun _ ↦ rfl
    have hmul : (fun n ↦ t n ^ 2 - (v n - a₁ * v n ^ 2) ^ 2) =o[atTop] (fun n ↦ v n ^ 3) :=
      (ht_lin2.mul_isBigO hsum_O).congr' (Eventually.of_forall fun n ↦ by ring)
        (Eventually.of_forall fun n ↦ (pow_succ (v n) 2).symm)
    have hv4_o : (fun n ↦ a₁ ^ 2 * v n ^ 4) =o[atTop] (fun n ↦ v n ^ 3) :=
      (((isBigO_refl (fun n ↦ v n ^ 3) atTop).mul_isLittleO
        ((isLittleO_one_iff ℝ).mpr hv0)).const_mul_left (a₁ ^ 2)).congr'
        (Eventually.of_forall fun n ↦ by ring) (Eventually.of_forall fun n ↦ mul_one _)
    exact (hmul.add hv4_o).congr_left fun n ↦ by ring
  have heps : (fun n ↦ 2 * starrEps 3 n (k n) -
      (-2 * a₁ * v n - 2 * b₂log * v n ^ 2 * Real.log (v n) +
        (4 * a₁ ^ 2 - 2 * C) * v n ^ 2)) =o[atTop] (fun n ↦ v n ^ 2) := by
    have htv3 : (fun n ↦ t n - v n - (-a₁ * v n ^ 2 - b₂log * v n ^ 3 * Real.log (v n) +
        (2 * a₁ ^ 2 - C) * v n ^ 3)) =o[atTop] (fun n ↦ v n ^ 3) :=
      (((hcomp_h3.neg_left.sub (ht_sq_v.const_mul_left a₁)).sub
        (hlog3.const_mul_left b₂log)).sub (hpow3.const_mul_left C)).congr_left fun n ↦ by ring
    refine (((isBigO_refl (fun n ↦ (v n)⁻¹) atTop).mul_isLittleO htv3).const_mul_left
        2).congr' ?_ ?_
    · filter_upwards [hev_kn, hv_pos] with n ⟨hk_pos, hkn⟩ hvn
      have hk_ne : (k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk_pos hkn)).ne'
      have heps3 : starrEps 3 n (k n) = (t n - v n) / v n := by
        rw [starrEps_apply]; dsimp only [t, v, u]; field_simp [hvn.ne', hk_ne, hn_ne]; ring
      rw [heps3]; field_simp [hvn.ne']; ring
    · filter_upwards [hv_pos] with n hn
      rw [inv_mul_eq_div, pow_succ, mul_div_cancel_right₀ _ hn.ne']
  have hlogU : (fun n ↦ Real.log (scaledZSelf 3 (t n)) -
      (a₁ * v n + (a₂ - 3 / 2 * a₁ ^ 2) * v n ^ 2)) =o[atTop] (fun n ↦ v n ^ 2) := by
    let yU : ℕ → ℝ := fun n ↦ scaledZSelf 3 (t n) - 1
    have hyU_sub : (fun n ↦ yU n - (a₁ * t n + a₂ * t n ^ 2)) =o[atTop] (fun n ↦ v n ^ 2) :=
      ((scaledZSelf_three_sub_isLittleO.comp_tendsto ht0).congr_right fun _ ↦ rfl).trans_isBigO
        (ht_O_v.pow 2) |>.congr_left fun n ↦ by simp only [Function.comp_def, yU, a₁, a₂]; ring
    have hyU_lin : (fun n ↦ yU n - a₁ * v n) =O[atTop] (fun n ↦ v n ^ 2) :=
      ((hyU_sub.isBigO.add ((ht_O_v.pow 2).const_mul_left a₂)).add
        (ht_sub_v_O.const_mul_left a₁)).congr_left fun n ↦ by ring
    have hyU_O : yU =O[atTop] v :=
      ((hyU_lin.trans hv2_o_v.isBigO).add ((isBigO_refl v atTop).const_mul_left a₁)).congr_left
        fun n ↦ by simp
    have hyU_sq : (fun n ↦ yU n ^ 2 - a₁ ^ 2 * v n ^ 2) =o[atTop] (fun n ↦ v n ^ 2) := by
      have hsum_O : (fun n ↦ yU n + a₁ * v n) =O[atTop] v :=
        hyU_O.add ((isBigO_refl v atTop).const_mul_left a₁)
      exact ((hyU_lin.mul hsum_O).trans_isLittleO
        (((isBigO_refl (fun n ↦ v n ^ 2) atTop).mul_isLittleO
          ((isLittleO_one_iff ℝ).mpr hv0)).congr_right fun n ↦ mul_one _)).congr_left
        fun n ↦ by ring
    have hlog_err : (fun n ↦ Real.log (scaledZSelf 3 (t n)) - (yU n - yU n ^ 2 / 2)) =o[atTop]
        (fun n ↦ v n ^ 2) :=
      (log_one_add_second_order hv0 hyU_O).congr_left fun n ↦ by
        dsimp only [yU]; rw [add_sub_cancel]
    exact (((hlog_err.add hyU_sub).add (ht_lin2.const_mul_left a₁)).add
      ((hpow2.const_mul_left a₂).sub (hyU_sq.const_mul_left (1 / 2)))).congr_left
      fun n ↦ by ring
  have hlogh : (fun n ↦ Real.log (saddleRatio 3 (t n) / t n) -
      (a₁ * v n + b₂log * v n ^ 2 * Real.log (v n) + (C - 3 / 2 * a₁ ^ 2) * v n ^ 2))
      =o[atTop] (fun n ↦ v n ^ 2) := by
    let z : ℕ → ℝ := fun n ↦ saddleRatio 3 (t n) / t n - 1
    have hz_sub : (fun n ↦ z n - (a₁ * t n + b₂log * t n ^ 2 * Real.log (t n) + C * t n ^ 2))
        =o[atTop] (fun n ↦ v n ^ 2) := by
      refine hcomp_div.congr' ?_ EventuallyEq.rfl
      filter_upwards [hev_kn] with n ⟨hk_pos, hkn⟩
      have hsat := saddleRatio_saddleT (ℓ := 3) (by decide) hk_pos hkn
      dsimp only [z, t, v, u]
      rw [hsat]; norm_num; ring
    have ht2log_o : (fun n ↦ t n ^ 2 * Real.log (t n)) =o[atTop] v := by
      have hm := ht_O_v.mul_isLittleO
        ((isLittleO_one_iff ℝ).mpr (tendsto_mul_log_nhdsGT_zero.comp ht0))
      exact hm.congr' (Eventually.of_forall fun n ↦ by dsimp only [Function.comp_def]; ring)
        (Eventually.of_forall fun n ↦ mul_one _)
    have hz_lin : (fun n ↦ z n - a₁ * v n) =o[atTop] v :=
      ((((hz_sub.trans hv2_o_v).add (ht_sub_v_O.trans_isLittleO hv2_o_v |>.const_mul_left a₁)).add
        (ht2log_o.const_mul_left b₂log)).add
        ((ht_O_v.pow 2).trans_isLittleO hv2_o_v |>.const_mul_left C)).congr_left fun n ↦ by ring
    have hz_O : z =O[atTop] v :=
      (hz_lin.isBigO.add ((isBigO_refl v atTop).const_mul_left a₁)).congr_left fun n ↦ by simp
    have hz_sq : (fun n ↦ z n ^ 2 - a₁ ^ 2 * v n ^ 2) =o[atTop] (fun n ↦ v n ^ 2) := by
      have hsum_O : (fun n ↦ z n + a₁ * v n) =O[atTop] v :=
        hz_O.add ((isBigO_refl v atTop).const_mul_left a₁)
      exact ((hz_lin.mul_isBigO hsum_O).congr_right fun n ↦ (sq (v n)).symm).congr_left
        fun n ↦ by ring
    have hlog_err : (fun n ↦ Real.log (saddleRatio 3 (t n) / t n) - (z n - z n ^ 2 / 2)) =o[atTop]
        (fun n ↦ v n ^ 2) :=
      (log_one_add_second_order hv0 hz_O).congr_left fun n ↦ by
        dsimp only [z]; rw [add_sub_cancel]
    exact ((((hlog_err.add hz_sub).add (ht_lin2.const_mul_left a₁)).add
      ((hlog2.const_mul_left b₂log).add (hpow2.const_mul_left C))).sub
      (hz_sq.const_mul_left (1 / 2))).congr_left fun n ↦ by ring
  have hcomb := (heps.add hlogU).add (hlogh.const_mul_left 3)
  have hv_sq_O : (fun n ↦ v n ^ 2) =O[atTop] (fun n ↦ u n ^ 2) :=
    ((isBigO_refl (fun n ↦ u n ^ 2) atTop).const_mul_left 4).congr_left fun n ↦ by
      simp only [v]; ring
  refine (hcomb.trans_isBigO hv_sq_O).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_kn, hu_pos] with n ⟨hk_pos, hkn⟩ hun
  have hlogv : Real.log (v n) = Real.log 2 + Real.log (u n) := by
    dsimp only [v]; exact Real.log_mul two_ne_zero hun.ne'
  have hz2 : realZeta 2 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  have hz3 : realZeta 3 ≠ 0 := (realZeta_nat_pos (by decide)).ne'
  rw [starrDelta_eq_add_logs (by decide) hk_pos hkn, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num,
    Nat.cast_ofNat, starrCorrThree_apply, hlogv]
  have hcoeff1 : 2 * a₁ * 2 = constJ1 := by
    rw [constJ1_def]; dsimp only [a₁]; field_simp [hz3]
  have hcoeff2 : 4 * b₂log = constJ2Log := by
    rw [constJ2Log_def]; dsimp only [b₂log]; field_simp [hz2, hz3]
  have hcoeff3 : 4 * b₂log * Real.log 2 + 4 * (-2 * a₁ ^ 2 + a₂ + C) = constJ2 := by
    rw [constJ2_def]; dsimp only [a₁, a₂, b₂log, C]; rw [constC_three_def]
    field_simp [hz2, hz3]; ring
  rw [← hcoeff1, ← hcoeff2, ← hcoeff3]
  simp only [v, u]; ring

/-- Remainder vanishing $\lim_{n \to \infty} k_n \bigl(\Delta_n - \mathscr{E}_3(k_n / n)\bigr)
= 0$ for $\ell = 3$. -/
theorem tendsto_kn_mul_starrDelta_sub_starrCorrThree {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) * (starrDelta 3 n (k n) -
      starrCorrThree ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 0) := by
  have hk' : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) ^ (((3 : ℝ) - 1) / (3 : ℝ)))
      atTop (𝓝 s) := by
    simpa [show ((3 : ℝ) - 1) / (3 : ℝ) = (2 / 3 : ℝ) by norm_num] using hk
  have hmul := (isBigO_refl (fun n : ℕ ↦ (k n : ℝ)) atTop).mul_isLittleO
    (starrDelta_three_sub_starrCorrThree_isLittleO hs0 hs1 hk)
  have hprod := tendsto_kn_mul_ratio_pow_pred (ℓ := 3) (by decide) hs0 hs1 hk'
  simp only [show 3 - 1 = 2 by decide] at hprod
  exact (isLittleO_one_iff ℝ).mp (hmul.trans_isBigO (tendsto_isBigO_one hprod))

end Papers.arxiv_2506_06894
