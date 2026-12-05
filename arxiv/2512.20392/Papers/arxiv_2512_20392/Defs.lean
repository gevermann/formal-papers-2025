module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Kühn, Lisa Sauermann, Raphael
   Steiner, Yuval Wigderson, "Disproof of the Odd Hadwiger Conjecture", arXiv:2512.20392,
   https://arxiv.org/abs/2512.20392. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.OddMinor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Card
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Construction Definitions, Parameters, and Pairings for `arxiv-2512.20392`

This module defines the deterministic graph construction, asymptotic parameters, pairing predicates,
and respectful projection structures used in Marcus Kühn, Lisa Sauermann, Raphael Steiner, and
Yuval Wigderson, *Disproof of the Odd Hadwiger Conjecture* (`arXiv:2512.20392`).

## Main declarations

* `Papers.arxiv_2512_20392.mParam`, `pParam`, `qStarParam`, `qThinParam`, `pUnit`, `qStarUnit`,
  `qThinUnit`: construction parameters $m = \lceil n / \log^8 n \rceil$,
  $p = m^{-1/2} \log^{-2} m$, and the intermediate sparsification probabilities $m^{-1/2}$ and
  $\log^{-2} m$, together with `Filter.atTop` asymptotic bounds.
* `Papers.arxiv_2512_20392.IsPairing`, `IsOddConnectedPairing`, `HasOddConnectedPairing`,
  `IsRespectful`: $s$-pairings, odd connected pairings, and $\varepsilon$-respectful maps.
* `Papers.arxiv_2512_20392.deleteTriangleEdges`, `isRedEdge`, `isBlueEdge`, `overlayGraph`,
  `closedByCherry`, `cleanOverlayGraph`, `counterexampleGraph`: deterministic construction of
  $H_R'$, $H_B'$, $H_0$, $H$, and $G = \overline{H}$, with proof that $\alpha(G) \le 2$.
* `Papers.arxiv_2512_20392.respectfulEdgeSet`, `nonBlueCherryEdgeSet`, `cherryEdgeGraph`:
  derived graph $\Gamma$ on $\binom{[m]}{2}$ for the survival argument.

## Source correspondence

* `main.tex` Sections 2–4: parameters (`sec:construction`),
  construction of $H_R', H_B', H_0, H, G$, odd connected pairings, $s$-pairings,
  $\varepsilon$-respectfulness, and pairs closed by red/blue cherries.

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph

namespace Papers.arxiv_2512_20392

/-! ### 1. Construction Parameters and Asymptotic Bounds -/

section Parameters

/-- Size of the auxiliary graphs $H_R, H_B$: $m(n) = \lceil n / \log^8 n \rceil$. -/
noncomputable def mParam (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) / (Real.log (n : ℝ)) ^ 8)

/-- Edge probability $p(n) = m(n)^{-1/2} \log^{-2} m(n)$. -/
noncomputable def pParam (n : ℕ) : ℝ :=
  1 / ((mParam n : ℝ) ^ (1 / 2 : ℝ) * (Real.log (mParam n : ℝ)) ^ 2)

/-- Edge probability $q^*(n) = m(n)^{-1/2}$ for the denser intermediate graphs $H_R^*, H_B^*$. -/
noncomputable def qStarParam (n : ℕ) : ℝ :=
  (mParam n : ℝ) ^ (-(1 / 2 : ℝ))

/-- Thinning probability $q_{\mathrm{thin}}(n) = \log^{-2} m(n)$ from $H_X^*$ to $H_X$. -/
noncomputable def qThinParam (n : ℕ) : ℝ :=
  1 / (Real.log (mParam n : ℝ)) ^ 2

/-- Clamped `unitInterval` version of `pParam n`. -/
noncomputable def pUnit (n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (pParam n)

/-- Clamped `unitInterval` version of `qStarParam n`. -/
noncomputable def qStarUnit (n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (qStarParam n)

/-- Clamped `unitInterval` version of `qThinParam n`. -/
noncomputable def qThinUnit (n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (qThinParam n)

lemma mParam_def (n : ℕ) :
    mParam n = Nat.ceil ((n : ℝ) / (Real.log (n : ℝ)) ^ 8) := by
  rfl

lemma pParam_def (n : ℕ) :
    pParam n = 1 / ((mParam n : ℝ) ^ (1 / 2 : ℝ) * (Real.log (mParam n : ℝ)) ^ 2) := by
  rfl

lemma qStarParam_def (n : ℕ) :
    qStarParam n = (mParam n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rfl

lemma qThinParam_def (n : ℕ) :
    qThinParam n = 1 / (Real.log (mParam n : ℝ)) ^ 2 := by
  rfl

lemma pUnit_def (n : ℕ) :
    pUnit n = Set.projIcc 0 1 zero_le_one (pParam n) := by
  rfl

lemma qStarUnit_def (n : ℕ) :
    qStarUnit n = Set.projIcc 0 1 zero_le_one (qStarParam n) := by
  rfl

lemma qThinUnit_def (n : ℕ) :
    qThinUnit n = Set.projIcc 0 1 zero_le_one (qThinParam n) := by
  rfl

/-- For every `n ≥ 3`, `mParam n ≥ 1`. -/
lemma one_le_mParam {n : ℕ} (hn : 3 ≤ n) : 1 ≤ mParam n := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hpos : 0 < (n : ℝ) / (Real.log (n : ℝ)) ^ 8 := by positivity
  rw [mParam_def]
  exact Nat.ceil_pos.mpr hpos

/-- For any positive exponent `r`, `(Real.log n) ^ k / (n : ℝ) ^ r → 0` as `n → ∞`. -/
lemma tendsto_log_pow_div_rpow (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ r) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (k : ℝ) / x ^ r) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).tendsto_div_nhds_zero
  refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp [Function.comp_apply, Real.rpow_natCast]

/-- Eventually `(Real.log n) ^ 8 ≤ (n : ℝ) ^ (1 / 2 : ℝ)`. -/
lemma eventually_log_pow_eight_le_sqrt :
    ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 8 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have ht := tendsto_log_pow_div_rpow 8 (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ht.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
  exact (div_le_one hnpos).mp hn

/-- Eventually `n / (Real.log n)^8 ≤ mParam n ≤ 2 * n / (Real.log n)^8`, `mParam n ≤ n`, and
`3 ≤ mParam n`. -/
lemma eventually_mParam_bounds :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / (Real.log (n : ℝ)) ^ 8 ≤ (mParam n : ℝ) ∧
        (mParam n : ℝ) ≤ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8 ∧
        mParam n ≤ n ∧ 3 ≤ mParam n := by
  have h0 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 8 / (n : ℝ)) atTop (nhds 0) := by
    simpa using tendsto_log_pow_div_rpow 8 zero_lt_one
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow : ∀ᶠ n : ℕ in atTop, 3 * (Real.log (n : ℝ)) ^ 8 ≤ (n : ℝ) := by
    filter_upwards [h0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
      eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hdiv : (Real.log (n : ℝ)) ^ 8 / (n : ℝ) ≤ 1 / 3 := hn.le
    rw [div_le_iff₀ hnpos] at hdiv
    linarith
  filter_upwards [hrpow, hlog.eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop 3] with n hrp hl2 _hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hpow_pos : 0 < (Real.log (n : ℝ)) ^ 8 := pow_pos hlog_pos 8
  have hpow_ge2 : (2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 8 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
    exact this.trans (pow_le_pow_left₀ (by norm_num) hl2 8)
  have hq_ge3 : 3 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 8 := by
    rw [le_div_iff₀ hpow_pos]
    exact hrp
  have hm_lb : (n : ℝ) / (Real.log (n : ℝ)) ^ 8 ≤ (mParam n : ℝ) :=
    Nat.le_ceil _
  have hm_lt : (mParam n : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ 8 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm_ub : (mParam n : ℝ) ≤ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8 := by
    have h1 : 1 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 8 := by linarith
    have h2 : (mParam n : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 8 +
        (n : ℝ) / (Real.log (n : ℝ)) ^ 8 := by linarith
    linarith [show (n : ℝ) / (Real.log (n : ℝ)) ^ 8 + (n : ℝ) / (Real.log (n : ℝ)) ^ 8 =
      2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8 by ring]
  have hm_le_n : mParam n ≤ n := by
    have hle_n : (mParam n : ℝ) ≤ (n : ℝ) := by
      have hdiv : 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8 ≤ (n : ℝ) := by
        rw [div_le_iff₀ hpow_pos]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      exact hm_ub.trans hdiv
    exact_mod_cast hle_n
  have hm_ge3 : 3 ≤ mParam n := by
    have : (3 : ℝ) ≤ (mParam n : ℝ) := hq_ge3.trans hm_lb
    exact_mod_cast this
  exact ⟨hm_lb, hm_ub, hm_le_n, hm_ge3⟩

/-- `mParam n → ∞` as `n → ∞`. -/
lemma tendsto_mParam_atTop : Tendsto mParam atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      (b : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
        (Real.log (n : ℝ)) ^ 8 ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
        1 < Real.log (n : ℝ) := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop |>.eventually (eventually_ge_atTop (b : ℝ))).and ?_
    refine eventually_log_pow_eight_le_sqrt.and (hlog.eventually (eventually_gt_atTop 1))
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  refine ⟨max N 3, fun n hn ↦ ?_⟩
  obtain ⟨hb, hpow, hl⟩ := hN n ((le_max_left N 3).trans hn)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hl
  have hpow_pos : 0 < (Real.log (n : ℝ)) ^ 8 := pow_pos hlog_pos 8
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hdiv : (b : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 8 := by
    rw [le_div_iff₀ hpow_pos]
    calc
      (b : ℝ) * (Real.log (n : ℝ)) ^ 8
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            exact mul_le_mul hb hpow (by positivity) (by positivity)
      _ = (n : ℝ) := hsq
  have hceil : (b : ℝ) ≤ (mParam n : ℝ) := hdiv.trans (Nat.le_ceil _)
  exact_mod_cast hceil

/-- Eventually `(1 / 2) * Real.log n ≤ Real.log (mParam n) ≤ Real.log n`. -/
lemma eventually_log_mParam_bounds :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (mParam n : ℝ) ∧
        Real.log (mParam n : ℝ) ≤ Real.log (n : ℝ) := by
  have hev : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 8 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    eventually_log_pow_eight_le_sqrt
  filter_upwards [eventually_mParam_bounds, hev, eventually_ge_atTop 3] with n hm hpow hn3
  obtain ⟨hm_lb, _, hm_le_n, _⟩ := hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (one_le_mParam hn3)
  have hub : Real.log (mParam n : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast hm_le_n)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (mParam n : ℝ) := by
    have hpow_pos : 0 < (Real.log (n : ℝ)) ^ 8 := pow_pos hlog_pos 8
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hdiv : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 8 := by
      rw [le_div_iff₀ hpow_pos]
      calc
        (n : ℝ) ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 8
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (n : ℝ) := hsq
    exact hdiv.trans hm_lb
  have hlog_sqrt : Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.log (mParam n : ℝ) :=
    Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hsqrt_le
  rw [Real.log_rpow hn_pos] at hlog_sqrt
  have hhlf : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (mParam n : ℝ) := by linarith
  exact ⟨hhlf, hub⟩

/-- Eventually `pUnit`, `qStarUnit`, and `qThinUnit` equal `pParam`, `qStarParam`, `qThinParam`,
with `0 < qStarUnit n < 1`, `0 < qThinUnit n < 1`, `0 < pUnit n < 1`, and
`(qStarUnit n : ℝ) * (qThinUnit n : ℝ) = (pUnit n : ℝ)`. -/
lemma eventually_probParams :
    ∀ᶠ n : ℕ in atTop,
      (pUnit n : ℝ) = pParam n ∧
        (qStarUnit n : ℝ) = qStarParam n ∧
        (qThinUnit n : ℝ) = qThinParam n ∧
        0 < (pUnit n : ℝ) ∧ (pUnit n : ℝ) < 1 ∧
        0 < (qStarUnit n : ℝ) ∧ (qStarUnit n : ℝ) < 1 ∧
        0 < (qThinUnit n : ℝ) ∧ (qThinUnit n : ℝ) < 1 ∧
        (qStarUnit n : ℝ) * (qThinUnit n : ℝ) = (pUnit n : ℝ) := by
  filter_upwards [eventually_mParam_bounds] with n hm
  obtain ⟨_, _, _, hm3⟩ := hm
  have hm_pos : (0 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (by omega : 0 < mParam n)
  have hm_gt1 : (1 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (by omega : 1 < mParam n)
  have hlog_gt1 : 1 < Real.log (mParam n : ℝ) := by
    have he : Real.exp 1 < (mParam n : ℝ) := by
      have hexp16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        have h16 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
        rw [Real.exp_neg] at h16
        calc
          Real.exp (1 / 6 : ℝ) = (Real.exp (1 / 6 : ℝ))⁻¹⁻¹ := (inv_inv _).symm
          _ ≤ (5 / 6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h16
          _ = 6 / 5 := by norm_num
      have hexp1 : Real.exp 1 < 3 := by
        have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ (6 : ℕ) := by
          rw [← Real.exp_nat_mul]
          norm_num
        calc
          Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ (6 : ℕ) := hpow
          _ ≤ (6 / 5 : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hexp16 6
          _ < 3 := by norm_num
      exact hexp1.trans_le (by exact_mod_cast hm3)
    exact (Real.lt_log_iff_exp_lt hm_pos).mpr he
  have hlog_pos : 0 < Real.log (mParam n : ℝ) := zero_lt_one.trans hlog_gt1
  have hsqrt_gt1 : 1 < (mParam n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_lt_rpow hm_gt1 (by norm_num)
  have hqStar_pos : 0 < qStarParam n := by
    rw [qStarParam_def]
    exact Real.rpow_pos_of_pos hm_pos _
  have hqStar_lt1 : qStarParam n < 1 := by
    rw [qStarParam_def, Real.rpow_neg hm_pos.le]
    exact inv_lt_one_of_one_lt₀ hsqrt_gt1
  have hqThin_pos : 0 < qThinParam n := by
    rw [qThinParam_def]
    positivity
  have hqThin_lt1 : qThinParam n < 1 := by
    rw [qThinParam_def, div_lt_one (pow_pos hlog_pos 2)]
    exact one_lt_pow₀ hlog_gt1 (by norm_num)
  have hp_eq_mul : qStarParam n * qThinParam n = pParam n := by
    rw [qStarParam_def, qThinParam_def, pParam_def, Real.rpow_neg hm_pos.le]
    ring
  have hp_pos : 0 < pParam n := by
    rw [← hp_eq_mul]
    exact mul_pos hqStar_pos hqThin_pos
  have hp_lt1 : pParam n < 1 := by
    rw [← hp_eq_mul]
    calc
      qStarParam n * qThinParam n ≤ qStarParam n * 1 :=
        mul_le_mul_of_nonneg_left hqThin_lt1.le hqStar_pos.le
      _ < 1 := by simpa using hqStar_lt1
  have hpU : (pUnit n : ℝ) = pParam n :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp_pos.le, hp_lt1.le⟩)
  have hqsU : (qStarUnit n : ℝ) = qStarParam n :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hqStar_pos.le, hqStar_lt1.le⟩)
  have hqtU : (qThinUnit n : ℝ) = qThinParam n :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hqThin_pos.le, hqThin_lt1.le⟩)
  refine ⟨hpU, hqsU, hqtU, hpU ▸ hp_pos, hpU ▸ hp_lt1, hqsU ▸ hqStar_pos, hqsU ▸ hqStar_lt1,
    hqtU ▸ hqThin_pos, hqtU ▸ hqThin_lt1, ?_⟩
  rw [hpU, hqsU, hqtU, hp_eq_mul]

end Parameters

/-! ### 2. $s$-Pairings, Odd Connected Pairings, and Respectful Maps -/

section Pairings

variable {V W : Type*}

/-- A finite set `P : Finset (V × V)` is an **`s`-pairing** in `V` if `P.card = s` and all `2s`
vertices occurring as first or second coordinates of pairs in `P` are pairwise distinct. -/
def IsPairing (P : Finset (V × V)) (s : ℕ) : Prop :=
  P.card = s ∧ (∀ p ∈ P, p.1 ≠ p.2) ∧
    (P : Set (V × V)).Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

lemma isPairing_def (P : Finset (V × V)) (s : ℕ) :
    IsPairing P s =
      (P.card = s ∧ (∀ p ∈ P, p.1 ≠ p.2) ∧
        (P : Set (V × V)).Pairwise fun p q ↦
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
  rfl

@[simp, grind =]
lemma isPairing_iff (P : Finset (V × V)) (s : ℕ) :
    IsPairing P s ↔
      P.card = s ∧ (∀ p ∈ P, p.1 ≠ p.2) ∧
        (P : Set (V × V)).Pairwise fun p q ↦
          p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
  Iff.rfl

/-- An $s$-pairing `P` has injective first coordinate projection. -/
lemma IsPairing.fst_injOn {P : Finset (V × V)} {s : ℕ} (hP : IsPairing P s) :
    (P : Set (V × V)).InjOn Prod.fst := by
  intro p hp q hq h
  by_contra hpq
  exact (hP.2.2 hp hq hpq).1 h

/-- An $s$-pairing `P` has injective second coordinate projection. -/
lemma IsPairing.snd_injOn {P : Finset (V × V)} {s : ℕ} (hP : IsPairing P s) :
    (P : Set (V × V)).InjOn Prod.snd := by
  intro p hp q hq h
  by_contra hpq
  exact (hP.2.2 hp hq hpq).2.2.2 h

/-- In an $s$-pairing `P`, the first-coordinate set and second-coordinate set are disjoint. -/
lemma IsPairing.disjoint_image_fst_snd [DecidableEq V] {P : Finset (V × V)} {s : ℕ}
    (hP : IsPairing P s) :
    Disjoint (P.image Prod.fst) (P.image Prod.snd) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv1
  obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hv2
  by_cases hpq : p = q
  · subst hpq; exact hP.2.1 p hp hqeq.symm
  · exact (hP.2.2 hp hq hpq).2.1 hqeq.symm

/-- Every subset `Q ⊆ P` of a pairing is a `Q.card`-pairing. -/
lemma IsPairing.subset {P Q : Finset (V × V)} {s : ℕ} (hP : IsPairing P s) (hQP : Q ⊆ P) :
    IsPairing Q Q.card :=
  ⟨rfl, fun p hp ↦ hP.2.1 p (hQP hp), hP.2.2.mono hQP⟩

/-- Any $s$-pairing in a finite vertex type `V` satisfies `2 * s ≤ Fintype.card V`. -/
lemma IsPairing.two_mul_le_card [Fintype V] {P : Finset (V × V)} {s : ℕ} (hP : IsPairing P s) :
    2 * s ≤ Fintype.card V := by
  classical
  have h1 : (P.image Prod.fst).card = P.card := Finset.card_image_of_injOn hP.fst_injOn
  have h2 : (P.image Prod.snd).card = P.card := Finset.card_image_of_injOn hP.snd_injOn
  have hu : (P.image Prod.fst ∪ P.image Prod.snd).card = 2 * s := by
    rw [Finset.card_union_of_disjoint hP.disjoint_image_fst_snd, h1, h2, hP.1]
    ring
  rw [← hu]
  exact Finset.card_le_univ _

/-- An $s$-pairing `P` is an **odd connected pairing** in `G` if for all distinct `p, q ∈ P`,
at least one of `{p.1, q.1}` or `{p.2, q.2}` is an edge of `G`. -/
def IsOddConnectedPairing (G : SimpleGraph V) (P : Finset (V × V)) : Prop :=
  ∀ ⦃p q : V × V⦄, p ∈ P → q ∈ P → p ≠ q → G.Adj p.1 q.1 ∨ G.Adj p.2 q.2

lemma isOddConnectedPairing_def (G : SimpleGraph V) (P : Finset (V × V)) :
    IsOddConnectedPairing G P =
      ∀ ⦃p q : V × V⦄, p ∈ P → q ∈ P → p ≠ q → G.Adj p.1 q.1 ∨ G.Adj p.2 q.2 := by
  rfl

@[simp, grind =]
lemma isOddConnectedPairing_iff (G : SimpleGraph V) (P : Finset (V × V)) :
    IsOddConnectedPairing G P ↔
      ∀ ⦃p q : V × V⦄, p ∈ P → q ∈ P → p ≠ q → G.Adj p.1 q.1 ∨ G.Adj p.2 q.2 :=
  Iff.rfl

/-- A graph `G` has an **odd connected pairing of size `s`** if there exists an `s`-pairing
`P` in `V` that is odd connected in `G`. -/
def HasOddConnectedPairing (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ P : Finset (V × V), IsPairing P s ∧ IsOddConnectedPairing G P

lemma hasOddConnectedPairing_def (G : SimpleGraph V) (s : ℕ) :
    HasOddConnectedPairing G s =
      ∃ P : Finset (V × V), IsPairing P s ∧ IsOddConnectedPairing G P := by
  rfl

@[simp, grind =]
lemma hasOddConnectedPairing_iff (G : SimpleGraph V) (s : ℕ) :
    HasOddConnectedPairing G s ↔
      ∃ P : Finset (V × V), IsPairing P s ∧ IsOddConnectedPairing G P :=
  Iff.rfl

/-- Antitonicity of `HasOddConnectedPairing` in the size `s`. -/
lemma HasOddConnectedPairing.anti_le {G : SimpleGraph V} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂)
    (h : HasOddConnectedPairing G s₂) : HasOddConnectedPairing G s₁ := by
  obtain ⟨P, hP, hconn⟩ := h
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq (hP.1.symm ▸ hle)
  refine ⟨Q, hQcard ▸ hP.subset hQP, fun p q hp hq hpq ↦ hconn (hQP hp) (hQP hq) hpq⟩

/-- A map `π : V → W` is **`ε`-respectful** of a pairing `P` if there exists `I ⊆ P` with
`|I| ≥ ε * |P|` such that `π p.1 ≠ π p.2` for all `p ∈ I` and the unordered pairs
`{π p.1, π p.2}` are pairwise distinct for `p ∈ I`. -/
def IsRespectful (π : V → W) (P : Finset (V × V)) (ε : ℝ) : Prop :=
  ∃ I ⊆ P, ε * (P.card : ℝ) ≤ (I.card : ℝ) ∧ (∀ p ∈ I, π p.1 ≠ π p.2) ∧
    (I : Set (V × V)).InjOn fun p ↦ s(π p.1, π p.2)

lemma isRespectful_def (π : V → W) (P : Finset (V × V)) (ε : ℝ) :
    IsRespectful π P ε =
      ∃ I ⊆ P, ε * (P.card : ℝ) ≤ (I.card : ℝ) ∧ (∀ p ∈ I, π p.1 ≠ π p.2) ∧
        (I : Set (V × V)).InjOn fun p ↦ s(π p.1, π p.2) := by
  rfl

@[simp, grind =]
lemma isRespectful_iff (π : V → W) (P : Finset (V × V)) (ε : ℝ) :
    IsRespectful π P ε ↔
      ∃ I ⊆ P, ε * (P.card : ℝ) ≤ (I.card : ℝ) ∧ (∀ p ∈ I, π p.1 ≠ π p.2) ∧
        (I : Set (V × V)).InjOn fun p ↦ s(π p.1, π p.2) :=
  Iff.rfl

/-- Number of `s`-pairings in `Fin n` is at most `(n.choose s) ^ 2 * s!`. -/
lemma card_pairings_le_choose_sq_mul_factorial (n s : ℕ) :
    Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s} ≤
      (n.choose s) ^ 2 * s.factorial := by
  classical
  let S : Finset (Finset (Fin n × Fin n)) := Finset.univ.filter fun P ↦ IsPairing P s
  let Aset (P : Finset (Fin n × Fin n)) : Finset (Fin n) := P.image Prod.fst
  let Bset (P : Finset (Fin n × Fin n)) : Finset (Fin n) := P.image Prod.snd
  let φ : S → (Finset (Fin n) × Finset (Fin n) × Equiv.Perm (Fin s)) := fun ⟨P, hPS⟩ ↦
    let hP : IsPairing P s := (Finset.mem_filter.mp hPS).2
    let A := Aset P
    let B := Bset P
    have hA : A.card = s := (Finset.card_image_of_injOn hP.fst_injOn).trans hP.1
    have hB : B.card = s := (Finset.card_image_of_injOn hP.snd_injOn).trans hP.1
    let gA : Fin s ≃ A := (A.orderIsoOfFin hA).toEquiv
    let gB : B ≃ Fin s := (B.orderIsoOfFin hB).symm.toEquiv
    let f (i : Fin s) : Fin s :=
      let p := Classical.choose (Finset.mem_image.mp (gA i).2)
      let hp := Classical.choose_spec (Finset.mem_image.mp (gA i).2)
      gB ⟨p.2, Finset.mem_image.mpr ⟨p, hp.1, rfl⟩⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      let pi := Classical.choose (Finset.mem_image.mp (gA i).2)
      have hpi := Classical.choose_spec (Finset.mem_image.mp (gA i).2)
      let pj := Classical.choose (Finset.mem_image.mp (gA j).2)
      have hpj := Classical.choose_spec (Finset.mem_image.mp (gA j).2)
      have h2 : pi.2 = pj.2 := congrArg Subtype.val (gB.injective hij)
      have hpeq : pi = pj := hP.snd_injOn hpi.1 hpj.1 h2
      have h1 : (gA i).1 = (gA j).1 := hpi.2.symm.trans (congrArg Prod.fst hpeq |>.trans hpj.2)
      exact gA.injective (Subtype.ext h1)
    (A, B, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩))
  have orderIso_val_eq :
      ∀ {A₁ A₂ : Finset (Fin n)} (h₁ : A₁.card = s) (h₂ : A₂.card = s),
        A₁ = A₂ → ∀ i : Fin s, (A₁.orderIsoOfFin h₁ i).1 = (A₂.orderIsoOfFin h₂ i).1 := by
    rintro A₁ _ h₁ h₂ rfl i
    rfl
  have orderIso_symm_val_eq :
      ∀ {B₁ B₂ : Finset (Fin n)} (h₁ : B₁.card = s) (h₂ : B₂.card = s),
        B₁ = B₂ → ∀ {b₁ : B₁} {b₂ : B₂},
          (B₁.orderIsoOfFin h₁).symm b₁ = (B₂.orderIsoOfFin h₂).symm b₂ → b₁.1 = b₂.1 := by
    rintro B₁ _ h₁ h₂ rfl b₁ b₂ h
    exact congrArg Subtype.val ((B₁.orderIsoOfFin h₁).symm.injective h)
  have hsub :
      ∀ {P₁ P₂ : Finset (Fin n × Fin n)} (hP₁ : IsPairing P₁ s) (hP₂ : IsPairing P₂ s)
        (hA : Aset P₁ = Aset P₂) (hB : Bset P₁ = Bset P₂),
        (let hA₁ : (Aset P₁).card = s := (Finset.card_image_of_injOn hP₁.fst_injOn).trans hP₁.1
        let hB₁ : (Bset P₁).card = s := (Finset.card_image_of_injOn hP₁.snd_injOn).trans hP₁.1
        let hA₂ : (Aset P₂).card = s := (Finset.card_image_of_injOn hP₂.fst_injOn).trans hP₂.1
        let hB₂ : (Bset P₂).card = s := (Finset.card_image_of_injOn hP₂.snd_injOn).trans hP₂.1
        ∀ i : Fin s,
          let p₁ := Classical.choose (Finset.mem_image.mp ((Aset P₁).orderIsoOfFin hA₁ i).2)
          let hp₁ := Classical.choose_spec
            (Finset.mem_image.mp ((Aset P₁).orderIsoOfFin hA₁ i).2)
          let p₂ := Classical.choose (Finset.mem_image.mp ((Aset P₂).orderIsoOfFin hA₂ i).2)
          let hp₂ := Classical.choose_spec
            (Finset.mem_image.mp ((Aset P₂).orderIsoOfFin hA₂ i).2)
          ((Bset P₁).orderIsoOfFin hB₁).symm ⟨p₁.2, Finset.mem_image.mpr ⟨p₁, hp₁.1, rfl⟩⟩ =
            ((Bset P₂).orderIsoOfFin hB₂).symm ⟨p₂.2, Finset.mem_image.mpr ⟨p₂, hp₂.1, rfl⟩⟩) →
        P₁ ⊆ P₂ := by
    intro P₁ P₂ hP₁ hP₂ hA hB hperm x hx
    have hA₁ : (Aset P₁).card = s := (Finset.card_image_of_injOn hP₁.fst_injOn).trans hP₁.1
    have hB₁ : (Bset P₁).card = s := (Finset.card_image_of_injOn hP₁.snd_injOn).trans hP₁.1
    have hA₂ : (Aset P₂).card = s := (Finset.card_image_of_injOn hP₂.fst_injOn).trans hP₂.1
    have hB₂ : (Bset P₂).card = s := (Finset.card_image_of_injOn hP₂.snd_injOn).trans hP₂.1
    have hxA : x.1 ∈ Aset P₁ := Finset.mem_image_of_mem Prod.fst hx
    let i : Fin s := ((Aset P₁).orderIsoOfFin hA₁).symm ⟨x.1, hxA⟩
    have hxi : ((Aset P₁).orderIsoOfFin hA₁ i).1 = x.1 := by simp [i]
    let p₁ := Classical.choose (Finset.mem_image.mp ((Aset P₁).orderIsoOfFin hA₁ i).2)
    have hp₁ := Classical.choose_spec (Finset.mem_image.mp ((Aset P₁).orderIsoOfFin hA₁ i).2)
    have hp₁_eq : p₁ = x := hP₁.fst_injOn hp₁.1 hx (hp₁.2.trans hxi)
    let p₂ := Classical.choose (Finset.mem_image.mp ((Aset P₂).orderIsoOfFin hA₂ i).2)
    have hp₂ := Classical.choose_spec (Finset.mem_image.mp ((Aset P₂).orderIsoOfFin hA₂ i).2)
    have hp₂_1 : p₂.1 = x.1 :=
      hp₂.2.trans ((orderIso_val_eq hA₁ hA₂ hA i).symm.trans hxi)
    have hp₂_2 : p₂.2 = x.2 := by
      have hsnd := orderIso_symm_val_eq hB₁ hB₂ hB (hperm i)
      exact hsnd.symm.trans (congrArg Prod.snd hp₁_eq)
    have hx_eq : x = p₂ := Prod.ext hp₂_1.symm hp₂_2.symm
    exact hx_eq ▸ hp₂.1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨P₁, hP₁S⟩ ⟨P₂, hP₂S⟩ heq
    have hP₁ : IsPairing P₁ s := (Finset.mem_filter.mp hP₁S).2
    have hP₂ : IsPairing P₂ s := (Finset.mem_filter.mp hP₂S).2
    have hAeq : Aset P₁ = Aset P₂ := congrArg Prod.fst heq
    have hBeq : Bset P₁ = Bset P₂ := congrArg (Prod.fst ∘ Prod.snd) heq
    have hpeq := congrArg (Prod.snd ∘ Prod.snd) heq
    have hperm12 : ∀ i : Fin s, _ := fun i ↦ DFunLike.congr_fun hpeq i
    have hperm21 : ∀ i : Fin s, _ := fun i ↦ (DFunLike.congr_fun hpeq i).symm
    exact Subtype.ext (Finset.Subset.antisymm
      (hsub hP₁ hP₂ hAeq hBeq hperm12) (hsub hP₂ hP₁ hAeq.symm hBeq.symm hperm21))
  let rng : Finset (Finset (Fin n) × Finset (Fin n) × Equiv.Perm (Fin s)) :=
    (Finset.univ.powersetCard s) ×ˢ ((Finset.univ.powersetCard s) ×ˢ Finset.univ)
  have hmem : ∀ x : S, φ x ∈ rng := fun ⟨P, hPS⟩ ↦ by
    have hP : IsPairing P s := (Finset.mem_filter.mp hPS).2
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injOn hP.fst_injOn).trans hP.1⟩, Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.card_image_of_injOn hP.snd_injOn).trans hP.1⟩, Finset.mem_univ _⟩⟩
  have hcard : Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s} = S.card := hcard
    _ = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card rng :=
        Fintype.card_le_of_injective (fun x ↦ ⟨φ x, hmem x⟩)
          (fun x y h ↦ hφ_inj (congrArg Subtype.val h))
    _ = rng.card := Fintype.card_coe rng
    _ = (n.choose s) ^ 2 * s.factorial := by
        simp [rng, Finset.card_product, Finset.card_powersetCard, Fintype.card_perm, sq, mul_assoc]

/-- The number of `s`-pairings in `Fin n` is at most `n ^ n`. -/
lemma card_pairings_le_pow (n s : ℕ) :
    Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s} ≤ n ^ n := by
  classical
  let S : Finset (Finset (Fin n × Fin n)) := Finset.univ.filter fun P ↦ IsPairing P s
  have hcardS : Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcardS]
  by_cases hs : 2 * s ≤ n
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hs0 : s = 0 := by omega
      subst hs0
      have hcard : S.card ≤ 1 := by
        calc
          S.card = Nat.card {P : Finset (Fin 0 × Fin 0) // IsPairing P 0} := hcardS.symm
          _ ≤ (0 : ℕ).choose 0 ^ 2 * Nat.factorial 0 :=
            card_pairings_le_choose_sq_mul_factorial 0 0
          _ = 1 := by norm_num
      simpa using hcard
    · calc
        S.card = Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s} := hcardS.symm
        _ ≤ (n.choose s) ^ 2 * s.factorial := card_pairings_le_choose_sq_mul_factorial n s
        _ = n.choose s * (s.factorial * n.choose s) := by ring
        _ = n.choose s * n.descFactorial s := by rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ n ^ s * n ^ s := by
            gcongr
            · exact Nat.choose_le_pow n s
            · exact n.descFactorial_le_pow s
        _ = n ^ (2 * s) := by rw [← pow_add, two_mul]
        _ ≤ n ^ n := Nat.pow_le_pow_right hn_pos hs
  · have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      have h2 := ((Finset.mem_filter.mp hP).2).two_mul_le_card
      simp only [Fintype.card_fin] at h2
      exact hs h2
    simp [hemp]

end Pairings

/-! ### 3. Deterministic Graph Construction ($H_R', H_B', H_0, H, G$) and $\Gamma$ -/

section GraphConstruction

variable {V W W₁ W₂ : Type*}

/-- Deleting every edge that lies in a triangle of `K`: `H_X'` is obtained from `H_X` by
retaining edges `{u, v} ∈ E(K)` having no common neighbor `w`. -/
def deleteTriangleEdges (K : SimpleGraph V) : SimpleGraph V where
  Adj u v := K.Adj u v ∧ ¬ ∃ w : V, K.Adj u w ∧ K.Adj v w
  symm := ⟨fun _ _ ⟨huv, hnt⟩ ↦ ⟨huv.symm, fun ⟨w, hvw, huw⟩ ↦ hnt ⟨w, huw, hvw⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ K.loopless.irrefl _ h⟩

lemma deleteTriangleEdges_def (K : SimpleGraph V) :
    deleteTriangleEdges K =
      { Adj := fun u v ↦ K.Adj u v ∧ ¬ ∃ w : V, K.Adj u w ∧ K.Adj v w
        symm := ⟨fun _ _ ⟨huv, hnt⟩ ↦ ⟨huv.symm, fun ⟨w, hvw, huw⟩ ↦ hnt ⟨w, huw, hvw⟩⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ K.loopless.irrefl _ h⟩ } := by
  rfl

@[simp, grind =]
lemma deleteTriangleEdges_adj {K : SimpleGraph V} {u v : V} :
    (deleteTriangleEdges K).Adj u v ↔ K.Adj u v ∧ ¬ ∃ w : V, K.Adj u w ∧ K.Adj v w :=
  Iff.rfl

/-- `deleteTriangleEdges K` is a subgraph of `K`. -/
lemma deleteTriangleEdges_le (K : SimpleGraph V) : deleteTriangleEdges K ≤ K :=
  fun _ _ h ↦ h.1

/-- Deleting all triangle edges leaves a triangle-free (`CliqueFree 3`) graph. -/
lemma cliqueFree_three_deleteTriangleEdges (K : SimpleGraph V) :
    (deleteTriangleEdges K).CliqueFree 3 := by
  classical
  intro s hs
  rw [is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := hs
  rw [deleteTriangleEdges_adj] at hab hac hbc
  exact hab.2 ⟨c, hac.1, hbc.1⟩

/-- A pair `{u, v}` is a **red edge** in `H_0` if `πR u` and `πR v` are adjacent in `HR'`. -/
def isRedEdge (HR' : SimpleGraph W₁) (πR : V → W₁) (u v : V) : Prop :=
  HR'.Adj (πR u) (πR v)

lemma isRedEdge_def (HR' : SimpleGraph W₁) (πR : V → W₁) (u v : V) :
    isRedEdge HR' πR u v = HR'.Adj (πR u) (πR v) := by
  rfl

@[simp, grind =]
lemma isRedEdge_iff (HR' : SimpleGraph W₁) (πR : V → W₁) (u v : V) :
    isRedEdge HR' πR u v ↔ HR'.Adj (πR u) (πR v) :=
  Iff.rfl

/-- A pair `{u, v}` is a **blue edge** in `H_0` if `πB u` and `πB v` are adjacent in `HB'`. -/
def isBlueEdge (HB' : SimpleGraph W₂) (πB : V → W₂) (u v : V) : Prop :=
  HB'.Adj (πB u) (πB v)

lemma isBlueEdge_def (HB' : SimpleGraph W₂) (πB : V → W₂) (u v : V) :
    isBlueEdge HB' πB u v = HB'.Adj (πB u) (πB v) := by
  rfl

@[simp, grind =]
lemma isBlueEdge_iff (HB' : SimpleGraph W₂) (πB : V → W₂) (u v : V) :
    isBlueEdge HB' πB u v ↔ HB'.Adj (πB u) (πB v) :=
  Iff.rfl

/-- Pullback overlay graph `H_0` on `V` obtained from `HR'`, `HB'`, `πR`, `πB`. -/
def overlayGraph (HR' : SimpleGraph W₁) (HB' : SimpleGraph W₂)
    (πR : V → W₁) (πB : V → W₂) : SimpleGraph V where
  Adj u v := HR'.Adj (πR u) (πR v) ∨ HB'.Adj (πB u) (πB v)
  symm := ⟨fun _ _ h ↦ h.elim (fun hr ↦ Or.inl hr.symm) (fun hb ↦ Or.inr hb.symm)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun hr ↦ HR'.loopless.irrefl _ hr)
    (fun hb ↦ HB'.loopless.irrefl _ hb)⟩

lemma overlayGraph_def (HR' : SimpleGraph W₁) (HB' : SimpleGraph W₂)
    (πR : V → W₁) (πB : V → W₂) :
    overlayGraph HR' HB' πR πB =
      { Adj := fun u v ↦ HR'.Adj (πR u) (πR v) ∨ HB'.Adj (πB u) (πB v)
        symm := ⟨fun _ _ h ↦ h.elim (fun hr ↦ Or.inl hr.symm) (fun hb ↦ Or.inr hb.symm)⟩
        loopless := ⟨fun _ h ↦ h.elim (fun hr ↦ HR'.loopless.irrefl _ hr)
          (fun hb ↦ HB'.loopless.irrefl _ hb)⟩ } := by
  rfl

@[simp, grind =]
lemma overlayGraph_adj {HR' : SimpleGraph W₁} {HB' : SimpleGraph W₂}
    {πR : V → W₁} {πB : V → W₂} {u v : V} :
    (overlayGraph HR' HB' πR πB).Adj u v ↔
      HR'.Adj (πR u) (πR v) ∨ HB'.Adj (πB u) (πB v) :=
  Iff.rfl

/-- A pair `(u, v)` is **closed by a cherry** of color `X` if there exists `w` such that `{u, w}`
and `{v, w}` are both edges of `H_0` of color `X`. -/
def closedByCherry (H' : SimpleGraph W) (π : V → W) (u v : V) : Prop :=
  ∃ w : V, H'.Adj (π u) (π w) ∧ H'.Adj (π v) (π w)

lemma closedByCherry_def (H' : SimpleGraph W) (π : V → W) (u v : V) :
    closedByCherry H' π u v = ∃ w : V, H'.Adj (π u) (π w) ∧ H'.Adj (π v) (π w) := by
  rfl

@[simp, grind =]
lemma closedByCherry_iff (H' : SimpleGraph W) (π : V → W) (u v : V) :
    closedByCherry H' π u v ↔ ∃ w : V, H'.Adj (π u) (π w) ∧ H'.Adj (π v) (π w) :=
  Iff.rfl

lemma closedByCherry_symm {H' : SimpleGraph W} {π : V → W} {u v : V} :
    closedByCherry H' π u v ↔ closedByCherry H' π v u :=
  ⟨fun ⟨w, h1, h2⟩ ↦ ⟨w, h2, h1⟩, fun ⟨w, h1, h2⟩ ↦ ⟨w, h2, h1⟩⟩

/-- Triangle-free subgraph `H ⊆ H_0` obtained by deleting minority-color edges from triangles. -/
def cleanOverlayGraph (HR' : SimpleGraph W₁) (HB' : SimpleGraph W₂)
    (πR : V → W₁) (πB : V → W₂) : SimpleGraph V where
  Adj u v :=
    (HR'.Adj (πR u) (πR v) ∧ ¬ closedByCherry HB' πB u v) ∨
      (HB'.Adj (πB u) (πB v) ∧ ¬ closedByCherry HR' πR u v)
  symm := ⟨fun _ _ h ↦ h.elim
    (fun ⟨hr, hcb⟩ ↦ Or.inl ⟨hr.symm, fun h' ↦ hcb (closedByCherry_symm.mpr h')⟩)
    (fun ⟨hb, hcr⟩ ↦ Or.inr ⟨hb.symm, fun h' ↦ hcr (closedByCherry_symm.mpr h')⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨hr, _⟩ ↦ HR'.loopless.irrefl _ hr)
    (fun ⟨hb, _⟩ ↦ HB'.loopless.irrefl _ hb)⟩

lemma cleanOverlayGraph_def (HR' : SimpleGraph W₁) (HB' : SimpleGraph W₂)
    (πR : V → W₁) (πB : V → W₂) :
    cleanOverlayGraph HR' HB' πR πB =
      { Adj := fun u v ↦
          (HR'.Adj (πR u) (πR v) ∧ ¬ closedByCherry HB' πB u v) ∨
            (HB'.Adj (πB u) (πB v) ∧ ¬ closedByCherry HR' πR u v)
        symm := ⟨fun _ _ h ↦ h.elim
          (fun ⟨hr, hcb⟩ ↦ Or.inl ⟨hr.symm, fun h' ↦ hcb (closedByCherry_symm.mpr h')⟩)
          (fun ⟨hb, hcr⟩ ↦ Or.inr ⟨hb.symm, fun h' ↦ hcr (closedByCherry_symm.mpr h')⟩)⟩
        loopless := ⟨fun _ h ↦ h.elim (fun ⟨hr, _⟩ ↦ HR'.loopless.irrefl _ hr)
          (fun ⟨hb, _⟩ ↦ HB'.loopless.irrefl _ hb)⟩ } := by
  rfl

@[simp, grind =]
lemma cleanOverlayGraph_adj {HR' : SimpleGraph W₁} {HB' : SimpleGraph W₂}
    {πR : V → W₁} {πB : V → W₂} {u v : V} :
    (cleanOverlayGraph HR' HB' πR πB).Adj u v ↔
      (HR'.Adj (πR u) (πR v) ∧ ¬ closedByCherry HB' πB u v) ∨
        (HB'.Adj (πB u) (πB v) ∧ ¬ closedByCherry HR' πR u v) :=
  Iff.rfl

/-- Deleting minority-color triangle edges from `overlayGraph` agrees with `cleanOverlayGraph`
whenever `HR'` and `HB'` are triangle-free. -/
lemma cleanOverlayGraph_adj_iff_sdiff {HR' : SimpleGraph W₁} {HB' : SimpleGraph W₂}
    (hHR' : HR'.CliqueFree 3) (hHB' : HB'.CliqueFree 3)
    (πR : V → W₁) (πB : V → W₂) (u v : V) :
    (cleanOverlayGraph HR' HB' πR πB).Adj u v ↔
      (overlayGraph HR' HB' πR πB).Adj u v ∧
        ¬ (isRedEdge HR' πR u v ∧ closedByCherry HB' πB u v) ∧
        ¬ (isBlueEdge HB' πB u v ∧ closedByCherry HR' πR u v) := by
  classical
  have noRedTri : ∀ x y z : V,
      ¬ (HR'.Adj (πR x) (πR y) ∧ HR'.Adj (πR x) (πR z) ∧ HR'.Adj (πR y) (πR z)) := by
    intro x y z ⟨h1, h2, h3⟩
    have hcl : HR'.IsNClique 3 ({πR x, πR y, πR z} : Finset W₁) := by
      rw [is3Clique_triple_iff]
      exact ⟨h1, h2, h3⟩
    exact hHR' _ hcl
  have noBlueTri : ∀ x y z : V,
      ¬ (HB'.Adj (πB x) (πB y) ∧ HB'.Adj (πB x) (πB z) ∧ HB'.Adj (πB y) (πB z)) := by
    intro x y z ⟨h1, h2, h3⟩
    have hcl : HB'.IsNClique 3 ({πB x, πB y, πB z} : Finset W₂) := by
      rw [is3Clique_triple_iff]
      exact ⟨h1, h2, h3⟩
    exact hHB' _ hcl
  simp only [cleanOverlayGraph_adj, overlayGraph_adj, isRedEdge_iff, isBlueEdge_iff]
  constructor
  · rintro (⟨hr, hcb⟩ | ⟨hb, hcr⟩)
    · refine ⟨Or.inl hr, fun ⟨_, h⟩ ↦ hcb h, fun ⟨_, w, h1, h2⟩ ↦ noRedTri u v w ⟨hr, h1, h2⟩⟩
    · refine ⟨Or.inr hb, fun ⟨_, w, h1, h2⟩ ↦ noBlueTri u v w ⟨hb, h1, h2⟩, fun ⟨_, h⟩ ↦ hcr h⟩
  · rintro ⟨hr | hb, hn1, hn2⟩
    · exact Or.inl ⟨hr, fun hcb ↦ hn1 ⟨hr, hcb⟩⟩
    · exact Or.inr ⟨hb, fun hcr ↦ hn2 ⟨hb, hcr⟩⟩

/-- Whenever `HR'` and `HB'` are triangle-free, `cleanOverlayGraph HR' HB' πR πB` is triangle-free.
-/
lemma cliqueFree_three_cleanOverlayGraph {HR' : SimpleGraph W₁} {HB' : SimpleGraph W₂}
    (hHR' : HR'.CliqueFree 3) (hHB' : HB'.CliqueFree 3) (πR : V → W₁) (πB : V → W₂) :
    (cleanOverlayGraph HR' HB' πR πB).CliqueFree 3 := by
  classical
  intro s hs
  rw [is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := hs
  rw [cleanOverlayGraph_adj] at hab hac hbc
  have noRedTri : ∀ x y z : V,
      ¬ (HR'.Adj (πR x) (πR y) ∧ HR'.Adj (πR x) (πR z) ∧ HR'.Adj (πR y) (πR z)) := by
    intro x y z ⟨h1, h2, h3⟩
    exact hHR' {πR x, πR y, πR z} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
  have noBlueTri : ∀ x y z : V,
      ¬ (HB'.Adj (πB x) (πB y) ∧ HB'.Adj (πB x) (πB z) ∧ HB'.Adj (πB y) (πB z)) := by
    intro x y z ⟨h1, h2, h3⟩
    exact hHB' {πB x, πB y, πB z} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
  rcases hab with ⟨rab, cbb_ab⟩ | ⟨bab, cbr_ab⟩
  · rcases hac with ⟨rac, _⟩ | ⟨bac, cbr_ac⟩
    · rcases hbc with ⟨rbc, _⟩ | ⟨_, cbr_bc⟩
      · exact noRedTri a b c ⟨rab, rac, rbc⟩
      · exact cbr_bc ⟨a, rab.symm, rac.symm⟩
    · rcases hbc with ⟨rbc, _⟩ | ⟨bbc, _⟩
      · exact cbr_ac ⟨b, rab, rbc.symm⟩
      · exact cbb_ab ⟨c, bac, bbc⟩
  · rcases hac with ⟨rac, cbb_ac⟩ | ⟨bac, _⟩
    · rcases hbc with ⟨rbc, _⟩ | ⟨bbc, _⟩
      · exact cbr_ab ⟨c, rac, rbc⟩
      · exact cbb_ac ⟨b, bab, bbc.symm⟩
    · rcases hbc with ⟨_, cbb_bc⟩ | ⟨bbc, _⟩
      · exact cbb_bc ⟨a, bab.symm, bac.symm⟩
      · exact noBlueTri a b c ⟨bab, bac, bbc⟩

/-- If `K` is triangle-free on any vertex type `V`, then `Kᶜ.indepNum ≤ 2`. -/
lemma indepNum_compl_le_two_of_cliqueFree_three {K : SimpleGraph V}
    (hK : K.CliqueFree 3) : Kᶜ.indepNum ≤ 2 := by
  rw [indepNum_compl]
  by_contra! hgt
  obtain ⟨s, hs⟩ := K.exists_isNClique_cliqueNum
  have h3 : 3 ≤ K.cliqueNum := hgt
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hs.2.symm ▸ h3)
  exact hK t ⟨hs.1.subset hts, ht⟩

/-- The final construction graph $G = \overline{H}$ on `V`. -/
def counterexampleGraph (HR' : SimpleGraph W₁) (HB' : SimpleGraph W₂)
    (πR : V → W₁) (πB : V → W₂) : SimpleGraph V :=
  (cleanOverlayGraph HR' HB' πR πB)ᶜ

lemma counterexampleGraph_def (HR' : SimpleGraph W₁) (HB' : SimpleGraph W₂)
    (πR : V → W₁) (πB : V → W₂) :
    counterexampleGraph HR' HB' πR πB = (cleanOverlayGraph HR' HB' πR πB)ᶜ := by
  rfl

@[simp, grind =]
lemma counterexampleGraph_adj {HR' : SimpleGraph W₁} {HB' : SimpleGraph W₂}
    {πR : V → W₁} {πB : V → W₂} {u v : V} :
    (counterexampleGraph HR' HB' πR πB).Adj u v ↔
      u ≠ v ∧ ¬ (cleanOverlayGraph HR' HB' πR πB).Adj u v := by
  simp [counterexampleGraph, compl_adj]

/-- Whenever `HR'` and `HB'` are triangle-free on any vertex type `V`, the constructed complement
graph `counterexampleGraph HR' HB' πR πB` has independence number at most `2`. -/
lemma indepNum_counterexampleGraph_le_two {HR' : SimpleGraph W₁}
    {HB' : SimpleGraph W₂} (hHR' : HR'.CliqueFree 3) (hHB' : HB'.CliqueFree 3)
    (πR : V → W₁) (πB : V → W₂) :
    (counterexampleGraph HR' HB' πR πB).indepNum ≤ 2 :=
  indepNum_compl_le_two_of_cliqueFree_three (cliqueFree_three_cleanOverlayGraph hHR' hHB' πR πB)

/-- Set `Π` of unordered pairs of distinct vertices in $\binom{W}{2}$ arising from a pairing `P`
under projection `π` (Lemma `lem:respectful yields many edges`). -/
def respectfulEdgeSet [DecidableEq W] (π : V → W) (P : Finset (V × V)) :
    Finset (Sym2 {e : Sym2 W // ¬ e.IsDiag}) :=
  ((P ×ˢ P).filter fun pq ↦
    π pq.1.1 ≠ π pq.2.1 ∧ π pq.1.2 ≠ π pq.2.2 ∧
      s(π pq.1.1, π pq.2.1) ≠ s(π pq.1.2, π pq.2.2)).attach.image fun pq ↦
    let h := (Finset.mem_filter.mp pq.2).2
    s(⟨s(π pq.1.1.1, π pq.1.2.1), by simpa [Sym2.mk_isDiag_iff] using h.1⟩,
      ⟨s(π pq.1.1.2, π pq.1.2.2), by simpa [Sym2.mk_isDiag_iff] using h.2.1⟩)

/-- Subset `Π_Γ ⊆ Π` obtained by removing pairs `(p, q)` for which `{p.1, q.1}` or `{p.2, q.2}`
is closed by a cherry of the opposite color `(Hopp', πopp)`. -/
noncomputable def nonBlueCherryEdgeSet [DecidableEq W] (π : V → W) (P : Finset (V × V))
    (Hopp' : SimpleGraph W₂) (πopp : V → W₂) :
    Finset (Sym2 {e : Sym2 W // ¬ e.IsDiag}) :=
  let _ : DecidablePred fun pq : (V × V) × (V × V) ↦
      π pq.1.1 ≠ π pq.2.1 ∧ π pq.1.2 ≠ π pq.2.2 ∧
        s(π pq.1.1, π pq.2.1) ≠ s(π pq.1.2, π pq.2.2) ∧
        ¬ closedByCherry Hopp' πopp pq.1.1 pq.2.1 ∧
        ¬ closedByCherry Hopp' πopp pq.1.2 pq.2.2 := Classical.decPred _
  ((P ×ˢ P).filter fun pq ↦
    π pq.1.1 ≠ π pq.2.1 ∧ π pq.1.2 ≠ π pq.2.2 ∧
      s(π pq.1.1, π pq.2.1) ≠ s(π pq.1.2, π pq.2.2) ∧
      ¬ closedByCherry Hopp' πopp pq.1.1 pq.2.1 ∧
      ¬ closedByCherry Hopp' πopp pq.1.2 pq.2.2).attach.image fun pq ↦
    let h := (Finset.mem_filter.mp pq.2).2
    s(⟨s(π pq.1.1.1, π pq.1.2.1), by simpa [Sym2.mk_isDiag_iff] using h.1⟩,
      ⟨s(π pq.1.1.2, π pq.1.2.2), by simpa [Sym2.mk_isDiag_iff] using h.2.1⟩)

/-- Membership criterion for `respectfulEdgeSet`. -/
lemma mem_respectfulEdgeSet [DecidableEq W] {π : V → W} {P : Finset (V × V)}
    {e₁ e₂ : {e : Sym2 W // ¬ e.IsDiag}} :
    s(e₁, e₂) ∈ respectfulEdgeSet π P ↔
      ∃ p ∈ P, ∃ q ∈ P,
        π p.1 ≠ π q.1 ∧ π p.2 ≠ π q.2 ∧ s(π p.1, π q.1) ≠ s(π p.2, π q.2) ∧
        ((e₁.1 = s(π p.1, π q.1) ∧ e₂.1 = s(π p.2, π q.2)) ∨
          (e₁.1 = s(π p.2, π q.2) ∧ e₂.1 = s(π p.1, π q.1))) := by
  classical
  simp only [respectfulEdgeSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, h1, h2, hne⟩, heq⟩
    refine ⟨p, hp, q, hq, h1, h2, hne, ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨congrArg Subtype.val ha.symm, congrArg Subtype.val hb.symm⟩
    · exact Or.inr ⟨congrArg Subtype.val hb.symm, congrArg Subtype.val ha.symm⟩
  · rintro ⟨p, hp, q, hq, h1, h2, hne, hside⟩
    refine ⟨(p, q), ⟨⟨hp, hq⟩, h1, h2, hne⟩, ?_⟩
    rw [Sym2.eq_iff]
    rcases hside with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact Or.inl ⟨Subtype.ext hL.symm, Subtype.ext hR.symm⟩
    · exact Or.inr ⟨Subtype.ext hR.symm, Subtype.ext hL.symm⟩

/-- Membership criterion for `nonBlueCherryEdgeSet`. -/
lemma mem_nonBlueCherryEdgeSet [DecidableEq W] {π : V → W} {P : Finset (V × V)}
    {Hopp' : SimpleGraph W₂} {πopp : V → W₂} {e₁ e₂ : {e : Sym2 W // ¬ e.IsDiag}} :
    s(e₁, e₂) ∈ nonBlueCherryEdgeSet π P Hopp' πopp ↔
      ∃ p ∈ P, ∃ q ∈ P,
        π p.1 ≠ π q.1 ∧ π p.2 ≠ π q.2 ∧ s(π p.1, π q.1) ≠ s(π p.2, π q.2) ∧
        ¬ closedByCherry Hopp' πopp p.1 q.1 ∧ ¬ closedByCherry Hopp' πopp p.2 q.2 ∧
        ((e₁.1 = s(π p.1, π q.1) ∧ e₂.1 = s(π p.2, π q.2)) ∨
          (e₁.1 = s(π p.2, π q.2) ∧ e₂.1 = s(π p.1, π q.1))) := by
  classical
  simp only [nonBlueCherryEdgeSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, h1, h2, hne, hc1, hc2⟩, heq⟩
    refine ⟨p, hp, q, hq, h1, h2, hne, hc1, hc2, ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨congrArg Subtype.val ha.symm, congrArg Subtype.val hb.symm⟩
    · exact Or.inr ⟨congrArg Subtype.val hb.symm, congrArg Subtype.val ha.symm⟩
  · rintro ⟨p, hp, q, hq, h1, h2, hne, hc1, hc2, hside⟩
    refine ⟨(p, q), ⟨⟨hp, hq⟩, h1, h2, hne, hc1, hc2⟩, ?_⟩
    rw [Sym2.eq_iff]
    rcases hside with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact Or.inl ⟨Subtype.ext hL.symm, Subtype.ext hR.symm⟩
    · exact Or.inr ⟨Subtype.ext hR.symm, Subtype.ext hL.symm⟩

/-- Every edge of `nonBlueCherryEdgeSet` lies in `respectfulEdgeSet`. -/
lemma nonBlueCherryEdgeSet_subset_respectfulEdgeSet [DecidableEq W] (π : V → W)
    (P : Finset (V × V)) (Hopp' : SimpleGraph W₂) (πopp : V → W₂) :
    nonBlueCherryEdgeSet π P Hopp' πopp ⊆ respectfulEdgeSet π P := by
  intro ef hef
  induction ef using Sym2.ind with | _ e₁ e₂ =>
  rw [mem_nonBlueCherryEdgeSet] at hef
  rcases hef with ⟨p, hp, q, hq, h1, h2, hne, _, _, hside⟩
  exact mem_respectfulEdgeSet.mpr ⟨p, hp, q, hq, h1, h2, hne, hside⟩

/-- Simple graph `Γ` on `{e : Sym2 W // ¬ e.IsDiag}` generated by a finset of non-diagonal pairs
`E : Finset (Sym2 {e : Sym2 W // ¬ e.IsDiag})`. -/
def cherryEdgeGraph (W : Type*)
    (E : Finset (Sym2 {e : Sym2 W // ¬ e.IsDiag})) :
    SimpleGraph {e : Sym2 W // ¬ e.IsDiag} :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 {e : Sym2 W // ¬ e.IsDiag}))

lemma cherryEdgeGraph_def (W : Type*)
    (E : Finset (Sym2 {e : Sym2 W // ¬ e.IsDiag})) :
    cherryEdgeGraph W E = SimpleGraph.fromEdgeSet (E : Set (Sym2 {e : Sym2 W // ¬ e.IsDiag})) := by
  rfl

@[simp, grind =]
lemma cherryEdgeGraph_adj {W : Type*} {E : Finset (Sym2 {e : Sym2 W // ¬ e.IsDiag})}
    {e f : {e : Sym2 W // ¬ e.IsDiag}} :
    (cherryEdgeGraph W E).Adj e f ↔ e ≠ f ∧ s(e, f) ∈ E := by
  simp [cherryEdgeGraph, SimpleGraph.fromEdgeSet_adj, and_comm]

end GraphConstruction

end Papers.arxiv_2512_20392
