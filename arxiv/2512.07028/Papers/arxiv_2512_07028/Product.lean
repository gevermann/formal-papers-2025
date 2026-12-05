module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Some inequalities for
   Gurland's ratio of the gamma functions", arXiv:2512.07028,
   https://arxiv.org/abs/2512.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07028.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weierstrass Product Representations for Gamma and Gurland's Ratio

This module establishes the real Weierstrass infinite-product representation of `Real.Gamma` and
`Real.Gamma (1 + x)` from `Real.GammaSeq_tendsto_Gamma` (`(\ref{gw1})`, `(\ref{t2})`), deduces the
infinite-product and logarithmic-series representations of the modified Gurland ratio
`\mathcal{G}_\star(x, y)` (`(\ref{k2})`, `(\ref{p3})`), and proves the non-strict and strict
inequalities for `\mathcal{G}_\star(x, y)` and `\mathcal{G}(x, y)`.

## Main declarations

* `Papers.arxiv_2512_07028.gammaWeierstrassFactor`,
  `Papers.arxiv_2512_07028.gammaWeierstrassFactor_def`:
  the Weierstrass factor `(1 + 1 / n)^x * (1 + x / n)⁻¹`.
* `Papers.arxiv_2512_07028.hasProd_gamma_add_one`,
  `Papers.arxiv_2512_07028.tprod_gamma_add_one`,
  `Papers.arxiv_2512_07028.hasProd_gamma`, `Papers.arxiv_2512_07028.tprod_gamma_eq`:
  real Weierstrass product representations for `Real.Gamma (1 + x)` and `Real.Gamma x`.
* `Papers.arxiv_2512_07028.hasProd_gurlandFactor`,
  `Papers.arxiv_2512_07028.multipliable_gurlandFactor`,
  `Papers.arxiv_2512_07028.tprod_gurlandFactor_eq_gurlandStarRatio`:
  infinite-product representation `\mathcal{G}_\star(x, y) = \prod_{n=1}^\infty G_n(x, y)`.
* `Papers.arxiv_2512_07028.summable_log_gurlandFactor`,
  `Papers.arxiv_2512_07028.hasSum_log_gurlandFactor`,
  `Papers.arxiv_2512_07028.tsum_log_gurlandFactor_eq_log_gurlandStarRatio`:
  logarithmic series `\ln \mathcal{G}_\star(x, y) = \sum_{n=1}^\infty \ln G_n(x, y)`.
* `Papers.arxiv_2512_07028.gurlandStarRatio_ge_one`,
  `Papers.arxiv_2512_07028.gurlandStarRatio_gt_one_of_ne`,
  `Papers.arxiv_2512_07028.gurlandRatio_ge_one`,
  `Papers.arxiv_2512_07028.gurlandRatio_gt_one_of_ne`:
  positivity of the logarithm and non-strict/strict Gurland inequalities on `x, y > 0`.

## Source correspondence

* `Inequalities_for_Gurlands_ratio.tex` (`arXiv:2512.07028`):
  - Eq. `(\ref{gw1})` (l. 155) & `(\ref{t2})` (l. 160):
    `Papers.arxiv_2512_07028.tprod_gamma_eq`,
    `Papers.arxiv_2512_07028.hasProd_gamma_add_one`.
  - Eqs. `(\ref{k2})`–`(\ref{p3})` (ll. 172–182):
    `Papers.arxiv_2512_07028.hasProd_gurlandFactor`,
    `Papers.arxiv_2512_07028.tprod_gurlandFactor_eq_gurlandStarRatio`.
  - Eq. `(\ref{p5})` first equality (l. 211):
    `Papers.arxiv_2512_07028.hasSum_log_gurlandFactor`.
  - Section 1 (ll. 58–60): `Papers.arxiv_2512_07028.gurlandRatio_ge_one`,
    `Papers.arxiv_2512_07028.gurlandRatio_gt_one_of_ne`.

## Formalization notes

See `Papers/arxiv_2512_07028/Errata.lean` and `Papers/arxiv_2512_07028/README.md` regarding the
diagonal case `x = y > 0` in the strict inequality of Section 1
(`Inequalities_for_Gurlands_ratio.tex:58`).
-/

public section

namespace Papers.arxiv_2512_07028

open Filter Finset Topology

/-! ### Weierstrass Product for the Gamma Function -/

/-- The `n`-th factor in the Weierstrass product for `Γ(1 + x)`:
$(1 + 1/n)^x (1 + x/n)^{-1}$. -/
noncomputable def gammaWeierstrassFactor (n : ℕ+) (x : ℝ) : ℝ :=
  (1 + 1 / (n : ℝ)) ^ x * (1 + x / (n : ℝ))⁻¹

/-- Definitional unfolding of `gammaWeierstrassFactor`. -/
theorem gammaWeierstrassFactor_def (n : ℕ+) (x : ℝ) :
    gammaWeierstrassFactor n x = (1 + 1 / (n : ℝ)) ^ x * (1 + x / (n : ℝ))⁻¹ := by
  rfl

theorem gammaWeierstrassFactor_pos (n : ℕ+) {x : ℝ} (hx : 0 < 1 + x / (n : ℝ)) :
    0 < gammaWeierstrassFactor n x := by
  rw [gammaWeierstrassFactor_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : 0 < 1 + 1 / (n : ℝ) := by positivity
  exact mul_pos (Real.rpow_pos_of_pos h1 x) (inv_pos.mpr hx)

private theorem abs_add_log_one_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |u + Real.log (1 - u)| ≤ 2 * u ^ 2 := by
  have h1 : |u| < 1 := lt_of_le_of_lt hu (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le h1 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
  have hden : (1 : ℝ) / 2 ≤ 1 - |u| := by linarith
  have hdiv : |u| ^ 2 / (1 - |u|) ≤ |u| ^ 2 / (1 / 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
  have h2 : |u| ^ 2 / (1 / 2) = 2 * u ^ 2 := by
    rw [sq_abs]
    ring
  exact h.trans (hdiv.trans_eq h2)

/-- Summability of `n ↦ Real.log (gammaWeierstrassFactor n x)` for every `x : ℝ`. -/
theorem summable_log_gammaWeierstrassFactor (x : ℝ) :
    Summable fun n : ℕ+ ↦ Real.log (gammaWeierstrassFactor n x) := by
  refine (summable_pnat_iff_summable_succ
    (f := fun n : ℕ ↦ Real.log ((1 + 1 / (n : ℝ)) ^ x * (1 + x / (n : ℝ))⁻¹))).mpr ?_
  have hinv1 : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
    have hinv : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    simpa [inv_pow] using (summable_nat_add_iff 1 (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)).mpr hinv
  have hp : Summable fun n : ℕ ↦ (2 * |x| + 2 * x ^ 2) * (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 :=
    hinv1.mul_left (2 * |x| + 2 * x ^ 2)
  refine hp.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop, eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * |x| + 2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_big : 2 * |x| + 2 ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    linarith
  have h_inv_half : |(-(1 / ((n + 1 : ℕ) : ℝ)))| ≤ 1 / 2 := by
    rw [abs_neg, abs_of_pos (by positivity), div_le_iff₀ hn1]
    linarith [abs_nonneg x]
  have h_x_half : |(-(x / ((n + 1 : ℕ) : ℝ)))| ≤ 1 / 2 := by
    rw [abs_neg, abs_div, abs_of_pos hn1, div_le_iff₀ hn1]
    linarith
  have h1pos : 0 < 1 + 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  have hxpos : 0 < 1 + x / ((n + 1 : ℕ) : ℝ) := by
    have hle12 : |x| / ((n + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn1]
      linarith
    have hneg : -(x / ((n + 1 : ℕ) : ℝ)) ≤ |x| / ((n + 1 : ℕ) : ℝ) := by
      calc
        -(x / ((n + 1 : ℕ) : ℝ)) ≤ |x / ((n + 1 : ℕ) : ℝ)| := neg_le_abs _
        _ = |x| / ((n + 1 : ℕ) : ℝ) := by rw [abs_div, abs_of_pos hn1]
    linarith
  have hlog : Real.log ((1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ x * (1 + x / ((n + 1 : ℕ) : ℝ))⁻¹) =
      x * ((-1 / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-1 / ((n + 1 : ℕ) : ℝ)))) -
        ((-x / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-x / ((n + 1 : ℕ) : ℝ)))) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos h1pos x).ne' (inv_ne_zero hxpos.ne'),
      Real.log_rpow h1pos, Real.log_inv]
    have h1eq : 1 + 1 / ((n + 1 : ℕ) : ℝ) = 1 - (-1 / ((n + 1 : ℕ) : ℝ)) := by ring
    have hxeq : 1 + x / ((n + 1 : ℕ) : ℝ) = 1 - (-x / ((n + 1 : ℕ) : ℝ)) := by ring
    rw [h1eq, hxeq]
    ring
  rw [hlog, Real.norm_eq_abs]
  have hb1 : |(-1 / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-1 / ((n + 1 : ℕ) : ℝ)))| ≤
      2 * (-1 / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    simpa [neg_div] using abs_add_log_one_sub_le h_inv_half
  have hb2 : |(-x / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-x / ((n + 1 : ℕ) : ℝ)))| ≤
      2 * (-x / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    simpa [neg_div] using abs_add_log_one_sub_le h_x_half
  calc
    |x * ((-1 / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-1 / ((n + 1 : ℕ) : ℝ)))) -
        ((-x / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-x / ((n + 1 : ℕ) : ℝ))))|
      ≤ |x * ((-1 / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-1 / ((n + 1 : ℕ) : ℝ))))| +
          |(-x / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-x / ((n + 1 : ℕ) : ℝ)))| := abs_sub _ _
    _ = |x| * |(-1 / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-1 / ((n + 1 : ℕ) : ℝ)))| +
          |(-x / ((n + 1 : ℕ) : ℝ)) + Real.log (1 - (-x / ((n + 1 : ℕ) : ℝ)))| := by
        rw [abs_mul]
    _ ≤ |x| * (2 * (-1 / ((n + 1 : ℕ) : ℝ)) ^ 2) + 2 * (-x / ((n + 1 : ℕ) : ℝ)) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (abs_nonneg x)) hb2
    _ = (2 * |x| + 2 * x ^ 2) * (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by ring

theorem multipliable_gammaWeierstrassFactor (x : ℝ) :
    Multipliable fun n : ℕ+ ↦ gammaWeierstrassFactor n x := by
  refine Real.multipliable_of_summable_log' ?_ (summable_log_gammaWeierstrassFactor x)
  rw [eventually_cofinite]
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  refine Set.Finite.subset (Set.finite_Iic (⟨max N 1, by positivity⟩ : ℕ+)) ?_
  intro n hn
  change ¬ 0 < gammaWeierstrassFactor n x at hn
  change n ≤ (⟨max N 1, by positivity⟩ : ℕ+)
  by_contra hlt
  apply hn
  rw [not_le] at hlt
  have hgt : (N : ℝ) < (n : ℝ) := by
    have h1 : max N 1 < (n : ℕ) := hlt
    exact_mod_cast lt_of_le_of_lt (le_max_left N 1) h1
  have hn0 : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr (PNat.pos n)
  have hlt1 : -(x / ((n : ℕ) : ℝ)) < 1 := by
    have hle : -(x / ((n : ℕ) : ℝ)) ≤ |x / ((n : ℕ) : ℝ)| := neg_le_abs _
    have hdiv : |x / ((n : ℕ) : ℝ)| < 1 := by
      rw [abs_div, abs_of_pos hn0, div_lt_one hn0]
      exact hN.trans hgt
    exact lt_of_le_of_lt hle hdiv
  exact gammaWeierstrassFactor_pos n (by change 0 < 1 + x / ((n : ℕ) : ℝ); linarith)

private theorem prod_gammaWeierstrassFactor_eq {x : ℝ}
    (hx : ∀ k : ℕ, 1 + x ≠ -(k : ℝ)) {N : ℕ} (hN : 1 ≤ N) :
    ∏ n ∈ Finset.range N, gammaWeierstrassFactor ⟨n + 1, n.succ_pos⟩ x =
      ((N + 1 : ℝ) / (N : ℝ)) ^ x * ((1 + x + (N : ℝ)) / (N : ℝ)) *
        Real.GammaSeq (1 + x) N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hprod1 : ∀ M : ℕ, ∏ n ∈ Finset.range M, (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ x =
      (M + 1 : ℝ) ^ x := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : 1 + 1 / ((M + 1 : ℕ) : ℝ) = ((M + 1 + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [h1, Real.div_rpow (by positivity) (by positivity)]
      have hM1 : (((M + 1 : ℕ) : ℝ) ^ x) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) x).ne'
      push_cast
      field_simp
  have hprod2 : ∏ n ∈ Finset.range N, (1 + x / ((n + 1 : ℕ) : ℝ))⁻¹ =
      (Nat.factorial N : ℝ) / ∏ j ∈ Finset.range N, (1 + x + (j : ℝ)) := by
    have hterm : ∀ n : ℕ, (1 + x / ((n + 1 : ℕ) : ℝ))⁻¹ =
        ((n + 1 : ℕ) : ℝ) / (1 + x + (n : ℝ)) := by
      intro n
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfrac : 1 + x / ((n + 1 : ℕ) : ℝ) = (1 + x + (n : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hfrac, inv_div]
    simp_rw [hterm, Finset.prod_div_distrib]
    congr 1
    exact_mod_cast Finset.prod_range_add_one_eq_factorial N
  have hGammaSeq : Real.GammaSeq (1 + x) N =
      (N : ℝ) ^ (1 + x) * (Nat.factorial N : ℝ) /
        ((∏ j ∈ Finset.range N, (1 + x + (j : ℝ))) * (1 + x + (N : ℝ))) := by
    rw [Real.GammaSeq, Finset.prod_range_succ]
  have hden1 : ∏ j ∈ Finset.range N, (1 + x + (j : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ heq
    exact hx j (by linarith)
  have hden2 : 1 + x + (N : ℝ) ≠ 0 := fun heq ↦ hx N (by linarith)
  have hrpow : ((N + 1 : ℝ) / (N : ℝ)) ^ x * (N : ℝ) ^ (1 + x) =
      (N + 1 : ℝ) ^ x * (N : ℝ) := by
    rw [Real.div_rpow (by positivity) hNpos.le, Real.rpow_add hNpos, Real.rpow_one]
    have hNx : (N : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos hNpos x).ne'
    field_simp
  calc
    ∏ n ∈ Finset.range N, gammaWeierstrassFactor ⟨n + 1, n.succ_pos⟩ x
      = (∏ n ∈ Finset.range N, (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ x) *
          (∏ n ∈ Finset.range N, (1 + x / ((n + 1 : ℕ) : ℝ))⁻¹) := by
        have hsplit : ∀ n : ℕ, gammaWeierstrassFactor ⟨n + 1, n.succ_pos⟩ x =
            (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ x * (1 + x / ((n + 1 : ℕ) : ℝ))⁻¹ := fun n ↦ rfl
        simp_rw [hsplit, Finset.prod_mul_distrib]
    _ = (N + 1 : ℝ) ^ x * ((Nat.factorial N : ℝ) / ∏ j ∈ Finset.range N, (1 + x + (j : ℝ))) := by
        rw [hprod1 N, hprod2]
    _ = ((N + 1 : ℝ) / (N : ℝ)) ^ x * ((1 + x + (N : ℝ)) / (N : ℝ)) *
          Real.GammaSeq (1 + x) N := by
        rw [hGammaSeq]
        calc
          (N + 1 : ℝ) ^ x * ((Nat.factorial N : ℝ) / ∏ j ∈ Finset.range N, (1 + x + (j : ℝ)))
            = ((N + 1 : ℝ) ^ x * (N : ℝ)) * (Nat.factorial N : ℝ) /
                ((∏ j ∈ Finset.range N, (1 + x + (j : ℝ))) * (N : ℝ)) := by
              field_simp
          _ = (((N + 1 : ℝ) / (N : ℝ)) ^ x * (N : ℝ) ^ (1 + x)) * (Nat.factorial N : ℝ) /
                ((∏ j ∈ Finset.range N, (1 + x + (j : ℝ))) * (N : ℝ)) := by
              rw [hrpow]
          _ = ((N + 1 : ℝ) / (N : ℝ)) ^ x * ((1 + x + (N : ℝ)) / (N : ℝ)) *
                ((N : ℝ) ^ (1 + x) * (Nat.factorial N : ℝ) /
                  ((∏ j ∈ Finset.range N, (1 + x + (j : ℝ))) * (1 + x + (N : ℝ)))) := by
              field_simp

/-- Real Weierstrass product for `Γ(1 + x)` (`(\ref{t2})`, l. 160), valid for every `x : ℝ`
with `1 + x ∉ -ℕ`. -/
theorem hasProd_gamma_add_one {x : ℝ} (hx : ∀ k : ℕ, 1 + x ≠ -(k : ℝ)) :
    HasProd (fun n : ℕ+ ↦ gammaWeierstrassFactor n x) (Real.Gamma (1 + x)) := by
  let g : ℕ → ℝ := fun n ↦ (1 + 1 / (n : ℝ)) ^ x * (1 + x / (n : ℝ))⁻¹
  have hmult : Multipliable fun n : ℕ ↦ g (n + 1) :=
    (multipliable_pnat_iff_multipliable_succ (f := g)).mp (multipliable_gammaWeierstrassFactor x)
  refine (hasProd_pnat_iff_hasProd_succ (f := g)).mpr ?_
  rw [hmult.hasProd_iff_tendsto_nat]
  have hlim1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) / (N : ℝ)) ^ x) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have heq : ∀ᶠ N : ℕ in atTop, (1 : ℝ) + 1 / (N : ℝ) = (N + 1 : ℝ) / (N : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      have hadd : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hadd
      exact hadd.congr' heq
    simpa [Real.one_rpow] using hdiv.rpow tendsto_const_nhds (Or.inl one_ne_zero)
  have hlim2 : Tendsto (fun N : ℕ ↦ (1 + x + (N : ℝ)) / (N : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ N : ℕ in atTop, (1 + x) / (N : ℝ) + 1 = (1 + x + (N : ℝ)) / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hadd : Tendsto (fun N : ℕ ↦ (1 + x) / (N : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at hadd
    exact hadd.congr' heq
  have hlim3 : Tendsto (Real.GammaSeq (1 + x)) atTop (𝓝 (Real.Gamma (1 + x))) :=
    Real.GammaSeq_tendsto_Gamma (1 + x)
  have hprod_lim : Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℝ) / (N : ℝ)) ^ x * ((1 + x + (N : ℝ)) / (N : ℝ)) *
        Real.GammaSeq (1 + x) N) atTop (𝓝 (Real.Gamma (1 + x))) := by
    simpa using (hlim1.mul hlim2).mul hlim3
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [← prod_gammaWeierstrassFactor_eq hx hN]
  refine Finset.prod_congr rfl fun k _ ↦ rfl

/-- Value form of `hasProd_gamma_add_one`:
`∏' n : ℕ+, (1 + 1 / n)^x * (1 + x / n)⁻¹ = Γ(1 + x)`. -/
theorem tprod_gamma_add_one {x : ℝ} (hx : ∀ k : ℕ, 1 + x ≠ -(k : ℝ)) :
    ∏' n : ℕ+, gammaWeierstrassFactor n x = Real.Gamma (1 + x) :=
  (hasProd_gamma_add_one hx).tprod_eq

/-- Real Weierstrass product for `x * Γ(x)` (`(\ref{gw1})`, l. 155), valid for `x ∉ -ℕ`. -/
theorem hasProd_gamma {x : ℝ} (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    HasProd (fun n : ℕ+ ↦ gammaWeierstrassFactor n x) (x * Real.Gamma x) := by
  have hx1 : ∀ k : ℕ, 1 + x ≠ -(k : ℝ) := fun k heq ↦
    hx (k + 1) (by push_cast; linarith)
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hrec : Real.Gamma (1 + x) = x * Real.Gamma x := by
    rw [add_comm 1 x]
    exact Real.Gamma_add_one hx0
  simpa [hrec] using hasProd_gamma_add_one hx1

/-- Value form of `(\ref{gw1})` (l. 155):
`Γ(x) = x⁻¹ * ∏' n : ℕ+, (1 + 1 / n)^x * (1 + x / n)⁻¹` for `x ∉ -ℕ`. -/
theorem tprod_gamma_eq {x : ℝ} (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    Real.Gamma x = x⁻¹ * ∏' n : ℕ+, gammaWeierstrassFactor n x := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  rw [(hasProd_gamma hx).tprod_eq, inv_mul_cancel_left₀ hx0]

/-! ### Infinite Product and Logarithmic Series for Gurland's Modified Ratio -/

private theorem gammaWeierstrassFactor_div_eq_gurlandFactor (n : ℕ+) (x y : ℝ) :
    gammaWeierstrassFactor n x * gammaWeierstrassFactor n y /
        gammaWeierstrassFactor n ((x + y) / 2) ^ 2 =
      gurlandFactor n x y := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : 0 < 1 + 1 / (n : ℝ) := by positivity
  rw [gammaWeierstrassFactor_def, gammaWeierstrassFactor_def, gammaWeierstrassFactor_def,
    gurlandFactor_def]
  have hrpow : (1 + 1 / (n : ℝ)) ^ x * (1 + 1 / (n : ℝ)) ^ y =
      ((1 + 1 / (n : ℝ)) ^ ((x + y) / 2)) ^ 2 := by
    rw [← Real.rpow_add h1, sq, ← Real.rpow_add h1]
    congr 1
    ring
  have hp1 : (1 + 1 / (n : ℝ)) ^ ((x + y) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  rw [mul_pow, mul_mul_mul_comm, hrpow]
  field_simp [hp1]

/-- Infinite product representation `(\ref{k2})`–`(\ref{p3})` (ll. 172–182) for all `x, y > 0`:
`\mathcal{G}_\star(x, y) = \prod_{n=1}^\infty G_n(x, y)`. -/
theorem hasProd_gurlandFactor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasProd (fun n : ℕ+ ↦ gurlandFactor n x y) (gurlandStarRatio x y) := by
  have hx1 : ∀ k : ℕ, 1 + x ≠ -(k : ℝ) := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hy1 : ∀ k : ℕ, 1 + y ≠ -(k : ℝ) := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm1 : ∀ k : ℕ, 1 + (x + y) / 2 ≠ -(k : ℝ) := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpx := hasProd_gamma_add_one hx1
  have hpy := hasProd_gamma_add_one hy1
  have hpm := hasProd_gamma_add_one hm1
  have hm_pos : 0 < Real.Gamma (1 + (x + y) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hm_sq_ne : Real.Gamma (1 + (x + y) / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hpm2 : HasProd (fun n : ℕ+ ↦ gammaWeierstrassFactor n ((x + y) / 2) ^ 2)
      (Real.Gamma (1 + (x + y) / 2) ^ 2) := by
    simpa [pow_two] using hpm.mul hpm
  have hdiv : HasProd
      (fun n : ℕ+ ↦
        gammaWeierstrassFactor n x * gammaWeierstrassFactor n y /
          gammaWeierstrassFactor n ((x + y) / 2) ^ 2)
      (Real.Gamma (1 + x) * Real.Gamma (1 + y) / Real.Gamma (1 + (x + y) / 2) ^ 2) :=
    (hpx.mul hpy).div₀ hpm2 hm_sq_ne
  rw [← gurlandStarRatio_def] at hdiv
  refine hdiv.congr_fun fun n ↦ ?_
  exact (gammaWeierstrassFactor_div_eq_gurlandFactor n x y).symm

/-- Multipliability of `n ↦ gurlandFactor n x y` for `x, y > 0`. -/
theorem multipliable_gurlandFactor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Multipliable fun n : ℕ+ ↦ gurlandFactor n x y :=
  (hasProd_gurlandFactor hx hy).multipliable

/-- Value equality for `(\ref{p3})`:
`\mathcal{G}_\star(x, y) = \prod_{n=1}^\infty G_n(x, y)` for `x, y > 0`. -/
theorem tprod_gurlandFactor_eq_gurlandStarRatio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∏' n : ℕ+, gurlandFactor n x y = gurlandStarRatio x y :=
  (hasProd_gurlandFactor hx hy).tprod_eq

/-- Summability of `n ↦ Real.log (gurlandFactor n x y)` for `x, y > 0`. -/
theorem summable_log_gurlandFactor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Summable fun n : ℕ+ ↦ Real.log (gurlandFactor n x y) := by
  have hB : Summable fun n : ℕ+ ↦ gurlandExcessTerm n x y := by
    have hsum_base : Summable fun n : ℕ+ ↦ ((n : ℝ)) ^ (-(2 : ℝ)) :=
      (summable_pnat_iff_summable_succ (f := fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ)))).mpr
        ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num)))
    have hsum_zeta : Summable fun n : ℕ+ ↦ ((x - y) / 2) ^ 2 * ((n : ℝ)) ^ (-(2 : ℝ)) :=
      hsum_base.mul_left (((x - y) / 2) ^ 2)
    refine hsum_zeta.of_nonneg_of_le (fun n ↦ gurlandExcessTerm_nonneg n hx hy) (fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hle := gurlandExcessTerm_le_inv_add_sqrt_sq n hx hy
    have hs : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
    have hpow : ((n : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hn (by linarith) (by norm_num)
    exact hle.trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
  simpa only [gurlandFactor_eq_one_add_excessTerm _ hx hy] using
    Real.summable_log_one_add_of_summable hB

/-- Logarithmic series representation (used in `(\ref{p5})`, l. 211, and Corollary `\ref{wn2}`):
`\sum_{n=1}^\infty \ln G_n(x, y) = \ln \mathcal{G}_\star(x, y)` for `x, y > 0`. -/
theorem hasSum_log_gurlandFactor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun n : ℕ+ ↦ Real.log (gurlandFactor n x y)) (Real.log (gurlandStarRatio x y)) := by
  have hsum := (summable_log_gurlandFactor hx hy).hasSum
  have hprod_exp : HasProd (fun n : ℕ+ ↦ gurlandFactor n x y)
      (Real.exp (∑' n : ℕ+, Real.log (gurlandFactor n x y))) :=
    Real.hasProd_of_hasSum_log (fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      exact gurlandFactor_pos n (by positivity) (by positivity)) hsum
  have heq : Real.exp (∑' n : ℕ+, Real.log (gurlandFactor n x y)) = gurlandStarRatio x y :=
    hprod_exp.unique (hasProd_gurlandFactor hx hy)
  have hlog : ∑' n : ℕ+, Real.log (gurlandFactor n x y) = Real.log (gurlandStarRatio x y) := by
    rw [← heq, Real.log_exp]
  rwa [hlog] at hsum

/-- Value equality for `hasSum_log_gurlandFactor`:
`\sum_{n=1}^\infty \ln G_n(x, y) = \ln \mathcal{G}_\star(x, y)` for `x, y > 0`. -/
theorem tsum_log_gurlandFactor_eq_log_gurlandStarRatio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∑' n : ℕ+, Real.log (gurlandFactor n x y) = Real.log (gurlandStarRatio x y) :=
  (hasSum_log_gurlandFactor hx hy).tsum_eq

/-! ### Non-Strict and Strict Gurland Inequalities -/

/-- Non-strict inequality `\mathcal{G}_\star(x, y) ≥ 1` for `x, y > 0`. -/
theorem gurlandStarRatio_ge_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 ≤ gurlandStarRatio x y := by
  have hlog : 0 ≤ Real.log (gurlandStarRatio x y) := by
    rw [← tsum_log_gurlandFactor_eq_log_gurlandStarRatio hx hy]
    exact tsum_nonneg fun n ↦ Real.log_nonneg (gurlandFactor_ge_one n hx hy)
  have hpos : 0 < gurlandStarRatio x y := gurlandStarRatio_pos (by linarith) (by linarith)
  exact (Real.log_nonneg_iff hpos).mp hlog

/-- Strict inequality `\mathcal{G}_\star(x, y) > 1` for `x, y > 0` with `x ≠ y`. -/
theorem gurlandStarRatio_gt_one_of_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    1 < gurlandStarRatio x y := by
  have hlog_pos : 0 < Real.log (gurlandStarRatio x y) := by
    rw [← tsum_log_gurlandFactor_eq_log_gurlandStarRatio hx hy]
    have h1 : 0 < Real.log (gurlandFactor 1 x y) := by
      refine Real.log_pos ?_
      rw [gurlandFactor_eq_one_add_excessTerm 1 hx hy]
      linarith [gurlandExcessTerm_pos_of_ne 1 hx hy hne]
    exact lt_of_lt_of_le h1 ((summable_log_gurlandFactor hx hy).le_tsum 1
      (fun n _ ↦ Real.log_nonneg (gurlandFactor_ge_one n hx hy)))
  have hpos : 0 < gurlandStarRatio x y := gurlandStarRatio_pos (by linarith) (by linarith)
  exact (Real.log_pos_iff hpos.le).mp hlog_pos

/-- Classical Gurland inequality `\mathcal{G}(x, y) ≥ 1` for all `x, y > 0`
(repaired non-strict form of Section 1, ll. 58–60). -/
theorem gurlandRatio_ge_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 ≤ gurlandRatio x y := by
  have hstar : 1 ≤ gurlandStarRatio x y := gurlandStarRatio_ge_one hx hy
  rw [gurlandStarRatio_eq_mul_gurlandRatio hx.ne' hy.ne' (by positivity)] at hstar
  have hcoef : 4 * x * y / (x + y) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (x - y)]
  have hgr_pos : 0 < gurlandRatio x y := gurlandRatio_pos hx hy
  have hmul : 4 * x * y / (x + y) ^ 2 * gurlandRatio x y ≤ 1 * gurlandRatio x y :=
    mul_le_mul_of_nonneg_right hcoef hgr_pos.le
  linarith

/-- Strict classical Gurland inequality `\mathcal{G}(x, y) > 1` for `x, y > 0` with `x ≠ y`
(repaired strict form of Section 1, ll. 58–60). -/
theorem gurlandRatio_gt_one_of_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    1 < gurlandRatio x y := by
  have hstar : 1 < gurlandStarRatio x y := gurlandStarRatio_gt_one_of_ne hx hy hne
  rw [gurlandStarRatio_eq_mul_gurlandRatio hx.ne' hy.ne' (by positivity)] at hstar
  have hcoef : 4 * x * y / (x + y) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  have hgr_pos : 0 < gurlandRatio x y := gurlandRatio_pos hx hy
  have hmul : 4 * x * y / (x + y) ^ 2 * gurlandRatio x y < 1 * gurlandRatio x y :=
    mul_lt_mul_of_pos_right hcoef hgr_pos
  linarith

end Papers.arxiv_2512_07028
