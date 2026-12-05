module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.OrderLimits
public import PaperLib.Probability.Copula.DiagonalTail

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Sqrt

/-!
# Tail-Dependence Coefficients and Non-Inclusion of the Product Copula

This module formalizes the lower and upper tail-dependence coefficients of the bivariate
power-divergence copula family $C_\lambda$ across all $\lambda \in \mathbb{R}$, the
Charpentier–Segers tail exponents $\nu_0(\lambda)$ and $\nu_1(\lambda)$, and the
non-inclusion of the product (independence) copula in the power-divergence family.

## Main declarations

* `Papers.arxiv_2510_06177.pdLowerTailDep`,
  `Papers.arxiv_2510_06177.pdUpperTailDep`,
  `Papers.arxiv_2510_06177.pdLowerTailDep_mem_Ioo`,
  `Papers.arxiv_2510_06177.pdUpperTailDep_pos`:
  exact lower tail-dependence formula $T_L(\lambda) = 2^{1/(\lambda + 1)}$ for $\lambda < -1$
  and $0$ for $\lambda \ge -1$, upper tail-dependence constant $T_U = 2 - \sqrt{2}$, and
  their positivity and unit-interval bounds.
* `Papers.arxiv_2510_06177.pdNuZero`,
  `Papers.arxiv_2510_06177.pdNuOne`,
  `Papers.arxiv_2510_06177.tendsto_pdNuZero_quotient`,
  `Papers.arxiv_2510_06177.tendsto_pdNuOne_quotient`:
  Charpentier–Segers tail exponents $\nu_0(\lambda)$ for $\lambda \le -1$ and $\nu_1 = 2$ for
  all $\lambda \in \mathbb{R}$, proved via direct power asymptotics and second-order Cauchy
  mean value expansions around $x = 1$.
* `Papers.arxiv_2510_06177.hasLowerTailDep_pdCopula`,
  `Papers.arxiv_2510_06177.hasUpperTailDep_pdCopula`,
  `Papers.arxiv_2510_06177.thm_tail_dependence`:
  direct proofs of `Copula.HasLowerTailDep` and `Copula.HasUpperTailDep` for `pdCopula lam`
  across all $\lambda \in \mathbb{R}$.
* `Papers.arxiv_2510_06177.pdCopula_ne_indep`:
  strict non-inclusion `pdCopula lam ≠ Copula.indep` for every $\lambda \in \mathbb{R}$,
  deduced from $T_U(\lambda) = 2 - \sqrt{2} > 0 = T_U(\Pi)$.

## Source correspondence

* Section 3.6 (`\label{sec:limiting_cases}`, line 327) in
  `PearseBondell_ArchCopula_Arxiv.tex`: non-inclusion of the
  product copula (`pdCopula_ne_indep`).
* Section 3.7 (`\label{sec:dependence_measures}`, `\label{thm:tail_dependence}`) and
  Supplement S7: Charpentier–Segers exponent limits (`tendsto_pdNuZero_quotient`,
  `tendsto_pdNuOne_quotient`), tail-dependence coefficients (`pdLowerTailDep`,
  `pdUpperTailDep`, `hasLowerTailDep_pdCopula`, `hasUpperTailDep_pdCopula`,
  `thm_tail_dependence`), and bounds (`pdLowerTailDep_mem_Ioo`, `pdUpperTailDep_pos`).

## Formalization notes

* **Formalization note** (Supplement S7, `PearseBondell_ArchCopula_Arxiv.tex`, `arXiv:2510.06177v1`,
  lines 911 and 929): In the Supplement S7 proof of `\label{thm:tail_dependence}`, line 911
  parenthetically writes $\lambda > -1$ in place of $\lambda < -1$ for the $\gamma > 1$
  ($\lambda = -\gamma$) branch, and line 929 writes $\lambda \neq -1$ in place of
  $\lambda < -1$ in the intermediate display for $T_L(\lambda)$; the statement of
  `\label{thm:tail_dependence}` itself (lines 360–363) has the exact threshold $\lambda < -1$
  versus $\lambda \ge -1$.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped Topology

namespace Papers.arxiv_2510_06177

/-! ### 1. Tail-Dependence Constants and Charpentier–Segers Exponents -/

/-- Lower tail-dependence coefficient $T_L(\lambda)$ of the power-divergence copula
`pdCopula lam`: $2^{1 / (\lambda + 1)}$ when $\lambda < -1$, and $0$ when $\lambda \ge -1$. -/
def pdLowerTailDep (lam : ℝ) : ℝ :=
  if lam < -1 then (2 : ℝ) ^ (1 / (lam + 1)) else 0

/-- Definitional unfolding of `pdLowerTailDep`. -/
theorem pdLowerTailDep_def (lam : ℝ) :
    pdLowerTailDep lam = if lam < -1 then (2 : ℝ) ^ (1 / (lam + 1)) else 0 := (rfl)

/-- Branch evaluation of `pdLowerTailDep` when $\lambda < -1$. -/
theorem pdLowerTailDep_of_lt {lam : ℝ} (hlam : lam < -1) :
    pdLowerTailDep lam = (2 : ℝ) ^ (1 / (lam + 1)) := by
  simp [pdLowerTailDep_def, hlam]

/-- Branch evaluation of `pdLowerTailDep` when $\lambda \ge -1$. -/
theorem pdLowerTailDep_of_ge {lam : ℝ} (hlam : -1 ≤ lam) : pdLowerTailDep lam = 0 := by
  simp [pdLowerTailDep_def, not_lt.mpr hlam]

/-- Upper tail-dependence coefficient $T_U = 2 - \sqrt{2}$ of `pdCopula lam` for all
$\lambda \in \mathbb{R}$. -/
def pdUpperTailDep : ℝ := 2 - Real.sqrt 2

/-- Definitional unfolding of `pdUpperTailDep`. -/
theorem pdUpperTailDep_def : pdUpperTailDep = 2 - Real.sqrt 2 := (rfl)

/-- Charpentier–Segers lower tail exponent $\nu_0(\lambda)$ for $\lambda \le -1$:
$-(\lambda + 1)$ when $\lambda < -1$, and $0$ when $\lambda \ge -1$. -/
def pdNuZero (lam : ℝ) : ℝ :=
  if lam < -1 then -(lam + 1) else 0

/-- Definitional unfolding of `pdNuZero`. -/
theorem pdNuZero_def (lam : ℝ) :
    pdNuZero lam = if lam < -1 then -(lam + 1) else 0 := (rfl)

/-- Branch evaluation of `pdNuZero` when $\lambda < -1$. -/
theorem pdNuZero_of_lt {lam : ℝ} (hlam : lam < -1) : pdNuZero lam = -(lam + 1) := by
  simp [pdNuZero_def, hlam]

/-- Branch evaluation of `pdNuZero` at $\lambda = -1$. -/
theorem pdNuZero_neg_one : pdNuZero (-1) = 0 := by
  simp [pdNuZero_def]

/-- Charpentier–Segers upper tail exponent $\nu_1 = 2$ for `pdCopula lam`. -/
def pdNuOne : ℝ := 2

/-- Definitional unfolding of `pdNuOne`. -/
theorem pdNuOne_def : pdNuOne = 2 := (rfl)

/-- For $\lambda < -1$, the lower tail-dependence value $2^{1 / (\lambda + 1)}$ lies strictly
inside $(0, 1)$. -/
theorem pdLowerTailDep_mem_Ioo {lam : ℝ} (hlam : lam < -1) :
    (2 : ℝ) ^ (1 / (lam + 1)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hneg : 1 / (lam + 1) < 0 := one_div_neg.mpr (by linarith)
  refine ⟨Real.rpow_pos_of_pos two_pos _, ?_⟩
  simpa using Real.rpow_lt_rpow_of_neg one_pos one_lt_two hneg

/-- Strict positivity $0 < 2 - \sqrt{2}$ of the upper tail-dependence coefficient. -/
theorem pdUpperTailDep_pos : 0 < 2 - Real.sqrt 2 := by
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Charpentier–Segers bridge formula $2^{-1 / \nu_0(\lambda)} = T_L(\lambda)$ for
$\lambda < -1$. -/
theorem pdLowerTailDep_eq_charpentierSegers {lam : ℝ} (hlam : lam < -1) :
    (2 : ℝ) ^ (-1 / pdNuZero lam) = pdLowerTailDep lam := by
  rw [pdNuZero_of_lt hlam, pdLowerTailDep_of_lt hlam]
  congr 1
  have h1 : lam + 1 ≠ 0 := by linarith
  field_simp [h1]

/-- Charpentier–Segers bridge formula $2 - 2^{1 / \nu_1} = T_U$. -/
theorem pdUpperTailDep_eq_charpentierSegers :
    2 - (2 : ℝ) ^ (1 / pdNuOne) = pdUpperTailDep := by
  rw [pdNuOne_def, pdUpperTailDep_def, ← Real.sqrt_eq_rpow]

/-! ### 2. Charpentier–Segers Exponent Limits and Taylor Expansion at Unity -/

private theorem tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ p) 0 :=
    continuousAt_id.rpow_const (Or.inr hp.le)
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa only [Real.zero_rpow hp.ne'] using ht

/-- Charpentier–Segers lower tail exponent limit: for every $\lambda \le -1$,
$-s \phi_\lambda'(s) / \phi_\lambda(s) \to \nu_0(\lambda)$ as $s \to 0^+$. -/
theorem tendsto_pdNuZero_quotient {lam : ℝ} (hlam : lam ≤ -1) :
    Tendsto (fun s : ℝ ↦ -(s * pdGenDeriv lam s / pdGen lam s))
      (𝓝[>] 0) (𝓝 (pdNuZero lam)) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · rw [pdNuZero_neg_one]
    have hnum : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ ↦ (1 : ℝ) - s) := by fun_prop
      simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun s : ℝ ↦ (pdGen (-1) s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pdGen_nhdsGT_zero_of_le le_rfl)
    refine (by simpa only [mul_zero] using hnum.mul hden :
        Tendsto (fun s : ℝ ↦ (1 - s) * (pdGen (-1) s)⁻¹) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Set.mem_Ioi] at hs
    rw [pdGenDeriv_neg_one_param, div_eq_mul_inv]
    have hmul : -(s * (1 - s⁻¹)) = 1 - s := by
      field_simp [hs.ne']
      ring
    rw [← neg_mul, hmul]
  · rw [pdNuZero_of_lt hlt]
    have h0 : lam ≠ 0 := by linarith
    have h1 : lam ≠ -1 := hlt.ne
    have h1' : lam + 1 ≠ 0 := by linarith
    have hr1 : Tendsto (fun s : ℝ ↦ s ^ (-lam)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rpow_pos_nhdsGT_zero (by linarith)
    have hr2 : Tendsto (fun s : ℝ ↦ s ^ (-(lam + 1))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rpow_pos_nhdsGT_zero (by linarith)
    have hlin : Tendsto (fun s : ℝ ↦ lam * (1 - s)) (𝓝[>] 0) (𝓝 lam) := by
      have hc : Continuous (fun s : ℝ ↦ lam * (1 - s)) := by fun_prop
      simpa only [sub_zero, mul_one] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun s : ℝ ↦ 1 - s ^ (-lam)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr1
    have hden : Tendsto (fun s : ℝ ↦ 1 - s ^ (-lam) + lam * (1 - s) * s ^ (-(lam + 1)))
        (𝓝[>] 0) (𝓝 1) := by
      have hprod : Tendsto (fun s : ℝ ↦ lam * (1 - s) * s ^ (-(lam + 1))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using hlin.mul hr2
      simpa only [add_zero] using hnum.add hprod
    have hquot : Tendsto (fun s : ℝ ↦ -(lam + 1) *
        ((1 - s ^ (-lam)) / (1 - s ^ (-lam) + lam * (1 - s) * s ^ (-(lam + 1)))))
        (𝓝[>] 0) (𝓝 (-(lam + 1))) := by
      simpa only [Pi.div_apply, div_one, mul_one] using
        (tendsto_const_nhds (x := -(lam + 1))).mul (hnum.div hden one_ne_zero)
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs_pos : 0 < s := hs.1
    have hsp_ne : s ^ (lam + 1) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    have hgen_pos : 0 < pdGen lam s := pdGen_pos_of_ne_one lam hs_pos hs.2.ne
    have hmul_pos : 0 < lam * (lam + 1) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hfac_ne : s ^ (lam + 1) - s + lam * (1 - s) ≠ 0 := by
      have heq : s ^ (lam + 1) - s + lam * (1 - s) = lam * (lam + 1) * pdGen lam s := by
        rw [pdGen_of_ne h0 h1]
        field_simp [h0, h1']
      rw [heq]
      exact (mul_pos hmul_pos hgen_pos).ne'
    have hpow1 : s ^ (lam + 1) * s ^ (-lam) = s := by
      rw [← Real.rpow_add hs_pos, add_neg_cancel_comm, Real.rpow_one]
    have hpow2 : s ^ (lam + 1) * s ^ (-(lam + 1)) = 1 := by
      rw [← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero]
    have hpow3 : s * s ^ lam = s ^ (lam + 1) := by
      calc s * s ^ lam = s ^ lam * s ^ (1 : ℝ) := by rw [mul_comm, Real.rpow_one]
        _ = s ^ (lam + 1) := (Real.rpow_add hs_pos lam 1).symm
    have hid_num : s ^ (lam + 1) - s = s ^ (lam + 1) * (1 - s ^ (-lam)) := by
      calc s ^ (lam + 1) - s = s ^ (lam + 1) - s ^ (lam + 1) * s ^ (-lam) := by rw [hpow1]
        _ = s ^ (lam + 1) * (1 - s ^ (-lam)) := by ring
    have hid_den : s ^ (lam + 1) - s + lam * (1 - s) =
        s ^ (lam + 1) * (1 - s ^ (-lam) + lam * (1 - s) * s ^ (-(lam + 1))) := by
      calc s ^ (lam + 1) - s + lam * (1 - s)
          = s ^ (lam + 1) - s ^ (lam + 1) * s ^ (-lam) +
              lam * (1 - s) * (s ^ (lam + 1) * s ^ (-(lam + 1))) := by rw [hpow1, hpow2]; ring
        _ = s ^ (lam + 1) * (1 - s ^ (-lam) + lam * (1 - s) * s ^ (-(lam + 1))) := by ring
    have hrem_ne : 1 - s ^ (-lam) + lam * (1 - s) * s ^ (-(lam + 1)) ≠ 0 := by
      intro heq
      rw [heq, mul_zero] at hid_den
      exact hfac_ne hid_den
    rw [pdGenDeriv_of_ne h0 h1, pdGen_of_ne h0 h1]
    have hmain : -(s * ((s ^ lam - 1) / lam) /
        ((s ^ (lam + 1) - s + lam * (1 - s)) / (lam * (lam + 1)))) =
        -(lam + 1) * ((s ^ (lam + 1) - s) / (s ^ (lam + 1) - s + lam * (1 - s))) := by
      have hl : s * (s ^ lam - 1) = s ^ (lam + 1) - s := by
        calc s * (s ^ lam - 1) = s * s ^ lam - s := by ring
          _ = s ^ (lam + 1) - s := by rw [hpow3]
      rw [← mul_div_assoc, hl]
      field_simp [h0, h1', hfac_ne]
    rw [hmain, hid_den, hid_num]
    field_simp [hsp_ne, hrem_ne]

private theorem continuousAt_pdGenSecondDeriv_one (lam : ℝ) :
    ContinuousAt (pdGenSecondDeriv lam) 1 := by
  by_cases h0 : lam = 0
  · subst h0
    have hfun : pdGenSecondDeriv 0 = fun x : ℝ ↦ x⁻¹ := funext pdGenSecondDeriv_zero_param
    rw [hfun]
    exact continuousAt_inv₀ one_ne_zero
  · by_cases h1 : lam = -1
    · subst h1
      have hfun : pdGenSecondDeriv (-1) = fun x : ℝ ↦ x⁻¹ ^ 2 :=
        funext pdGenSecondDeriv_neg_one_param
      rw [hfun]
      exact (continuousAt_inv₀ one_ne_zero).pow 2
    · have hfun : pdGenSecondDeriv lam = fun x : ℝ ↦ x ^ (lam - 1) :=
        funext (pdGenSecondDeriv_of_ne h0 h1)
      rw [hfun]
      exact continuousAt_id.rpow_const (Or.inl one_ne_zero)

private theorem tendsto_pdGenDeriv_sub_div_nhdsGT (lam : ℝ) :
    Tendsto (fun s : ℝ ↦ pdGenDeriv lam (1 - s) / (-s)) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont : ContinuousAt (pdGenSecondDeriv lam) 1 := continuousAt_pdGenSecondDeriv_one lam
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hcont.tendsto ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun s hs_pos hs_lt ↦ ?_⟩
  rw [Set.mem_Ioi] at hs_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_lt
  have hs1 : s < 1 := hs_lt.trans_le (min_le_left _ _)
  have hsδ : s < δ := hs_lt.trans_le (min_le_right _ _)
  have ha_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hab : 1 - s < 1 := sub_lt_self 1 hs_pos
  have hcont_on : ContinuousOn (pdGenDeriv lam) (Set.Icc (1 - s) 1) := fun x hx ↦
    (hasDerivAt_pdGenDeriv lam (ha_pos.trans_le hx.1)).continuousAt.continuousWithinAt
  have hderiv_on : ∀ x ∈ Set.Ioo (1 - s) 1,
      HasDerivAt (pdGenDeriv lam) (pdGenSecondDeriv lam x) x :=
    fun x hx ↦ hasDerivAt_pdGenDeriv lam (ha_pos.trans hx.1)
  obtain ⟨η, hη_mem, hη_eq⟩ :=
    exists_hasDerivAt_eq_slope (pdGenDeriv lam) (pdGenSecondDeriv lam) hab hcont_on hderiv_on
  have hratio : pdGenDeriv lam (1 - s) / (-s) = pdGenSecondDeriv lam η := by
    rw [hη_eq, pdGenDeriv_one, zero_sub, show (1 : ℝ) - (1 - s) = s by ring, neg_div, div_neg]
  rw [hratio]
  have hη_dist : dist η 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hη_mem.2), neg_sub]
    linarith [hη_mem.1]
  simpa only [pdGenSecondDeriv_one] using hδ hη_dist

private theorem tendsto_pdGen_sub_div_sq_nhdsGT (lam : ℝ) :
    Tendsto (fun s : ℝ ↦ pdGen lam (1 - s) / (s ^ 2 / 2)) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_pdGenDeriv_sub_div_nhdsGT lam) ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun s hs_pos hs_lt ↦ ?_⟩
  rw [Set.mem_Ioi] at hs_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_lt
  have hs1 : s < 1 := hs_lt.trans_le (min_le_left _ _)
  have hsδ : s < δ := hs_lt.trans_le (min_le_right _ _)
  have ha_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hab : 1 - s < 1 := sub_lt_self 1 hs_pos
  let g : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 / 2
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (x - 1) x := fun x ↦ by
    have h1 : HasDerivAt g ((2 : ℕ) * (x - 1) ^ (2 - 1) * 1 / 2) x :=
      (((hasDerivAt_id x).sub_const 1).pow 2).div_const 2
    exact h1.congr_deriv (by norm_num)
  have hf_cont : ContinuousOn (pdGen lam) (Set.Icc (1 - s) 1) := fun x hx ↦
    (hasDerivAt_pdGen lam (ha_pos.trans_le hx.1)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ x ∈ Set.Ioo (1 - s) 1, HasDerivAt (pdGen lam) (pdGenDeriv lam x) x :=
    fun x hx ↦ hasDerivAt_pdGen lam (ha_pos.trans hx.1)
  have hg_cont : ContinuousOn g (Set.Icc (1 - s) 1) :=
    fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (pdGen lam) (pdGenDeriv lam) hab hf_cont hf_deriv g (fun x ↦ x - 1) hg_cont
    (fun x _ ↦ hg_deriv x)
  set t : ℝ := 1 - ξ
  have ht_pos : 0 < t := sub_pos.mpr hξ_mem.2
  have ht_lt_s : t < s := by dsimp [t]; linarith [hξ_mem.1]
  have hratio : pdGen lam (1 - s) / (s ^ 2 / 2) = pdGenDeriv lam (1 - t) / (-t) := by
    have hξ_sub : ξ = 1 - t := by dsimp [t]; ring
    have hg1 : g 1 = 0 := by simp [g]
    have hg_sub : g (1 - s) = s ^ 2 / 2 := by simp [g]
    rw [hg1, hg_sub, pdGen_one, zero_sub, zero_sub, hξ_sub] at hξ_eq
    have hs2_ne : s ^ 2 / 2 ≠ 0 := by positivity
    have ht_ne : -t ≠ 0 := neg_ne_zero.mpr ht_pos.ne'
    have hξ1 : 1 - t - 1 = -t := by ring
    rw [hξ1] at hξ_eq
    field_simp [hs2_ne, ht_ne]
    linarith
  rw [hratio]
  refine hδ (Set.mem_Ioi.mpr ht_pos) ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
  exact ht_lt_s.trans hsδ

/-- Charpentier–Segers upper tail exponent limit: for every $\lambda \in \mathbb{R}$,
$-s \phi_\lambda'(1 - s) / \phi_\lambda(1 - s) \to \nu_1 = 2$ as $s \to 0^+$. -/
theorem tendsto_pdNuOne_quotient (lam : ℝ) :
    Tendsto (fun s : ℝ ↦ -(s * pdGenDeriv lam (1 - s) / pdGen lam (1 - s)))
      (𝓝[>] 0) (𝓝 pdNuOne) := by
  have h1 := tendsto_pdGenDeriv_sub_div_nhdsGT lam
  have h2 := tendsto_pdGen_sub_div_sq_nhdsGT lam
  have hquot : Tendsto
      (fun s : ℝ ↦ 2 * ((pdGenDeriv lam (1 - s) / (-s)) / (pdGen lam (1 - s) / (s ^ 2 / 2))))
      (𝓝[>] 0) (𝓝 pdNuOne) := by
    rw [pdNuOne_def]
    simpa only [Pi.div_apply, div_one, mul_one] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (h1.div h2 one_ne_zero)
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hs_ne : s ≠ 0 := hs.1.ne'
  have hgen_ne : pdGen lam (1 - s) ≠ 0 :=
    (pdGen_pos_of_ne_one lam (sub_pos.mpr hs.2) (sub_lt_self 1 hs.1).ne).ne'
  field_simp [hs_ne, hgen_ne]

/-! ### 3. Lower and Upper Tail-Dependence Coefficients -/

private theorem pdPseudoInv_mem_Ioo {lam t : ℝ} (ht : 0 < t)
    (hlt : (t : EReal) < pdGenZero lam) :
    pdPseudoInv lam t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem := pdPseudoInv_mem_Ioc ht.le hlt
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
  have hval := congrArg (pdGen lam) heq
  rw [pdGen_pdPseudoInv ht.le hlt, pdGen_one] at hval
  linarith

private theorem pdPseudoInv_two_mul_pdGen_mem_Ioo {lam u : ℝ} (hlam : lam ≤ -1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    pdPseudoInv lam (2 * pdGen lam u) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h2g : 0 < 2 * pdGen lam u := by linarith [pdGen_pos_of_ne_one lam hu.1 hu.2.ne]
  exact pdPseudoInv_mem_Ioo h2g (by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _)

private theorem pdGen_pdPseudoInv_two_mul_of_le {lam u : ℝ} (hlam : lam ≤ -1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    pdGen lam (pdPseudoInv lam (2 * pdGen lam u)) = 2 * pdGen lam u := by
  have h2g : 0 ≤ 2 * pdGen lam u := by linarith [pdGen_nonneg lam hu.1]
  exact pdGen_pdPseudoInv h2g (by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _)

private theorem pdCopula_lowerTailQuotient_eq {lam u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (pdCopula lam).lowerTailQuotient u = pdPseudoInv lam (2 * pdGen lam u) / u := by
  rw [(pdCopula lam).lowerTailQuotient_of_mem_Ioo hu, pdCopula_apply_of_pos lam hu.1 hu.1,
    two_mul]

/-- Lower tail-dependence coefficient of `pdCopula lam` for all $\lambda \in \mathbb{R}$:
$(C_\lambda(u, u) / u) \to 2^{1 / (\lambda + 1)}$ when $\lambda < -1$, and $0$ when
$\lambda \ge -1$. -/
theorem hasLowerTailDep_pdCopula (lam : ℝ) :
    (pdCopula lam).HasLowerTailDep (pdLowerTailDep lam) := by
  rw [Copula.hasLowerTailDep_iff_nhdsGT]
  rcases lt_trichotomy lam (-1) with hlam | rfl | hlam
  · rw [pdLowerTailDep_of_lt hlam]
    have h0 : lam ≠ 0 := by linarith
    have h1 : lam ≠ -1 := hlam.ne
    have h1' : lam + 1 ≠ 0 := by linarith
    have hrpow_zero : Tendsto (fun u : ℝ ↦ u ^ (-(lam + 1))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rpow_pos_nhdsGT_zero (by linarith)
    have herr_zero : Tendsto
        (fun u : ℝ ↦ (pdPseudoInv lam (2 * pdGen lam u) / u) ^ (lam + 1) - 2)
        (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have hbound : Tendsto (fun u : ℝ ↦ 3 * (|lam| + 1) * u ^ (-(lam + 1)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := 3 * (|lam| + 1))).mul hrpow_zero
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hbound
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      set c : ℝ := pdPseudoInv lam (2 * pdGen lam u)
      have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_two_mul_pdGen_mem_Ioo hlam.le hu
      have hmul_eq : c ^ (lam + 1) - c + lam * (1 - c) =
          2 * (u ^ (lam + 1) - u + lam * (1 - u)) := by
        have hgen_eq : pdGen lam c = 2 * pdGen lam u :=
          pdGen_pdPseudoInv_two_mul_of_le hlam.le hu
        have heq := congrArg (fun z ↦ lam * (lam + 1) * z) hgen_eq
        rw [pdGen_of_ne h0 h1 c, pdGen_of_ne h0 h1 u] at heq
        field_simp [h0, h1'] at heq
        linarith
      have hdiv_pow : (c / u) ^ (lam + 1) = c ^ (lam + 1) / u ^ (lam + 1) :=
        Real.div_rpow hc_mem.1.le hu.1.le _
      have hup_pos : 0 < u ^ (lam + 1) := Real.rpow_pos_of_pos hu.1 _
      have hinv_up : (u ^ (lam + 1))⁻¹ = u ^ (-(lam + 1)) := (Real.rpow_neg hu.1.le _).symm
      have hid : (c / u) ^ (lam + 1) - 2 =
          (2 * (lam * (1 - u) - u) - (lam * (1 - c) - c)) * u ^ (-(lam + 1)) := by
        rw [hdiv_pow, ← hinv_up]
        have hsub : c ^ (lam + 1) - 2 * u ^ (lam + 1) =
            2 * (lam * (1 - u) - u) - (lam * (1 - c) - c) := by linarith
        rw [sub_eq_add_neg, div_eq_mul_inv, show -(2 : ℝ) = -(2 * u ^ (lam + 1)) * (u ^ (lam + 1))⁻¹
          from by field_simp [hup_pos.ne'], ← add_mul, ← sub_eq_add_neg, hsub]
      have hterm_bound : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → |lam * (1 - x) - x| ≤ |lam| + 1 :=
        fun {x} hx ↦ by
          calc |lam * (1 - x) - x|
              ≤ |lam * (1 - x)| + |x| := abs_sub _ _
            _ = |lam| * |1 - x| + |x| := by rw [abs_mul]
            _ ≤ |lam| * 1 + 1 := add_le_add
                (mul_le_mul_of_nonneg_left (by rw [abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1])
                  (abs_nonneg _)) (by rw [abs_of_pos hx.1]; exact hx.2.le)
            _ = |lam| + 1 := by ring
      have hdiff_bound : |2 * (lam * (1 - u) - u) - (lam * (1 - c) - c)| ≤ 3 * (|lam| + 1) := by
        calc |2 * (lam * (1 - u) - u) - (lam * (1 - c) - c)|
            ≤ |2 * (lam * (1 - u) - u)| + |lam * (1 - c) - c| := abs_sub _ _
          _ = 2 * |lam * (1 - u) - u| + |lam * (1 - c) - c| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * (|lam| + 1) + (|lam| + 1) := add_le_add
              (mul_le_mul_of_nonneg_left (hterm_bound hu) two_pos.le) (hterm_bound hc_mem)
          _ = 3 * (|lam| + 1) := by ring
      dsimp only [Function.comp_apply]
      rw [hid, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      exact mul_le_mul_of_nonneg_right hdiff_bound (Real.rpow_nonneg hu.1.le _)
    have hpow_lim : Tendsto (fun u : ℝ ↦ (pdPseudoInv lam (2 * pdGen lam u) / u) ^ (lam + 1))
        (𝓝[>] 0) (𝓝 2) := by
      simpa only [sub_add_cancel, zero_add] using herr_zero.add_const (2 : ℝ)
    have hcont_rpow : ContinuousAt (fun y : ℝ ↦ y ^ (1 / (lam + 1))) 2 :=
      continuousAt_id.rpow_const (Or.inl two_ne_zero)
    refine (hcont_rpow.tendsto.comp hpow_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hc_pos : 0 < pdPseudoInv lam (2 * pdGen lam u) :=
      (pdPseudoInv_two_mul_pdGen_mem_Ioo hlam.le hu).1
    have hq_pos : 0 < pdPseudoInv lam (2 * pdGen lam u) / u := div_pos hc_pos hu.1
    dsimp only [Function.comp_apply]
    rw [pdCopula_lowerTailQuotient_eq hu, ← Real.rpow_mul hq_pos.le, mul_one_div_cancel h1',
      Real.rpow_one]
  · rw [pdLowerTailDep_of_ge le_rfl]
    have hlog_lim : Tendsto (fun u : ℝ ↦ 2 + Real.log u) (𝓝[>] 0) atBot :=
      tendsto_const_nhds.add_atBot Real.tendsto_log_nhdsGT_zero
    have hlog_quot : Tendsto
        (fun u : ℝ ↦ Real.log (pdPseudoInv (-1) (2 * pdGen (-1) u) / u)) (𝓝[>] 0) atBot := by
      refine tendsto_atBot_mono' (𝓝[>] (0 : ℝ)) ?_ hlog_lim
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      set c : ℝ := pdPseudoInv (-1) (2 * pdGen (-1) u)
      have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_two_mul_pdGen_mem_Ioo le_rfl hu
      have hgen_eq : pdGen (-1) c = 2 * pdGen (-1) u :=
        pdGen_pdPseudoInv_two_mul_of_le (lam := -1) le_rfl hu
      rw [pdGen_neg_one_param c, pdGen_neg_one_param u] at hgen_eq
      rw [Real.log_div hc_mem.1.ne' hu.1.ne']
      linarith [hc_mem.2, hu.1]
    refine (Real.tendsto_exp_atBot.comp hlog_quot).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hc_pos : 0 < pdPseudoInv (-1) (2 * pdGen (-1) u) :=
      (pdPseudoInv_two_mul_pdGen_mem_Ioo le_rfl hu).1
    dsimp only [Function.comp_apply]
    rw [pdCopula_lowerTailQuotient_eq hu, Real.exp_log (div_pos hc_pos hu.1)]
  · rw [pdLowerTailDep_of_ge hlam.le]
    have hlt_lim : 1 / (lam + 1) < 2 / (lam + 1) := by
      rw [div_lt_div_iff_of_pos_right (by linarith)]
      norm_num
    have h2lim : Tendsto (fun u : ℝ ↦ 2 * pdGen lam u) (𝓝[>] 0) (𝓝 (2 / (lam + 1))) := by
      simpa only [mul_one_div] using (tendsto_pdGen_nhdsGT_zero_of_lt hlam).const_mul 2
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), 1 / (lam + 1) ≤ 2 * pdGen lam u :=
      (h2lim.eventually (Ioi_mem_nhds hlt_lim)).mono fun _ h ↦ h.le
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev] with u hu hge
    rw [pdCopula_lowerTailQuotient_eq hu, pdPseudoInv_eq_zero_of_ge hlam hge, zero_div]

private theorem tendsto_two_mul_pdGen_sub_nhdsGT (lam : ℝ) :
    Tendsto (fun s : ℝ ↦ 2 * pdGen lam (1 - s)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun s : ℝ ↦ 1 - s) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  have h2 : ContinuousAt (pdGen lam) (1 - (0 : ℝ)) := by
    rw [sub_zero]
    exact (hasDerivAt_pdGen lam zero_lt_one).continuousAt
  have hcont : ContinuousAt (fun s : ℝ ↦ 2 * pdGen lam (1 - s)) 0 := (h2.comp h1).const_mul 2
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa only [sub_zero, pdGen_one, mul_zero] using ht

private theorem eventually_two_mul_pdGen_lt_pdGenZero (lam : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ ((2 * pdGen lam (1 - s) : ℝ) : EReal) < pdGenZero lam := by
  rcases lt_or_ge (-1) lam with hlam | hlam
  · have hpos : (0 : ℝ) < 1 / (lam + 1) := one_div_pos.mpr (by linarith)
    have hev_lt : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * pdGen lam (1 - s) < 1 / (lam + 1) :=
      (tendsto_two_mul_pdGen_sub_nhdsGT lam).eventually (Iio_mem_nhds hpos)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_lt] with s hs hlt
    exact ⟨hs, by rw [pdGenZero_of_lt hlam, EReal.coe_lt_coe_iff]; exact hlt⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact ⟨hs, by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top _⟩

/-- Upper tail-dependence coefficient of `pdCopula lam` for all $\lambda \in \mathbb{R}$:
$(1 - 2u + C_\lambda(u, u)) / (1 - u) \to 2 - \sqrt{2}$ as $u \to 1^-$. -/
theorem hasUpperTailDep_pdCopula (lam : ℝ) :
    (pdCopula lam).HasUpperTailDep pdUpperTailDep := by
  rw [Copula.hasUpperTailDep_iff_nhdsLT]
  let c : ℝ → ℝ := fun s ↦ pdPseudoInv lam (2 * pdGen lam (1 - s))
  let r : ℝ → ℝ := fun s ↦ 1 - c s
  have hev := eventually_two_mul_pdGen_lt_pdGenZero lam
  have hc_pos_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ r s ∈ Set.Ioo (0 : ℝ) 1 ∧
        pdGen lam (1 - r s) = 2 * pdGen lam (1 - s) := by
    filter_upwards [hev] with s ⟨hs, hlt⟩
    have h1s_mem : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩
    have hg_pos : 0 < pdGen lam (1 - s) := pdGen_pos_of_ne_one lam h1s_mem.1 h1s_mem.2.ne
    have h2g_pos : 0 < 2 * pdGen lam (1 - s) := by linarith
    have hc_mem : c s ∈ Set.Ioo (0 : ℝ) 1 := pdPseudoInv_mem_Ioo h2g_pos hlt
    have hr_mem : r s ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hc_mem.2, sub_lt_self 1 hc_mem.1⟩
    have hgen_eq : pdGen lam (1 - r s) = 2 * pdGen lam (1 - s) := by
      have h1r : 1 - r s = c s := by dsimp [r]; ring
      rw [h1r]
      exact pdGen_pdPseudoInv h2g_pos.le hlt
    exact ⟨hs, hr_mem, hgen_eq⟩
  have hr_tendsto : Tendsto r (𝓝[>] 0) (𝓝[>] 0) := by
    have h2g_tendsto : Tendsto (fun s : ℝ ↦ 2 * pdGen lam (1 - s)) (𝓝[>] 0) (𝓝[Set.Ici 0] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_two_mul_pdGen_sub_nhdsGT lam) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
      exact Set.mem_Ici.mpr (by linarith [pdGen_nonneg lam h1s_pos])
    have hc_tendsto : Tendsto c (𝓝[>] 0) (𝓝 1) := by
      have hpi_cont : ContinuousWithinAt (pdPseudoInv lam) (Set.Ici 0) 0 :=
        continuousOn_pdPseudoInv lam 0 (Set.mem_Ici.mpr le_rfl)
      have hpi_tend : Tendsto (pdPseudoInv lam) (𝓝[Set.Ici 0] 0) (𝓝 1) := by
        simpa only [pdPseudoInv_zero_arg] using hpi_cont.tendsto
      exact hpi_tend.comp h2g_tendsto
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hc_tendsto
    · filter_upwards [hc_pos_ev] with s ⟨_, hr_mem, _⟩
      exact hr_mem.1
  let Q : ℝ → ℝ := fun t ↦ pdGen lam (1 - t) / (t ^ 2 / 2)
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 1) := tendsto_pdGen_sub_div_sq_nhdsGT lam
  have hQ_r : Tendsto (fun s ↦ Q (r s)) (𝓝[>] 0) (𝓝 1) := hQ.comp hr_tendsto
  have hsq_tendsto : Tendsto (fun s : ℝ ↦ (r s / s) ^ 2) (𝓝[>] 0) (𝓝 2) := by
    have hlim : Tendsto (fun s : ℝ ↦ 2 * (Q s / Q (r s))) (𝓝[>] 0) (𝓝 2) := by
      simpa only [Pi.div_apply, div_one, mul_one] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (hQ.div hQ_r one_ne_zero)
    refine hlim.congr' ?_
    filter_upwards [hc_pos_ev] with s ⟨hs, hr_mem, hgen_eq⟩
    have hs_ne : s ≠ 0 := hs.1.ne'
    have hr_ne : r s ≠ 0 := hr_mem.1.ne'
    have hg_ne : pdGen lam (1 - s) ≠ 0 :=
      (pdGen_pos_of_ne_one lam (sub_pos.mpr hs.2) (sub_lt_self 1 hs.1).ne).ne'
    dsimp only [Q]
    rw [hgen_eq]
    field_simp [hs_ne, hr_ne, hg_ne]
  have hsqrt_tendsto : Tendsto (fun s : ℝ ↦ r s / s) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto).congr' ?_
    filter_upwards [hc_pos_ev] with s ⟨hs, hr_mem, _⟩
    dsimp only [Function.comp_apply]
    exact Real.sqrt_sq (div_pos hr_mem.1 hs.1).le
  have hsub_tendsto : Tendsto (fun s : ℝ ↦ (pdCopula lam).upperTailQuotient (1 - s))
      (𝓝[>] 0) (𝓝 pdUpperTailDep) := by
    rw [pdUpperTailDep_def]
    refine ((tendsto_const_nhds (x := (2 : ℝ))).sub hsqrt_tendsto).congr' ?_
    filter_upwards [hc_pos_ev] with s ⟨hs, _, _⟩
    have h1s_mem : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩
    rw [(pdCopula lam).upperTailQuotient_of_mem_Ioo h1s_mem,
      pdCopula_apply_of_pos lam h1s_mem.1 h1s_mem.1]
    dsimp only [r, c]
    rw [← two_mul]
    field_simp [hs.1.ne']
    ring
  have ht_sub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun u : ℝ ↦ (1 : ℝ) - u) := by fun_prop
      simpa only [sub_self] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_pos.mpr hu
  simpa only [Function.comp_def, sub_sub_cancel] using hsub_tendsto.comp ht_sub

/-- Tail-dependence characterization of the power-divergence copula family $C_\lambda$ for all
$\lambda \in \mathbb{R}$: lower tail-dependence coefficient `pdLowerTailDep lam` and constant
upper tail-dependence coefficient $2 - \sqrt{2}$. -/
theorem thm_tail_dependence :
    (∀ lam : ℝ, (pdCopula lam).HasLowerTailDep (pdLowerTailDep lam)) ∧
    (∀ lam : ℝ, (pdCopula lam).HasUpperTailDep (2 - Real.sqrt 2)) :=
  ⟨hasLowerTailDep_pdCopula, fun lam ↦ by
    rw [← pdUpperTailDep_def]
    exact hasUpperTailDep_pdCopula lam⟩

/-! ### 4. Non-Inclusion of the Product Copula -/

/-- No power-divergence copula `pdCopula lam` equals the independence (product) copula
`Copula.indep`, since `pdCopula lam` has strictly positive upper tail-dependence coefficient
$2 - \sqrt{2} > 0$ whereas `Copula.indep` has upper tail-dependence coefficient $0$. -/
theorem pdCopula_ne_indep (lam : ℝ) : pdCopula lam ≠ Copula.indep := by
  intro heq
  have hindep : Copula.indep.HasUpperTailDep pdUpperTailDep := by
    rw [← heq]
    exact hasUpperTailDep_pdCopula lam
  have hzero : pdUpperTailDep = 0 := hindep.unique Copula.hasUpperTailDep_indep
  rw [pdUpperTailDep_def] at hzero
  linarith [pdUpperTailDep_pos]

end Papers.arxiv_2510_06177
