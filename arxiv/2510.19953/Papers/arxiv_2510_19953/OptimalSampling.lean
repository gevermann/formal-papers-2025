module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaocong Ma, Heng Huang, "On the Optimal
   Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization", arXiv:2510.19953
   (v1), https://arxiv.org/abs/2510.19953. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19953.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Optimal Perturbation Stepsizes and Sampling Distributions

This module formalizes the optimal choices of perturbation stepsize sequences and discrete
sampling distributions (Section 3.2 and Appendix C.5) of Shaocong Ma and Heng Huang, "On the
Optimal Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization",
`arXiv:2510.19953v1`, verified under standard Lean axioms.

## Main results

* `Papers.arxiv_2510_19953.prop_lower_bound_varrho_ennreal`,
  `Papers.arxiv_2510_19953.prop_lower_bound_varphi_ennreal`,
  `Papers.arxiv_2510_19953.prop_lower_bound_varrho`,
  `Papers.arxiv_2510_19953.prop_lower_bound_varphi`: sharp Cauchy--Schwarz lower bounds and
  necessary and sufficient optimizer characterizations for the variance functionals `varrho` and
  `varphi` in both extended-real (`ℝ≥0∞`) and real (`ℝ`) forms, together with `StrictAnti`
  specializations and automatic summability at the optimal sampling laws.
* `Papers.arxiv_2510_19953.summable_varrho_tailStepsize`,
  `Papers.arxiv_2510_19953.varrho_tailStepsize`,
  `Papers.arxiv_2510_19953.summable_tailStepsize_iff`: parameter-free optimality
  `varrho = μ₁ ^ 2` of the reverse tail stepsize schedule associated with any positive PMF on
  `ℕ+`, and characterization of stepsize summability by finiteness of the first moment.
* `Papers.arxiv_2510_19953.varrho_geometric`,
  `Papers.arxiv_2510_19953.varphi_geometric`: closed-form stepsizes, sums, and exact `varrho`
  and `varphi` values for the geometric sampling scheme.
* `Papers.arxiv_2510_19953.varrho_zipf`,
  `Papers.arxiv_2510_19953.counterexample_example_zipf_varphi`,
  `Papers.arxiv_2510_19953.varphi_zipf_le_repaired`: exact `varrho = μ₁ ^ 2` optimality for the
  Zipf sampling scheme (`s > 1`), explicit `s = 4` counterexample to the un-multiplied upper bound
  on `varphi`, and the repaired `s ^ 2`-scaled upper bound for all `s > 3`.

## Source correspondence

* `tex/main.tex` and `tex/appendix.tex`: `prop_lower_bound_varrho_ennreal`,
  `prop_lower_bound_varrho_ennreal_of_strictAnti`, `prop_lower_bound_varphi_ennreal`,
  `prop_lower_bound_varphi_ennreal_of_strictAnti`, `summable_varrho_of_optimal`,
  `varrho_eq_of_optimal`, `summable_varphi_of_optimal`, `varphi_eq_of_optimal`,
  `prop_lower_bound_varrho`, `prop_lower_bound_varrho_of_strictAnti`,
  `prop_lower_bound_varphi`, `prop_lower_bound_varrho_and_varphi_of_strictAnti`.
* `tex/main.tex` (reverse tail stepsize paragraph): `summable_varrho_tailStepsize`,
  `varrho_tailStepsize`, `varrhoENNReal_tailStepsize`, `summable_tailStepsize_iff`.
* `tex/main.tex`: `geometricStepsize_pos`,
  `geometricStepsize_strictAnti`, `hasSum_geometricStepsize`, `summable_geometricStepsize`,
  `tsum_geometricStepsize`, `geometricStepsize_sub_succ`, `summable_varrho_geometric`,
  `varrho_geometric`, `summable_varphi_geometric`, `varphi_geometric`.
* `tex/main.tex` and `tex/appendix.tex`:
  `zipfStepsize_sub_succ`, `zipfStepsize_pos`, `zipfStepsize_strictAnti`, `summable_varrho_zipf`,
  `varrho_zipf`, `summable_zipfStepsize`, `zipfPMF_real_Ici_le`, `summable_varphi_zipf`,
  `varphi_zipf_le_repaired`, `counterexample_example_zipf_varphi`.

## Formalization Notes

* In `tex/main.tex` and `tex/appendix.tex` of `arXiv:2510.19953v1`, the upper bound
  `varphi ≤ \zeta(s - 2) / ((s - 1)^2 * \zeta(s)) * \mu_1^2` for `s > 3` drops a factor of `s^2`
  when bounding the first term (`n = 1`, where `\int_0^\infty` does not converge and the exact
  remainder `\zeta(s)` replaces `(n - 1)^{1 - s} / (s - 1)`) and uniformly across `n \ge 2` (since
  `(n - 1)^{1 - s} \le (n / 2)^{1 - s}`, whereas `n = 1` contributes `\mu_1^2 * \zeta(s)`). At
  `s = 4` and `\mu_1 = 1`, `varphi` is summable and at least `\zeta(4) \ge 1`, whereas
  `\zeta(2) / (9 * \zeta(4)) \le 2 / 9 < 1` (`counterexample_example_zipf_varphi`). Adding the
  prefactor `s^2` yields the valid upper bound `varphi \le s^2 * \zeta(s - 2) / ((s - 1)^2 *
  \zeta(s)) * \mu_1^2` for all `s > 3` (`varphi_zipf_le_repaired`).
-/

public section

namespace Papers.arxiv_2510_19953

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Lower Bounds and Optimal Sampling Characterizations for `varrho` and `varphi` -/

private theorem pointwise_sq_div_add_mul_eq {w q W : ℝ} (hq : q ≠ 0) :
    w ^ 2 / q + W ^ 2 * q = q * (w / q - W) ^ 2 + 2 * W * w := by
  field_simp
  ring

private theorem tsum_ofReal_sq_div_pmf_eq {w : ℕ+ → ℝ} {W : ℝ}
    (hw_nonneg : ∀ n : ℕ+, 0 ≤ w n) (hW_nonneg : 0 ≤ W) (hw_sum : HasSum w W)
    {p : PMF ℕ+} (hp : IsPositivePMF p) :
    (∑' n : ℕ+, ENNReal.ofReal ((w n) ^ 2 / (p n).toReal)) =
      ENNReal.ofReal (W ^ 2) +
        ∑' n : ℕ+, ENNReal.ofReal ((p n).toReal * (w n / (p n).toReal - W) ^ 2) := by
  have hp_sum : HasSum (fun n : ℕ+ ↦ W ^ 2 * (p n).toReal) (W ^ 2) := by
    simpa [mul_one] using (hasSum_pmf_toReal p).mul_left (W ^ 2)
  have hw2_sum : HasSum (fun n : ℕ+ ↦ 2 * W * w n) (2 * W ^ 2) := by
    have h := hw_sum.mul_left (2 * W)
    rwa [show 2 * W * W = 2 * W ^ 2 by ring] at h
  have htsum_p :
      (∑' n : ℕ+, ENNReal.ofReal (W ^ 2 * (p n).toReal)) = ENNReal.ofReal (W ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (sq_nonneg W) ENNReal.toReal_nonneg) hp_sum.summable,
      hp_sum.tsum_eq]
  have htsum_w :
      (∑' n : ℕ+, ENNReal.ofReal (2 * W * w n)) =
        ENNReal.ofReal (W ^ 2) + ENNReal.ofReal (W ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (by positivity) (hw_nonneg n)) hw2_sum.summable,
      hw2_sum.tsum_eq, show 2 * W ^ 2 = W ^ 2 + W ^ 2 by ring,
      ENNReal.ofReal_add (sq_nonneg W) (sq_nonneg W)]
  have hcomb :
      (∑' n : ℕ+, ENNReal.ofReal ((w n) ^ 2 / (p n).toReal)) + ENNReal.ofReal (W ^ 2) =
        (ENNReal.ofReal (W ^ 2) +
          ∑' n : ℕ+, ENNReal.ofReal ((p n).toReal * (w n / (p n).toReal - W) ^ 2)) +
          ENNReal.ofReal (W ^ 2) := by
    have hpoint :
        (fun n : ℕ+ ↦
          ENNReal.ofReal ((w n) ^ 2 / (p n).toReal) +
            ENNReal.ofReal (W ^ 2 * (p n).toReal)) =
          fun n : ℕ+ ↦
            ENNReal.ofReal ((p n).toReal * (w n / (p n).toReal - W) ^ 2) +
              ENNReal.ofReal (2 * W * w n) := by
      ext n
      have hq : 0 < (p n).toReal := hp.toReal_pos n
      rw [← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) hq.le)
        (mul_nonneg (sq_nonneg _) hq.le),
        pointwise_sq_div_add_mul_eq hq.ne',
        ENNReal.ofReal_add (mul_nonneg hq.le (sq_nonneg _))
          (mul_nonneg (by positivity) (hw_nonneg n))]
    have hsum_eq := congrArg tsum hpoint
    rw [tsum_add (f := fun n : ℕ+ ↦ ENNReal.ofReal ((w n) ^ 2 / (p n).toReal))
      (g := fun n : ℕ+ ↦ ENNReal.ofReal (W ^ 2 * (p n).toReal)),
      tsum_add (f := fun n : ℕ+ ↦ ENNReal.ofReal ((p n).toReal * (w n / (p n).toReal - W) ^ 2))
      (g := fun n : ℕ+ ↦ ENNReal.ofReal (2 * W * w n)),
      htsum_p, htsum_w] at hsum_eq
    rw [hsum_eq]
    ac_rfl
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hcomb

private theorem tsum_ofReal_sq_div_pmf_ge_and_eq_iff {w : ℕ+ → ℝ} {W : ℝ}
    (hw_nonneg : ∀ n : ℕ+, 0 ≤ w n) (hW_pos : 0 < W) (hw_sum : HasSum w W)
    {p : PMF ℕ+} (hp : IsPositivePMF p) :
    ENNReal.ofReal (W ^ 2) ≤ ∑' n : ℕ+, ENNReal.ofReal ((w n) ^ 2 / (p n).toReal) ∧
      ((∑' n : ℕ+, ENNReal.ofReal ((w n) ^ 2 / (p n).toReal)) = ENNReal.ofReal (W ^ 2) ↔
        ∀ n : ℕ+, (p n).toReal = w n / W) := by
  have hid := tsum_ofReal_sq_div_pmf_eq hw_nonneg hW_pos.le hw_sum hp
  refine ⟨hid ▸ le_self_add, ?_⟩
  rw [hid]
  have hzero_iff :
      ENNReal.ofReal (W ^ 2) +
          (∑' n : ℕ+, ENNReal.ofReal ((p n).toReal * (w n / (p n).toReal - W) ^ 2)) =
        ENNReal.ofReal (W ^ 2) ↔
        (∑' n : ℕ+, ENNReal.ofReal ((p n).toReal * (w n / (p n).toReal - W) ^ 2)) = 0 := by
    constructor
    · intro h
      have h' : ENNReal.ofReal (W ^ 2) +
          (∑' n : ℕ+, ENNReal.ofReal ((p n).toReal * (w n / (p n).toReal - W) ^ 2)) =
          ENNReal.ofReal (W ^ 2) + 0 := by rwa [add_zero]
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp h'
    · intro h
      rw [h, add_zero]
  rw [hzero_iff, tsum_eq_zero_iff]
  refine forall_congr' fun n ↦ ?_
  have hq : 0 < (p n).toReal := hp.toReal_pos n
  have hnn : 0 ≤ (p n).toReal * (w n / (p n).toReal - W) ^ 2 :=
    mul_nonneg hq.le (sq_nonneg _)
  rw [ENNReal.ofReal_eq_zero]
  constructor
  · intro hle
    have heq0 : (p n).toReal * (w n / (p n).toReal - W) ^ 2 = 0 := le_antisymm hle hnn
    have hsub : w n / (p n).toReal - W = 0 := by
      rcases mul_eq_zero.mp heq0 with hq0 | hsq0
      · exact absurd hq0 hq.ne'
      · exact sq_eq_zero_iff.mp hsq0
    have hdiv : w n / (p n).toReal = W := sub_eq_zero.mp hsub
    have hw_eq : w n = W * (p n).toReal := (div_eq_iff hq.ne').mp hdiv
    rw [hw_eq, mul_div_cancel_left₀ _ hW_pos.ne']
  · intro hp_eq
    have hw_eq : w n = W * (p n).toReal := by
      rw [hp_eq]
      exact (mul_div_cancel₀ (w n) hW_pos.ne').symm
    have hdiv : w n / (p n).toReal = W := by
      rw [hw_eq, mul_div_cancel_right₀ _ hq.ne']
    rw [hdiv, sub_self, sq, mul_zero, mul_zero]

private theorem hasSum_sq_div_pmf_of_eq {w : ℕ+ → ℝ} {W : ℝ} (hW : W ≠ 0)
    (hw_sum : HasSum w W) {p : PMF ℕ+} (hopt : ∀ n : ℕ+, (p n).toReal = w n / W) :
    HasSum (fun n : ℕ+ ↦ (w n) ^ 2 / (p n).toReal) (W ^ 2) := by
  have hterm : (fun n : ℕ+ ↦ (w n) ^ 2 / (p n).toReal) = fun n : ℕ+ ↦ W * w n := by
    ext n
    rw [hopt n]
    rcases eq_or_ne (w n) 0 with hw0 | hw0
    · rw [hw0, zero_pow two_ne_zero, zero_div, mul_zero]
    · field_simp
  rw [hterm, sq]
  exact hw_sum.mul_left W

private theorem hasSum_sub_succ_of_isStepsizeSeq {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ)
    (hanti : Antitone μ) : HasSum (fun n : ℕ+ ↦ μ n - μ (n + 1)) (μ 1) := by
  let g : ℕ → ℝ := fun k ↦ μ (Nat.succPNat k) - μ (Nat.succPNat (k + 1))
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    have hle : Nat.succPNat k ≤ Nat.succPNat (k + 1) := Nat.succPNat_mono (Nat.le_succ k)
    exact sub_nonneg.mpr (hanti hle)
  have hrange : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k = μ 1 - μ (Nat.succPNat N) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h0 : Nat.succPNat 0 = 1 := rfl
      rw [h0, sub_self]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [g]
      ring
  have htendsto_succ : Tendsto Nat.succPNat atTop atTop := by
    have heq : (Nat.succPNat : ℕ → ℕ+) = OrderIso.pnatIsoNat.symm := by
      ext k
      exact (congrFun OrderIso.pnatIsoNat_symm_apply k).symm
    rw [heq]
    exact OrderIso.pnatIsoNat.symm.tendsto_atTop
  have htendsto_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k) atTop (𝓝 (μ 1)) := by
    simp_rw [hrange]
    simpa [sub_zero] using tendsto_const_nhds.sub (hμ.tendsto_zero.comp htendsto_succ)
  have hg_sum : HasSum g (μ 1) := hasSum_iff_tendsto_nat_of_nonneg hg_nonneg _ |>.mpr htendsto_sum
  have hcomp : (fun n : ℕ+ ↦ μ n - μ (n + 1)) = g ∘ OrderIso.pnatIsoNat := by
    ext n
    have hn : Nat.succPNat (OrderIso.pnatIsoNat n) = n := by
      rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
    have hn1 : Nat.succPNat (OrderIso.pnatIsoNat n + 1) = n + 1 := by
      have hstep : Nat.succPNat (OrderIso.pnatIsoNat n + 1) =
          Nat.succPNat (OrderIso.pnatIsoNat n) + 1 := Subtype.ext rfl
      rw [hstep, hn]
    dsimp only [Function.comp_apply, g]
    rw [hn, hn1]
  rw [hcomp]
  exact OrderIso.pnatIsoNat.toEquiv.hasSum_iff.mpr hg_sum

private theorem sq_apply_one_lt_sq_tsum {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hsum : Summable μ) : (μ 1) ^ 2 < (∑' n : ℕ+, μ n) ^ 2 := by
  have h12 : ({1, 2} : Finset ℕ+).sum μ ≤ ∑' n : ℕ+, μ n :=
    hsum.sum_le_tsum ({1, 2} : Finset ℕ+) fun n _ ↦ (hpos n).le
  have hne : (1 : ℕ+) ≠ 2 := by decide
  rw [Finset.sum_pair hne] at h12
  have hlt : μ 1 < ∑' n : ℕ+, μ n := by linarith [hpos 2]
  exact pow_lt_pow_left₀ hlt (hpos 1).le two_ne_zero

/-- Extended-real Cauchy--Schwarz lower bound `ENNReal.ofReal ((μ 1) ^ 2) ≤ varrhoENNReal μ p`
and exact equality characterization for any positive, antitone, summable stepsize sequence and
positive PMF on `ℕ+`. -/
theorem prop_lower_bound_varrho_ennreal {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hanti : Antitone μ) (hsum : Summable μ) {p : PMF ℕ+} (hp : IsPositivePMF p) :
    ENNReal.ofReal ((μ 1) ^ 2) ≤ varrhoENNReal μ p ∧
      (varrhoENNReal μ p = ENNReal.ofReal ((μ 1) ^ 2) ↔
        ∀ n : ℕ+, (p n).toReal = (μ n - μ (n + 1)) / μ 1) := by
  have hμ := isStepsizeSeq_of_summable hpos hsum
  have hw_sum := hasSum_sub_succ_of_isStepsizeSeq hμ hanti
  have hw_nonneg : ∀ n : ℕ+, 0 ≤ μ n - μ (n + 1) :=
    fun n ↦ sub_nonneg.mpr (hanti (le_of_lt (PNat.lt_add_right n 1)))
  have hcs := tsum_ofReal_sq_div_pmf_ge_and_eq_iff hw_nonneg (hpos 1) hw_sum hp
  have hswap : varrhoENNReal μ p =
      ∑' n : ℕ+, ENNReal.ofReal ((μ n - μ (n + 1)) ^ 2 / (p n).toReal) := by
    rw [varrhoENNReal_def]
    refine tsum_congr fun n ↦ ?_
    rw [sub_sq_comm]
  rwa [← hswap] at hcs

/-- Strict-antitone specialization of `prop_lower_bound_varrho_ennreal`. -/
theorem prop_lower_bound_varrho_ennreal_of_strictAnti {μ : ℕ+ → ℝ}
    (hpos : ∀ n : ℕ+, 0 < μ n) (hstrict : StrictAnti μ) (hsum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) :
    ENNReal.ofReal ((μ 1) ^ 2) ≤ varrhoENNReal μ p ∧
      (varrhoENNReal μ p = ENNReal.ofReal ((μ 1) ^ 2) ↔
        ∀ n : ℕ+, (p n).toReal = (μ n - μ (n + 1)) / μ 1) :=
  prop_lower_bound_varrho_ennreal hpos hstrict.antitone hsum hp

/-- Extended-real Cauchy--Schwarz lower bound `(∑' n, μ n) ^ 2 ≤ varphiENNReal μ p`, strict gap
`(μ 1) ^ 2 < (∑' n, μ n) ^ 2`, and exact equality characterization for any positive summable
stepsize sequence and positive PMF on `ℕ+`. -/
theorem prop_lower_bound_varphi_ennreal {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hsum : Summable μ) {p : PMF ℕ+} (hp : IsPositivePMF p) :
    ENNReal.ofReal ((μ 1) ^ 2) < ENNReal.ofReal ((∑' n : ℕ+, μ n) ^ 2) ∧
      ENNReal.ofReal ((∑' n : ℕ+, μ n) ^ 2) ≤ varphiENNReal μ p ∧
      (varphiENNReal μ p = ENNReal.ofReal ((∑' n : ℕ+, μ n) ^ 2) ↔
        ∀ n : ℕ+, (p n).toReal = μ n / (∑' k : ℕ+, μ k)) := by
  have hlt := sq_apply_one_lt_sq_tsum hpos hsum
  have hS_pos : 0 < ∑' n : ℕ+, μ n := by
    have h1 : μ 1 ≤ ∑' n : ℕ+, μ n :=
      by simpa using hsum.sum_le_tsum ({1} : Finset ℕ+) fun n _ ↦ (hpos n).le
    exact lt_of_lt_of_le (hpos 1) h1
  have hcs := tsum_ofReal_sq_div_pmf_ge_and_eq_iff (fun n ↦ (hpos n).le) hS_pos hsum.hasSum hp
  rw [← varphiENNReal_def] at hcs
  exact ⟨ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hS_pos) |>.mpr hlt, hcs.1, hcs.2⟩

/-- Strict-antitone specialization of `prop_lower_bound_varphi_ennreal`. -/
theorem prop_lower_bound_varphi_ennreal_of_strictAnti {μ : ℕ+ → ℝ}
    (hpos : ∀ n : ℕ+, 0 < μ n) (_hstrict : StrictAnti μ) (hsum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) :
    ENNReal.ofReal ((μ 1) ^ 2) < ENNReal.ofReal ((∑' n : ℕ+, μ n) ^ 2) ∧
      ENNReal.ofReal ((∑' n : ℕ+, μ n) ^ 2) ≤ varphiENNReal μ p ∧
      (varphiENNReal μ p = ENNReal.ofReal ((∑' n : ℕ+, μ n) ^ 2) ↔
        ∀ n : ℕ+, (p n).toReal = μ n / (∑' k : ℕ+, μ k)) :=
  prop_lower_bound_varphi_ennreal hpos hsum hp

/-- Automatic summability of the `varrho` series at the optimal difference sampling law
`(p n).toReal = (μ n - μ (n + 1)) / μ 1`. -/
theorem summable_varrho_of_optimal {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hanti : Antitone μ) (hsum : Summable μ) {p : PMF ℕ+}
    (hopt : ∀ n : ℕ+, (p n).toReal = (μ n - μ (n + 1)) / μ 1) :
    Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal) := by
  have hw_sum := hasSum_sub_succ_of_isStepsizeSeq (isStepsizeSeq_of_summable hpos hsum) hanti
  have h := (hasSum_sq_div_pmf_of_eq (hpos 1).ne' hw_sum hopt).summable
  refine h.congr fun n ↦ ?_
  rw [sub_sq_comm]

/-- Evaluation `varrho μ p = (μ 1) ^ 2` at the optimal difference sampling law
`(p n).toReal = (μ n - μ (n + 1)) / μ 1`. -/
theorem varrho_eq_of_optimal {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hanti : Antitone μ) (hsum : Summable μ) {p : PMF ℕ+}
    (hopt : ∀ n : ℕ+, (p n).toReal = (μ n - μ (n + 1)) / μ 1) :
    varrho μ p = (μ 1) ^ 2 := by
  have hw_sum := hasSum_sub_succ_of_isStepsizeSeq (isStepsizeSeq_of_summable hpos hsum) hanti
  have h := hasSum_sq_div_pmf_of_eq (hpos 1).ne' hw_sum hopt
  rw [varrho_def]
  have hswap : (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal) =
      fun n : ℕ+ ↦ (μ n - μ (n + 1)) ^ 2 / (p n).toReal := by
    ext n
    rw [sub_sq_comm]
  rw [hswap]
  exact h.tsum_eq

/-- Automatic summability of the `varphi` series at the proportional sampling law
`(p n).toReal = μ n / ∑' k, μ k`. -/
theorem summable_varphi_of_optimal {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hsum : Summable μ) {p : PMF ℕ+}
    (hopt : ∀ n : ℕ+, (p n).toReal = μ n / (∑' k : ℕ+, μ k)) :
    Summable (fun n : ℕ+ ↦ (μ n) ^ 2 / (p n).toReal) := by
  have hS_pos : 0 < ∑' n : ℕ+, μ n :=
    lt_of_lt_of_le (hpos 1)
      (by simpa using hsum.sum_le_tsum ({1} : Finset ℕ+) fun n _ ↦ (hpos n).le)
  exact (hasSum_sq_div_pmf_of_eq hS_pos.ne' hsum.hasSum hopt).summable

/-- Evaluation `varphi μ p = (∑' n, μ n) ^ 2` at the proportional sampling law
`(p n).toReal = μ n / ∑' k, μ k`. -/
theorem varphi_eq_of_optimal {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hsum : Summable μ) {p : PMF ℕ+}
    (hopt : ∀ n : ℕ+, (p n).toReal = μ n / (∑' k : ℕ+, μ k)) :
    varphi μ p = (∑' n : ℕ+, μ n) ^ 2 := by
  have hS_pos : 0 < ∑' n : ℕ+, μ n :=
    lt_of_lt_of_le (hpos 1)
      (by simpa using hsum.sum_le_tsum ({1} : Finset ℕ+) fun n _ ↦ (hpos n).le)
  rw [varphi_def]
  exact (hasSum_sq_div_pmf_of_eq hS_pos.ne' hsum.hasSum hopt).tsum_eq

/-- Real-valued Cauchy--Schwarz lower bound `(μ 1) ^ 2 ≤ varrho μ p` and necessary and sufficient
optimizer characterization under summability of the `varrho` series. -/
theorem prop_lower_bound_varrho {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hanti : Antitone μ) (hsum : Summable μ) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal)) :
    (μ 1) ^ 2 ≤ varrho μ p ∧
      (varrho μ p = (μ 1) ^ 2 ↔ ∀ n : ℕ+, (p n).toReal = (μ n - μ (n + 1)) / μ 1) := by
  have henn := prop_lower_bound_varrho_ennreal hpos hanti hsum hp
  rw [varrhoENNReal_eq_ofReal hvarrho] at henn
  have hle : (μ 1) ^ 2 ≤ varrho μ p :=
    (ENNReal.ofReal_le_ofReal_iff (varrho_nonneg μ p)).mp henn.1
  have heq : varrho μ p = (μ 1) ^ 2 ↔
      ENNReal.ofReal (varrho μ p) = ENNReal.ofReal ((μ 1) ^ 2) :=
    (ENNReal.ofReal_eq_ofReal_iff (varrho_nonneg μ p) (sq_nonneg (μ 1))).symm
  exact ⟨hle, heq.trans henn.2⟩

/-- Strict-antitone specialization of `prop_lower_bound_varrho`. -/
theorem prop_lower_bound_varrho_of_strictAnti {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hstrict : StrictAnti μ) (hsum : Summable μ) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal)) :
    (μ 1) ^ 2 ≤ varrho μ p ∧
      (varrho μ p = (μ 1) ^ 2 ↔ ∀ n : ℕ+, (p n).toReal = (μ n - μ (n + 1)) / μ 1) :=
  prop_lower_bound_varrho hpos hstrict.antitone hsum hp hvarrho

/-- Real-valued Cauchy--Schwarz lower bound `(∑' n, μ n) ^ 2 ≤ varphi μ p`, strict inequality
`(μ 1) ^ 2 < (∑' n, μ n) ^ 2`, and necessary and sufficient optimizer characterization under
summability of the `varphi` series. -/
theorem prop_lower_bound_varphi {μ : ℕ+ → ℝ} (hpos : ∀ n : ℕ+, 0 < μ n)
    (hsum : Summable μ) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarphi : Summable (fun n : ℕ+ ↦ (μ n) ^ 2 / (p n).toReal)) :
    (μ 1) ^ 2 < (∑' n : ℕ+, μ n) ^ 2 ∧
      (∑' n : ℕ+, μ n) ^ 2 ≤ varphi μ p ∧
      (varphi μ p = (∑' n : ℕ+, μ n) ^ 2 ↔
        ∀ n : ℕ+, (p n).toReal = μ n / (∑' k : ℕ+, μ k)) := by
  have henn := prop_lower_bound_varphi_ennreal hpos hsum hp
  rw [varphiENNReal_eq_ofReal hvarphi] at henn
  have hlt := sq_apply_one_lt_sq_tsum hpos hsum
  have hle : (∑' n : ℕ+, μ n) ^ 2 ≤ varphi μ p :=
    (ENNReal.ofReal_le_ofReal_iff (varphi_nonneg μ p)).mp henn.2.1
  have heq : varphi μ p = (∑' n : ℕ+, μ n) ^ 2 ↔
      ENNReal.ofReal (varphi μ p) = ENNReal.ofReal ((∑' n : ℕ+, μ n) ^ 2) :=
    (ENNReal.ofReal_eq_ofReal_iff (varphi_nonneg μ p) (sq_nonneg _)).symm
  exact ⟨hlt, hle, heq.trans henn.2.2⟩

/-- Combined strict-antitone lower-bound and optimality characterization for both `varrho` and
`varphi`. -/
theorem prop_lower_bound_varrho_and_varphi_of_strictAnti {μ : ℕ+ → ℝ}
    (hpos : ∀ n : ℕ+, 0 < μ n) (hstrict : StrictAnti μ) (hsum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (hvarphi : Summable (fun n : ℕ+ ↦ (μ n) ^ 2 / (p n).toReal)) :
    ((μ 1) ^ 2 ≤ varrho μ p ∧
      (varrho μ p = (μ 1) ^ 2 ↔ ∀ n : ℕ+, (p n).toReal = (μ n - μ (n + 1)) / μ 1)) ∧
    ((μ 1) ^ 2 < (∑' n : ℕ+, μ n) ^ 2 ∧
      (∑' n : ℕ+, μ n) ^ 2 ≤ varphi μ p ∧
      (varphi μ p = (∑' n : ℕ+, μ n) ^ 2 ↔
        ∀ n : ℕ+, (p n).toReal = μ n / (∑' k : ℕ+, μ k))) :=
  ⟨prop_lower_bound_varrho_of_strictAnti hpos hstrict hsum hp hvarrho,
    prop_lower_bound_varphi hpos hsum hp hvarphi⟩

/-! ### 2. Reverse Tail Stepsize Optimality and First-Moment Summability -/

private theorem hasSum_varrho_tailStepsize (μ₁ : ℝ) {p : PMF ℕ+} (hp : IsPositivePMF p) :
    HasSum (fun n : ℕ+ ↦
      (tailStepsize μ₁ p (n + 1) - tailStepsize μ₁ p n) ^ 2 / (p n).toReal) (μ₁ ^ 2) := by
  have hterm : (fun n : ℕ+ ↦
      (tailStepsize μ₁ p (n + 1) - tailStepsize μ₁ p n) ^ 2 / (p n).toReal) =
      fun n : ℕ+ ↦ μ₁ ^ 2 * (p n).toReal := by
    ext n
    have hsub := tailStepsize_sub_succ μ₁ p n
    have hq : (p n).toReal ≠ 0 := hp.toReal_ne_zero n
    rw [sub_sq_comm, hsub]
    field_simp
  rw [hterm]
  simpa [mul_one] using (hasSum_pmf_toReal p).mul_left (μ₁ ^ 2)

/-- Summability of the `varrho` series for the reverse tail stepsize schedule `tailStepsize μ₁ p`
under any positive PMF `p` on `ℕ+`. -/
theorem summable_varrho_tailStepsize (μ₁ : ℝ) {p : PMF ℕ+} (hp : IsPositivePMF p) :
    Summable (fun n : ℕ+ ↦
      (tailStepsize μ₁ p (n + 1) - tailStepsize μ₁ p n) ^ 2 / (p n).toReal) :=
  (hasSum_varrho_tailStepsize μ₁ hp).summable

/-- Exact parameter-free optimality `varrho (tailStepsize μ₁ p) p = μ₁ ^ 2` of the reverse tail
stepsize schedule associated with any positive PMF `p` on `ℕ+`. -/
theorem varrho_tailStepsize (μ₁ : ℝ) {p : PMF ℕ+} (hp : IsPositivePMF p) :
    varrho (tailStepsize μ₁ p) p = μ₁ ^ 2 := by
  rw [varrho_def]
  exact (hasSum_varrho_tailStepsize μ₁ hp).tsum_eq

/-- Extended-real optimality `varrhoENNReal (tailStepsize μ₁ p) p = ENNReal.ofReal (μ₁ ^ 2)` of the
reverse tail stepsize schedule associated with any positive PMF `p` on `ℕ+`. -/
theorem varrhoENNReal_tailStepsize (μ₁ : ℝ) {p : PMF ℕ+} (hp : IsPositivePMF p) :
    varrhoENNReal (tailStepsize μ₁ p) p = ENNReal.ofReal (μ₁ ^ 2) := by
  rw [varrhoENNReal_eq_ofReal (summable_varrho_tailStepsize μ₁ hp), varrho_tailStepsize μ₁ hp]

private theorem tsum_pnat_toMeasure_Ici_eq (p : PMF ℕ+) :
    (∑' n : ℕ+, p.toMeasure (Set.Ici n)) = ∑' k : ℕ+, (k : ℝ≥0∞) * p k := by
  have hmeas : ∀ n : ℕ+, p.toMeasure (Set.Ici n) = ∑' k : ℕ+, (Set.Ici n).indicator p k :=
    fun n ↦ p.toMeasure_apply (MeasurableSet.of_discrete)
  simp_rw [hmeas]
  rw [tsum_comm]
  refine tsum_congr fun k ↦ ?_
  let S : Finset ℕ+ := (Finset.range (k : ℕ)).image Nat.succPNat
  have hmem : ∀ n : ℕ+, n ∈ S ↔ n ≤ k := by
    intro n
    simp only [S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact hm
    · intro hle
      refine ⟨(n : ℕ) - 1, ?_, ?_⟩
      · have hn : 0 < (n : ℕ) := n.pos
        have hk : (n : ℕ) ≤ (k : ℕ) := hle
        omega
      · apply Subtype.ext
        change ((n : ℕ) - 1) + 1 = (n : ℕ)
        have hn : 0 < (n : ℕ) := n.pos
        omega
  have hsupp : ∀ n : ℕ+, n ∉ S → (Set.Ici n).indicator p k = 0 := by
    intro n hn
    have hnot : k ∉ Set.Ici n := by
      rw [Set.mem_Ici]
      exact fun hle ↦ hn ((hmem n).mpr hle)
    exact Set.indicator_of_notMem hnot p
  rw [tsum_eq_sum hsupp]
  have hconst : ∀ n ∈ S, (Set.Ici n).indicator p k = p k := by
    intro n hn
    exact Set.indicator_of_mem (Set.mem_Ici.mpr ((hmem n).mp hn)) p
  rw [Finset.sum_congr rfl hconst, Finset.sum_const]
  have hcard : S.card = (k : ℕ) := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ Nat.succPNat_injective, Finset.card_range]
  rw [hcard, nsmul_eq_mul]

private theorem summable_nonneg_iff_tsum_ofReal_ne_top {g : ℕ+ → ℝ} (hg : ∀ n : ℕ+, 0 ≤ g n) :
    Summable g ↔ (∑' n : ℕ+, ENNReal.ofReal (g n)) ≠ ⊤ := by
  let gnn : ℕ+ → ℝ≥0 := fun n ↦ Real.toNNReal (g n)
  have hcoe : g = fun n : ℕ+ ↦ (gnn n : ℝ) := by
    ext n
    exact (Real.coe_toNNReal (g n) (hg n)).symm
  have hofReal : (fun n : ℕ+ ↦ ENNReal.ofReal (g n)) = fun n : ℕ+ ↦ (gnn n : ℝ≥0∞) := by
    ext n
    rfl
  rw [hofReal, ENNReal.tsum_coe_ne_top_iff_summable, hcoe, NNReal.summable_coe]

/-- First-moment characterization of summability of the reverse tail stepsize schedule:
`tailStepsize μ₁ p` is summable (`0 < μ₁`) if and only if `∑' n, n * p_n < ∞`. -/
theorem summable_tailStepsize_iff {μ₁ : ℝ} (hμ₁ : 0 < μ₁) (p : PMF ℕ+) :
    Summable (tailStepsize μ₁ p) ↔ Summable (fun n : ℕ+ ↦ (n : ℝ) * (p n).toReal) := by
  have hmul_iff : Summable (tailStepsize μ₁ p) ↔
      Summable (fun n : ℕ+ ↦ (p.toMeasure).real (Set.Ici n)) := by
    rw [tailStepsize_def]
    exact ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ hμ₁.ne'] using h.mul_left μ₁⁻¹,
      fun h ↦ h.mul_left μ₁⟩
  rw [hmul_iff,
    summable_nonneg_iff_tsum_ofReal_ne_top (fun _ ↦ measureReal_nonneg),
    summable_nonneg_iff_tsum_ofReal_ne_top
      (fun n ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)]
  have hleft : (fun n : ℕ+ ↦ ENNReal.ofReal ((p.toMeasure).real (Set.Ici n))) =
      fun n : ℕ+ ↦ p.toMeasure (Set.Ici n) := by
    ext n
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top p.toMeasure _)]
  have hright : (fun n : ℕ+ ↦ ENNReal.ofReal ((n : ℝ) * (p n).toReal)) =
      fun n : ℕ+ ↦ (n : ℝ≥0∞) * p n := by
    ext n
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (p.apply_ne_top n)]
  rw [hleft, hright, tsum_pnat_toMeasure_Ici_eq]

/-! ### 3. Geometric Sampling Schedule -/

/-- Strict positivity of the geometric perturbation stepsize `geometricStepsize μ₁ c n`. -/
theorem geometricStepsize_pos {μ₁ c : ℝ} (hμ₁ : 0 < μ₁) (hc0 : 0 < c) (n : ℕ+) :
    0 < geometricStepsize μ₁ c n := by
  rw [geometricStepsize_apply]
  exact mul_pos hμ₁ (pow_pos hc0 _)

/-- Strict decrease of `geometricStepsize μ₁ c` for `0 < μ₁` and `c ∈ (0, 1)`. -/
theorem geometricStepsize_strictAnti {μ₁ c : ℝ} (hμ₁ : 0 < μ₁) (hc0 : 0 < c) (hc1 : c < 1) :
    StrictAnti (geometricStepsize μ₁ c) := by
  have heq : geometricStepsize μ₁ c = tailStepsize μ₁ (geometricPMF c hc0 hc1) :=
    funext fun n ↦ (tailStepsize_geometricPMF μ₁ hc0 hc1 n).symm
  rw [heq]
  exact tailStepsize_strictAnti hμ₁ (isPositivePMF_geometricPMF c hc0 hc1)

/-- Exact series evaluation `HasSum (geometricStepsize μ₁ c) (μ₁ / (1 - c))` for `c ∈ (0, 1)`. -/
theorem hasSum_geometricStepsize (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasSum (geometricStepsize μ₁ c) (μ₁ / (1 - c)) := by
  have hnat : HasSum (fun k : ℕ ↦ μ₁ * c ^ k) (μ₁ / (1 - c)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hc0.le hc1).mul_left μ₁
  have hcomp : geometricStepsize μ₁ c = (fun k : ℕ ↦ μ₁ * c ^ k) ∘ OrderIso.pnatIsoNat := by
    ext n
    rw [geometricStepsize_apply, Function.comp_apply]
    have hsymm : Nat.succPNat (OrderIso.pnatIsoNat n) = n := by
      rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
    have hval : (OrderIso.pnatIsoNat n : ℕ) + 1 = (n : ℕ) := congrArg Subtype.val hsymm
    have hk : (OrderIso.pnatIsoNat n : ℕ) = (n : ℕ) - 1 := by omega
    rw [hk]
  rw [hcomp]
  exact OrderIso.pnatIsoNat.toEquiv.hasSum_iff.mpr hnat

/-- Summability of `geometricStepsize μ₁ c` for `c ∈ (0, 1)`. -/
theorem summable_geometricStepsize (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable (geometricStepsize μ₁ c) :=
  (hasSum_geometricStepsize μ₁ hc0 hc1).summable

/-- Closed-form sum `∑' n, geometricStepsize μ₁ c n = μ₁ / (1 - c)` for `c ∈ (0, 1)`. -/
theorem tsum_geometricStepsize (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∑' n : ℕ+, geometricStepsize μ₁ c n = μ₁ / (1 - c) :=
  (hasSum_geometricStepsize μ₁ hc0 hc1).tsum_eq

/-- One-step difference recursion
`geometricStepsize μ₁ c n - geometricStepsize μ₁ c (n + 1) =
  μ₁ * (geometricPMF c hc0 hc1 n).toReal`. -/
theorem geometricStepsize_sub_succ (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ+) :
    geometricStepsize μ₁ c n - geometricStepsize μ₁ c (n + 1) =
      μ₁ * (geometricPMF c hc0 hc1 n).toReal := by
  rw [← tailStepsize_geometricPMF μ₁ hc0 hc1 n, ← tailStepsize_geometricPMF μ₁ hc0 hc1 (n + 1)]
  exact tailStepsize_sub_succ μ₁ (geometricPMF c hc0 hc1) n

/-- Summability of the `varrho` series for the geometric schedule and PMF. -/
theorem summable_varrho_geometric (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable (fun n : ℕ+ ↦
      (geometricStepsize μ₁ c (n + 1) - geometricStepsize μ₁ c n) ^ 2 /
        (geometricPMF c hc0 hc1 n).toReal) := by
  have heq : geometricStepsize μ₁ c = tailStepsize μ₁ (geometricPMF c hc0 hc1) :=
    funext fun n ↦ (tailStepsize_geometricPMF μ₁ hc0 hc1 n).symm
  rw [heq]
  exact summable_varrho_tailStepsize μ₁ (isPositivePMF_geometricPMF c hc0 hc1)

/-- Exact optimality `varrho (geometricStepsize μ₁ c) (geometricPMF c hc0 hc1) = μ₁ ^ 2`. -/
theorem varrho_geometric (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    varrho (geometricStepsize μ₁ c) (geometricPMF c hc0 hc1) = μ₁ ^ 2 := by
  have heq : geometricStepsize μ₁ c = tailStepsize μ₁ (geometricPMF c hc0 hc1) :=
    funext fun n ↦ (tailStepsize_geometricPMF μ₁ hc0 hc1 n).symm
  rw [heq]
  exact varrho_tailStepsize μ₁ (isPositivePMF_geometricPMF c hc0 hc1)

private theorem hasSum_varphi_geometric (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasSum (fun n : ℕ+ ↦
      (geometricStepsize μ₁ c n) ^ 2 / (geometricPMF c hc0 hc1 n).toReal)
      (μ₁ ^ 2 / (1 - c) ^ 2) := by
  have h1c : 1 - c ≠ 0 := by linarith
  have hterm : (fun n : ℕ+ ↦
      (geometricStepsize μ₁ c n) ^ 2 / (geometricPMF c hc0 hc1 n).toReal) =
      geometricStepsize (μ₁ ^ 2 / (1 - c)) c := by
    ext n
    rw [geometricStepsize_apply, geometricPMF_toReal_apply, geometricStepsize_apply]
    have hpow : c ^ ((n : ℕ) - 1) ≠ 0 := (pow_pos hc0 _).ne'
    field_simp
  rw [hterm, show μ₁ ^ 2 / (1 - c) ^ 2 = (μ₁ ^ 2 / (1 - c)) / (1 - c) by field_simp]
  exact hasSum_geometricStepsize (μ₁ ^ 2 / (1 - c)) hc0 hc1

/-- Summability of the `varphi` series for the geometric schedule and PMF. -/
theorem summable_varphi_geometric (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable (fun n : ℕ+ ↦
      (geometricStepsize μ₁ c n) ^ 2 / (geometricPMF c hc0 hc1 n).toReal) :=
  (hasSum_varphi_geometric μ₁ hc0 hc1).summable

/-- Closed-form value
`varphi (geometricStepsize μ₁ c) (geometricPMF c hc0 hc1) = μ₁ ^ 2 / (1 - c) ^ 2`. -/
theorem varphi_geometric (μ₁ : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    varphi (geometricStepsize μ₁ c) (geometricPMF c hc0 hc1) = μ₁ ^ 2 / (1 - c) ^ 2 := by
  rw [varphi_def]
  exact (hasSum_varphi_geometric μ₁ hc0 hc1).tsum_eq

/-! ### 4. Zipf Sampling Schedule: Counterexample and Sharp `s ^ 2` Repair -/

/-- One-step difference recursion
`zipfStepsize μ₁ s hs n - zipfStepsize μ₁ s hs (n + 1) = μ₁ * (zipfPMF s hs n).toReal`. -/
theorem zipfStepsize_sub_succ (μ₁ : ℝ) {s : ℝ} (hs : 1 < s) (n : ℕ+) :
    zipfStepsize μ₁ s hs n - zipfStepsize μ₁ s hs (n + 1) = μ₁ * (zipfPMF s hs n).toReal := by
  rw [zipfStepsize_apply, zipfStepsize_apply]
  exact tailStepsize_sub_succ μ₁ (zipfPMF s hs) n

/-- Strict positivity of the Zipf perturbation stepsize `zipfStepsize μ₁ s hs n`. -/
theorem zipfStepsize_pos {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {s : ℝ} (hs : 1 < s) (n : ℕ+) :
    0 < zipfStepsize μ₁ s hs n := by
  rw [zipfStepsize_apply]
  exact tailStepsize_pos hμ₁ (isPositivePMF_zipfPMF s hs) n

/-- Strict decrease of `zipfStepsize μ₁ s hs` for `0 < μ₁` and `s > 1`. -/
theorem zipfStepsize_strictAnti {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {s : ℝ} (hs : 1 < s) :
    StrictAnti (zipfStepsize μ₁ s hs) := by
  rw [zipfStepsize_def]
  exact tailStepsize_strictAnti hμ₁ (isPositivePMF_zipfPMF s hs)

/-- Summability of the `varrho` series for the Zipf schedule and PMF (`s > 1`). -/
theorem summable_varrho_zipf (μ₁ : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ+ ↦
      (zipfStepsize μ₁ s hs (n + 1) - zipfStepsize μ₁ s hs n) ^ 2 /
        (zipfPMF s hs n).toReal) := by
  rw [zipfStepsize_def]
  exact summable_varrho_tailStepsize μ₁ (isPositivePMF_zipfPMF s hs)

/-- Exact optimality `varrho (zipfStepsize μ₁ s hs) (zipfPMF s hs) = μ₁ ^ 2` for all `s > 1`. -/
theorem varrho_zipf (μ₁ : ℝ) {s : ℝ} (hs : 1 < s) :
    varrho (zipfStepsize μ₁ s hs) (zipfPMF s hs) = μ₁ ^ 2 := by
  rw [zipfStepsize_def]
  exact varrho_tailStepsize μ₁ (isPositivePMF_zipfPMF s hs)

private theorem hasSum_pnat_rpow_neg_zeta {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-s)) (riemannZeta s).re := by
  have hnat := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hcomp : (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-s)) =
      (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-s)) ∘ OrderIso.pnatIsoNat := by
    ext n
    dsimp only [Function.comp_apply]
    have hsymm : Nat.succPNat (OrderIso.pnatIsoNat n) = n := by
      rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
    have hval : (OrderIso.pnatIsoNat n : ℕ) + 1 = (n : ℕ) := congrArg Subtype.val hsymm
    exact congrArg (fun x : ℝ ↦ x ^ (-s)) (by exact_mod_cast hval.symm)
  rw [hcomp]
  exact OrderIso.pnatIsoNat.toEquiv.hasSum_iff.mpr hnat

private theorem one_le_riemannZeta_re {s : ℝ} (hs : 1 < s) : 1 ≤ (riemannZeta s).re := by
  have h := hasSum_pnat_rpow_neg_zeta hs
  have hle := h.summable.sum_le_tsum ({1} : Finset ℕ+)
    fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) (-s)
  rw [Finset.sum_singleton, PNat.one_coe, Nat.cast_one, Real.one_rpow, h.tsum_eq] at hle
  exact hle

private theorem riemannZeta_re_pos {s : ℝ} (hs : 1 < s) : 0 < (riemannZeta s).re :=
  lt_of_lt_of_le zero_lt_one (one_le_riemannZeta_re hs)

/-- Summability of `zipfStepsize μ₁ s hs` whenever `s > 2`. -/
theorem summable_zipfStepsize (μ₁ : ℝ) {s : ℝ} (hs : 1 < s) (hs2 : 2 < s) :
    Summable (zipfStepsize μ₁ s hs) := by
  have hm1 : Summable (fun n : ℕ+ ↦ (n : ℝ) * (zipfPMF s hs n).toReal) := by
    have hterm : (fun n : ℕ+ ↦ (n : ℝ) * (zipfPMF s hs n).toReal) =
        fun n : ℕ+ ↦ (riemannZeta s).re⁻¹ * ((n : ℕ) : ℝ) ^ (1 - s) := by
      ext n
      rw [zipfPMF_toReal_eq_rpow_div_zeta]
      have hn0 : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
      have hrpow : ((n : ℕ) : ℝ) * ((n : ℕ) : ℝ) ^ (-s) = ((n : ℕ) : ℝ) ^ (1 - s) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ((n : ℕ) : ℝ)]
        rw [← Real.rpow_add hn0, show (1 : ℝ) + -s = 1 - s by ring]
      rw [mul_div_assoc', hrpow, div_eq_inv_mul]
    rw [hterm]
    have hnat : Summable (fun k : ℕ ↦ (k : ℝ) ^ (1 - s)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact (hnat.comp_injective PNat.coe_injective).mul_left _
  have htail1 : Summable (tailStepsize 1 (zipfPMF s hs)) :=
    (summable_tailStepsize_iff zero_lt_one (zipfPMF s hs)).mpr hm1
  have heq : zipfStepsize μ₁ s hs = fun n : ℕ+ ↦ μ₁ * tailStepsize 1 (zipfPMF s hs) n := by
    ext n
    rw [zipfStepsize_apply, tailStepsize_apply, tailStepsize_apply, one_mul]
  rw [heq]
  exact htail1.mul_left μ₁

private theorem tsum_shift_rpow_neg_le {s : ℝ} (hs : 1 < s) (n : ℕ+) :
    (∑' k : ℕ, (((n : ℕ) + k : ℕ) : ℝ) ^ (-s)) ≤
      s / (s - 1) * ((n : ℕ) : ℝ) ^ (1 - s) := by
  have hbase_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift_sum : Summable (fun k : ℕ ↦ (((n : ℕ) + k : ℕ) : ℝ) ^ (-s)) :=
    hbase_sum.comp_injective (add_right_injective (n : ℕ))
  have hshift1_sum : Summable (fun k : ℕ ↦ (((n : ℕ) + (k + 1) : ℕ) : ℝ) ^ (-s)) :=
    hbase_sum.comp_injective fun a b hab ↦ by omega
  have hsplit : (∑' k : ℕ, (((n : ℕ) + k : ℕ) : ℝ) ^ (-s)) =
      ((n : ℕ) : ℝ) ^ (-s) + ∑' k : ℕ, (((n : ℕ) + (k + 1) : ℕ) : ℝ) ^ (-s) := by
    simpa [Nat.add_zero] using hshift_sum.tsum_eq_zero_add
  have htail_le : (∑' k : ℕ, (((n : ℕ) + (k + 1) : ℕ) : ℝ) ^ (-s)) ≤
      ((n : ℕ) : ℝ) ^ (1 - s) / (s - 1) := by
    refine hshift1_sum.tsum_le_of_sum_range_le fun M ↦ ?_
    have hIco : (∑ k ∈ Finset.range M, (((n : ℕ) + (k + 1) : ℕ) : ℝ) ^ (-s)) =
        ∑ i ∈ Finset.Ico (n : ℕ) ((n : ℕ) + M), ((i + 1 : ℕ) : ℝ) ^ (-s) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left, Nat.add_assoc]
    rw [hIco]
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-s))
        (Set.Icc ((n : ℕ) : ℝ) (((n : ℕ) + M : ℕ) : ℝ)) := by
      intro x hx y hy hxy
      have hx_pos : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr n.pos) hx.1
      exact Real.rpow_le_rpow_of_nonpos hx_pos hxy (by linarith)
    have hint_le : (∑ i ∈ Finset.Ico (n : ℕ) ((n : ℕ) + M), ((i + 1 : ℕ) : ℝ) ^ (-s)) ≤
        ∫ x in ((n : ℕ) : ℝ)..(((n : ℕ) + M : ℕ) : ℝ), x ^ (-s) := by
      simpa using AntitoneOn.sum_le_integral_Ico (Nat.le_add_right (n : ℕ) M) hanti
    have h0_not_mem : (0 : ℝ) ∉ Set.uIcc ((n : ℕ) : ℝ) (((n : ℕ) + M : ℕ) : ℝ) := by
      have hab : ((n : ℕ) : ℝ) ≤ (((n : ℕ) + M : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_add_right (n : ℕ) M)
      rw [Set.uIcc_of_le hab, Set.mem_Icc]
      have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.one_le_cast.mpr n.pos
      intro hmem
      linarith [hmem.1]
    have hint_eq : (∫ x in ((n : ℕ) : ℝ)..(((n : ℕ) + M : ℕ) : ℝ), x ^ (-s)) =
        ((((n : ℕ) + M : ℕ) : ℝ) ^ (-s + 1) - ((n : ℕ) : ℝ) ^ (-s + 1)) / (-s + 1) :=
      integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩)
    have hval_le : ((((n : ℕ) + M : ℕ) : ℝ) ^ (-s + 1) - ((n : ℕ) : ℝ) ^ (-s + 1)) / (-s + 1) ≤
        ((n : ℕ) : ℝ) ^ (1 - s) / (s - 1) := by
      have hexp : -s + 1 = 1 - s := by ring
      rw [hexp]
      have hrewrite : ((((n : ℕ) + M : ℕ) : ℝ) ^ (1 - s) - ((n : ℕ) : ℝ) ^ (1 - s)) / (1 - s) =
          (((n : ℕ) : ℝ) ^ (1 - s) - (((n : ℕ) + M : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
        have hs1 : s - 1 ≠ 0 := by linarith
        have h1s : 1 - s ≠ 0 := by linarith
        field_simp
        ring
      rw [hrewrite]
      have hnonneg : 0 ≤ (((n : ℕ) + M : ℕ) : ℝ) ^ (1 - s) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) (1 - s)
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact hint_le.trans (hint_eq.le.trans hval_le)
  have hfirst_le : ((n : ℕ) : ℝ) ^ (-s) ≤ ((n : ℕ) : ℝ) ^ (1 - s) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr n.pos) (by linarith)
  have hcomb : ((n : ℕ) : ℝ) ^ (1 - s) + ((n : ℕ) : ℝ) ^ (1 - s) / (s - 1) =
      s / (s - 1) * ((n : ℕ) : ℝ) ^ (1 - s) := by
    have hs1 : s - 1 ≠ 0 := by linarith
    field_simp
    ring
  linarith

private theorem riemannZeta_re_le {s : ℝ} (hs : 1 < s) :
    (riemannZeta s).re ≤ s / (s - 1) := by
  have h1 := tsum_shift_rpow_neg_le hs 1
  have hsum : (∑' k : ℕ, (((1 : ℕ+) + k : ℕ) : ℝ) ^ (-s)) = (riemannZeta s).re := by
    have heq : (fun k : ℕ ↦ (((1 : ℕ+) + k : ℕ) : ℝ) ^ (-s)) =
        fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-s) := by
      ext k
      congr 1
      rw [PNat.one_coe, Nat.cast_add, Nat.cast_one, add_comm]
    rw [heq]
    exact (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).tsum_eq
  rw [hsum, PNat.one_coe, Nat.cast_one, Real.one_rpow, mul_one] at h1
  exact h1

private theorem pmf_real_Ici_eq_tsum_shift (p : PMF ℕ+) (n : ℕ+) :
    (p.toMeasure).real (Set.Ici n) =
      ∑' k : ℕ, (p ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩).toReal := by
  let shift : ℕ → ℕ+ := fun k ↦ ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩
  have hinj : Function.Injective shift := by
    intro a b hab
    have hval : (n : ℕ) + a = (n : ℕ) + b := congrArg Subtype.val hab
    exact Nat.add_left_cancel hval
  have hmeas : p.toMeasure (Set.Ici n) = ∑' m : ℕ+, (Set.Ici n).indicator p m :=
    p.toMeasure_apply MeasurableSet.of_discrete
  let g : ℕ+ → ℝ := (Set.Ici n).indicator fun m ↦ (p m).toReal
  have hg_nonneg : ∀ m : ℕ+, 0 ≤ g m :=
    fun m ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) m
  have hg_sum : Summable g :=
    (summable_pmf_toReal p).of_nonneg_of_le hg_nonneg fun m ↦
      Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) m
  have hofReal : (fun m : ℕ+ ↦ (Set.Ici n).indicator p m) =
      fun m : ℕ+ ↦ ENNReal.ofReal (g m) := by
    ext m
    by_cases hm : m ∈ Set.Ici n
    · simp only [g, Set.indicator_of_mem hm, ENNReal.ofReal_toReal (p.apply_ne_top m)]
    · simp only [g, Set.indicator_of_notMem hm, ENNReal.ofReal_zero]
  have hreal_eq : (p.toMeasure).real (Set.Ici n) = ∑' m : ℕ+, g m := by
    rw [measureReal_def, hmeas, hofReal, ← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum,
      ENNReal.toReal_ofReal (tsum_nonneg hg_nonneg)]
  have hsupp : Function.support g ⊆ Set.range shift := by
    intro m hm
    by_contra hnot_range
    have hnot : m ∉ Set.Ici n := by
      intro hge
      rw [Set.mem_Ici] at hge
      have hle : (n : ℕ) ≤ (m : ℕ) := hge
      have hshift : shift ((m : ℕ) - (n : ℕ)) = m := Subtype.ext (by
        change (n : ℕ) + ((m : ℕ) - (n : ℕ)) = (m : ℕ)
        omega)
      exact hnot_range ⟨(m : ℕ) - (n : ℕ), hshift⟩
    exact hm (Set.indicator_of_notMem hnot _)
  rw [hreal_eq, ← hinj.tsum_eq hsupp]
  refine tsum_congr fun k ↦ ?_
  have hmem : shift k ∈ Set.Ici n := Set.mem_Ici.mpr (Nat.le_add_right (n : ℕ) k)
  exact Set.indicator_of_mem hmem _

/-- Upper bound on the tail probability `P(N ≥ n)` of `zipfPMF s hs` (`s > 1`) for all `n : ℕ+`. -/
theorem zipfPMF_real_Ici_le {s : ℝ} (hs : 1 < s) (n : ℕ+) :
    ((zipfPMF s hs).toMeasure).real (Set.Ici n) ≤
      s / (s - 1) * ((n : ℕ) : ℝ) ^ (1 - s) / (riemannZeta s).re := by
  rw [pmf_real_Ici_eq_tsum_shift]
  have hterm : (fun k : ℕ ↦ (zipfPMF s hs ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩).toReal) =
      fun k : ℕ ↦ (riemannZeta s).re⁻¹ * (((n : ℕ) + k : ℕ) : ℝ) ^ (-s) := by
    ext k
    let m : ℕ+ := ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩
    rw [zipfPMF_toReal_eq_rpow_div_zeta s hs m, div_eq_inv_mul]
    rfl
  rw [hterm, tsum_mul_left, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (tsum_shift_rpow_neg_le hs n) (riemannZeta_re_pos hs).le

private theorem zipf_varphi_term_le (μ₁ : ℝ) {s : ℝ} (hs : 1 < s) (n : ℕ+) :
    (zipfStepsize μ₁ s hs n) ^ 2 / (zipfPMF s hs n).toReal ≤
      s ^ 2 / ((s - 1) ^ 2 * (riemannZeta s).re) * μ₁ ^ 2 * ((n : ℕ) : ℝ) ^ (-(s - 2)) := by
  rw [zipfStepsize_apply, tailStepsize_apply, zipfPMF_toReal_eq_rpow_div_zeta]
  have hZ : 0 < (riemannZeta s).re := riemannZeta_re_pos hs
  have ha_pos : 0 < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
  have ha_rpow_pos : 0 < ((n : ℕ) : ℝ) ^ (-s) := Real.rpow_pos_of_pos ha_pos (-s)
  have hq_pos : 0 < ((n : ℕ) : ℝ) ^ (-s) / (riemannZeta s).re := div_pos ha_rpow_pos hZ
  have htail := zipfPMF_real_Ici_le hs n
  have hsq : (((zipfPMF s hs).toMeasure).real (Set.Ici n)) ^ 2 ≤
      (s / (s - 1) * ((n : ℕ) : ℝ) ^ (1 - s) / (riemannZeta s).re) ^ 2 :=
    pow_le_pow_left₀ measureReal_nonneg htail 2
  have hmul : (μ₁ * ((zipfPMF s hs).toMeasure).real (Set.Ici n)) ^ 2 ≤
      μ₁ ^ 2 * (s / (s - 1) * ((n : ℕ) : ℝ) ^ (1 - s) / (riemannZeta s).re) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg μ₁)
  refine (div_le_div_of_nonneg_right hmul hq_pos.le).trans_eq ?_
  have hrpow_sq : (((n : ℕ) : ℝ) ^ (1 - s)) ^ 2 = ((n : ℕ) : ℝ) ^ (2 - 2 * s) := by
    rw [← Real.rpow_natCast (((n : ℕ) : ℝ) ^ (1 - s)) 2, ← Real.rpow_mul ha_pos.le]
    congr 1
    ring
  have hrpow_div : ((n : ℕ) : ℝ) ^ (2 - 2 * s) / ((n : ℕ) : ℝ) ^ (-s) =
      ((n : ℕ) : ℝ) ^ (-(s - 2)) := by
    rw [← Real.rpow_sub ha_pos]
    congr 1
    ring
  have hs1 : s - 1 ≠ 0 := by linarith
  have hZ_ne : (riemannZeta s).re ≠ 0 := hZ.ne'
  have ha_ne : ((n : ℕ) : ℝ) ^ (-s) ≠ 0 := ha_rpow_pos.ne'
  calc μ₁ ^ 2 * (s / (s - 1) * ((n : ℕ) : ℝ) ^ (1 - s) / (riemannZeta s).re) ^ 2 /
        (((n : ℕ) : ℝ) ^ (-s) / (riemannZeta s).re)
      = s ^ 2 / ((s - 1) ^ 2 * (riemannZeta s).re) * μ₁ ^ 2 *
          ((((n : ℕ) : ℝ) ^ (1 - s)) ^ 2 / ((n : ℕ) : ℝ) ^ (-s)) := by
        field_simp
    _ = s ^ 2 / ((s - 1) ^ 2 * (riemannZeta s).re) * μ₁ ^ 2 * ((n : ℕ) : ℝ) ^ (-(s - 2)) := by
        rw [hrpow_sq, hrpow_div]

/-- Summability of the `varphi` series for the Zipf schedule and PMF whenever `s > 3`. -/
theorem summable_varphi_zipf (μ₁ : ℝ) {s : ℝ} (hs : 1 < s) (hs3 : 3 < s) :
    Summable (fun n : ℕ+ ↦
      (zipfStepsize μ₁ s hs n) ^ 2 / (zipfPMF s hs n).toReal) := by
  have hdom : Summable (fun n : ℕ+ ↦
      s ^ 2 / ((s - 1) ^ 2 * (riemannZeta s).re) * μ₁ ^ 2 * ((n : ℕ) : ℝ) ^ (-(s - 2))) :=
    (hasSum_pnat_rpow_neg_zeta (by linarith : 1 < s - 2)).summable.mul_left _
  exact hdom.of_nonneg_of_le
    (fun _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
    (zipf_varphi_term_le μ₁ hs)

/-- Repaired `s ^ 2`-scaled upper bound on `varphi` for the Zipf schedule and PMF across all
`s > 3`. -/
theorem varphi_zipf_le_repaired (μ₁ : ℝ) {s : ℝ} (hs : 1 < s) (hs3 : 3 < s) :
    varphi (zipfStepsize μ₁ s hs) (zipfPMF s hs) ≤
      s ^ 2 * (riemannZeta (s - 2)).re / ((s - 1) ^ 2 * (riemannZeta s).re) * μ₁ ^ 2 := by
  rw [varphi_def]
  have hdom_hasSum :=
    (hasSum_pnat_rpow_neg_zeta (by linarith : 1 < s - 2)).mul_left
      (s ^ 2 / ((s - 1) ^ 2 * (riemannZeta s).re) * μ₁ ^ 2)
  have hle := (summable_varphi_zipf μ₁ hs hs3).tsum_le_tsum
    (zipf_varphi_term_le μ₁ hs) hdom_hasSum.summable
  refine hle.trans_eq ?_
  rw [hdom_hasSum.tsum_eq, Complex.ofReal_sub, Complex.ofReal_ofNat]
  ring

/-- Explicit counterexample at `s = 4`, `μ₁ = 1` showing that the `varphi` series is summable yet
strictly violates the un-multiplied upper bound `(riemannZeta (s - 2)).re / ((s - 1) ^ 2 *
(riemannZeta s).re) * μ₁ ^ 2` lacking the `s ^ 2` factor. -/
theorem counterexample_example_zipf_varphi (hs : (1 : ℝ) < 4) :
    Summable (fun n : ℕ+ ↦ (zipfStepsize 1 4 hs n) ^ 2 / (zipfPMF 4 hs n).toReal) ∧
      ¬ (varphi (zipfStepsize 1 4 hs) (zipfPMF 4 hs) ≤
        (riemannZeta (4 - 2 : ℝ)).re / ((4 - 1 : ℝ) ^ 2 * (riemannZeta (4 : ℝ)).re) * 1 ^ 2) := by
  have hs3 : (3 : ℝ) < 4 := by norm_num
  have hsum := summable_varphi_zipf 1 hs hs3
  refine ⟨hsum, fun hbad ↦ ?_⟩
  have h1_le : (zipfStepsize 1 4 hs 1) ^ 2 / (zipfPMF 4 hs 1).toReal ≤
      varphi (zipfStepsize 1 4 hs) (zipfPMF 4 hs) := by
    rw [varphi_def]
    simpa using hsum.sum_le_tsum ({1} : Finset ℕ+)
      fun _ _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hz4 : 1 ≤ (riemannZeta (4 : ℝ)).re := one_le_riemannZeta_re hs
  have hz4_pos : 0 < (riemannZeta (4 : ℝ)).re := lt_of_lt_of_le zero_lt_one hz4
  have hterm1 : (zipfStepsize 1 4 hs 1) ^ 2 / (zipfPMF 4 hs 1).toReal =
      (riemannZeta (4 : ℝ)).re := by
    rw [zipfStepsize_apply, tailStepsize_one, zipfPMF_toReal_eq_rpow_div_zeta,
      PNat.one_coe, Nat.cast_one, Real.one_rpow]
    field_simp
  have hz2 : (riemannZeta (4 - 2 : ℝ)).re ≤ 2 := by
    have h42 : (4 - 2 : ℝ) = (2 : ℝ) := by norm_num
    rw [h42]
    exact (riemannZeta_re_le (by norm_num : (1 : ℝ) < 2)).trans_eq (by norm_num)
  have hz2_nonneg : 0 ≤ (riemannZeta (4 - 2 : ℝ)).re := by
    have h42 : (4 - 2 : ℝ) = (2 : ℝ) := by norm_num
    rw [h42]
    exact (riemannZeta_re_pos (by norm_num : (1 : ℝ) < 2)).le
  have hdenom : 9 ≤ (4 - 1 : ℝ) ^ 2 * (riemannZeta (4 : ℝ)).re := by linarith
  have hrhs_le : (riemannZeta (4 - 2 : ℝ)).re / ((4 - 1 : ℝ) ^ 2 * (riemannZeta (4 : ℝ)).re) *
      1 ^ 2 ≤ 2 / 9 := by
    rw [one_pow, mul_one]
    calc (riemannZeta (4 - 2 : ℝ)).re / ((4 - 1 : ℝ) ^ 2 * (riemannZeta (4 : ℝ)).re)
        ≤ 2 / ((4 - 1 : ℝ) ^ 2 * (riemannZeta (4 : ℝ)).re) :=
          div_le_div_of_nonneg_right hz2 (by linarith)
      _ ≤ 2 / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdenom
  linarith

end Papers.arxiv_2510_19953
