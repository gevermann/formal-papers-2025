module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.NonGaussianLocation
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.GeneralizedNormal.Moments

/-!
# Generalized Normal Target Reduction (`arXiv:2510.07250`)

Formalization of Corollary `example:generalized-normal` for positive even integer shape $\beta$:
verification of `LogDensityAssumptions` with $(C_\psi, \widetilde{C}_\psi) = (1, 2\beta^2)$,
tail-error and envelope bounds `truncErr ≤ 3 exp (-√λ)` and `envBound ≤ 3`, exact connection to
`TauCeti.Probability.generalizedNormalPDFReal` and `generalizedNormalMeasure`, and the
$\varepsilon \in (0, 1)$ TV guarantee for $\tau \ge C_1 \sigma \beta^2 \log^{12}(C_2 /
\varepsilon)$.

## Source correspondence

- `concrete-reduction.tex`
- `proofs/proof-thm-1.tex`

## Implementation notes

None. (In `proof-thm-1.tex:480`, $\Gamma(k + 1/\beta)/\Gamma(1/\beta)$ is bounded by $k!$ rather
than equal to $k!$ for $\beta \ge 2$.)
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

/-! ### Definition and TauCeti distribution bridge -/

/-- Negative log-density of the standard generalized normal distribution of even order $\beta$:
$\psi(t) = t^\beta - \log(\beta / (2\Gamma(1/\beta)))$. -/
def psiGenNormal (β : ℕ) (t : ℝ) : ℝ :=
  t ^ β - Real.log ((β : ℝ) / (2 * Real.Gamma (1 / (β : ℝ))))

/-- Definitional unfolding of `psiGenNormal`. -/
theorem psiGenNormal_eq (β : ℕ) (t : ℝ) :
    psiGenNormal β t = t ^ β - Real.log ((β : ℝ) / (2 * Real.Gamma (1 / (β : ℝ)))) := rfl

private lemma two_le_of_pos_even {β : ℕ} (hβ : 0 < β) (hβ_even : Even β) : 2 ≤ β := by
  obtain ⟨k, hk⟩ := hβ_even; omega

private lemma genNormalConst_pos {β : ℕ} (hβ : 0 < β) :
    0 < (β : ℝ) / (2 * Real.Gamma (1 / (β : ℝ))) := by
  have hG : 0 < Real.Gamma (1 / (β : ℝ)) := Real.Gamma_pos_of_pos (by positivity); positivity

/-- Identity `exp (-psiGenNormal β t) = generalizedNormalPDFReal 0 1 β t` for positive even `β`. -/
theorem exp_neg_psiGenNormal_eq {β : ℕ} (hβ : 0 < β) (hβ_even : Even β) (t : ℝ) :
    Real.exp (-psiGenNormal β t) = TauCeti.Probability.generalizedNormalPDFReal 0 1 (β : ℝ) t := by
  rw [psiGenNormal_eq, neg_sub, Real.exp_sub, Real.exp_log (genNormalConst_pos hβ),
    TauCeti.Probability.generalizedNormalPDFReal_of_pos one_pos (by positivity)]
  simp only [sub_zero, div_one, mul_one, one_div]
  rw [Real.rpow_natCast, hβ_even.pow_abs, div_eq_mul_inv, Real.exp_neg]

/-- Exact match between `locationTargetDensity (psiGenNormal β) τ y θ` and
`TauCeti.Probability.generalizedNormalPDFReal`. -/
theorem locationTargetDensity_genNormal_eq {β : ℕ} (hβ : 0 < β) (hβ_even : Even β)
    {τ : ℝ} (hτ : 0 < τ) (y θ : ℝ) :
    locationTargetDensity (psiGenNormal β) τ y θ =
        TauCeti.Probability.generalizedNormalPDFReal θ τ (β : ℝ) y ∧
      locationTargetDensity (psiGenNormal β) τ y θ =
        TauCeti.Probability.generalizedNormalPDFReal 0 1 (β : ℝ) ((y - θ) / τ) / τ := by
  have h0 : locationTargetDensity (psiGenNormal β) τ y θ =
      TauCeti.Probability.generalizedNormalPDFReal 0 1 (β : ℝ) ((y - θ) / τ) / τ := by
    rw [locationTargetDensity_eq, exp_neg_psiGenNormal_eq hβ hβ_even, inv_mul_eq_div]
  refine ⟨?_, h0⟩
  rw [h0, TauCeti.Probability.generalizedNormalPDFReal_of_pos hτ (by positivity),
    TauCeti.Probability.generalizedNormalPDFReal_of_pos one_pos (by positivity)]
  simp only [sub_zero, div_one, mul_one]; ring

/-- Measure equality `locationTargetMeasure (psiGenNormal β) τ θ =
generalizedNormalMeasure θ τ β` for positive even `β` and `τ > 0`. -/
theorem locationTargetMeasure_genNormal_eq {β : ℕ} (hβ : 0 < β) (hβ_even : Even β)
    {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) :
    locationTargetMeasure (psiGenNormal β) τ θ =
      TauCeti.Probability.generalizedNormalMeasure θ τ (β : ℝ) := by
  rw [locationTargetMeasure_eq_withDensity,
    TauCeti.Probability.generalizedNormalMeasure_eq_withDensity]
  congr 1; funext y
  rw [(locationTargetDensity_genNormal_eq hβ hβ_even hτ y θ).1,
    TauCeti.Probability.generalizedNormalPDF_eq_ofReal]

/-! ### Gamma ratio bound and Assumption 2 (`LogDensityAssumptions`) -/

/-- For `1 ≤ β` and `k : ℕ`, `Γ(k + 1 / β) / Γ(1 / β) ≤ k!`. -/
theorem gamma_add_div_gamma_le_factorial {β : ℕ} (hβ : 1 ≤ β) (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / (β : ℝ)) / Real.Gamma (1 / (β : ℝ)) ≤ (k ! : ℝ) := by
  have hs : 0 < 1 / (β : ℝ) := by positivity
  rw [add_comm (k : ℝ) (1 / (β : ℝ)), ← Real.prod_range_add_mul_Gamma hs k,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hs).ne']
  have hfac : (k ! : ℝ) = ∏ j ∈ Finset.range k, ((j : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]; push_cast; ring
  have hinv : 1 / (β : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hβ)
  rw [hfac]; exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by linarith

private lemma iteratedDeriv_psiGenNormal_eq {β j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    iteratedDeriv j (psiGenNormal β) t = (β.descFactorial j : ℝ) * t ^ (β - j) := by
  rw [show psiGenNormal β = fun u ↦ u ^ β -
      Real.log ((β : ℝ) / (2 * Real.Gamma (1 / (β : ℝ)))) from funext (psiGenNormal_eq β),
    iteratedDeriv_fun_sub (contDiff_id.pow β).contDiffAt contDiffAt_const]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hc : iteratedDeriv (m + 1) (fun _ : ℝ ↦
      Real.log ((β : ℝ) / (2 * Real.Gamma (1 / (β : ℝ))))) t = 0 := by
    rw [iteratedDeriv_succ']; simp
  rw [hc, sub_zero, iteratedDeriv_pow]

private lemma sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, r ^ j ≤ r / (1 - r) := by
  have hsub : Finset.Icc 1 m ⊆ (Finset.range (m + 1)).erase 0 := fun j hj ↦ Finset.mem_erase.mpr
    ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ ↦ r ^ j) hsub
    (fun _ _ _ ↦ pow_nonneg hr0 _)
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos m)), pow_zero] at hle
  have h1 := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hr1.le)
  exact (le_div_iff₀ (sub_pos.mpr hr1)).mpr
    (by linarith [pow_nonneg hr0 (m + 1), mul_geom_sum r (m + 1)])

private lemma sum_deriv_psiGenNormal_le {β n : ℕ} {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ)) ≤
      ∑ j ∈ Finset.Icc 1 β, ((β : ℝ) / lam) ^ j * |t| ^ (β - j) := by
  refine (Finset.sum_le_sum (fun j hj ↦ ?_ : ∀ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ)) ≤
        if j ≤ β then ((β : ℝ) / lam) ^ j * |t| ^ (β - j) else 0)).trans ?_
  · rw [iteratedDeriv_psiGenNormal_eq (Finset.mem_Icc.mp hj).1, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    by_cases hjβ : j ≤ β
    · have hch : (β.choose j : ℝ) ≤ (β : ℝ) ^ j := by
        exact_mod_cast (Nat.choose_le_descFactorial β j).trans (Nat.descFactorial_le_pow β j)
      rw [ite_eq_left hjβ, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc,
        ← mul_assoc (j ! : ℝ), show (j ! : ℝ) * (β.choose j : ℝ) * |t| ^ (β - j) /
          (lam ^ j * (j ! : ℝ)) = ((β.choose j : ℝ) / lam ^ j) * |t| ^ (β - j) by
            field_simp [(by positivity : (j ! : ℝ) ≠ 0)], div_pow]; gcongr
    · rw [ite_eq_right hjβ, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hjβ)]; simp
  · rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ ↦ by positivity)

private lemma sum_deriv_psiGenNormal_cTilde_le {β n : ℕ} (hβ : 2 ≤ β) (t : ℝ) :
    ∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (psiGenNormal β) t| / ((2 * (β : ℝ) ^ 2) ^ j * (j ! : ℝ)) ≤
      (1 / 2 : ℝ) * max 1 (|t| ^ β) := by
  have hβpos : 0 < β := by omega
  refine (sum_deriv_psiGenNormal_le (by positivity : 0 < 2 * (β : ℝ) ^ 2) t).trans ?_
  have hfrac : (β : ℝ) / (2 * (β : ℝ) ^ 2) ≤ 1 / 4 := by
    rw [show (β : ℝ) / (2 * (β : ℝ) ^ 2) = 1 / (2 * (β : ℝ)) by field_simp [hβpos.ne'],
      one_div_le_one_div (by positivity) (by positivity)]
    exact_mod_cast (by omega : 4 ≤ 2 * β)
  have hterm : ∀ j ∈ Finset.Icc 1 β, ((β : ℝ) / (2 * (β : ℝ) ^ 2)) ^ j * |t| ^ (β - j) ≤
      (1 / 4 : ℝ) ^ j * max 1 (|t| ^ β) := fun j _ ↦ by
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) hfrac j) ?_ (by positivity) (by positivity)
    rcases le_or_gt |t| 1 with ht1 | ht1
    · exact (pow_le_one₀ (abs_nonneg t) ht1).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ ht1.le (Nat.sub_le β j)).trans (le_max_right _ _)
  refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((sum_Icc_pow_le (by norm_num) (by norm_num) β).trans
    (by norm_num)) (le_max_of_le_left zero_le_one)

private lemma integral_exp_neg_psiGenNormal_mul_abs_pow {β k : ℕ} (hβ : 0 < β) (hβ_even : Even β) :
    Integrable (fun t : ℝ ↦ Real.exp (-psiGenNormal β t) * |t| ^ (β * k)) volume ∧
      ∫ t : ℝ, Real.exp (-psiGenNormal β t) * |t| ^ (β * k) =
        Real.Gamma ((k : ℝ) + 1 / (β : ℝ)) / Real.Gamma (1 / (β : ℝ)) := by
  have hp : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hq : (-1 : ℝ) < ((β * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (β * k)]
  have hint_m := (TauCeti.Probability.integrable_rpow_abs_sub_generalizedNormalMeasure_iff
    one_pos hp 0 (q := ((β * k : ℕ) : ℝ))).mpr hq
  rw [TauCeti.Probability.integrable_generalizedNormalMeasure_iff] at hint_m
  have heq : (fun t : ℝ ↦ Real.exp (-psiGenNormal β t) * |t| ^ (β * k)) =
      fun x : ℝ ↦ TauCeti.Probability.generalizedNormalPDFReal 0 1 (β : ℝ) x •
        |x - 0| ^ ((β * k : ℕ) : ℝ) := funext fun t ↦ by
    rw [exp_neg_psiGenNormal_eq hβ hβ_even, smul_eq_mul, sub_zero, Real.rpow_natCast]
  have hval := TauCeti.Probability.integral_rpow_abs_sub_generalizedNormalMeasure
    (q := ((β * k : ℕ) : ℝ)) one_pos hp hq 0
  rw [TauCeti.Probability.integral_generalizedNormalMeasure_eq] at hval
  refine ⟨heq ▸ hint_m, ?_⟩
  rw [heq, hval, Real.one_rpow, one_mul, one_div]; congr 2; push_cast; field_simp [hp.ne']

/-- Verification of Assumption 2 (`assump:log-density`) for `psiGenNormal β` with
$C_\psi = 1$ and $\widetilde{C}_\psi = 2\beta^2$. -/
theorem logDensityAssumptions_genNormal {β : ℕ} (hβ : 0 < β) (hβ_even : Even β) :
    LogDensityAssumptions (psiGenNormal β) 1 (2 * (β : ℝ) ^ 2) := by
  have hβ2 : 2 ≤ β := two_le_of_pos_even hβ hβ_even
  have hp : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hint1 : Integrable (fun t : ℝ ↦ Real.exp (-psiGenNormal β t)) volume := by
    simp_rw [exp_neg_psiGenNormal_eq hβ hβ_even]
    exact TauCeti.Probability.integrable_generalizedNormalPDFReal 0 1 (β : ℝ)
  have hone : (∫ t : ℝ, Real.exp (-psiGenNormal β t)) = 1 := by
    simp_rw [exp_neg_psiGenNormal_eq hβ hβ_even]
    exact TauCeti.Probability.integral_generalizedNormalPDFReal_eq_one one_pos hp 0
  have hint2 : Integrable (fun t : ℝ ↦ Real.exp (-2 * psiGenNormal β t)) volume := by
    refine (hint1.const_mul ((β : ℝ) / (2 * Real.Gamma (1 / (β : ℝ))))).mono'
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_id.pow β).sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show -2 * psiGenNormal β t = -psiGenNormal β t + -psiGenNormal β t by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [exp_neg_psiGenNormal_eq hβ hβ_even,
      TauCeti.Probability.generalizedNormalPDFReal_of_pos one_pos hp]
    simp only [sub_zero, div_one, mul_one]; rw [← one_div]
    exact mul_le_of_le_one_right (genNormalConst_pos hβ).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg t) (β : ℝ))))
  have hsmooth : ContDiff ℝ ⊤ (psiGenNormal β) := (contDiff_id.pow β).sub contDiff_const
  let S : ℕ → ℝ → ℝ := fun n t ↦ ∑ j ∈ Finset.Icc 1 n,
    |iteratedDeriv j (psiGenNormal β) t| / ((2 * (β : ℝ) ^ 2) ^ j * (j ! : ℝ))
  have hpt : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (t : ℝ), Real.exp (-psiGenNormal β t) * S n t ^ k ≤
      (1 / 2 : ℝ) * Real.exp (-psiGenNormal β t) +
        (1 / 2 : ℝ) * (Real.exp (-psiGenNormal β t) * |t| ^ (β * k)) := fun n k hk1 t ↦ by
    have hmax_k : (max 1 (|t| ^ β)) ^ k ≤ 1 + |t| ^ (β * k) := by
      rcases le_total 1 (|t| ^ β) with ht | ht
      · rw [max_eq_right ht, ← pow_mul]; linarith [pow_nonneg (abs_nonneg t) (β * k)]
      · rw [max_eq_left ht, one_pow]; linarith [pow_nonneg (abs_nonneg t) (β * k)]
    have hmul := mul_le_mul ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1).trans_eq
      (pow_one (1 / 2 : ℝ))) hmax_k (pow_nonneg (le_max_of_le_left zero_le_one) k) (by positivity)
    exact (mul_le_mul_of_nonneg_left (((pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (sum_deriv_psiGenNormal_cTilde_le (n := n) hβ2 t) k).trans_eq
        (mul_pow (1 / 2 : ℝ) (max 1 (|t| ^ β)) k)).trans hmul) (Real.exp_pos _).le).trans_eq
      (by ring)
  have hint_lhs : ∀ n k : ℕ, 1 ≤ k →
      Integrable (fun t : ℝ ↦ Real.exp (-psiGenNormal β t) * S n t ^ k) volume := fun n k hk1 ↦ by
    have : ∀ j : ℕ, Continuous fun t : ℝ ↦
        |iteratedDeriv j (psiGenNormal β) t| / ((2 * (β : ℝ) ^ 2) ^ j * (j ! : ℝ)) := fun j ↦
      ((hsmooth.continuous_iteratedDeriv j (by simp)).abs).div_const _
    exact ((hint1.const_mul (1 / 2 : ℝ)).add ((integral_exp_neg_psiGenNormal_mul_abs_pow hβ hβ_even
      (k := k)).1.const_mul (1 / 2 : ℝ))).mono' ((Real.continuous_exp.comp
        hsmooth.continuous.neg).mul ((by fun_prop : Continuous fun t ↦ S n t).pow
          k)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) k))]
        exact hpt n k hk1 t)
  refine ⟨by positivity, hint1, hone, hint2, hsmooth, fun n k _ hk1 _ ↦ hint_lhs n k hk1,
    fun n k _ hk1 hkn ↦ ?_⟩
  obtain ⟨hk_int, hk_val⟩ := integral_exp_neg_psiGenNormal_mul_abs_pow hβ hβ_even (k := k)
  have hgam_le := gamma_add_div_gamma_le_factorial (by omega : 1 ≤ β) k
  have hk_fac1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hkn_fac : (k ! : ℝ) ≤ ((1 * n)! : ℝ) := by rw [one_mul]; exact_mod_cast Nat.factorial_le hkn
  calc ∫ t : ℝ, Real.exp (-psiGenNormal β t) * S n t ^ k
      ≤ ∫ t : ℝ, (1 / 2 : ℝ) * Real.exp (-psiGenNormal β t) +
          (1 / 2 : ℝ) * (Real.exp (-psiGenNormal β t) * |t| ^ (β * k)) :=
        integral_mono (hint_lhs n k hk1)
          ((hint1.const_mul _).add (hk_int.const_mul _)) (hpt n k hk1)
    _ = (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) *
          (Real.Gamma ((k : ℝ) + 1 / (β : ℝ)) / Real.Gamma (1 / (β : ℝ))) := by
        rw [integral_add (hint1.const_mul _) (hk_int.const_mul _),
          integral_const_mul, integral_const_mul, hone, hk_val]
    _ ≤ ((1 * n)! : ℝ) := by nlinarith

/-! ### Tail truncation error and envelope bounds -/

private lemma pow_add_ge_add_pow {u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) :
    ∀ {m : ℕ}, 1 ≤ m → u ^ m + a ^ m ≤ (u + a) ^ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
    have h1 := mul_le_mul_of_nonneg_left (pow_add_ge_add_pow hu ha (m := m + 1) (by omega))
      (add_nonneg hu ha)
    have hcross : 0 ≤ u * a ^ (m + 1) + a * u ^ (m + 1) := by positivity
    rw [pow_succ' u, pow_succ' a, pow_succ' (u + a)]; nlinarith

private lemma setIntegral_compl_abs_ge_le {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_nn : ∀ t : ℝ, 0 ≤ f t)
    (hf_even : ∀ t : ℝ, f (-t) = f t) {S : Set ℝ} (hS : S ⊆ {t : ℝ | a ≤ |t|}) :
    ∫ t in S, f t ≤ 2 * ∫ t in Set.Ici a, f t := by
  have hsub : S ⊆ Set.Iic (-a) ∪ Set.Ici a := fun t ht ↦ by
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici]
    exact (le_abs.mp (hS ht)).elim Or.inr fun h ↦ Or.inl (by linarith)
  have hIic_eq : ∫ t in Set.Iic (-a), f t = ∫ t in Set.Ici a, f t := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self (fun t ↦ (Set.Ici a).indicator f t)]
    congr 1; ext t; by_cases ht : t ≤ -a
    · simp [ht, show a ≤ -t by linarith, hf_even t]
    · simp [ht, show ¬ a ≤ -t by linarith]
  have hle := setIntegral_mono_set hf_int.integrableOn
    (ae_of_all _ hf_nn) (Eventually.of_forall hsub)
  rw [setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ≤ -a) (h2 : a ≤ _) ↦ by linarith)
    measurableSet_Ici hf_int.integrableOn hf_int.integrableOn, hIic_eq] at hle
  linarith

private lemma two_mul_integral_Ici_zero_eq_integral {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_even : ∀ t : ℝ, f (-t) = f t) : 2 * ∫ t in Set.Ici 0, f t = ∫ t : ℝ, f t := by
  have hIio_eq : ∫ t in Set.Iio 0, f t = ∫ t in Set.Ici 0, f t := by
    rw [integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (fun t ↦ (Set.Ioi 0).indicator f t)]
    congr 1; ext t; by_cases ht : t < 0
    · simp [ht, neg_pos.mpr ht, hf_even t]
    · simp [ht, show ¬ 0 < -t by linarith]
  have htot := setIntegral_union (Set.Iio_disjoint_Ici (a := (0 : ℝ)) le_rfl)
    measurableSet_Ici hf_int.integrableOn hf_int.integrableOn
  rw [Set.Iio_union_Ici, Measure.restrict_univ] at htot; linarith

private lemma integral_Ici_exp_neg_mul_pow_le {β : ℕ} (hβ : 1 ≤ β) {a c C₀ : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀)
    (hint : Integrable (fun t : ℝ ↦ C₀ * Real.exp (-(c * t ^ β))) volume) :
    ∫ t in Set.Ici a, C₀ * Real.exp (-(c * t ^ β)) ≤
      Real.exp (-(c * a ^ β)) * ∫ u in Set.Ici 0, C₀ * Real.exp (-(c * u ^ β)) := by
  have hshift : ∀ g : ℝ → ℝ, ∫ t in Set.Ici a, g t = ∫ u in Set.Ici 0, g (u + a) := fun g ↦ by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← integral_add_right_eq_self (fun u ↦ (Set.Ici 0).indicator (fun w ↦ g (w + a)) u) (-a)]
    congr 1; ext t; by_cases ht : a ≤ t <;> simp [ht, add_assoc]
  rw [hshift, ← integral_const_mul]
  refine setIntegral_mono_on (hint.comp_add_right a).integrableOn
    (hint.const_mul _).integrableOn measurableSet_Ici fun u (hu : 0 ≤ u) ↦ ?_
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by have hpow := pow_add_ge_add_pow hu ha hβ; nlinarith)) hC₀

private lemma beta_div_lam_pow_le {β j : ℕ} {lam : ℝ} (hj : 1 ≤ j) (hlam4 : 4 ≤ lam)
    (h2β_sqrt : 2 * (β : ℝ) ≤ Real.sqrt lam) :
    ((β : ℝ) / lam) ^ j ≤ (1 / 2 : ℝ) ^ j / Real.sqrt lam := by
  have hlam_pos : 0 < lam := by linarith
  have hmul : (β : ℝ) ^ j * Real.sqrt lam * (2 : ℝ) ^ j ≤ lam ^ j := by
    calc (β : ℝ) ^ j * Real.sqrt lam * (2 : ℝ) ^ j
        = Real.sqrt lam * (2 * (β : ℝ)) ^ j := by rw [mul_pow]; ring
      _ ≤ (Real.sqrt lam) ^ j * (Real.sqrt lam) ^ j := mul_le_mul
          (le_self_pow₀ (Real.one_le_sqrt.mpr (by linarith)) (by omega))
          (pow_le_pow_left₀ (by positivity) h2β_sqrt j) (by positivity) (by positivity)
      _ = lam ^ j := by rw [← mul_pow, Real.mul_self_sqrt hlam_pos.le]
  rw [div_pow, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hlam_pos), one_div, inv_pow,
    inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
  exact hmul

private lemma compl_goodSet_genNormal_subset {β n : ℕ} (hβ : 0 < β) (hβ_even : Even β)
    {lam : ℝ} (hlam : 4 * (β : ℝ) ^ 2 ≤ lam) :
    (goodSet (psiGenNormal β) n lam)ᶜ ⊆ {t : ℝ | lam ^ (1 / (2 * (β : ℝ))) ≤ |t|} := by
  have hb2 : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast two_le_of_pos_even hβ hβ_even
  have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hlam4 : 4 ≤ lam := by nlinarith
  have hlam_pos : 0 < lam := by linarith
  have h2β_sqrt : 2 * (β : ℝ) ≤ Real.sqrt lam :=
    (Real.sqrt_sq (by positivity : 0 ≤ 2 * (β : ℝ))).symm ▸ Real.sqrt_le_sqrt (by linarith)
  intro t ht; by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
  have h3 : (lam ^ (1 / (2 * (β : ℝ)))) ^ β = Real.sqrt lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le, Real.sqrt_eq_rpow]
    congr 1; field_simp [hβpos.ne']
  have ht_pow : ∀ j ∈ Finset.Icc 1 β, |t| ^ (β - j) ≤ Real.sqrt lam := fun j _ ↦
    ((pow_le_pow_left₀ (abs_nonneg t) hlt.le (β - j)).trans
      (pow_le_pow_right₀ (Real.one_le_rpow (by linarith) (by positivity))
        (Nat.sub_le β j))).trans_eq h3
  refine ht (mem_goodSet.mpr ((sum_deriv_psiGenNormal_le hlam_pos t).trans ?_))
  refine (Finset.sum_le_sum fun j hj ↦ (mul_le_mul (beta_div_lam_pow_le
    (Finset.mem_Icc.mp hj).1 hlam4 h2β_sqrt) (ht_pow j hj) (by positivity)
    (by positivity)).trans_eq (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hlam_pos).ne')).trans ?_
  exact (sum_Icc_pow_le (by norm_num) (by norm_num) β).trans (by norm_num)

private lemma sum_deriv_psiGenNormal_tail_le {β n : ℕ} {lam : ℝ}
    (hlam4 : 4 ≤ lam) (h2β_sqrt : 2 * (β : ℝ) ≤ Real.sqrt lam) {t : ℝ} (ht1 : 1 ≤ |t|) :
    ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ)) ≤
      |t| ^ β / Real.sqrt lam := by
  refine (sum_deriv_psiGenNormal_le (by linarith : 0 < lam) t).trans
    ((Finset.sum_le_sum fun j hj ↦ (mul_le_mul
      (beta_div_lam_pow_le (Finset.mem_Icc.mp hj).1 hlam4 h2β_sqrt)
      (pow_le_pow_right₀ ht1 (Nat.sub_le β j)) (by positivity) (by positivity)).trans_eq
      (by ring : ((1 / 2 : ℝ) ^ j / Real.sqrt lam) * |t| ^ β =
        (|t| ^ β / Real.sqrt lam) * (1 / 2 : ℝ) ^ j)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity)
    ((sum_Icc_pow_le (by norm_num) (by norm_num) β).trans (by norm_num))

/-- Tail truncation error bound for `psiGenNormal β`:
`truncErr (psiGenNormal β) n lam ≤ 3 * Real.exp (-Real.sqrt lam)` for `1 ≤ n` and
`4 * n ^ 2 * β ^ 2 ≤ lam`. -/
theorem truncErr_genNormal_le {β n : ℕ} (hβ : 0 < β) (hβ_even : Even β) (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 4 * (n : ℝ) ^ 2 * (β : ℝ) ^ 2 ≤ lam) :
    truncErr (psiGenNormal β) n lam ≤ 3 * Real.exp (-Real.sqrt lam) := by
  have hp : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hb2 : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast two_le_of_pos_even hβ hβ_even
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlam_beta : 4 * (β : ℝ) ^ 2 ≤ lam := by
    nlinarith [one_le_pow₀ (n := 2) hn1, sq_nonneg (β : ℝ)]
  have hlam4 : 4 ≤ lam := by nlinarith
  have hlam_pos : 0 < lam := by linarith
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have h2β_sqrt : 2 * (β : ℝ) ≤ Real.sqrt lam :=
    (Real.sqrt_sq (by positivity : 0 ≤ 2 * (β : ℝ))).symm ▸ Real.sqrt_le_sqrt (by linarith)
  let a : ℝ := lam ^ (1 / (2 * (β : ℝ)))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hlam_pos _
  have ha_ge1 : 1 ≤ a := Real.one_le_rpow (by linarith) (by positivity)
  have ha_pow : a ^ β = Real.sqrt lam := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le, Real.sqrt_eq_rpow]
    congr 1; field_simp [hp.ne']
  have hsub := compl_goodSet_genNormal_subset (n := n) hβ hβ_even hlam_beta
  have hlog := logDensityAssumptions_genNormal hβ hβ_even
  let C₀ : ℝ := (β : ℝ) / (2 * Real.Gamma (1 / (β : ℝ)))
  have hC0 : 0 < C₀ := genNormalConst_pos hβ
  have hexp_eq : ∀ t : ℝ, Real.exp (-psiGenNormal β t) = C₀ * Real.exp (-(1 * t ^ β)) := fun t ↦ by
    rw [psiGenNormal_eq, neg_sub, Real.exp_sub, Real.exp_log hC0, div_eq_mul_inv, Real.exp_neg,
      one_mul]
  have heven_exp : ∀ t : ℝ, Real.exp (-psiGenNormal β (-t)) = Real.exp (-psiGenNormal β t) :=
    fun t ↦ by rw [psiGenNormal_eq, psiGenNormal_eq, hβ_even.neg_pow]
  have hterm0 : ∫ t in (goodSet (psiGenNormal β) n lam)ᶜ, Real.exp (-psiGenNormal β t) ≤
      Real.exp (-Real.sqrt lam) := by
    have h1 := setIntegral_compl_abs_ge_le ha_pos hlog.integrableExp (fun t ↦ (Real.exp_pos _).le)
      heven_exp hsub
    have h2 : ∫ t in Set.Ici a, Real.exp (-psiGenNormal β t) ≤
        Real.exp (-Real.sqrt lam) * ∫ u in Set.Ici 0, Real.exp (-psiGenNormal β u) := by
      simp_rw [hexp_eq]; simpa [ha_pow] using integral_Ici_exp_neg_mul_pow_le hβ ha_pos.le
        zero_le_one hC0.le (hlog.integrableExp.congr (ae_of_all _ hexp_eq))
    have h3 : 2 * ∫ u in Set.Ici 0, Real.exp (-psiGenNormal β u) = 1 := by
      rw [two_mul_integral_Ici_zero_eq_integral hlog.integrableExp heven_exp, hlog.integralExpEqOne]
    have h2' := mul_le_mul_of_nonneg_left h2 zero_le_two
    rw [mul_left_comm, h3, mul_one] at h2'; linarith
  let fhalf : ℝ → ℝ := fun t ↦ C₀ * Real.exp (-(1 / 2 * t ^ β))
  have hfhalf_eq : ∀ t : ℝ, fhalf t = Real.exp (-psiGenNormal β (t / (2 : ℝ) ^ (1 / (β : ℝ)))) :=
    fun t ↦ by
      rw [hexp_eq, one_mul, div_pow, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le,
        one_div_mul_cancel hp.ne', Real.rpow_one]; dsimp [fhalf]; congr 2; ring
  have hfhalf_int : Integrable fhalf volume :=
    ((integrable_comp_div_iff (fun s : ℝ ↦ Real.exp (-psiGenNormal β s))
      (Real.rpow_pos_of_pos two_pos (1 / (β : ℝ))).ne').mpr hlog.integrableExp).congr
      (ae_of_all _ fun t ↦ (hfhalf_eq t).symm)
  have hfhalf_val : ∫ t : ℝ, fhalf t = 2 ^ (1 / (β : ℝ)) := by
    simp_rw [hfhalf_eq]; rw [Measure.integral_comp_div (fun s : ℝ ↦ Real.exp (-psiGenNormal β s)),
      abs_of_pos (Real.rpow_pos_of_pos two_pos _), hlog.integralExpEqOne, smul_eq_mul, mul_one]
  have htermk : ∀ k ∈ Set.Icc 1 n,
      ∫ t in (goodSet (psiGenNormal β) n lam)ᶜ, Real.exp (-psiGenNormal β t) *
        (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ))) ^ k ≤
        2 * Real.exp (-Real.sqrt lam) := fun k hk ↦ by
    obtain ⟨hk1, hkn⟩ := Set.mem_Icc.mp hk
    have h2k_sqrt : 2 * (k : ℝ) ≤ Real.sqrt lam :=
      (Real.sqrt_sq (by positivity : 0 ≤ 2 * (k : ℝ))).symm ▸ Real.sqrt_le_sqrt (by
        have : (k : ℝ) ≤ n := by exact_mod_cast hkn
        nlinarith [show (1 : ℝ) ≤ (β : ℝ) ^ 2 by nlinarith, sq_nonneg (k : ℝ), sq_nonneg (n : ℝ)])
    let g : ℝ → ℝ := fun t ↦ Real.exp (-psiGenNormal β t) *
      (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ))) ^ k
    have hg_pt : ∀ t : ℝ, a ≤ |t| → g t ≤ Real.exp (-Real.sqrt lam / 2) * fhalf t := fun t ht ↦ by
      let u : ℝ := t ^ β
      have hu_eq : |t| ^ β = u := hβ_even.pow_abs t
      have hu_ge : Real.sqrt lam ≤ u := ha_pow ▸ hu_eq ▸ pow_le_pow_left₀ ha_pos.le ht β
      have hu_exp : (u / Real.sqrt lam) ^ k ≤ Real.exp ((u - Real.sqrt lam) / 2) := by
        have hadd := Real.add_one_le_exp ((u - Real.sqrt lam) / Real.sqrt lam)
        rw [show (u - Real.sqrt lam) / Real.sqrt lam + 1 = u / Real.sqrt lam by
          field_simp [hsqrt_pos.ne']; ring] at hadd
        refine ((pow_le_pow_left₀ (div_nonneg (by rw [← hu_eq]; positivity) hsqrt_pos.le)
          hadd k).trans_eq (Real.exp_nat_mul _ k).symm).trans (Real.exp_le_exp.mpr ?_)
        have hk_half : (k : ℝ) / Real.sqrt lam ≤ 1 / 2 := (div_le_div_iff₀ hsqrt_pos two_pos).mpr
          (by linarith)
        nlinarith [sub_nonneg.mpr hu_ge, show (k : ℝ) * ((u - Real.sqrt lam) / Real.sqrt lam) =
          ((k : ℝ) / Real.sqrt lam) * (u - Real.sqrt lam) by ring]
      calc g t ≤ Real.exp (-psiGenNormal β t) * (u / Real.sqrt lam) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (hu_eq ▸ sum_deriv_psiGenNormal_tail_le hlam4 h2β_sqrt (ha_ge1.trans ht)) k)
              (Real.exp_pos _).le
        _ ≤ (Real.exp (-(u / 2)) * Real.exp ((u - Real.sqrt lam) / 2)) *
              (C₀ * Real.exp (-(1 / 2 * u))) := by
            refine (mul_le_mul_of_nonneg_left hu_exp (Real.exp_pos _).le).trans_eq ?_
            rw [hexp_eq, one_mul, show -(t ^ β) = -(u / 2) + -(1 / 2 * u) by dsimp [u]; ring,
              Real.exp_add]; ring
        _ = Real.exp (-Real.sqrt lam / 2) * fhalf t := by
            rw [← Real.exp_add]; dsimp [fhalf, u]; congr 2; ring
    have : ∀ j : ℕ, Continuous fun t : ℝ ↦
        |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ)) := fun j ↦
      ((hlog.smooth.continuous_iteratedDeriv j (by simp)).abs).div_const _
    have hg_cont : Continuous g := (Real.continuous_exp.comp hlog.smooth.continuous.neg).mul
      (by fun_prop)
    have hg_int_on : IntegrableOn g (goodSet (psiGenNormal β) n lam)ᶜ volume :=
      (hfhalf_int.const_mul _).integrableOn.mono' hg_cont.aestronglyMeasurable.restrict (by
        filter_upwards [ae_restrict_mem (measurableSet_goodSet hlog.smooth n lam).compl] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) k))]
        exact hg_pt t (hsub ht))
    have hIci_le : ∫ t in (goodSet (psiGenNormal β) n lam)ᶜ, g t ≤
        2 * Real.exp (-Real.sqrt lam / 2) * ∫ t in Set.Ici a, fhalf t := by
      have h1 := ((setIntegral_mono_ae_restrict hg_int_on (hfhalf_int.const_mul _).integrableOn
        (ae_restrict_of_forall_mem (measurableSet_goodSet hlog.smooth n lam).compl
          fun t ht ↦ hg_pt t (hsub ht))).trans (setIntegral_mono_set
        (hfhalf_int.const_mul _).integrableOn (ae_of_all _ fun _ ↦ by positivity)
        (Eventually.of_forall hsub))).trans (setIntegral_compl_abs_ge_le ha_pos
        (hfhalf_int.const_mul (Real.exp (-Real.sqrt lam / 2))) (fun _ ↦ by positivity)
        (fun t ↦ by dsimp [fhalf]; rw [hβ_even.neg_pow]) (Set.Subset.refl _))
      rw [integral_const_mul] at h1; linarith
    have hshift_f : ∫ t in Set.Ici a, fhalf t ≤
        Real.exp (-Real.sqrt lam / 2) * ∫ u in Set.Ici 0, fhalf u := by
      dsimp [fhalf]
      simpa [ha_pow, one_div, show -(2⁻¹ * Real.sqrt lam) = -Real.sqrt lam / 2 by ring] using
        integral_Ici_exp_neg_mul_pow_le hβ ha_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          hC0.le hfhalf_int
    have h2_pow : (2 : ℝ) ^ (1 / (β : ℝ)) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((div_le_one hp).mpr (by exact_mod_cast hβ))).trans_eq (Real.rpow_one 2)
    have h2_int : 2 * ∫ u in Set.Ici 0, fhalf u = 2 ^ (1 / (β : ℝ)) := by
      rw [two_mul_integral_Ici_zero_eq_integral hfhalf_int
        (fun t ↦ by dsimp [fhalf]; rw [hβ_even.neg_pow]), hfhalf_val]
    have hfin := hIci_le.trans (mul_le_mul_of_nonneg_left hshift_f (by positivity))
    rw [show 2 * Real.exp (-Real.sqrt lam / 2) * (Real.exp (-Real.sqrt lam / 2) *
        ∫ u in Set.Ici 0, fhalf u) = (Real.exp (-Real.sqrt lam / 2) *
          Real.exp (-Real.sqrt lam / 2)) * (2 * ∫ u in Set.Ici 0, fhalf u) by ring,
      ← Real.exp_add, show -Real.sqrt lam / 2 + -Real.sqrt lam / 2 = -Real.sqrt lam by ring,
      h2_int] at hfin
    exact hfin.trans (by nlinarith [Real.exp_pos (-Real.sqrt lam)])
  rw [truncErr_eq]; have hsSup_le : sSup ((fun k : ℕ ↦
      ∫ t in (goodSet (psiGenNormal β) n lam)ᶜ, Real.exp (-psiGenNormal β t) *
        (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ))) ^ k) '' Set.Icc 1 n) ≤
      2 * Real.exp (-Real.sqrt lam) :=
    Real.sSup_le (fun _ ⟨k, hk, hr⟩ ↦ hr ▸ htermk k hk) (by positivity)
  linarith

private lemma envBound_genNormal_pointwise {β n k : ℕ} (hβ : 0 < β) (hβ_even : Even β)
    (hn : 1 ≤ n) (hk : k ∈ Set.Icc 1 n) {lam : ℝ}
    (hlam : 4 * (n : ℝ) ^ 2 * (β : ℝ) ^ 2 ≤ lam) (t : ℝ) :
    Real.exp (-psiGenNormal β t + psiGenNormal β (t / 2)) *
        (1 + (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ))) ^ k) ≤ 3 := by
  have hb2 : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast two_le_of_pos_even hβ hβ_even
  obtain ⟨hk1, hkn⟩ := Set.mem_Icc.mp hk
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlam_pos : 0 < lam := by
    nlinarith [show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith, show (4 : ℝ) ≤ (β : ℝ) ^ 2 by nlinarith]
  have hexp_diff : Real.exp (-psiGenNormal β t + psiGenNormal β (t / 2)) ≤
      Real.exp (-(t ^ β / 2)) := by
    rw [psiGenNormal_eq, psiGenNormal_eq,
      show -(t ^ β - Real.log ((β : ℝ) / (2 * Real.Gamma (1 / (β : ℝ))))) +
        ((t / 2) ^ β - Real.log ((β : ℝ) / (2 * Real.Gamma (1 / (β : ℝ))))) =
        -(t ^ β * (1 - (2 : ℝ)⁻¹ ^ β)) by rw [div_pow, div_eq_mul_inv, inv_pow]; ring]
    have h2β : (2 : ℝ)⁻¹ ^ β ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ β)).trans (by norm_num)
    exact Real.exp_le_exp.mpr (by nlinarith [hβ_even.pow_nonneg t])
  have hexp_le_one : Real.exp (-psiGenNormal β t + psiGenNormal β (t / 2)) ≤ 1 :=
    hexp_diff.trans (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (hβ_even.pow_nonneg t) zero_le_two)))
  have hgeom_beta : ∑ j ∈ Finset.Icc 1 β, ((β : ℝ) / lam) ^ j ≤ 2 * ((β : ℝ) / lam) := by
    have hratio : (β : ℝ) / lam ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlam_pos two_pos]; nlinarith [show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith]
    refine (sum_Icc_pow_le (by positivity) (by linarith) β).trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ (β : ℝ) / lam by positivity]
  have hprod_le : Real.exp (-psiGenNormal β t + psiGenNormal β (t / 2)) *
      (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ))) ^ k ≤
      1 := by
    let S := ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j (psiGenNormal β) t| / (lam ^ j * (j ! : ℝ))
    rcases le_or_gt |t| 1 with ht1 | ht1
    · have hS1 : S ≤ 1 := (sum_deriv_psiGenNormal_le hlam_pos t).trans
        ((Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (abs_nonneg t) ht1)).trans (hgeom_beta.trans (by
          rw [mul_div_assoc', div_le_one hlam_pos]
          nlinarith [show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith])))
      exact (mul_le_mul hexp_le_one (pow_le_one₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hS1)
        (by positivity) zero_le_one).trans_eq (one_mul 1)
    · have hS_u : S ≤ (2 * (β : ℝ) / lam) * t ^ β := (sum_deriv_psiGenNormal_le hlam_pos t).trans
        (((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ht1.le
          (Nat.sub_le β j)).trans_eq (hβ_even.pow_abs t)) (by positivity)).trans_eq
          (Finset.sum_mul _ _ _).symm).trans (by
            simpa [mul_div_assoc'] using
              mul_le_mul_of_nonneg_right hgeom_beta (hβ_even.pow_nonneg t)))
      have hu_exp : (t ^ β) ^ k ≤ (2 * (k : ℝ)) ^ k * Real.exp (t ^ β / 2) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hp_k := pow_le_pow_left₀ (div_nonneg (hβ_even.pow_nonneg t) (by positivity))
          (by linarith [Real.add_one_le_exp (t ^ β / (2 * (k : ℝ)))] :
            t ^ β / (2 * (k : ℝ)) ≤ Real.exp (t ^ β / (2 * (k : ℝ)))) k
        rw [← Real.exp_nat_mul, show (k : ℝ) * (t ^ β / (2 * (k : ℝ))) = t ^ β / 2 by
          field_simp [hkpos.ne'], div_pow, div_le_iff₀ (by positivity)] at hp_k; linarith
      have h4βk : 4 * (β : ℝ) * (k : ℝ) ≤ lam := by
        have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        nlinarith [show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith, show (β : ℝ) ≤ (β : ℝ) ^ 2 by nlinarith]
      calc Real.exp (-psiGenNormal β t + psiGenNormal β (t / 2)) * S ^ k
          ≤ Real.exp (-(t ^ β / 2)) * ((2 * (β : ℝ) / lam) ^ k *
              ((2 * (k : ℝ)) ^ k * Real.exp (t ^ β / 2))) :=
            mul_le_mul hexp_diff (((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
              hS_u k).trans_eq (mul_pow _ _ k)).trans (mul_le_mul_of_nonneg_left hu_exp
                (by positivity))) (by positivity) (Real.exp_pos _).le
        _ = (4 * (β : ℝ) * (k : ℝ) / lam) ^ k := by
            rw [show Real.exp (-(t ^ β / 2)) * ((2 * (β : ℝ) / lam) ^ k * ((2 * (k : ℝ)) ^ k *
                  Real.exp (t ^ β / 2))) = (4 * (β : ℝ) * (k : ℝ) / lam) ^ k *
                  (Real.exp (-(t ^ β / 2)) * Real.exp (t ^ β / 2)) by
                  rw [show (4 * (β : ℝ) * (k : ℝ) / lam) ^ k =
                    (2 * (β : ℝ) / lam) ^ k * (2 * (k : ℝ)) ^ k by rw [← mul_pow]; ring_nf]; ring,
              ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hlam_pos).mpr h4βk)
  rw [mul_add, mul_one]; linarith

/-- Boundedness from above of the defining set of `envBound (psiGenNormal β) n lam`. -/
theorem bddAbove_envBound_genNormal {β n : ℕ} (hβ : 0 < β) (hβ_even : Even β) (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 4 * (n : ℝ) ^ 2 * (β : ℝ) ^ 2 ≤ lam) :
    BddAbove ((fun p : ℕ × ℝ ↦ Real.exp (-psiGenNormal β p.2 + psiGenNormal β (p.2 / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j (psiGenNormal β) p.2| / (lam ^ j * (j ! : ℝ))) ^ p.1)) ''
      (Set.Icc 1 n ×ˢ Set.univ)) :=
  ⟨3, fun _ ⟨p, hp, hr⟩ ↦
    hr ▸ envBound_genNormal_pointwise hβ hβ_even hn (Set.mem_prod.mp hp).1 hlam p.2⟩

/-- Envelope bound `envBound (psiGenNormal β) n lam ≤ 3` for `1 ≤ n` and
`4 * n ^ 2 * β ^ 2 ≤ lam`. -/
theorem envBound_genNormal_le {β n : ℕ} (hβ : 0 < β) (hβ_even : Even β) (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 4 * (n : ℝ) ^ 2 * (β : ℝ) ^ 2 ≤ lam) :
    envBound (psiGenNormal β) n lam ≤ 3 :=
  envBound_le_of_forall (by norm_num) fun _ hk t ↦
    envBound_genNormal_pointwise hβ hβ_even hn hk hlam t

/-! ### Corollary -/

/-- **Corollary `example:generalized-normal`** (Generalized normal target):
for every positive even integer $\beta$:
(a) `LogDensityAssumptions (psiGenNormal β) 1 (2 * β ^ 2)` holds;
(b) `truncErr (psiGenNormal β) n lam ≤ 3 * Real.exp (-Real.sqrt lam)`,
    `envBound (psiGenNormal β) n lam ≤ 3`, and `envBound`'s defining image is `BddAbove` for all
    `1 ≤ n` and `4 * n ^ 2 * β ^ 2 ≤ lam`;
(c) there exist universal positive constants `(C₁, C₂)` such that for every `ε ∈ (0, 1)`, `σ > 0`,
    and `τ ≥ C₁ * σ * β ^ 2 * (Real.log (C₂ / ε)) ^ 12`, the rejection-sampling kernel achieves
    uniform TV distance at most `ε` against `TauCeti.Probability.generalizedNormalMeasure θ τ β`. -/
theorem cor_generalized_normal :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {β : ℕ}, 0 < β → Even β →
        LogDensityAssumptions (psiGenNormal β) 1 (2 * (β : ℝ) ^ 2) ∧
        (∀ {n : ℕ} {lam : ℝ}, 1 ≤ n → 4 * (n : ℝ) ^ 2 * (β : ℝ) ^ 2 ≤ lam →
          truncErr (psiGenNormal β) n lam ≤ 3 * Real.exp (-Real.sqrt lam) ∧
          envBound (psiGenNormal β) n lam ≤ 3 ∧
          BddAbove ((fun p : ℕ × ℝ ↦ Real.exp (-psiGenNormal β p.2 + psiGenNormal β (p.2 / 2)) *
            (1 + (∑ j ∈ Finset.Icc 1 n,
              |iteratedDeriv j (psiGenNormal β) p.2| / (lam ^ j * (j ! : ℝ))) ^ p.1)) ''
            (Set.Icc 1 n ×ˢ Set.univ))) ∧
        ∀ {ε σ τ : ℝ}, 0 < ε → ε < 1 → 0 < σ →
          c₁ * σ * (β : ℝ) ^ 2 * (Real.log (c₂ / ε)) ^ 12 ≤ τ →
          ∃ N : ℕ, 1 ≤ N ∧ ∃ lam : ℝ, 0 < lam ∧
            let Titer := Nat.ceil (12 * Real.log (3 / ε))
            ∀ y₀ : ℝ,
              sSup ((fun θ : ℝ ↦ probTvDist
                ((gaussianSourceMeasure σ θ).bind
                  (rejKernel (locationProposalKernel (psiGenNormal β) τ)
                    (locationTargetDensity (psiGenNormal β) (2 * τ))
                    (truncSignedKernel N σ (locationTargetDensity (psiGenNormal β) τ))
                    (4 * envBound (psiGenNormal β) (2 * N) lam) y₀ Titer))
                (TauCeti.Probability.generalizedNormalMeasure θ τ (β : ℝ))) '' Set.univ) ≤ ε := by
  let B₁ : ℝ := constCB 1
  let c₂ : ℝ := max 36 (max (3 * B₁) (Real.exp B₁))
  let kN : ℝ := 8 * (Real.exp 1) ^ 4 + 1
  let c₁ : ℝ := 128 * Real.exp 1 * kN ^ 3
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨c₁, c₂, by positivity, hc₂_pos, fun {β} hβ hβ_even ↦ ?_⟩
  have hLog := logDensityAssumptions_genNormal hβ hβ_even
  refine ⟨hLog, fun {n} {lam} hn hlam ↦ ⟨truncErr_genNormal_le hβ hβ_even hn hlam,
      envBound_genNormal_le hβ hβ_even hn hlam, bddAbove_envBound_genNormal hβ hβ_even hn hlam⟩,
    fun {ε σ τ} hε0 hε1 hσ hτ_ge ↦ ?_⟩
  have hB3 : 3 < B₁ := three_lt_constCB 1
  let L : ℝ := Real.log (c₂ / ε)
  have hL_ge_B1 : B₁ ≤ L := (Real.log_exp B₁).symm ▸ Real.log_le_log (Real.exp_pos _)
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_div_self hc₂_pos.le hε0 hε1.le))
  have hL1 : 1 ≤ L := by linarith
  let N : ℕ := Nat.ceil (8 * (Real.exp 1) ^ 4 * L ^ 4)
  have h2e4 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := (by norm_num : (16 : ℝ) = 2 ^ 4) ▸
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
  have hN_ge_real : 8 * (Real.exp 1) ^ 4 * L ^ 4 ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt
    (by exact_mod_cast (lt_of_lt_of_le (by positivity) hN_ge_real : (0 : ℝ) < (N : ℝ)))
  have hN_ge : constCB 1 ≤ 2 * (N : ℝ) + 1 := by
    have hmul : B₁ ≤ 16 * (Real.exp 1) ^ 4 * L ^ 4 :=
      (hL_ge_B1.trans (le_self_pow₀ hL1 (by decide : 4 ≠ 0))).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    change B₁ ≤ 2 * (N : ℝ) + 1; linarith
  have hN_eps : (2 * Real.exp 1 * Real.log (3 * constCB 1 / ε)) ^ (2 * (1 + 1)) ≤
      2 * (N : ℝ) + 1 := by
    have hlog_pos : 0 < Real.log (3 * constCB 1 / ε) :=
      Real.log_pos (by rw [one_lt_div hε0]; change 3 * B₁ > ε; linarith)
    have hL_log3B : Real.log (3 * B₁ / ε) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε0.le)
    have hpow : (2 * Real.exp 1 * Real.log (3 * constCB 1 / ε)) ^ (2 * (1 + 1)) ≤
        16 * (Real.exp 1) ^ 4 * L ^ 4 := by
      rw [show (2 * Real.exp 1 * Real.log (3 * constCB 1 / ε)) ^ (2 * (1 + 1)) =
        16 * (Real.exp 1) ^ 4 * (Real.log (3 * B₁ / ε)) ^ 4 by ring]; gcongr
    linarith
  let lam : ℝ := 16 * (N : ℝ) ^ 2 * (β : ℝ) ^ 2
  have hlam_pos : 0 < lam := by positivity
  have hlam_2N : 4 * ((2 * N : ℕ) : ℝ) ^ 2 * (β : ℝ) ^ 2 ≤ lam := by
    push_cast; dsimp [lam]; linarith
  have h2N1 : 1 ≤ 2 * N := by omega
  have hτ_thm : 8 * Real.exp 1 * σ * max (2 * (β : ℝ) ^ 2) (lam * (N : ℝ)) ≤ τ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * (Real.exp 1) ^ 4 * L ^ 4)
    have hL4_ge1 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
    have hN_ub : (N : ℝ) ≤ kN * L ^ 4 := by dsimp [kN]; linarith
    have hN_real1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    rw [max_eq_right
      (by dsimp [lam]; nlinarith [sq_nonneg (β : ℝ), one_le_pow₀ (n := 3) hN_real1])]
    have hN3 : (N : ℝ) ^ 3 ≤ kN ^ 3 * L ^ 12 :=
      (pow_le_pow_left₀ (by positivity) hN_ub 3).trans_eq (by ring)
    calc 8 * Real.exp 1 * σ * (lam * (N : ℝ))
        = 128 * Real.exp 1 * σ * (β : ℝ) ^ 2 * (N : ℝ) ^ 3 := by dsimp [lam]; ring
      _ ≤ 128 * Real.exp 1 * σ * (β : ℝ) ^ 2 * (kN ^ 3 * L ^ 12) := by gcongr
      _ ≤ τ := (le_of_eq (by dsimp [c₁]; ring)).trans hτ_ge
  have herr_le : 4 * truncErr (psiGenNormal β) (2 * N) lam ≤ ε / 3 := by
    have htr := truncErr_genNormal_le hβ hβ_even h2N1 hlam_2N
    have hsqrt_lam : Real.sqrt lam = 4 * (N : ℝ) * (β : ℝ) := by
      dsimp [lam]; rw [show 16 * (N : ℝ) ^ 2 * (β : ℝ) ^ 2 = (4 * (N : ℝ) * (β : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hL_le_N : L ≤ (N : ℝ) := by
      nlinarith [le_self_pow₀ hL1 (by decide : 4 ≠ 0), hN_ge_real, h2e4]
    have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
    have hL_le_sqrt : Real.log (36 / ε) ≤ Real.sqrt lam := (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (le_max_left _ _) hε0.le)).trans
      (hL_le_N.trans (by rw [hsqrt_lam]; nlinarith))
    have hexp_le : Real.exp (-Real.sqrt lam) ≤ ε / 36 :=
      (Real.exp_le_exp.mpr (neg_le_neg hL_le_sqrt)).trans_eq (by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hε0.ne'])
    linarith
  have hbdd := bddAbove_envBound_genNormal hβ hβ_even h2N1 hlam_2N
  have henv3 := envBound_genNormal_le hβ hβ_even h2N1 hlam_2N
  have henv1 := one_le_envBound h2N1 hlam_pos.le hbdd
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_thm
  refine ⟨N, hN1, lam, hlam_pos, fun y₀ ↦ ?_⟩
  let Titer := Nat.ceil (12 * Real.log (3 / ε))
  have hthm := thm_non_gaussian_part2 hLog hσ hlam_pos hε0 hε1 hN_ge hN_eps hτ_thm hbdd y₀ Titer
  have hlog3 : 0 < Real.log (3 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have henv12 : 4 * envBound (psiGenNormal β) (2 * N) lam ≤ 12 := by linarith
  have hT_div : Real.log (3 / ε) ≤ (Titer : ℝ) / (4 * envBound (psiGenNormal β) (2 * N) lam) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith [Nat.le_ceil (12 * Real.log (3 / ε))])
  have hexp_T : Real.exp (-(Titer : ℝ) / (4 * envBound (psiGenNormal β) (2 * N) lam)) ≤ ε / 3 :=
    (Real.exp_le_exp.mpr (show -(Titer : ℝ) / (4 * envBound (psiGenNormal β) (2 * N) lam) ≤
        -Real.log (3 / ε) by rw [neg_div]; exact neg_le_neg hT_div)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hε0.ne'])
  simp_rw [← locationTargetMeasure_genNormal_eq hβ hβ_even hτ_pos]; linarith

end Papers.arxiv_2510_07250
