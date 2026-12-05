module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2505_14392.BaseSums

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Watson and Whipple–Thomae `${}_3F_2(1)$` Hypergeometric Evaluators

This module proves in Lean with standard axioms the Watson and Whipple–Thomae `${}_3F_2(1)$`
evaluations required by John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`):

1. **Watson's `${}_3F_2(1, 1, r; 2, r / 2 + 1; 1)$` summation** (`hasSum_watson_one_one_r`) for
   `0 < r < 2`, `r ≠ 1`, proved by Tonelli double-integration of Euler's Beta kernel and the
   unit-interval cotangent difference integral `Real.integral_rpow_sub_neg_sub_one_div_one_sub_Ioo`,
   together with specializations at `r = 1 / 3`, `1 / 2`, `2 / 3`, and `3 / 2`.
2. **Chebyshev–ODE `${}_2F_1$` and Whipple–Thomae `${}_3F_2(1)$` evaluators**:
   - Chebyshev ODE uniqueness for `₂F₁(-α, α; 1/2; sin² θ) = cos (2αθ)` and
     `₂F₁(α, 1 - α; 3/2; sin² θ) = sin ((1 - 2α)θ) / ((1 - 2α) sin θ)` on `θ ∈ (0, π / 2)`;
   - Double-sum Thomae transformation against Gauss's `${}_2F_1(1)$` identity yielding
     `hasSum_ex42_hypergeom` (`∑ (1/2)_k² / ((7/6)_k (11/6)_k) = 5 / 4`) and
     `hasSum_ex85_hypergeom` (`∑ (1/2)_k (-1/2)_k / ((1/3)_k (5/3)_k) = (16 - 8√3) / 7`).

## Main declarations

* `hasSum_watson_one_one_r`, `hasSum_watson_one_third`, `hasSum_watson_one_half`,
  `hasSum_watson_two_thirds`, `hasSum_watson_three_halves`.
* `hasSum_ex42_hypergeom`, `hasSum_ex85_hypergeom`.

## Source correspondence

* Supports the Watson-type and Whipple-type `${}_3F_2(1)$` base evaluations in
  `arXiv:2505.14392v1`, Section 4 and Section 5 (Examples 34, 36, 42, 43, 45, 76, 85).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2505_14392

private lemma ascPochhammer_eval_pos_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma neg_one_pow_mul_ringChoose_neg' (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff hn_ne).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma ofReal_integral_Ioo_eq_lintegral {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioo 0 b))
    (hf_nn : ∀ x ∈ Set.Ioo 0 b, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in (0 : ℝ)..b, f x) =
      ∫⁻ x in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (f x) := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hf_nn x hx
  rw [intervalIntegral.integral_of_le hb, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hae]

private lemma hasSum_of_ofReal_tsum {f : ℕ → ℝ} {S : ℝ} (hnn : ∀ n, 0 ≤ f n) (hS : 0 ≤ S)
    (h : ∑' n : ℕ, ENNReal.ofReal (f n) = ENNReal.ofReal S) : HasSum f S := by
  let fNN : ℕ → ℝ≥0 := fun n ↦ ⟨f n, hnn n⟩
  have hne : (∑' n : ℕ, (fNN n : ℝ≥0∞)) ≠ ⊤ := by
    have heq : (∑' n : ℕ, (fNN n : ℝ≥0∞)) = ∑' n : ℕ, ENNReal.ofReal (f n) :=
      tsum_congr fun n ↦ (ENNReal.ofReal_eq_coe_nnreal (hnn n)).symm
    rw [heq, h]
    exact ENNReal.ofReal_ne_top
  have hsum_nn : Summable fNN := ENNReal.tsum_coe_ne_top_iff_summable.mp hne
  have hsum : Summable f := NNReal.summable_coe.mpr hsum_nn
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) hS).mp h) ▸ hsum.hasSum

private lemma ascPochhammer_nat_add_one_mul_factorial (a b : ℕ) :
    (ascPochhammer ℝ b).eval ((a : ℝ) + 1) * (a ! : ℝ) = ((a + b)! : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial a,
    ← Gamma_add_nat_eq (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) b,
    show (a : ℝ) + 1 + b = ((a + b : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]

private lemma summable_prod_of_summable_row (g : ℕ → ℕ → ℝ) (hnn : ∀ m n, 0 ≤ g m n)
    (hrow : ∀ m, Summable (fun n ↦ g m n))
    (hsum : Summable (fun m ↦ ∑' n, g m n)) :
    Summable (fun p : ℕ × ℕ ↦ g p.1 p.2) := by
  refine summable_of_sum_le (c := ∑' m, ∑' n, g m n) (fun p ↦ hnn p.1 p.2) (fun s ↦ ?_)
  classical
  let S1 := s.image Prod.fst
  let S2 := s.image Prod.snd
  have hs_sub : s ⊆ S1 ×ˢ S2 := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    ∑ p ∈ s, g p.1 p.2
        ≤ ∑ p ∈ S1 ×ˢ S2, g p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun p _ _ ↦ hnn p.1 p.2
    _ = ∑ m ∈ S1, ∑ n ∈ S2, g m n := Finset.sum_product ..
    _ ≤ ∑ m ∈ S1, ∑' n : ℕ, g m n := Finset.sum_le_sum fun m _ ↦
          Summable.sum_le_tsum S2 (fun n _ ↦ hnn m n) (hrow m)
    _ ≤ ∑' m : ℕ, ∑' n : ℕ, g m n :=
          Summable.sum_le_tsum S1 (fun m _ ↦ tsum_nonneg fun n ↦ hnn m n) hsum

private lemma hasSum_col_of_summable_prod (T : ℕ → ℕ → ℝ) {r c : ℕ → ℝ} {S : ℝ}
    (hsumm : Summable (fun p : ℕ × ℕ ↦ T p.1 p.2))
    (hrow : ∀ m, HasSum (fun n ↦ T m n) (r m))
    (hcol : ∀ n, HasSum (fun m ↦ T m n) (c n))
    (hrS : HasSum r S) : HasSum c S := by
  have hprod : HasSum (fun p : ℕ × ℕ ↦ T p.1 p.2) S :=
    ((hsumm.hasSum.prod_fiberwise hrow).unique hrS) ▸ hsumm.hasSum
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod).prod_fiberwise hcol

private lemma sin_pos_of_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma sin_lt_one_of_Ioo_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.sin θ < 1 := by
  simpa only [Real.sin_pi_div_two] using
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) le_rfl hθ.2

private lemma hasSum_gauss_nat_add_one (a b : ℝ) (q : ℕ) (hs : 0 < (q : ℝ) + 1 - a - b) :
    HasSum
      (fun m : ℕ ↦
        (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ m).eval b /
          ((m ! : ℝ) * ((q + m)! : ℝ)))
      (Real.Gamma ((q : ℝ) + 1 - a - b) /
        (Real.Gamma ((q : ℝ) + 1 - a) * Real.Gamma ((q : ℝ) + 1 - b))) := by
  have hg := (Real.hasSum_ordinaryHypergeometricCoefficient (a := a) (b := b)
    (c := (q : ℝ) + 1) (fun k ↦ by positivity) hs).div_const (q ! : ℝ)
  have hq_ne : (q ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  have hval : Real.Gamma ((q : ℝ) + 1) * Real.Gamma ((q : ℝ) + 1 - a - b) /
      (Real.Gamma ((q : ℝ) + 1 - a) * Real.Gamma ((q : ℝ) + 1 - b)) / (q ! : ℝ) =
      Real.Gamma ((q : ℝ) + 1 - a - b) /
        (Real.Gamma ((q : ℝ) + 1 - a) * Real.Gamma ((q : ℝ) + 1 - b)) := by
    rw [Real.Gamma_nat_eq_factorial]
    field_simp [hq_ne]
  rw [hval] at hg
  refine hg.congr_fun fun m ↦ ?_
  simp only [ordinaryHypergeometricCoefficient]
  have hpoch := ascPochhammer_nat_add_one_mul_factorial q m
  have hpoch_ne : (ascPochhammer ℝ m).eval ((q : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by positivity) m).ne'
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← hpoch]
  field_simp [hq_ne, hpoch_ne, hm_ne]

/-! ### 1. Watson `${}_3F_2(1, 1, r; 2, r/2 + 1; 1)$` Evaluator -/

/-- **Watson `${}_3F_2(1, 1, r; 2, r/2 + 1; 1)$` summation** for `0 < r < 2`, `r ≠ 1`:
`∑' k : ℕ, (r)_k / ((k + 1) * (r / 2 + 1)_k) = π * r / (2 * (1 - r) * tan (π * r / 2))`. -/
theorem hasSum_watson_one_one_r {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (hr1 : r ≠ 1) :
    HasSum
      (fun k : ℕ ↦
        (ascPochhammer ℝ k).eval r / (((k : ℝ) + 1) * (ascPochhammer ℝ k).eval (r / 2 + 1)))
      (Real.pi * r / (2 * (1 - r) * Real.tan (Real.pi * r / 2))) := by
  let f : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval r / (((k : ℝ) + 1) * (ascPochhammer ℝ k).eval (r / 2 + 1))
  have hr2_pos : 0 < r / 2 := by positivity
  have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ by
    dsimp only [f]
    have h1 := ascPochhammer_eval_pos_of_pos hr0 k
    have h2 := ascPochhammer_eval_pos_of_pos (by positivity : 0 < r / 2 + 1) k
    positivity
  let c : ℝ := r / 2 - 1
  have hc0 : -1 < c := by dsimp only [c]; linarith
  have hc1 : c < 0 := by dsimp only [c]; linarith
  have hofReal_tsum : ∑' k : ℕ, ENNReal.ofReal (f k) =
      ENNReal.ofReal (Real.pi * r / (2 * (1 - r) * Real.tan (Real.pi * r / 2))) := by
    let g : ℕ → ℝ × ℝ → ℝ := fun k p ↦
      (ascPochhammer ℝ k).eval r / (k ! : ℝ) * (p.1 * p.2) ^ k * (1 - p.2) ^ (r / 2 - 1)
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal (f k) =
          ENNReal.ofReal (r / 2) *
            ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g k (x, t)) := by
      intro k
      have hx_int : ∫ x in (0 : ℝ)..1, x ^ k = 1 / ((k : ℝ) + 1) := by
        rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, one_div]
      have ht_int : ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ (r / 2 - 1) =
          (k ! : ℝ) / (r / 2 * (ascPochhammer ℝ k).eval (r / 2 + 1)) := by
        have hb := TauCeti.integral_rpow_mul_one_sub_rpow (a := (k : ℝ) + 1) (b := r / 2)
          (by positivity) hr2_pos
        have heq_fun : ∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ (r / 2 - 1) =
            ∫ t in (0 : ℝ)..1, t ^ ((k : ℝ) + 1 - 1) * (1 - t) ^ (r / 2 - 1) :=
          intervalIntegral.integral_congr fun t _ ↦ by
            rw [add_sub_cancel_right, Real.rpow_natCast]
        rw [heq_fun, hb, ProbabilityTheory.beta]
        have hG1 : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := Real.Gamma_nat_eq_factorial k
        have hGr2 : Real.Gamma (r / 2) ≠ 0 := (Real.Gamma_pos_of_pos hr2_pos).ne'
        have hGsum : Real.Gamma ((k : ℝ) + 1 + r / 2) =
            r / 2 * (ascPochhammer ℝ k).eval (r / 2 + 1) * Real.Gamma (r / 2) := by
          have harg : (k : ℝ) + 1 + r / 2 = (r / 2 + 1) + k := by ring
          rw [harg, Gamma_add_nat_eq (fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) k,
            Real.Gamma_add_one hr2_pos.ne']
          ring
        rw [hG1, hGsum]
        field_simp [hGr2]
      have hint_prod :
          (r / 2) * ((ascPochhammer ℝ k).eval r / (k ! : ℝ) *
            ((1 / ((k : ℝ) + 1)) *
              ((k ! : ℝ) / (r / 2 * (ascPochhammer ℝ k).eval (r / 2 + 1))))) =
          f k := by
        have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hpoch_ne : (ascPochhammer ℝ k).eval (r / 2 + 1) ≠ 0 :=
          (ascPochhammer_eval_pos_of_pos (by positivity : 0 < r / 2 + 1) k).ne'
        dsimp only [f]
        field_simp [hk_ne, hpoch_ne, hr2_pos.ne']
      have hx_le : ENNReal.ofReal (1 / ((k : ℝ) + 1)) =
          ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ k) := by
        rw [← hx_int]
        exact ofReal_integral_Ioo_eq_lintegral zero_le_one
          ((continuous_pow k).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (fun x hx ↦ pow_nonneg hx.1.le _)
      have ht_le : ENNReal.ofReal ((k ! : ℝ) / (r / 2 * (ascPochhammer ℝ k).eval (r / 2 + 1))) =
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k * (1 - t) ^ (r / 2 - 1)) := by
        have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ k * (1 - t) ^ (r / 2 - 1))
            (Set.Ioo (0 : ℝ) 1) := by
          have hii := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
            (a := (k : ℝ) + 1) (b := r / 2)).mpr ⟨by positivity, hr2_pos⟩
          refine hii.congr_fun ?_ measurableSet_Ioo
          intro t _
          dsimp only
          rw [add_sub_cancel_right, Real.rpow_natCast]
        rw [← ht_int]
        exact ofReal_integral_Ioo_eq_lintegral zero_le_one hint_t fun t ht ↦
          mul_nonneg (pow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      have hconst_nn : 0 ≤ (ascPochhammer ℝ k).eval r / (k ! : ℝ) :=
        div_nonneg (ascPochhammer_eval_pos_of_pos hr0 k).le (by positivity)
      have hx_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (x ^ k) *
            ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((ascPochhammer ℝ k).eval r / (k ! : ℝ) *
                t ^ k * (1 - t) ^ (r / 2 - 1)) =
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g k (x, t)) := by
        intro x hx
        have hc_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (x ^ k) *
              ENNReal.ofReal ((ascPochhammer ℝ k).eval r / (k ! : ℝ) *
                t ^ k * (1 - t) ^ (r / 2 - 1)) =
            ENNReal.ofReal (g k (x, t)) := by
          intro t _
          rw [← ENNReal.ofReal_mul (pow_nonneg hx.1.le _)]
          congr 1
          dsimp only [g]
          rw [mul_pow]
          ring
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hc_eq t ht
      calc
        ENNReal.ofReal (f k)
            = ENNReal.ofReal ((r / 2) * ((ascPochhammer ℝ k).eval r / (k ! : ℝ) *
                ((1 / ((k : ℝ) + 1)) *
                  ((k ! : ℝ) / (r / 2 * (ascPochhammer ℝ k).eval (r / 2 + 1)))))) := by
              rw [hint_prod]
        _ = ENNReal.ofReal (r / 2) * (ENNReal.ofReal ((ascPochhammer ℝ k).eval r / (k ! : ℝ)) *
              (ENNReal.ofReal (1 / ((k : ℝ) + 1)) *
                ENNReal.ofReal ((k ! : ℝ) / (r / 2 * (ascPochhammer ℝ k).eval (r / 2 + 1))))) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hconst_nn,
                ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (r / 2) *
              ((∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ k)) *
                (ENNReal.ofReal ((ascPochhammer ℝ k).eval r / (k ! : ℝ)) *
                  ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ k * (1 - t) ^ (r / 2 - 1)))) := by
              rw [hx_le, ht_le,
                mul_left_comm (ENNReal.ofReal ((ascPochhammer ℝ k).eval r / (k ! : ℝ)))]
        _ = ENNReal.ofReal (r / 2) *
              ((∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ k)) *
                (∫⁻ t in Set.Ioo (0 : ℝ) 1,
                  ENNReal.ofReal ((ascPochhammer ℝ k).eval r / (k ! : ℝ) *
                    t ^ k * (1 - t) ^ (r / 2 - 1)))) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              congr 2
              refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
              rw [← ENNReal.ofReal_mul hconst_nn]
              congr 1; ring
        _ = ENNReal.ofReal (r / 2) *
              ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ k) *
                (∫⁻ t in Set.Ioo (0 : ℝ) 1,
                  ENNReal.ofReal ((ascPochhammer ℝ k).eval r / (k ! : ℝ) *
                    t ^ k * (1 - t) ^ (r / 2 - 1))) := by
              rw [lintegral_mul_const _ ((continuous_pow k).measurable.ennreal_ofReal)]
        _ = ENNReal.ofReal (r / 2) *
              ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal (g k (x, t)) := by
              congr 1
              exact setLIntegral_congr_fun measurableSet_Ioo hx_eq
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hg_meas : ∀ k : ℕ, Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g k p)) := fun k ↦
      Measurable.ennreal_ofReal <|
        ((measurable_const.mul ((measurable_fst.mul measurable_snd).pow_const k)).mul
          ((measurable_const.sub measurable_snd).pow_const (r / 2 - 1)))
    have hinner_meas : ∀ k : ℕ,
        Measurable (fun x : ℝ ↦ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g k (x, t))) := fun k ↦
      (hg_meas k).lintegral_prod_right'
    rw [← lintegral_tsum (fun k ↦ (hinner_meas k).aemeasurable)]
    have hsum_inner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (∑' k : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g k (x, t))) =
          ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - t) ^ (r / 2 - 1) * (1 - x * t) ^ (-r)) := by
      intro x hx
      have hmeas_t : ∀ k : ℕ,
          AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (g k (x, t)))
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun k ↦ by
        refine (Measurable.ennreal_ofReal ?_).aemeasurable
        dsimp only [g]
        exact ((measurable_const.mul ((measurable_const.mul measurable_id).pow_const k)).mul
          ((measurable_const.sub measurable_id).pow_const (r / 2 - 1)))
      rw [← lintegral_tsum hmeas_t]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hxt : |x * t| < 1 := by
        rw [abs_of_pos (mul_pos hx.1 ht.1)]
        nlinarith [hx.1, hx.2, ht.1, ht.2]
      have hbin : HasSum (fun k : ℕ ↦ g k (x, t)) ((1 - t) ^ (r / 2 - 1) * (1 - x * t) ^ (-r)) := by
        have h1 : HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval r / (k ! : ℝ) * (x * t) ^ k)
            ((1 - x * t) ^ (-r)) := by
          have hy : -(x * t) ∈ Metric.eball (0 : ℝ) 1 := by
            rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
            exact ENNReal.ofReal_lt_one.mpr hxt
          have hb := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -r)).hasSum hy
          rw [zero_add, ← sub_eq_add_neg] at hb
          refine hb.congr_fun fun k ↦ ?_
          simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
          rw [show Ring.choose (-r) k * (-(x * t)) ^ k =
              ((-1 : ℝ) ^ k * Ring.choose (-r) k) * (x * t) ^ k by ring,
            neg_one_pow_mul_ringChoose_neg']
        refine (h1.mul_left ((1 - t) ^ (r / 2 - 1))).congr_fun fun k ↦ ?_
        dsimp only [g]
        ring
      have hnn_g : ∀ k : ℕ, 0 ≤ g k (x, t) := fun k ↦ by
        dsimp only [g]
        exact mul_nonneg (mul_nonneg (div_nonneg (ascPochhammer_eval_pos_of_pos hr0 k).le
          (by positivity)) (pow_nonneg (mul_nonneg hx.1.le ht.1.le) _))
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn_g hbin.summable, hbin.tsum_eq]
    rw [setLIntegral_congr_fun measurableSet_Ioo hsum_inner]
    have hswap :
        ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - t) ^ (r / 2 - 1) * (1 - x * t) ^ (-r)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - t) ^ (r / 2 - 1) * (1 - x * t) ^ (-r)) := by
      refine lintegral_lintegral_swap ?_
      refine (Measurable.ennreal_ofReal ?_).aemeasurable
      exact ((measurable_const.sub measurable_snd).pow_const _).mul
        ((measurable_const.sub (measurable_fst.mul measurable_snd)).pow_const _)
    rw [hswap]
    have hinner_x : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - t) ^ (r / 2 - 1) * (1 - x * t) ^ (-r))) =
          ENNReal.ofReal ((1 - t) ^ (r / 2 - 1) * ((1 - (1 - t) ^ (1 - r)) / ((1 - r) * t))) := by
      intro t ht
      have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2
      have hc_x : ContinuousOn (fun x : ℝ ↦ (1 - t) ^ (r / 2 - 1) * (1 - x * t) ^ (-r))
          (Set.Icc 0 1) := by
        refine continuousOn_const.mul (ContinuousOn.rpow_const
          (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) fun x hx ↦ Or.inl ?_)
        nlinarith [hx.1, hx.2, ht.1, ht.2]
      have hftc : ∫ x in (0 : ℝ)..1, (1 - x * t) ^ (-r) =
          (1 - (1 - t) ^ (1 - r)) / ((1 - r) * t) := by
        let F : ℝ → ℝ := fun x ↦ -(1 - x * t) ^ (1 - r) / ((1 - r) * t)
        have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - x * t) ^ (-r)) x := by
          intro x hx
          rw [Set.uIcc_of_le zero_le_one] at hx
          have hpos : 0 < 1 - x * t := by nlinarith [hx.1, hx.2, ht.1, ht.2]
          have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u * t) (-t) x := by
            simpa using ((hasDerivAt_id x).mul_const t).const_sub 1
          have h2 := h1.rpow_const (p := 1 - r) (Or.inl hpos.ne')
          have h3 := (h2.neg).div_const ((1 - r) * t)
          refine h3.congr_deriv ?_
          rw [show (1 - r) - 1 = -r by ring]
          field_simp [h1r_ne, ht.1.ne']
        have hc0 : ContinuousOn (fun x : ℝ ↦ (1 - x * t) ^ (-r)) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          refine ContinuousOn.rpow_const
            (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) fun x hx ↦ Or.inl ?_
          nlinarith [hx.1, hx.2, ht.1, ht.2]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc0.intervalIntegrable]
        dsimp only [F]
        norm_num
        field_simp [h1r_ne, ht.1.ne']
        ring
      have hfull_int : ∫ x in (0 : ℝ)..1, (1 - t) ^ (r / 2 - 1) * (1 - x * t) ^ (-r) =
          (1 - t) ^ (r / 2 - 1) * ((1 - (1 - t) ^ (1 - r)) / ((1 - r) * t)) := by
        rw [intervalIntegral.integral_const_mul, hftc]
      rw [← hfull_int, ofReal_integral_Ioo_eq_lintegral zero_le_one
        (hc_x.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)]
      intro x hx
      have hpos : 0 < 1 - x * t := by nlinarith [hx.1, hx.2, ht.1, ht.2]
      exact mul_nonneg (Real.rpow_nonneg h1mt_pos.le _) (Real.rpow_nonneg hpos.le _)
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner_x]
    let kCot : ℝ → ℝ := fun u ↦ (u ^ c - u ^ (-c - 1)) / (1 - u)
    have hcot_int : IntegrableOn kCot (Set.Ioo (0 : ℝ) 1) :=
      Real.integrableOn_rpow_sub_rpow_div_one_sub_Ioo hc0 (by linarith)
    have heval_cot : ∫ u in Set.Ioo (0 : ℝ) 1, kCot u = Real.pi * Real.cot (Real.pi * c) :=
      Real.integral_rpow_sub_neg_sub_one_div_one_sub_Ioo hc0 hc1
    have hint_interval : IntervalIntegrable kCot volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hcot_int
    have hint_comp_int : IntervalIntegrable (fun t : ℝ ↦ kCot (1 - t)) volume 0 1 := by
      simpa only [sub_zero, sub_self] using (hint_interval.comp_sub_left 1).symm
    have hint_comp : IntegrableOn (fun t : ℝ ↦ kCot (1 - t)) (Set.Ioo (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_comp_int
    have hcongr_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) ^ (r / 2 - 1) * ((1 - (1 - t) ^ (1 - r)) / ((1 - r) * t)) =
        (1 - r)⁻¹ * kCot (1 - t) := by
      intro t ht
      have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
      dsimp only [kCot, c]
      rw [show 1 - (1 - t) = t by ring, ← mul_div_assoc]
      have heq1 : (1 - t) ^ (r / 2 - 1) * (1 - (1 - t) ^ (1 - r)) =
          (1 - t) ^ (r / 2 - 1) - (1 - t) ^ (-(r / 2 - 1) - 1) := by
        rw [mul_sub, mul_one]
        congr 1
        rw [← Real.rpow_add h1mt]
        congr 1; ring
      rw [heq1]
      field_simp [h1r_ne, ht.1.ne']
    have hint_t : IntegrableOn
        (fun t : ℝ ↦ (1 - t) ^ (r / 2 - 1) * ((1 - (1 - t) ^ (1 - r)) / ((1 - r) * t)))
        (Set.Ioo (0 : ℝ) 1) :=
      IntegrableOn.congr_fun (hint_comp.const_mul (1 - r)⁻¹)
        (fun t ht ↦ (hcongr_t t ht).symm) measurableSet_Ioo
    have hnn_t : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun t : ℝ ↦ (1 - t) ^ (r / 2 - 1) * ((1 - (1 - t) ^ (1 - r)) / ((1 - r) * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
      have h1mt_le : 1 - t < 1 := by linarith [ht.1]
      have hratio : 0 ≤ (1 - (1 - t) ^ (1 - r)) / ((1 - r) * t) := by
        by_cases hr_lt : r < 1
        · have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
          have hpow : (1 - t) ^ (1 - r) < 1 := Real.rpow_lt_one h1mt.le h1mt_le h1r
          exact div_nonneg (sub_nonneg.mpr hpow.le) (mul_nonneg h1r.le ht.1.le)
        · have h1r : 1 - r < 0 := sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hr_lt) hr1.symm)
          have hpow : 1 ≤ (1 - t) ^ (1 - r) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1mt h1mt_le.le h1r.le
          exact div_nonneg_of_nonpos (sub_nonpos.mpr hpow)
            (mul_nonpos_of_nonpos_of_nonneg h1r.le ht.1.le)
      exact mul_nonneg (Real.rpow_nonneg h1mt.le _) hratio
    have hcomp_eval : ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) ^ (r / 2 - 1) * ((1 - (1 - t) ^ (1 - r)) / ((1 - r) * t)) =
        Real.pi / ((1 - r) * Real.tan (Real.pi * r / 2)) := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr_t,
        MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left kCot 1]
      simp only [sub_zero, sub_self, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, heval_cot]
      have hcot_eq : Real.cot (Real.pi * c) = (Real.tan (Real.pi * r / 2))⁻¹ := by
        dsimp only [c]
        rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]
        have harg : Real.pi * (r / 2 - 1) = Real.pi * r / 2 - Real.pi := by ring
        rw [harg, Real.cos_sub_pi, Real.sin_sub_pi, neg_div_neg_eq]
      rw [hcot_eq]
      field_simp [h1r_ne]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_t hnn_t, hcomp_eval,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_mul_div_comm]
    congr 1 <;> ring
  have hrhs_nn : 0 ≤ Real.pi * r / (2 * (1 - r) * Real.tan (Real.pi * r / 2)) := by
    by_cases hr_lt : r < 1
    · have h1 : 0 < 1 - r := sub_pos.mpr hr_lt
      have h2 : 0 < Real.tan (Real.pi * r / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])
      positivity
    · have hr_gt : 1 < r := lt_of_le_of_ne (not_lt.mp hr_lt) hr1.symm
      have h1 : 1 - r < 0 := sub_neg.mpr hr_gt
      have h2 : Real.tan (Real.pi * r / 2) < 0 := by
        rw [Real.tan_eq_sin_div_cos]
        have hs : 0 < Real.sin (Real.pi * r / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        have hc : Real.cos (Real.pi * r / 2) < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos])
        exact div_neg_of_pos_of_neg hs hc
      exact div_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos (by linarith) h2.le)
  exact hasSum_of_ofReal_tsum (fun k ↦ (hf_pos k).le) hrhs_nn hofReal_tsum

/-- Specialization of Watson's sum at `r = 1 / 3`:
`∑' k : ℕ, (1/3)_k / ((k + 1) * (7/6)_k) = √3 * π / 4`. -/
theorem hasSum_watson_one_third :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval (1 / 3 : ℝ) /
      (((k : ℝ) + 1) * (ascPochhammer ℝ k).eval (7 / 6 : ℝ))) (Real.sqrt 3 * Real.pi / 4) := by
  have h := hasSum_watson_one_one_r (r := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 3 : ℝ) / 2 + 1 = 7 / 6 by norm_num,
    show Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 6 by ring, Real.tan_pi_div_six] at h
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rwa [show Real.pi * (1 / 3) / (2 * (1 - 1 / 3) * (1 / Real.sqrt 3)) =
    Real.sqrt 3 * Real.pi / 4 by field_simp [h3]; ring] at h

/-- Specialization of Watson's sum at `r = 1 / 2`:
`∑' k : ℕ, (1/2)_k / ((k + 1) * (5/4)_k) = π / 2`. -/
theorem hasSum_watson_one_half :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval (1 / 2 : ℝ) /
      (((k : ℝ) + 1) * (ascPochhammer ℝ k).eval (5 / 4 : ℝ))) (Real.pi / 2) := by
  have h := hasSum_watson_one_one_r (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) / 2 + 1 = 5 / 4 by norm_num,
    show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four] at h
  rwa [show Real.pi * (1 / 2) / (2 * (1 - 1 / 2) * 1) = Real.pi / 2 by ring] at h

/-- Specialization of Watson's sum at `r = 2 / 3`:
`∑' k : ℕ, (2/3)_k / ((k + 1) * (4/3)_k) = π / √3`. -/
theorem hasSum_watson_two_thirds :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval (2 / 3 : ℝ) /
      (((k : ℝ) + 1) * (ascPochhammer ℝ k).eval (4 / 3 : ℝ))) (Real.pi / Real.sqrt 3) := by
  have h := hasSum_watson_one_one_r (r := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 / 3 : ℝ) / 2 + 1 = 4 / 3 by norm_num,
    show Real.pi * (2 / 3 : ℝ) / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three] at h
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rwa [show Real.pi * (2 / 3) / (2 * (1 - 2 / 3) * Real.sqrt 3) =
    Real.pi / Real.sqrt 3 by field_simp [h3]; ring] at h

/-- Specialization of Watson's sum at `r = 3 / 2`:
`∑' k : ℕ, (3/2)_k / ((k + 1) * (7/4)_k) = 3 * π / 2`. -/
theorem hasSum_watson_three_halves :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval (3 / 2 : ℝ) /
      (((k : ℝ) + 1) * (ascPochhammer ℝ k).eval (7 / 4 : ℝ))) (3 * Real.pi / 2) := by
  have h := hasSum_watson_one_one_r (r := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (3 / 2 : ℝ) / 2 + 1 = 7 / 4 by norm_num,
    show Real.pi * (3 / 2 : ℝ) / 2 = Real.pi - Real.pi / 4 by ring,
    Real.tan_pi_sub, Real.tan_pi_div_four] at h
  rwa [show Real.pi * (3 / 2) / (2 * (1 - 3 / 2) * -1) = 3 * Real.pi / 2 by ring] at h

/-! ### 2. Chebyshev-ODE Evaluators for `${}_2F_1$` and Thomae–Whipple `${}_3F_2(1)$` -/

/-- Uniqueness for the Chebyshev differential equation `(1 - t²) D''(t) - t D'(t) + λ² D(t) = 0`
on `(-1, 1)` with `D(0) = 0`, `D'(0) = 0` and `λ ≠ 0`. -/
private lemma chebyshev_ode_unique {D D' D'' : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (hD : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt D (D' t) t)
    (hD' : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt D' (D'' t) t)
    (hode : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (1 - t ^ 2) * D'' t - t * D' t + lam ^ 2 * D t = 0)
    (hD0 : D 0 = 0) (hD'0 : D' 0 = 0) :
    ∀ t ∈ Set.Ioo (-1 : ℝ) 1, D t = 0 := by
  let E : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * (D' t * D' t) + lam ^ 2 * (D t * D t)
  have hE_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt E 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
    have h2 := ((hD' t ht).mul (hD' t ht)).congr_deriv (show D'' t * D' t + D' t * D'' t =
      2 * D' t * D'' t by ring)
    have h3 := ((hD t ht).mul (hD t ht)).congr_deriv (show D' t * D t + D t * D' t =
      2 * D t * D' t by ring)
    have hE' := (h1.mul h2).add (h3.const_mul (lam ^ 2))
    refine hE'.congr_deriv ?_
    have hode_t := hode t ht
    calc
      (-2 * t) * (D' t * D' t) + (1 - t ^ 2) * (2 * D' t * D'' t) + lam ^ 2 * (2 * D t * D' t)
          = 2 * D' t * ((1 - t ^ 2) * D'' t - t * D' t + lam ^ 2 * D t) := by ring
      _ = 0 := by rw [hode_t, mul_zero]
  have hE_diff : DifferentiableOn ℝ E (Set.Ioo (-1 : ℝ) 1) :=
    fun t ht ↦ (hE_deriv t ht).differentiableAt.differentiableWithinAt
  have hE_zero : Set.EqOn (deriv E) 0 (Set.Ioo (-1 : ℝ) 1) :=
    fun t ht ↦ (hE_deriv t ht).deriv
  intro t ht
  have hEt : E t = E 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected hE_diff hE_zero
      ht (by constructor <;> norm_num)
  have hE0 : E 0 = 0 := by dsimp only [E]; rw [hD0, hD'0]; ring
  rw [hE0] at hEt
  have ht2 : 0 ≤ 1 - t ^ 2 := by
    rw [sub_nonneg, sq_le_one_iff_abs_le_one]
    exact (abs_lt.mpr ht).le
  have hsq1 : 0 ≤ (1 - t ^ 2) * (D' t * D' t) := mul_nonneg ht2 (mul_self_nonneg _)
  have hsq2 : 0 ≤ lam ^ 2 * (D t * D t) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have hlam2 : lam ^ 2 * (D t * D t) = 0 := by linarith
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hlam2).resolve_left (pow_ne_zero 2 hlam))

private lemma hasDerivAt_ordinaryHypergeometric_sq (a b c : ℝ) (hc : ∀ n : ℕ, c + n ≠ 0)
    {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ ordinaryHypergeometric a b c (x ^ 2))
      (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (u ^ 2) * (2 * u)) u := by
  let sqf : ℝ → ℝ := fun x ↦ x ^ 2
  have hu2 : ‖sqf u‖ < 1 := by
    dsimp only [sqf]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u), sq_lt_one_iff_abs_lt_one]
    exact abs_lt.mpr hu
  have h1 : HasDerivAt (ordinaryHypergeometric (𝔸 := ℝ) a b c)
      (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (sqf u)) (sqf u) :=
    hasDerivAt_ordinaryHypergeometric a b hc hu2
  have h2 : HasDerivAt sqf (2 * u) u := by
    simpa [sqf] using (hasDerivAt_pow 2 u).congr_deriv (by ring)
  exact h1.comp u h2

/-- Closed form on `t ∈ (-1, 1)` for `₂F₁(-α, α; 1/2; t²) = cos (2 α arcsin t)`. -/
private theorem ordinaryHypergeometric_neg_half_eq_cos_arcsin {α : ℝ} (hα : α ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ordinaryHypergeometric (-α) α (1 / 2 : ℝ) (t ^ 2) =
      Real.cos (2 * α * Real.arcsin t) := by
  let F : ℝ → ℝ := fun u ↦ ordinaryHypergeometric (-α) α (1 / 2 : ℝ) (u ^ 2)
  let G : ℝ → ℝ := fun u ↦ Real.cos (2 * α * Real.arcsin u)
  have hc0 : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hc1 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  let F1 : ℝ → ℝ := fun u ↦
    -(2 * α ^ 2) * ordinaryHypergeometric (-α + 1) (α + 1) (3 / 2 : ℝ) (u ^ 2)
  let F' : ℝ → ℝ := fun u ↦ 2 * u * F1 u
  let F'' : ℝ → ℝ := fun u ↦
    2 * F1 u + 2 * u * (2 * u * ((-α + 1) * (α + 1) / (3 / 2 : ℝ) * (-(2 * α ^ 2)) *
      ordinaryHypergeometric (-α + 2) (α + 2) (5 / 2 : ℝ) (u ^ 2)))
  have hF_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (F' u) u := by
    intro u hu
    refine (hasDerivAt_ordinaryHypergeometric_sq (-α) α (1 / 2 : ℝ) hc0 hu).congr_deriv ?_
    dsimp only [F', F1]
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    ring
  have hF'_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F' (F'' u) u := by
    intro u hu
    have hF1_d : HasDerivAt F1
        (2 * u * ((-α + 1) * (α + 1) / (3 / 2 : ℝ) * (-(2 * α ^ 2)) *
          ordinaryHypergeometric (-α + 2) (α + 2) (5 / 2 : ℝ) (u ^ 2))) u := by
      have hconst :=
        (hasDerivAt_ordinaryHypergeometric_sq (-α + 1) (α + 1) (3 / 2 : ℝ) hc1 hu).const_mul
          (-(2 * α ^ 2))
      refine hconst.congr_deriv ?_
      rw [show (-α + 1) + 1 = -α + 2 by ring, show (α + 1) + 1 = α + 2 by ring,
        show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
      ring
    have h2u : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
    exact h2u.mul hF1_d
  have hF_ode : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - u ^ 2) * F'' u - u * F' u + (2 * α) ^ 2 * F u = 0 := by
    intro u hu
    have hu2 : |u ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg u), sq_lt_one_iff_abs_lt_one]
      exact abs_lt.mpr hu
    have hu2_norm : ‖u ^ 2‖ < 1 := by simpa [Real.norm_eq_abs] using hu2
    have hgauss := ordinaryHypergeometric_ode (-α) α hc0 hu2_norm
    have hderiv1 : deriv (ordinaryHypergeometric (𝔸 := ℝ) (-α) α (1 / 2 : ℝ)) (u ^ 2) =
        (-α) * α / (1 / 2 : ℝ) *
          ordinaryHypergeometric (-α + 1) (α + 1) (3 / 2 : ℝ) (u ^ 2) := by
      rw [deriv_ordinaryHypergeometric (-α) α hc0 hu2_norm]
      norm_num
    have hnhd : deriv (ordinaryHypergeometric (𝔸 := ℝ) (-α) α (1 / 2 : ℝ)) =ᶠ[𝓝 (u ^ 2)]
        fun w : ℝ ↦ (-α) * α / (1 / 2 : ℝ) *
          ordinaryHypergeometric (-α + 1) (α + 1) (3 / 2 : ℝ) w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show u ^ 2 ∈ Metric.ball (0 : ℝ) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hu2_norm)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [deriv_ordinaryHypergeometric (-α) α hc0 hw]
      norm_num
    have hderiv2 : deriv (deriv (ordinaryHypergeometric (𝔸 := ℝ) (-α) α (1 / 2 : ℝ))) (u ^ 2) =
        (-α) * α / (1 / 2 : ℝ) * ((-α + 1) * (α + 1) / (3 / 2 : ℝ) *
          ordinaryHypergeometric (-α + 2) (α + 2) (5 / 2 : ℝ) (u ^ 2)) := by
      rw [Filter.EventuallyEq.deriv_eq hnhd,
        ((hasDerivAt_ordinaryHypergeometric (-α + 1) (α + 1) hc1 hu2_norm).const_mul _).deriv]
      ring_nf
    rw [hderiv1, hderiv2] at hgauss
    dsimp only [F, F', F'', F1]
    have hsub1 : (1 - u ^ 2) *
          (2 * (-(2 * α ^ 2) * ordinaryHypergeometric (-α + 1) (α + 1) (3 / 2 : ℝ) (u ^ 2)) +
            2 * u * (2 * u * ((-α + 1) * (α + 1) / (3 / 2 : ℝ) * (-(2 * α ^ 2)) *
              ordinaryHypergeometric (-α + 2) (α + 2) (5 / 2 : ℝ) (u ^ 2)))) -
          u * (2 * u * (-(2 * α ^ 2) *
            ordinaryHypergeometric (-α + 1) (α + 1) (3 / 2 : ℝ) (u ^ 2))) +
          (2 * α) ^ 2 * ordinaryHypergeometric (-α) α (1 / 2 : ℝ) (u ^ 2) =
        4 * (u ^ 2 * (1 - u ^ 2) *
          ((-α) * α / (1 / 2 : ℝ) * ((-α + 1) * (α + 1) / (3 / 2 : ℝ) *
            ordinaryHypergeometric (-α + 2) (α + 2) (5 / 2 : ℝ) (u ^ 2))) +
          (1 / 2 - (-α + α + 1) * u ^ 2) *
            ((-α) * α / (1 / 2 : ℝ) *
              ordinaryHypergeometric (-α + 1) (α + 1) (3 / 2 : ℝ) (u ^ 2)) -
          (-α) * α * ordinaryHypergeometric (-α) α (1 / 2 : ℝ) (u ^ 2)) := by
      ring
    rw [hsub1, hgauss, mul_zero]
  let G' : ℝ → ℝ := fun u ↦ -2 * α * Real.sin (2 * α * Real.arcsin u) / Real.sqrt (1 - u ^ 2)
  let G'' : ℝ → ℝ := fun u ↦
    (-(2 * α) ^ 2 * Real.cos (2 * α * Real.arcsin u) +
      u * (-2 * α * Real.sin (2 * α * Real.arcsin u) / Real.sqrt (1 - u ^ 2))) / (1 - u ^ 2)
  have hG_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G (G' u) u := by
    intro u hu
    have ha := Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have h1 := (ha.const_mul (2 * α)).cos
    refine h1.congr_deriv ?_
    dsimp only [G']
    ring
  have hG'_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G' (G'' u) u := by
    intro u hu
    have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hu2
    have ha := Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have hnum : HasDerivAt (fun x : ℝ ↦ -2 * α * Real.sin (2 * α * Real.arcsin x))
        (-2 * α * Real.cos (2 * α * Real.arcsin u) * (2 * α * (Real.sqrt (1 - u ^ 2))⁻¹)) u := by
      have h0 := ((ha.const_mul (2 * α)).sin).const_mul (-2 * α)
      refine h0.congr_deriv ?_
      ring
    have hden : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
        (-u / Real.sqrt (1 - u ^ 2)) u := by
      have hs := ((hasDerivAt_pow 2 u).const_sub 1).sqrt hu2.ne'
      refine hs.congr_deriv ?_
      ring
    have hq := hnum.div hden hsq_pos.ne'
    refine hq.congr_deriv ?_
    dsimp only [G'']
    have hsq2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hu2.le
    field_simp [hsq_pos.ne', hu2.ne']
    rw [hsq2]
    ring
  have hG_ode : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - u ^ 2) * G'' u - u * G' u + (2 * α) ^ 2 * G u = 0 := by
    intro u hu
    have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu2).ne'
    dsimp only [G, G', G'']
    field_simp [hu2.ne', hsq_ne]
    ring
  have hD0 : F 0 - G 0 = 0 := by
    dsimp only [F, G]
    simp [ordinaryHypergeometric_zero]
  have hD'0 : F' 0 - G' 0 = 0 := by
    dsimp only [F', G']
    simp
  have hzero := chebyshev_ode_unique (D := fun u ↦ F u - G u) (D' := fun u ↦ F' u - G' u)
    (D'' := fun u ↦ F'' u - G'' u) (lam := 2 * α) (mul_ne_zero two_ne_zero hα)
    (fun u hu ↦ (hF_deriv u hu).sub (hG_deriv u hu))
    (fun u hu ↦ (hF'_deriv u hu).sub (hG'_deriv u hu))
    (fun u hu ↦ by linear_combination hF_ode u hu - hG_ode u hu)
    hD0 hD'0 t ht
  exact sub_eq_zero.mp hzero

/-- Closed form on `t ∈ (-1, 1)` for
`t * ₂F₁(α, 1 - α; 3/2; t²) = sin ((1 - 2α) arcsin t) / (1 - 2α)`. -/
private theorem mul_ordinaryHypergeometric_three_halves_eq_sin_arcsin {α : ℝ}
    (hα : 1 - 2 * α ≠ 0) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    t * ordinaryHypergeometric α (1 - α) (3 / 2 : ℝ) (t ^ 2) =
      Real.sin ((1 - 2 * α) * Real.arcsin t) / (1 - 2 * α) := by
  let lam : ℝ := 1 - 2 * α
  let H : ℝ → ℝ := fun u ↦ ordinaryHypergeometric α (1 - α) (3 / 2 : ℝ) u
  let F : ℝ → ℝ := fun u ↦ u * H (u ^ 2)
  let G : ℝ → ℝ := fun u ↦ Real.sin (lam * Real.arcsin u) / lam
  have hc0 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hc1 : ∀ n : ℕ, (5 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  let H1 : ℝ → ℝ := fun u ↦
    α * (1 - α) / (3 / 2 : ℝ) * ordinaryHypergeometric (α + 1) (2 - α) (5 / 2 : ℝ) u
  let H2 : ℝ → ℝ := fun u ↦
    α * (1 - α) / (3 / 2 : ℝ) * ((α + 1) * (2 - α) / (5 / 2 : ℝ) *
      ordinaryHypergeometric (α + 2) (3 - α) (7 / 2 : ℝ) u)
  let F' : ℝ → ℝ := fun u ↦ H (u ^ 2) + 2 * u ^ 2 * H1 (u ^ 2)
  let F'' : ℝ → ℝ := fun u ↦ 6 * u * H1 (u ^ 2) + 4 * u ^ 3 * H2 (u ^ 2)
  have hH_d : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun x ↦ H (x ^ 2)) (2 * u * H1 (u ^ 2)) u := by
    intro u hu
    refine (hasDerivAt_ordinaryHypergeometric_sq α (1 - α) (3 / 2 : ℝ) hc0 hu).congr_deriv ?_
    dsimp only [H1]
    rw [show (1 - α) + 1 = 2 - α by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    ring
  have hH1_d : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun x ↦ H1 (x ^ 2)) (2 * u * H2 (u ^ 2)) u := by
    intro u hu
    have hconst :=
      (hasDerivAt_ordinaryHypergeometric_sq (α + 1) (2 - α) (5 / 2 : ℝ) hc1 hu).const_mul
        (α * (1 - α) / (3 / 2 : ℝ))
    refine hconst.congr_deriv ?_
    dsimp only [H2]
    rw [show (α + 1) + 1 = α + 2 by ring, show (2 - α) + 1 = 3 - α by ring,
      show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num]
    ring
  have hF_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (F' u) u := by
    intro u hu
    exact ((hasDerivAt_id u).mul (hH_d u hu)).congr_deriv (by dsimp only [F', id]; ring)
  have hF'_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F' (F'' u) u := by
    intro u hu
    have hd2 := ((hasDerivAt_pow 2 u).const_mul 2).mul (hH1_d u hu)
    exact ((hH_d u hu).add hd2).congr_deriv (by dsimp only [F'']; ring)
  have hF_ode : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - u ^ 2) * F'' u - u * F' u + lam ^ 2 * F u = 0 := by
    intro u hu
    have hu2 : |u ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg u), sq_lt_one_iff_abs_lt_one]; exact abs_lt.mpr hu
    have hu2_norm : ‖u ^ 2‖ < 1 := by simpa [Real.norm_eq_abs] using hu2
    have hgauss := ordinaryHypergeometric_ode α (1 - α) hc0 hu2_norm
    have hderiv1 : deriv (ordinaryHypergeometric (𝔸 := ℝ) α (1 - α) (3 / 2 : ℝ)) (u ^ 2) =
        H1 (u ^ 2) := by
      rw [deriv_ordinaryHypergeometric α (1 - α) hc0 hu2_norm]
      dsimp only [H1]
      rw [show (1 - α) + 1 = 2 - α by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    have hnhd : deriv (ordinaryHypergeometric (𝔸 := ℝ) α (1 - α) (3 / 2 : ℝ)) =ᶠ[𝓝 (u ^ 2)]
        H1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show u ^ 2 ∈ Metric.ball (0 : ℝ) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hu2_norm)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [deriv_ordinaryHypergeometric α (1 - α) hc0 hw]
      dsimp only [H1]
      rw [show (1 - α) + 1 = 2 - α by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
    have hderiv2 : deriv (deriv (ordinaryHypergeometric (𝔸 := ℝ) α (1 - α) (3 / 2 : ℝ))) (u ^ 2) =
        H2 (u ^ 2) := by
      rw [Filter.EventuallyEq.deriv_eq hnhd,
        ((hasDerivAt_ordinaryHypergeometric (α + 1) (2 - α) hc1 hu2_norm).const_mul _).deriv]
      dsimp only [H2]
      rw [show (α + 1) + 1 = α + 2 by ring, show (2 - α) + 1 = 3 - α by ring,
        show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num]
    rw [hderiv1, hderiv2] at hgauss
    dsimp only [F, F', F'', H, lam]
    have halg : (1 - u ^ 2) * (6 * u * H1 (u ^ 2) + 4 * u ^ 3 * H2 (u ^ 2)) -
          u * (ordinaryHypergeometric α (1 - α) (3 / 2 : ℝ) (u ^ 2) +
            2 * u ^ 2 * H1 (u ^ 2)) +
          (1 - 2 * α) ^ 2 * (u * ordinaryHypergeometric α (1 - α) (3 / 2 : ℝ) (u ^ 2)) =
        4 * u * (u ^ 2 * (1 - u ^ 2) * H2 (u ^ 2) +
          (3 / 2 - (α + (1 - α) + 1) * u ^ 2) * H1 (u ^ 2) -
          α * (1 - α) * ordinaryHypergeometric α (1 - α) (3 / 2 : ℝ) (u ^ 2)) := by
      ring
    rw [halg, hgauss, mul_zero]
  let G' : ℝ → ℝ := fun u ↦ Real.cos (lam * Real.arcsin u) / Real.sqrt (1 - u ^ 2)
  let G'' : ℝ → ℝ := fun u ↦
    (-(lam ^ 2) * Real.sin (lam * Real.arcsin u) / lam + u * G' u) / (1 - u ^ 2)
  have hG_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G (G' u) u := by
    intro u hu
    have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu2).ne'
    have ha := Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have h1 := ((ha.const_mul lam).sin).div_const lam
    refine h1.congr_deriv ?_
    dsimp only [G', lam]
    field_simp [hα, hsq_ne]
  have hG'_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G' (G'' u) u := by
    intro u hu
    have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hu2
    have ha := Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have hnum : HasDerivAt (fun x : ℝ ↦ Real.cos (lam * Real.arcsin x))
        (-Real.sin (lam * Real.arcsin u) * (lam * (Real.sqrt (1 - u ^ 2))⁻¹)) u := by
      have h0 := (ha.const_mul lam).cos
      refine h0.congr_deriv ?_
      ring
    have hden : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
        (-u / Real.sqrt (1 - u ^ 2)) u := by
      have hs := ((hasDerivAt_pow 2 u).const_sub 1).sqrt hu2.ne'
      refine hs.congr_deriv ?_
      ring
    have hq := hnum.div hden hsq_pos.ne'
    refine hq.congr_deriv ?_
    dsimp only [G'', G', lam]
    have hsq2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hu2.le
    field_simp [hsq_pos.ne', hu2.ne', hα]
    rw [hsq2]
    ring
  have hG_ode : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - u ^ 2) * G'' u - u * G' u + lam ^ 2 * G u = 0 := by
    intro u hu
    have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu2).ne'
    dsimp only [G, G', G'', lam]
    field_simp [hu2.ne', hsq_ne, hα]
    ring
  have hD0 : F 0 - G 0 = 0 := by dsimp only [F, G]; simp
  have hD'0 : F' 0 - G' 0 = 0 := by
    dsimp only [F', G', H]
    simp [ordinaryHypergeometric_zero]
  have hzero := chebyshev_ode_unique (D := fun u ↦ F u - G u) (D' := fun u ↦ F' u - G' u)
    (D'' := fun u ↦ F'' u - G'' u) (lam := lam) hα
    (fun u hu ↦ (hF_deriv u hu).sub (hG_deriv u hu))
    (fun u hu ↦ (hF'_deriv u hu).sub (hG'_deriv u hu))
    (fun u hu ↦ by linear_combination hF_ode u hu - hG_ode u hu)
    hD0 hD'0 t ht
  exact sub_eq_zero.mp hzero

private lemma integral_sin_odd_pow (m : ℕ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m + 1)) =
      (m ! : ℝ) / (ascPochhammer ℝ m).eval (3 / 2 : ℝ) := by
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
      ascPochhammer_zero, Polynomial.eval_one, div_one]
    rw [integral_sin]
    simp
  | succ m ih =>
    have hrec := integral_sin_pow (a := 0) (b := Real.pi / 2) (n := 2 * m + 1)
    simp only [Real.sin_zero, zero_pow (by omega : 2 * m + 2 ≠ 0), Real.cos_zero, mul_one,
      Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, sub_self, zero_div, zero_add] at hrec
    have hrec' : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m + 3) =
        ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * m + 1) := by
      have harg : 2 * m + 1 + 2 = 2 * m + 3 := by omega
      rw [← harg, hrec]
      push_cast
      ring
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, hrec', ih,
      Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval]
    have h23 : (2 : ℝ) * (m : ℝ) + 3 ≠ 0 := by positivity
    have hpoch : (ascPochhammer ℝ m).eval (3 / 2 : ℝ) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) m).ne'
    field_simp [h23, hpoch]
    push_cast
    ring

/-- Whipple–Thomae evaluation of `${}_3F_2(1/2, 1/2, 1; 7/6, 11/6; 1)$`:
`∑' k : ℕ, ((1 / 2)_k) ^ 2 / ((7 / 6)_k * (11 / 6)_k) = 5 / 4`. -/
theorem hasSum_ex42_hypergeom :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℝ k).eval (1 / 2 : ℝ)) ^ 2 /
          ((ascPochhammer ℝ k).eval (7 / 6 : ℝ) * (ascPochhammer ℝ k).eval (11 / 6 : ℝ)))
      (5 / 4 : ℝ) := by
  let C : ℝ := 5 * Real.pi / 18
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hG_prod : Real.Gamma (7 / 6 : ℝ) * Real.Gamma (11 / 6 : ℝ) = C := by
    have h7 : Real.Gamma (7 / 6 : ℝ) = (1 / 6 : ℝ) * Real.Gamma (1 / 6 : ℝ) := by
      rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have h11 : Real.Gamma (11 / 6 : ℝ) = (5 / 6 : ℝ) * Real.Gamma (5 / 6 : ℝ) := by
      rw [show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    rw [h7, h11,
      show ((1 / 6 : ℝ) * Real.Gamma (1 / 6 : ℝ)) * ((5 / 6 : ℝ) * Real.Gamma (5 / 6 : ℝ)) =
        (5 / 36 : ℝ) * (Real.Gamma (1 / 6 : ℝ) * Real.Gamma (5 / 6 : ℝ)) by ring,
      Gamma_one_sixth_mul_Gamma_five_sixths]
    dsimp only [C]
    ring
  let T : ℕ → ℕ → ℝ := fun m n ↦
    C * ((ascPochhammer ℝ m).eval (1 / 6 : ℝ) * (ascPochhammer ℝ m).eval (5 / 6 : ℝ) / (m ! : ℝ)) *
      (((ascPochhammer ℝ n).eval (1 / 2 : ℝ)) ^ 2 / (n ! : ℝ)) / ((m + n + 1)! : ℝ)
  have hT_nn : ∀ m n : ℕ, 0 ≤ T m n := fun m n ↦ by
    dsimp only [T]
    have h1 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6) m).le
    have h2 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 6) m).le
    have h3 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) n).le
    positivity
  have hcol_m : ∀ n : ℕ,
      HasSum (fun m : ℕ ↦ T m n)
        (((ascPochhammer ℝ n).eval (1 / 2 : ℝ)) ^ 2 /
          ((ascPochhammer ℝ n).eval (7 / 6 : ℝ) * (ascPochhammer ℝ n).eval (11 / 6 : ℝ))) := by
    intro n
    have hg := (hasSum_gauss_nat_add_one (1 / 6 : ℝ) (5 / 6) (n + 1)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])).mul_left
      (C * (((ascPochhammer ℝ n).eval (1 / 2 : ℝ)) ^ 2 / (n ! : ℝ)))
    have hval : C * (((ascPochhammer ℝ n).eval (1 / 2 : ℝ)) ^ 2 / (n ! : ℝ)) *
        (Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 - 1 / 6 - 5 / 6) /
          (Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 - 1 / 6) *
            Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 - 5 / 6))) =
        ((ascPochhammer ℝ n).eval (1 / 2 : ℝ)) ^ 2 /
          ((ascPochhammer ℝ n).eval (7 / 6 : ℝ) * (ascPochhammer ℝ n).eval (11 / 6 : ℝ)) := by
      have hGn1 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 - 1 / 6 - 5 / 6) = (n ! : ℝ) := by
        rw [show ((n + 1 : ℕ) : ℝ) + 1 - 1 / 6 - 5 / 6 = (n : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial]
      have hG11 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 - 1 / 6) =
          (ascPochhammer ℝ n).eval (11 / 6 : ℝ) * Real.Gamma (11 / 6 : ℝ) := by
        rw [show ((n + 1 : ℕ) : ℝ) + 1 - 1 / 6 = (11 / 6 : ℝ) + n by push_cast; ring]
        exact Gamma_add_nat_eq (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) n
      have hG7 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 - 5 / 6) =
          (ascPochhammer ℝ n).eval (7 / 6 : ℝ) * Real.Gamma (7 / 6 : ℝ) := by
        rw [show ((n + 1 : ℕ) : ℝ) + 1 - 5 / 6 = (7 / 6 : ℝ) + n by push_cast; ring]
        exact Gamma_add_nat_eq (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) n
      rw [hGn1, hG11, hG7]
      have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h7_ne : (ascPochhammer ℝ n).eval (7 / 6 : ℝ) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 7 / 6) n).ne'
      have h11_ne : (ascPochhammer ℝ n).eval (11 / 6 : ℝ) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 11 / 6) n).ne'
      rw [show (ascPochhammer ℝ n).eval (11 / 6 : ℝ) * Real.Gamma (11 / 6 : ℝ) *
          ((ascPochhammer ℝ n).eval (7 / 6 : ℝ) * Real.Gamma (7 / 6 : ℝ)) =
          ((ascPochhammer ℝ n).eval (7 / 6 : ℝ) * (ascPochhammer ℝ n).eval (11 / 6 : ℝ)) *
            (Real.Gamma (7 / 6 : ℝ) * Real.Gamma (11 / 6 : ℝ)) by ring, hG_prod]
      field_simp [hn_ne, h7_ne, h11_ne, hC_pos.ne']
    rw [hval] at hg
    refine hg.congr_fun fun m ↦ ?_
    dsimp only [T]
    rw [show n + 1 + m = m + n + 1 by omega]
    ring
  let rowSum : ℕ → ℝ := fun m ↦
    (ascPochhammer ℝ m).eval (1 / 6 : ℝ) * (ascPochhammer ℝ m).eval (5 / 6 : ℝ) /
      ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) ^ 2)
  have hrow_n : ∀ m : ℕ, HasSum (fun n : ℕ ↦ T m n) ((10 / 9 : ℝ) * rowSum m) := by
    intro m
    have hg := (hasSum_gauss_nat_add_one (1 / 2 : ℝ) (1 / 2) (m + 1)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])).mul_left
      (C * ((ascPochhammer ℝ m).eval (1 / 6 : ℝ) * (ascPochhammer ℝ m).eval (5 / 6 : ℝ) /
        (m ! : ℝ)))
    have hval : C * ((ascPochhammer ℝ m).eval (1 / 6 : ℝ) *
          (ascPochhammer ℝ m).eval (5 / 6 : ℝ) / (m ! : ℝ)) *
        (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 - 1 / 2 - 1 / 2) /
          (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 - 1 / 2) *
            Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 - 1 / 2))) =
        (10 / 9 : ℝ) * rowSum m := by
      have hGm1 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 - 1 / 2 - 1 / 2) = (m ! : ℝ) := by
        rw [show ((m + 1 : ℕ) : ℝ) + 1 - 1 / 2 - 1 / 2 = (m : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial]
      have hGm32 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 - 1 / 2) =
          (ascPochhammer ℝ m).eval (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
        rw [show ((m + 1 : ℕ) : ℝ) + 1 - 1 / 2 = (3 / 2 : ℝ) + m by push_cast; ring]
        exact Gamma_add_nat_eq (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) m
      have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        ring
      have hG32_sq : Real.Gamma (3 / 2 : ℝ) ^ 2 = Real.pi / 4 := by
        rw [hG32, div_pow, Real.sq_sqrt Real.pi_pos.le]; ring
      rw [hGm1, hGm32]
      have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h32_ne : (ascPochhammer ℝ m).eval (3 / 2 : ℝ) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) m).ne'
      dsimp only [C, rowSum]
      rw [show ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ)) *
          ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ)) =
          (ascPochhammer ℝ m).eval (3 / 2 : ℝ) ^ 2 * Real.Gamma (3 / 2 : ℝ) ^ 2 by ring, hG32_sq]
      field_simp [hm_ne, h32_ne, Real.pi_ne_zero]
      ring
    rw [hval] at hg
    refine hg.congr_fun fun n ↦ ?_
    dsimp only [T]
    rw [show m + 1 + n = m + n + 1 by omega, sq]
    ring
  have hrow_pos : ∀ m : ℕ, 0 ≤ rowSum m := fun m ↦ by
    dsimp only [rowSum]
    have h1 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6) m).le
    have h2 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 6) m).le
    positivity
  have hrowSum_eval : HasSum rowSum (9 / 8 : ℝ) := by
    let F : ℕ → ℝ → ℝ := fun m θ ↦
      ordinaryHypergeometricCoefficient (1 / 6 : ℝ) (5 / 6 : ℝ) (3 / 2 : ℝ) m *
        Real.sin θ ^ (2 * m + 1)
    have hF_coef_nn : ∀ m : ℕ,
        0 ≤ ordinaryHypergeometricCoefficient (1 / 6 : ℝ) (5 / 6 : ℝ) (3 / 2 : ℝ) m := fun m ↦ by
      simp only [ordinaryHypergeometricCoefficient]
      have h1 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6) m).le
      have h2 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 6) m).le
      have h3 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) m).le
      positivity
    have hofReal : ∑' m : ℕ, ENNReal.ofReal (rowSum m) = ENNReal.ofReal (9 / 8 : ℝ) := by
      have hterm : ∀ m : ℕ,
          ENNReal.ofReal (rowSum m) =
            ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (F m θ) := by
        intro m
        have hint : ∫ θ in (0 : ℝ)..(Real.pi / 2), F m θ = rowSum m := by
          dsimp only [F]
          rw [intervalIntegral.integral_const_mul, integral_sin_odd_pow m]
          simp only [ordinaryHypergeometricCoefficient, rowSum]
          have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
          have h32_ne : (ascPochhammer ℝ m).eval (3 / 2 : ℝ) ≠ 0 :=
            (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) m).ne'
          field_simp [hm_ne, h32_ne]
        have hF_cont : Continuous (F m) :=
          continuous_const.mul ((Real.continuous_sin).pow (2 * m + 1))
        rw [← hint]
        exact ofReal_integral_Ioo_eq_lintegral (by positivity)
          ((hF_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
          (fun θ hθ ↦ mul_nonneg (hF_coef_nn m) (pow_nonneg (sin_pos_of_Ioo_pi_div_two hθ).le _))
      simp_rw [hterm]
      have hmeas : ∀ m : ℕ,
          AEMeasurable (fun θ : ℝ ↦ ENNReal.ofReal (F m θ))
            (volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))) := fun m ↦
        ((continuous_const.mul
          ((Real.continuous_sin).pow (2 * m + 1))).measurable.ennreal_ofReal).aemeasurable
      rw [← lintegral_tsum hmeas]
      have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
          (∑' m : ℕ, ENNReal.ofReal (F m θ)) =
            ENNReal.ofReal (Real.sin (2 / 3 * θ) / (2 / 3 : ℝ)) := by
        intro θ hθ
        have hsin_pos := sin_pos_of_Ioo_pi_div_two hθ
        have hsin_lt := sin_lt_one_of_Ioo_pi_div_two hθ
        have hsin_mem : Real.sin θ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hsin_lt⟩
        have hsin2 : ‖Real.sin θ ^ 2‖ < 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_lt_one_iff_abs_lt_one,
            abs_of_pos hsin_pos]
          exact hsin_lt
        have hs_hg := (hasSum_ordinaryHypergeometric (1 / 6 : ℝ) (5 / 6 : ℝ) (3 / 2 : ℝ)
          hsin2).mul_right (Real.sin θ)
        have hcheb := mul_ordinaryHypergeometric_three_halves_eq_sin_arcsin (α := 1 / 6)
          (by norm_num) hsin_mem
        rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
          show (1 : ℝ) - 2 * (1 / 6) = 2 / 3 by norm_num,
          Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) hθ.2.le] at hcheb
        rw [mul_comm (ordinaryHypergeometric _ _ _ _), hcheb] at hs_hg
        have hF_sum : HasSum (fun m : ℕ ↦ F m θ) (Real.sin (2 / 3 * θ) / (2 / 3 : ℝ)) := by
          refine hs_hg.congr_fun fun m ↦ ?_
          dsimp only [F]
          rw [← pow_mul, pow_succ]
          ring
        have hF_nn : ∀ m : ℕ, 0 ≤ F m θ := fun m ↦
          mul_nonneg (hF_coef_nn m) (pow_nonneg hsin_pos.le _)
        rw [← ENNReal.ofReal_tsum_of_nonneg hF_nn hF_sum.summable, hF_sum.tsum_eq]
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
      have hint_sin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (2 / 3 * θ) / (2 / 3 : ℝ) =
          (9 / 8 : ℝ) := by
        let A : ℝ → ℝ := fun θ ↦ -(9 / 4 : ℝ) * Real.cos (2 / 3 * θ)
        have hA : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
            HasDerivAt A (Real.sin (2 / 3 * θ) / (2 / 3 : ℝ)) θ := by
          intro θ _
          have h1 := ((hasDerivAt_id θ).const_mul (2 / 3 : ℝ)).cos.const_mul (-(9 / 4 : ℝ))
          refine h1.congr_deriv ?_
          dsimp only [id]
          ring
        have hc : ContinuousOn (fun θ : ℝ ↦ Real.sin (2 / 3 * θ) / (2 / 3 : ℝ))
            (Set.uIcc 0 (Real.pi / 2)) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA hc.intervalIntegrable]
        dsimp only [A]
        rw [mul_zero, Real.cos_zero, show (2 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 3 by ring,
          Real.cos_pi_div_three]
        norm_num
      have hcont_f : Continuous fun θ : ℝ ↦ Real.sin (2 / 3 * θ) / (2 / 3 : ℝ) := by fun_prop
      rw [← hint_sin]
      exact (ofReal_integral_Ioo_eq_lintegral (by positivity)
        (hcont_f.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (fun θ hθ ↦ div_nonneg (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
          (by nlinarith [hθ.2, Real.pi_pos])).le (by norm_num))).symm
    exact hasSum_of_ofReal_tsum hrow_pos (by norm_num) hofReal
  have hrow_109 := hrowSum_eval.mul_left (10 / 9 : ℝ)
  rw [show (10 / 9 : ℝ) * (9 / 8 : ℝ) = 5 / 4 by norm_num] at hrow_109
  have hsumm_prod : Summable (fun p : ℕ × ℕ ↦ T p.1 p.2) :=
    summable_prod_of_summable_row T hT_nn (fun m ↦ (hrow_n m).summable)
      (hrow_109.summable.congr fun m ↦ ((hrow_n m).tsum_eq).symm)
  exact hasSum_col_of_summable_prod T hsumm_prod hrow_n hcol_m hrow_109

/-- Whipple–Thomae evaluation of `${}_3F_2(1/2, -1/2, 1; 1/3, 5/3; 1)$`:
`∑' k : ℕ, (1 / 2)_k * (-1 / 2)_k / ((1 / 3)_k * (5 / 3)_k) = (16 - 8 * √3) / 7`. -/
theorem hasSum_ex85_hypergeom :
    HasSum
      (fun k : ℕ ↦
        (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (-1 / 2 : ℝ) /
          ((ascPochhammer ℝ k).eval (1 / 3 : ℝ) * (ascPochhammer ℝ k).eval (5 / 3 : ℝ)))
      ((16 - 8 * Real.sqrt 3) / 7) := by
  let C : ℝ := 4 * Real.pi / (3 * Real.sqrt 3)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hG_prod : Real.Gamma (1 / 3 : ℝ) * Real.Gamma (5 / 3 : ℝ) = C := by
    have h5 : Real.Gamma (5 / 3 : ℝ) = (2 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ) := by
      rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    rw [h5, show Real.Gamma (1 / 3 : ℝ) * ((2 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ)) =
        (2 / 3 : ℝ) * (Real.Gamma (1 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ)) by ring,
      Gamma_one_third_mul_Gamma_two_thirds]
    dsimp only [C]
    ring
  let T : ℕ → ℕ → ℝ := fun m n ↦
    C * ((ascPochhammer ℝ m).eval (-2 / 3 : ℝ) * (ascPochhammer ℝ m).eval (2 / 3 : ℝ) / (m ! : ℝ)) *
      ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 2 : ℝ) / (n ! : ℝ)) /
      ((m + n)! : ℝ)
  have hpoch_half_neg : ∀ n : ℕ, 1 ≤ n → (ascPochhammer ℝ n).eval (-1 / 2 : ℝ) < 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases n with _ | n
      · simp; norm_num
      · rw [ascPochhammer_succ_eval]
        exact mul_neg_of_neg_of_pos (ih (by omega))
          (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpoch_two_third_neg : ∀ m : ℕ, 1 ≤ m → (ascPochhammer ℝ m).eval (-2 / 3 : ℝ) < 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simp; norm_num
      · rw [ascPochhammer_succ_eval]
        exact mul_neg_of_neg_of_pos (ih (by omega))
          (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hcol_m : ∀ n : ℕ,
      HasSum (fun m : ℕ ↦ T m n)
        ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 2 : ℝ) /
          ((ascPochhammer ℝ n).eval (1 / 3 : ℝ) * (ascPochhammer ℝ n).eval (5 / 3 : ℝ))) := by
    intro n
    have hg := (hasSum_gauss_nat_add_one (-2 / 3 : ℝ) (2 / 3) n
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).mul_left
      (C * ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 2 : ℝ) /
        (n ! : ℝ)))
    have hval : C * ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ n).eval (-1 / 2 : ℝ) / (n ! : ℝ)) *
        (Real.Gamma ((n : ℝ) + 1 - (-2 / 3) - 2 / 3) /
          (Real.Gamma ((n : ℝ) + 1 - (-2 / 3)) * Real.Gamma ((n : ℝ) + 1 - 2 / 3))) =
        (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (-1 / 2 : ℝ) /
          ((ascPochhammer ℝ n).eval (1 / 3 : ℝ) * (ascPochhammer ℝ n).eval (5 / 3 : ℝ)) := by
      have hGn1 : Real.Gamma ((n : ℝ) + 1 - (-2 / 3) - 2 / 3) = (n ! : ℝ) := by
        rw [show (n : ℝ) + 1 - (-2 / 3) - 2 / 3 = (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
      have hG53 : Real.Gamma ((n : ℝ) + 1 - (-2 / 3)) =
          (ascPochhammer ℝ n).eval (5 / 3 : ℝ) * Real.Gamma (5 / 3 : ℝ) := by
        rw [show (n : ℝ) + 1 - (-2 / 3) = (5 / 3 : ℝ) + n by ring]
        exact Gamma_add_nat_eq (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) n
      have hG13 : Real.Gamma ((n : ℝ) + 1 - 2 / 3) =
          (ascPochhammer ℝ n).eval (1 / 3 : ℝ) * Real.Gamma (1 / 3 : ℝ) := by
        rw [show (n : ℝ) + 1 - 2 / 3 = (1 / 3 : ℝ) + n by ring]
        exact Gamma_add_nat_eq (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) n
      rw [hGn1, hG53, hG13]
      have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h1_ne : (ascPochhammer ℝ n).eval (1 / 3 : ℝ) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3) n).ne'
      have h5_ne : (ascPochhammer ℝ n).eval (5 / 3 : ℝ) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 3) n).ne'
      rw [show (ascPochhammer ℝ n).eval (5 / 3 : ℝ) * Real.Gamma (5 / 3 : ℝ) *
          ((ascPochhammer ℝ n).eval (1 / 3 : ℝ) * Real.Gamma (1 / 3 : ℝ)) =
          ((ascPochhammer ℝ n).eval (1 / 3 : ℝ) * (ascPochhammer ℝ n).eval (5 / 3 : ℝ)) *
            (Real.Gamma (1 / 3 : ℝ) * Real.Gamma (5 / 3 : ℝ)) by ring, hG_prod]
      field_simp [hn_ne, h1_ne, h5_ne, hC_pos.ne']
    rw [hval] at hg
    refine hg.congr_fun fun m ↦ ?_
    dsimp only [T]
    rw [add_comm n m]
    ring
  let rowSum : ℕ → ℝ := fun m ↦
    (ascPochhammer ℝ m).eval (-2 / 3 : ℝ) * (ascPochhammer ℝ m).eval (2 / 3 : ℝ) /
      ((ascPochhammer ℝ m).eval (1 / 2 : ℝ) * (ascPochhammer ℝ m).eval (3 / 2 : ℝ))
  have hrow_n : ∀ m : ℕ, HasSum (fun n : ℕ ↦ T m n) ((8 / (3 * Real.sqrt 3)) * rowSum m) := by
    intro m
    have hg := (hasSum_gauss_nat_add_one (1 / 2 : ℝ) (-1 / 2) m
      (by linarith [Nat.cast_nonneg (α := ℝ) m])).mul_left
      (C * ((ascPochhammer ℝ m).eval (-2 / 3 : ℝ) * (ascPochhammer ℝ m).eval (2 / 3 : ℝ) /
        (m ! : ℝ)))
    have hval : C * ((ascPochhammer ℝ m).eval (-2 / 3 : ℝ) *
          (ascPochhammer ℝ m).eval (2 / 3 : ℝ) / (m ! : ℝ)) *
        (Real.Gamma ((m : ℝ) + 1 - 1 / 2 - (-1 / 2)) /
          (Real.Gamma ((m : ℝ) + 1 - 1 / 2) * Real.Gamma ((m : ℝ) + 1 - (-1 / 2)))) =
        (8 / (3 * Real.sqrt 3)) * rowSum m := by
      have hGm1 : Real.Gamma ((m : ℝ) + 1 - 1 / 2 - (-1 / 2)) = (m ! : ℝ) := by
        rw [show (m : ℝ) + 1 - 1 / 2 - (-1 / 2) = (m : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
      have hGm12 : Real.Gamma ((m : ℝ) + 1 - 1 / 2) =
          (ascPochhammer ℝ m).eval (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
        rw [show (m : ℝ) + 1 - 1 / 2 = (1 / 2 : ℝ) + m by ring]
        exact Gamma_add_nat_eq (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) m
      have hGm32 : Real.Gamma ((m : ℝ) + 1 - (-1 / 2)) =
          (ascPochhammer ℝ m).eval (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
        rw [show (m : ℝ) + 1 - (-1 / 2) = (3 / 2 : ℝ) + m by ring]
        exact Gamma_add_nat_eq (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) m
      have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        ring
      have hG_prod12 : Real.Gamma (1 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) = Real.pi / 2 := by
        rw [Real.Gamma_one_half_eq, hG32, div_eq_mul_inv, ← mul_assoc,
          Real.mul_self_sqrt Real.pi_pos.le, div_eq_mul_inv]
      rw [hGm1, hGm12, hGm32]
      have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h12_ne : (ascPochhammer ℝ m).eval (1 / 2 : ℝ) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) m).ne'
      have h32_ne : (ascPochhammer ℝ m).eval (3 / 2 : ℝ) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) m).ne'
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      dsimp only [C, rowSum]
      rw [show (ascPochhammer ℝ m).eval (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) *
          ((ascPochhammer ℝ m).eval (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ)) =
          ((ascPochhammer ℝ m).eval (1 / 2 : ℝ) * (ascPochhammer ℝ m).eval (3 / 2 : ℝ)) *
            (Real.Gamma (1 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ)) by ring, hG_prod12]
      field_simp [hm_ne, h12_ne, h32_ne, Real.pi_ne_zero, hs3]
      ring
    rw [hval] at hg
    refine hg.congr_fun fun n ↦ ?_
    dsimp only [T]
    ring
  have hrowSum_eval : HasSum rowSum ((6 * Real.sqrt 3 - 9) / 7) := by
    let F : ℕ → ℝ → ℝ := fun m θ ↦
      ordinaryHypergeometricCoefficient (-(2 / 3 : ℝ)) (2 / 3 : ℝ) (1 / 2 : ℝ) m *
        Real.sin θ ^ (2 * m + 1)
    have hF_coef_np : ∀ k : ℕ,
        ordinaryHypergeometricCoefficient (-(2 / 3 : ℝ)) (2 / 3 : ℝ) (1 / 2 : ℝ) (k + 1) ≤ 0 := by
      intro k
      simp only [ordinaryHypergeometricCoefficient]
      have hneg : (ascPochhammer ℝ (k + 1)).eval (-(2 / 3 : ℝ)) ≤ 0 := by
        simpa [neg_div] using (hpoch_two_third_neg (k + 1) (by omega)).le
      have h2 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3) (k + 1)).le
      have h3 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)).le
      have hf : 0 ≤ (((k + 1)! : ℝ))⁻¹ := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hf hneg) h2)
        (inv_nonneg.mpr h3)
    have hrow_shifted_nn : ∀ k : ℕ, 0 ≤ -rowSum (k + 1) := fun k ↦ by
      dsimp only [rowSum]
      have hneg := (hpoch_two_third_neg (k + 1) (by omega)).le
      have h2 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3) (k + 1)).le
      have h3 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)).le
      have h4 := (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (k + 1)).le
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hneg h2) (mul_nonneg h3 h4))
    have hrow_shifted_val : ∑' k : ℕ, ENNReal.ofReal (-rowSum (k + 1)) =
        ENNReal.ofReal (1 - (6 * Real.sqrt 3 - 9) / 7) := by
      have hterm : ∀ k : ℕ,
          ENNReal.ofReal (-rowSum (k + 1)) =
            ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (-F (k + 1) θ) := by
        intro k
        have hint : ∫ θ in (0 : ℝ)..(Real.pi / 2), -F (k + 1) θ = -rowSum (k + 1) := by
          dsimp only [F]
          simp_rw [← neg_mul]
          rw [intervalIntegral.integral_const_mul, integral_sin_odd_pow (k + 1)]
          simp only [rowSum, neg_div]
          have hm_ne : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h32_ne : (ascPochhammer ℝ (k + 1)).eval (3 / 2 : ℝ) ≠ 0 :=
            (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (k + 1)).ne'
          field_simp [hm_ne, h32_ne]
        have hF_cont : Continuous (fun θ ↦ -F (k + 1) θ) :=
          (continuous_const.mul ((Real.continuous_sin).pow (2 * (k + 1) + 1))).neg
        rw [← hint]
        exact ofReal_integral_Ioo_eq_lintegral (by positivity)
          ((hF_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
          (fun θ hθ ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hF_coef_np k)
            (pow_nonneg (sin_pos_of_Ioo_pi_div_two hθ).le _)))
      simp_rw [hterm]
      have hmeas : ∀ k : ℕ,
          AEMeasurable (fun θ : ℝ ↦ ENNReal.ofReal (-F (k + 1) θ))
            (volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))) := fun k ↦
        (continuous_const.mul
          ((Real.continuous_sin).pow (2 * (k + 1) + 1))).neg.measurable.ennreal_ofReal.aemeasurable
      rw [← lintegral_tsum hmeas]
      have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
          (∑' k : ℕ, ENNReal.ofReal (-F (k + 1) θ)) =
            ENNReal.ofReal (Real.sin θ * (1 - Real.cos (4 / 3 * θ))) := by
        intro θ hθ
        have hsin_pos := sin_pos_of_Ioo_pi_div_two hθ
        have hsin_lt := sin_lt_one_of_Ioo_pi_div_two hθ
        have hsin_mem : Real.sin θ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hsin_lt⟩
        have hsin2 : ‖Real.sin θ ^ 2‖ < 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_lt_one_iff_abs_lt_one,
            abs_of_pos hsin_pos]
          exact hsin_lt
        have hs_hg := (hasSum_ordinaryHypergeometric (-(2 / 3 : ℝ)) (2 / 3 : ℝ) (1 / 2 : ℝ)
          hsin2).mul_right (Real.sin θ)
        have hcheb := ordinaryHypergeometric_neg_half_eq_cos_arcsin (α := 2 / 3)
          (by norm_num) hsin_mem
        rw [show 2 * (2 / 3 : ℝ) = 4 / 3 by norm_num,
          Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) hθ.2.le] at hcheb
        rw [mul_comm (ordinaryHypergeometric _ _ _ _), hcheb] at hs_hg
        have hF_sum : HasSum (fun m : ℕ ↦ F m θ) (Real.sin θ * Real.cos (4 / 3 * θ)) := by
          refine hs_hg.congr_fun fun m ↦ ?_
          dsimp only [F]
          rw [← pow_mul, pow_succ]
          ring
        have hF_shift : HasSum (fun k : ℕ ↦ -F (k + 1) θ)
            (Real.sin θ * (1 - Real.cos (4 / 3 * θ))) := by
          have hs1 := ((hasSum_nat_add_iff' 1).mpr hF_sum).neg
          have hF0 : F 0 θ = Real.sin θ := by simp [F, ordinaryHypergeometricCoefficient]
          rw [Finset.sum_range_one, hF0] at hs1
          have hval : -(Real.sin θ * Real.cos (4 / 3 * θ) - Real.sin θ) =
              Real.sin θ * (1 - Real.cos (4 / 3 * θ)) := by ring
          rwa [hval] at hs1
        have hF_nn : ∀ k : ℕ, 0 ≤ -F (k + 1) θ := fun k ↦
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hF_coef_np k) (pow_nonneg hsin_pos.le _))
        rw [← ENNReal.ofReal_tsum_of_nonneg hF_nn hF_shift.summable, hF_shift.tsum_eq]
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
      have hint_sin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * (1 - Real.cos (4 / 3 * θ)) =
          1 - (6 * Real.sqrt 3 - 9) / 7 := by
        let A : ℝ → ℝ := fun θ ↦
          -Real.cos θ + (3 / 14 : ℝ) * Real.cos (7 / 3 * θ) - (3 / 2 : ℝ) * Real.cos (1 / 3 * θ)
        have hA : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
            HasDerivAt A (Real.sin θ * (1 - Real.cos (4 / 3 * θ))) θ := by
          intro θ _
          have h1 := (hasDerivAt_id θ).cos.neg
          have h2 := ((hasDerivAt_id θ).const_mul (7 / 3 : ℝ)).cos.const_mul (3 / 14 : ℝ)
          have h3 := ((hasDerivAt_id θ).const_mul (1 / 3 : ℝ)).cos.const_mul (3 / 2 : ℝ)
          refine ((h1.add h2).sub h3).congr_deriv ?_
          have htrig : Real.sin θ * Real.cos (4 / 3 * θ) =
              (Real.sin (7 / 3 * θ) - Real.sin (1 / 3 * θ)) / 2 := by
            have h1' := Real.sin_add θ (4 / 3 * θ)
            have h2' := Real.sin_sub θ (4 / 3 * θ)
            rw [show θ + 4 / 3 * θ = 7 / 3 * θ by ring] at h1'
            rw [show θ - 4 / 3 * θ = -(1 / 3 * θ) by ring, Real.sin_neg] at h2'
            linarith
          dsimp only [id]
          rw [mul_sub, mul_one, htrig]
          ring
        have hc : ContinuousOn (fun θ : ℝ ↦ Real.sin θ * (1 - Real.cos (4 / 3 * θ)))
            (Set.uIcc 0 (Real.pi / 2)) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA hc.intervalIntegrable]
        dsimp only [A]
        rw [Real.cos_pi_div_two, Real.cos_zero, mul_zero, mul_zero, Real.cos_zero,
          show (7 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 6 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_six,
          show (1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 6 by ring, Real.cos_pi_div_six]
        ring
      have hcont_f : Continuous fun θ : ℝ ↦ Real.sin θ * (1 - Real.cos (4 / 3 * θ)) := by fun_prop
      rw [← hint_sin]
      exact (ofReal_integral_Ioo_eq_lintegral (by positivity)
        (hcont_f.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) fun θ hθ ↦
        mul_nonneg (sin_pos_of_Ioo_pi_div_two hθ).le (sub_nonneg.mpr (Real.cos_le_one _))).symm
    have hrhs_nn : 0 ≤ 1 - (6 * Real.sqrt 3 - 9) / 7 := by
      have h3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    have hsum_sh := hasSum_of_ofReal_tsum hrow_shifted_nn hrhs_nn hrow_shifted_val
    have hsum_sh_pos : HasSum (fun k : ℕ ↦ rowSum (k + 1)) ((6 * Real.sqrt 3 - 9) / 7 - 1) := by
      simpa only [neg_neg, show -(1 - (6 * Real.sqrt 3 - 9) / 7) =
        (6 * Real.sqrt 3 - 9) / 7 - 1 by ring] using hsum_sh.neg
    rw [← hasSum_nat_add_iff' 1]
    have hrow0 : rowSum 0 = 1 := by simp [rowSum]
    rw [Finset.sum_range_one, hrow0]
    simpa [add_comm] using hsum_sh_pos
  have hnorm_succ : ∀ k : ℕ, HasSum (fun n : ℕ ↦ ‖T (k + 1) n‖)
      ((8 / (3 * Real.sqrt 3)) * rowSum (k + 1) - 2 * T (k + 1) 0) := by
    intro k
    have hk_neg : (ascPochhammer ℝ (k + 1)).eval (-2 / 3 : ℝ) < 0 :=
      hpoch_two_third_neg (k + 1) (by omega)
    have hnum1 : C * ((ascPochhammer ℝ (k + 1)).eval (-2 / 3 : ℝ) *
        (ascPochhammer ℝ (k + 1)).eval (2 / 3 : ℝ) / ((k + 1)! : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg hC_pos (div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hk_neg
          (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3) (k + 1)))
        (by positivity))
    have hT0_neg : T (k + 1) 0 < 0 := by
      dsimp only [T]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hnum1 (by simp))
        (by positivity)
    have hT_pos : ∀ j : ℕ, 0 < T (k + 1) (j + 1) := fun j ↦ by
      dsimp only [T]
      have h3 := ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 1)
      have hn := hpoch_half_neg (j + 1) (by omega)
      have hnum2 : (ascPochhammer ℝ (j + 1)).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ (j + 1)).eval (-1 / 2 : ℝ) / ((j + 1)! : ℝ) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h3 hn) (by positivity)
      exact div_pos (mul_pos_of_neg_of_neg hnum1 hnum2) (by positivity)
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Real.norm_eq_abs, abs_of_neg hT0_neg]
    have htail := (hasSum_nat_add_iff' 1).mpr (hrow_n (k + 1))
    rw [Finset.sum_range_one] at htail
    have hval : (8 / (3 * Real.sqrt 3)) * rowSum (k + 1) - 2 * T (k + 1) 0 - -T (k + 1) 0 =
        (8 / (3 * Real.sqrt 3)) * rowSum (k + 1) - T (k + 1) 0 := by ring
    rw [hval]
    exact htail.congr_fun fun j ↦ by rw [Real.norm_eq_abs, abs_of_pos (hT_pos j)]
  have hnorm_row : ∀ m : ℕ, Summable (fun n : ℕ ↦ ‖T m n‖) := by
    intro m
    rcases m with _ | k
    · rw [← summable_nat_add_iff 1]
      have hT0_neg : ∀ j : ℕ, T 0 (j + 1) < 0 := fun j ↦ by
        dsimp only [T]
        have h1 : C * ((ascPochhammer ℝ 0).eval (-2 / 3 : ℝ) *
            (ascPochhammer ℝ 0).eval (2 / 3 : ℝ) / (0 ! : ℝ)) = C := by simp
        rw [h1]
        have h3 := ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 1)
        have hn := hpoch_half_neg (j + 1) (by omega)
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hC_pos
          (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h3 hn) (by positivity))) (by positivity)
      exact (((summable_nat_add_iff 1).mpr (hrow_n 0).summable).neg).congr fun j ↦ by
        rw [Real.norm_eq_abs, abs_of_neg (hT0_neg j)]
    · exact (hnorm_succ k).summable
  have hrow_norm_sum : Summable (fun m : ℕ ↦ ∑' n : ℕ, ‖T m n‖) := by
    rw [← summable_nat_add_iff 1]
    have hsum1 : Summable (fun k : ℕ ↦ (8 / (3 * Real.sqrt 3)) * rowSum (k + 1)) :=
      ((summable_nat_add_iff 1).mpr hrowSum_eval.summable).mul_left _
    have hsum2 : Summable (fun k : ℕ ↦ 2 * T (k + 1) 0) :=
      ((summable_nat_add_iff 1).mpr (hcol_m 0).summable).mul_left 2
    exact (hsum1.sub hsum2).congr fun k ↦ (hnorm_succ k).tsum_eq.symm
  have hsumm_prod : Summable (fun p : ℕ × ℕ ↦ T p.1 p.2) :=
    Summable.of_norm (summable_prod_of_summable_row (fun m n ↦ ‖T m n‖)
      (fun _ _ ↦ norm_nonneg _) hnorm_row hrow_norm_sum)
  have hrS := hrowSum_eval.mul_left (8 / (3 * Real.sqrt 3))
  have hval_final : (8 / (3 * Real.sqrt 3)) * ((6 * Real.sqrt 3 - 9) / 7) =
      (16 - 8 * Real.sqrt 3) / 7 := by
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hs3]
    nlinarith [hsq]
  rw [hval_final] at hrS
  exact hasSum_col_of_summable_prod T hsumm_prod hrow_n hcol_m hrS

end Papers.arxiv_2505_14392

end
