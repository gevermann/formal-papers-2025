module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Nazmiye Alemdar, Mariam
   Zaarour, Hüseyin Altındiş, "On Bell numbers of type $D$", arXiv:2504.16522 (v1),
   https://arxiv.org/abs/2504.16522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16522.Defs
public import Papers.arxiv_2504_16522.TypeDBellRecurrence
public import PaperLib.Combinatorics.TypeBStirling.SignedBell

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Exponential Generating Function and Dobiński Formula for Type $D$ Bell Numbers

Formalization of Theorem 2.4, the line 306 binomial identity, and Corollary 2.5 of
Section 2 of Arslan--Alemdar--Zaarour--Altındiş (`arXiv:2504.16522v1`, lines 296--336) under
standard Lean axioms, together with a formal counterexample and sharp repair for the sign misprint
in the ODE of `main.tex` lines 312 and 315.

## Main declarations

- Binomial / Stirling identity (line 306): `sum_choose_stirlingSecond_add_eq_bellB`,
  `sum_choose_stirlingSecond_eq_bellB_sub_int`.
- Theorem 2.4 (`\label{00}`, formal and analytic EGF + IVP): `egf_bellTypeD`,
  `complex_hasSum_bellTypeD_div_factorial`, `real_hasSum_bellTypeD_div_factorial`,
  `real_bellTypeD_egf_ivp`, `eq_bellTypeD_egf_of_ivp`.
- Erratum counterexample (`main.tex` lines 312, 315): `erratum_plus_ode_counterexample`.
- Corollary 2.5 (Dobiński-type series): `hasSum_two_mul_pow_div_two_pow_factorial`,
  `hasSum_bellTypeD_dobinski_succ`, `bellTypeD_succ_eq_exp_neg_half_tsum`,
  `hasSum_bellTypeD_dobinski`, `bellTypeD_eq_exp_neg_half_tsum`,
  `bellTypeD_eq_exp_neg_half_tsum_uncond`.

## Source correspondence & errata

`main.tex` (`arXiv:2504.16522v1`, Section 2, lines 296--336).
Erratum: lines 312 and 315 misprint `- e^{(e^{2x}-1)/2}` (from line 311) as `+ e^{(e^{2x}-1)/2}`;
`egf_bellTypeD` and `real_bellTypeD_egf_ivp` use the corrected `-` sign, and
`erratum_plus_ode_counterexample` proves that `D(x)` violates the `+` ODE at `x = 0` while the
unique solution `e^{(e^{2x}-1)/2}(e^x + x)` to the `+` IVP has derivative `3 ≠ D(1)`.
-/

public section

namespace Papers.arxiv_2504_16522

open Finset
open scoped PowerSeries

/-! ### Binomial-Stirling identity for type B Bell numbers -/

private lemma sum_range_choose_stirlingSecond_eq_bellB (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        n.choose i * ∑ k ∈ Finset.range (n - i + 1), 2 ^ (n - i - k) * (n - i).stirlingSecond k =
      Nat.bellB n := by
  have h1 :
      ∑ i ∈ Finset.range (n + 1),
          n.choose i * ∑ k ∈ Finset.range (i + 1), 2 ^ (i - k) * i.stirlingSecond k =
        Nat.bellB n := by
    rw [Nat.bellB_eq_sum_stirlingSecondB]
    simp_rw [Nat.stirlingSecondB_eq_sum_range_choose_stirlingSecond]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : ∑ k ∈ Finset.range (i + 1), 2 ^ (i - k) * n.choose i * i.stirlingSecond k =
        ∑ k ∈ Finset.range (n + 1), 2 ^ (i - k) * n.choose i * i.stirlingSecond k := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
      have hlt : i < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
      simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
    rw [← hsub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← h1, ← Finset.sum_range_reflect (fun i ↦
    n.choose i * ∑ k ∈ Finset.range (i + 1), 2 ^ (i - k) * i.stirlingSecond k) (n + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.choose_symm hin]

/-- Splitting off the `i = 0` term from the binomial-Stirling expansion of `Nat.bellB n`:
$\sum_{i=1}^{n} \binom{n}{i} \sum_{k=0}^{n-i} 2^{n-i-k} S(n-i, k) +
\sum_{k=0}^{n} 2^{n-k} S(n, k) = B(n)$. -/
theorem sum_choose_stirlingSecond_add_eq_bellB (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n,
        n.choose i * ∑ k ∈ Finset.range (n - i + 1), 2 ^ (n - i - k) * (n - i).stirlingSecond k +
      ∑ k ∈ Finset.range (n + 1), 2 ^ (n - k) * n.stirlingSecond k = Nat.bellB n := by
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h := sum_range_choose_stirlingSecond_eq_bellB n
  rw [hsplit, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.sub_zero, one_mul,
    add_comm] at h
  exact h

/-- Integer subtraction form of the binomial-Stirling identity:
$\sum_{i=1}^{n} \binom{n}{i} \sum_{k=0}^{n-i} 2^{n-i-k} S(n-i, k) =
B(n) - \sum_{k=0}^{n} 2^{n-k} S(n, k)$ in $\mathbb{Z}$. -/
theorem sum_choose_stirlingSecond_eq_bellB_sub_int (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n,
        (n.choose i : ℤ) * ∑ k ∈ Finset.range (n - i + 1),
          (2 : ℤ) ^ (n - i - k) * ((n - i).stirlingSecond k : ℤ)) =
      (Nat.bellB n : ℤ) -
        ∑ k ∈ Finset.range (n + 1), (2 : ℤ) ^ (n - k) * (n.stirlingSecond k : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (sum_choose_stirlingSecond_add_eq_bellB n)
  push_cast at h; omega

/-! ### Formal and analytic exponential generating function for type D Bell numbers -/

private lemma derivative_rescale_two_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.derivative (PowerSeries.rescale (2 : R) (PowerSeries.exp R)) =
      (2 : R) • PowerSeries.rescale (2 : R) (PowerSeries.exp R) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_smul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp, smul_eq_mul]
  have h1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  rw [mul_assoc, h1, ← map_mul, Nat.factorial_succ n]
  have hq :
      1 / (((n + 1 : ℕ) * n.factorial : ℕ) : ℚ) * ((n : ℚ) + 1) = 1 / (n.factorial : ℚ) := by
    push_cast
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hn, hn1]
  rw [hq, pow_succ]; ring

private lemma egf_two_pow_stirlingSecond_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.egf (fun n ↦ ∑ k ∈ Finset.range (n + 1),
        (2 : R) ^ (n - k) * (n.stirlingSecond k : R)) =
      (PowerSeries.exp R).subst
        (algebraMap ℚ R (1 / 2) • (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1)) := by
  have hexp_egf : PowerSeries.exp R = PowerSeries.egf (fun _ ↦ (1 : R)) := by
    ext n; simp [PowerSeries.coeff_exp]
  have hmul : PowerSeries.exp R * PowerSeries.egf (fun n ↦ ∑ k ∈ Finset.range (n + 1),
        (2 : R) ^ (n - k) * (n.stirlingSecond k : R)) =
      PowerSeries.egf (fun n ↦ (Nat.bellB n : R)) := by
    rw [hexp_egf, PowerSeries.egf_mul]; congr 1; funext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hnat := congrArg (Nat.cast : ℕ → R) (sum_range_choose_stirlingSecond_eq_bellB n)
    push_cast at hnat; rw [← hnat]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [PowerSeries.egf_bellB R] at hmul
  exact (PowerSeries.isUnit_exp R).mul_left_cancel hmul

/-- Formal exponential generating series for type $D$ Bell numbers:
$\sum_{n \ge 0} D(n) \frac{X^n}{n!} = \exp\bigl(\frac{e^{2X} - 1}{2}\bigr) (e^X - X)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem egf_bellTypeD (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.egf (fun n ↦ (bellTypeD n : R)) =
      (PowerSeries.exp R).subst
          (algebraMap ℚ R (1 / 2) • (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1)) *
        (PowerSeries.exp R - PowerSeries.X) := by
  let W : R⟦X⟧ :=
    algebraMap ℚ R (1 / 2) • (PowerSeries.rescale (2 : R) (PowerSeries.exp R) - 1)
  let expW : R⟦X⟧ := (PowerSeries.exp R).subst W
  let P : R⟦X⟧ := PowerSeries.rescale (2 : R) (PowerSeries.exp R)
  let Q : R⟦X⟧ := PowerSeries.egf (fun n ↦ (Nat.bellB n : R)) - expW
  have hW0 : PowerSeries.constantCoeff W = 0 := by
    have hc : PowerSeries.constantCoeff P = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]
    simp [W, P, hc]
  have hdW : PowerSeries.derivative W = P := by
    have h2 : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num,
        map_one]
    dsimp only [W, P]
    rw [Derivation.map_smul, map_sub, PowerSeries.derivative_one, sub_zero,
      derivative_rescale_two_exp, smul_smul, mul_comm (algebraMap ℚ R (1 / 2)) 2, h2, one_smul]
  have hF_ode :
      (1 : R⟦X⟧) * PowerSeries.derivative (PowerSeries.egf fun n ↦ (bellTypeD n : R)) =
        P * PowerSeries.egf (fun n ↦ (bellTypeD n : R)) + Q := by
    rw [one_mul, PowerSeries.derivative_egf]
    have h2exp : P = PowerSeries.egf (fun k ↦ (2 : R) ^ k) := by
      ext k; simp [P, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_egf,
        one_div, mul_comm]
    have hconv : P * PowerSeries.egf (fun n ↦ (bellTypeD n : R)) =
        PowerSeries.egf (fun n ↦ ∑ k ∈ Finset.range (n + 1),
          (2 : R) ^ k * (n.choose k : R) * (bellTypeD (n - k) : R)) := by
      rw [h2exp, PowerSeries.egf_mul]; congr 1; funext n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hst := egf_two_pow_stirlingSecond_eq R
    change PowerSeries.egf (fun n ↦ ∑ k ∈ Finset.range (n + 1),
        (2 : R) ^ (n - k) * (n.stirlingSecond k : R)) = expW at hst
    have hegf_sub : ∀ a b : ℕ → R, PowerSeries.egf a - PowerSeries.egf b =
        PowerSeries.egf (fun n ↦ a n - b n) := fun a b ↦ by
      ext n; simp [PowerSeries.coeff_egf, mul_sub]
    rw [hconv, show Q = PowerSeries.egf (fun n ↦ (Nat.bellB n : R)) - expW from rfl, ← hst,
      hegf_sub, add_comm, ← PowerSeries.egf_add]
    congr 1; funext n; simp only [Pi.add_apply]
    have hrec := congrArg (Nat.cast : ℕ → R) (bellTypeD_succ n)
    have hsub := congrArg (Int.cast : ℤ → R) (sum_choose_stirlingSecond_eq_bellB_sub_int n)
    push_cast at hrec hsub; rw [hrec, hsub]
  have hG_ode :
      (1 : R⟦X⟧) * PowerSeries.derivative (expW * (PowerSeries.exp R - PowerSeries.X)) =
        P * (expW * (PowerSeries.exp R - PowerSeries.X)) + Q := by
    dsimp only [expW]
    rw [one_mul, Derivation.leibniz,
      PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hW0),
      PowerSeries.derivative_exp, hdW, map_sub, PowerSeries.derivative_exp,
      PowerSeries.derivative_X]
    have hbellB : PowerSeries.exp R * (PowerSeries.exp R).subst W =
        PowerSeries.egf (fun n ↦ (Nat.bellB n : R)) := (PowerSeries.egf_bellB R).symm
    dsimp only [Q, expW]; rw [← hbellB]; ring
  refine PowerSeries.eq_of_mul_derivative_eq_linear (U := (1 : R⟦X⟧)) (P := P) (R := Q)
    isUnit_one ?_ hF_ode hG_ode
  rw [PowerSeries.constantCoeff_egf, bellTypeD_zero, Nat.cast_one, map_mul, map_sub,
    PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_X, sub_zero, mul_one]
  change (1 : R) = PowerSeries.constantCoeff ((PowerSeries.exp R).subst W)
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hW0,
    PowerSeries.constantCoeff_exp, Algebra.algebraMap_self_apply]

private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n
  have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.exp_hasFPowerSeriesAt_zero
  rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _
  rw [NormedSpace.expSeries_apply_eq]; simp

private lemma iteratedDeriv_cexp_two_mul (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (2 * w)) =
      fun w ↦ (2 : ℂ) ^ n * Complex.exp (2 * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext w
    have he : HasDerivAt (fun t : ℂ ↦ Complex.exp (2 * t)) (Complex.exp (2 * w) * 2) w := by
      simpa [mul_comm] using ((hasDerivAt_id w).const_mul (2 : ℂ)).cexp
    rw [(he.const_mul ((2 : ℂ) ^ n)).deriv]; ring

private lemma taylorSeries_cexp_two_mul_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (2 * w)) 0 =
      PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) := by
  ext n
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (2 * w)) 0 := by fun_prop
  rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    iteratedDeriv_cexp_two_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_inv_mul, mul_comm]

private lemma derivative_taylorSeries (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    PowerSeries.derivative (TauCeti.taylorSeries f 0) = TauCeti.taylorSeries (deriv f) 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, hf.hasFPowerSeriesAt.coeff_taylorSeries,
    hf.deriv.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_succ', Nat.factorial_succ]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hn1, hnf]

private lemma taylorSeries_cexp_half_exp_two_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp ((Complex.exp (2 * w) - 1) / 2)) 0 =
      (PowerSeries.exp ℂ).subst
        (algebraMap ℚ ℂ (1 / 2) • (PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) - 1)) := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp ((Complex.exp (2 * w) - 1) / 2)
  let W : ℂ⟦X⟧ := algebraMap ℚ ℂ (1 / 2) • (PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) - 1)
  have hg_an : AnalyticAt ℂ g 0 := by fun_prop
  have hderiv : deriv g = fun w ↦ Complex.exp (2 * w) * g w := by
    ext w
    have he : HasDerivAt (fun t : ℂ ↦ Complex.exp (2 * t)) (Complex.exp (2 * w) * 2) w := by
      simpa [mul_comm] using ((hasDerivAt_id w).const_mul (2 : ℂ)).cexp
    simpa [g, mul_comm] using (((he.sub_const 1).div_const 2).cexp).deriv
  have hts_ode : (1 : ℂ⟦X⟧) * PowerSeries.derivative (TauCeti.taylorSeries g 0) =
      PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) * TauCeti.taylorSeries g 0 + 0 := by
    rw [one_mul, add_zero, derivative_taylorSeries g hg_an, hderiv,
      show (fun w : ℂ ↦ Complex.exp (2 * w) * g w) = (fun w ↦ Complex.exp (2 * w)) * g from rfl,
      TauCeti.taylorSeries_mul (by fun_prop) hg_an, taylorSeries_cexp_two_mul_zero]
  have hW0 : PowerSeries.constantCoeff W = 0 := by
    have hc : PowerSeries.constantCoeff
        (PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]
    simp [W, hc]
  have hdW : PowerSeries.derivative W = PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) := by
    have h2 : (2 : ℂ) * algebraMap ℚ ℂ (1 / 2) = 1 := by norm_num
    dsimp only [W]
    rw [Derivation.map_smul, map_sub, PowerSeries.derivative_one, sub_zero,
      derivative_rescale_two_exp, smul_smul, mul_comm (algebraMap ℚ ℂ (1 / 2)) 2, h2, one_smul]
  have hW_ode : (1 : ℂ⟦X⟧) * PowerSeries.derivative ((PowerSeries.exp ℂ).subst W) =
      PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) * (PowerSeries.exp ℂ).subst W + 0 := by
    rw [one_mul, add_zero,
      PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hW0),
      PowerSeries.derivative_exp, hdW, mul_comm]
  refine PowerSeries.eq_of_mul_derivative_eq_linear
    (U := (1 : ℂ⟦X⟧)) (P := PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)) (R := 0)
    isUnit_one ?_ hts_ode hW_ode
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg_an.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero hW0, PowerSeries.constantCoeff_exp]
  simp [g]

/-- Convergent complex exponential generating series for type $D$ Bell numbers:
$\sum_{n=0}^{\infty} D(n) \frac{z^n}{n!} = \exp\bigl(\frac{e^{2z} - 1}{2}\bigr)(e^z - z)$
for all $z \in \mathbb{C}$. -/
theorem complex_hasSum_bellTypeD_div_factorial (z : ℂ) :
    HasSum (fun n : ℕ ↦ (bellTypeD n : ℂ) * z ^ n / (n.factorial : ℂ))
      (Complex.exp ((Complex.exp (2 * z) - 1) / 2) * (Complex.exp z - z)) := by
  let f : ℂ → ℂ := fun w ↦ Complex.exp ((Complex.exp (2 * w) - 1) / 2) * (Complex.exp w - w)
  have hf_diff : Differentiable ℂ f := by fun_prop
  have hf_an := hf_diff.analyticAt 0
  have hid : TauCeti.taylorSeries (fun w : ℂ ↦ w) 0 = PowerSeries.X := by
    simpa using TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ))
  have hts_lin : TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp w - w) 0 =
      PowerSeries.exp ℂ - PowerSeries.X := by
    rw [show (fun w : ℂ ↦ Complex.exp w - w) =
        Complex.exp + (fun _ : ℂ ↦ (-1 : ℂ)) * fun w ↦ w from by ext w; simp; ring,
      TauCeti.taylorSeries_add analyticAt_cexp (by fun_prop),
      TauCeti.taylorSeries_mul analyticAt_const (by fun_prop), TauCeti.taylorSeries_const,
      taylorSeries_complex_exp_zero, hid, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  have hts_f : TauCeti.taylorSeries f 0 = PowerSeries.egf (fun n ↦ (bellTypeD n : ℂ)) := by
    rw [show f = (fun w : ℂ ↦ Complex.exp ((Complex.exp (2 * w) - 1) / 2)) *
        (fun w ↦ Complex.exp w - w) from rfl,
      TauCeti.taylorSeries_mul (by fun_prop) (by fun_prop), taylorSeries_cexp_half_exp_two_zero,
      hts_lin, egf_bellTypeD ℂ]
  refine (Complex.hasSum_taylorSeries_of_entire hf_diff 0 z).congr_fun fun n ↦ ?_
  have hc : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
    rw [hf_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      div_eq_inv_mul]
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hc, hts_f, PowerSeries.coeff_egf,
    eq_ratCast]
  push_cast; ring

/-- Convergent real exponential generating series for type $D$ Bell numbers:
$\sum_{n=0}^{\infty} D(n) \frac{x^n}{n!} = \exp\bigl(\frac{e^{2x} - 1}{2}\bigr)(e^x - x)$
for all $x \in \mathbb{R}$. -/
theorem real_hasSum_bellTypeD_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ (bellTypeD n : ℝ) * x ^ n / (n.factorial : ℝ))
      (Real.exp ((Real.exp (2 * x) - 1) / 2) * (Real.exp x - x)) := by
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_ofNat, Complex.ofReal_re] using
      Complex.hasSum_re (complex_hasSum_bellTypeD_div_factorial (x : ℂ))

/-! ### Initial value problem verification, uniqueness, and sign erratum counterexample -/

private lemma eq_of_exp_two_ode {g y₁ y₂ : ℝ → ℝ}
    (hy₁ : Differentiable ℝ y₁) (hy₂ : Differentiable ℝ y₂) (hy0 : y₁ 0 = y₂ 0)
    (hode₁ : ∀ x : ℝ, deriv y₁ x = g x + Real.exp (2 * x) * y₁ x)
    (hode₂ : ∀ x : ℝ, deriv y₂ x = g x + Real.exp (2 * x) * y₂ x) (x : ℝ) : y₁ x = y₂ x := by
  let h : ℝ → ℝ := fun t ↦ (y₁ t - y₂ t) * Real.exp (-(Real.exp (2 * t) - 1) / 2)
  have hh_diff : Differentiable ℝ h := by fun_prop
  have hh_deriv : ∀ t : ℝ, deriv h t = 0 := fun t ↦ by
    have hd1 := (hy₁ t).hasDerivAt.fun_sub (hy₂ t).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ -(Real.exp (2 * s) - 1) / 2) (-Real.exp (2 * t)) t := by
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
      convert (((he.sub_const 1).neg).div_const 2) using 1; ring
    dsimp [h]; rw [(hd1.fun_mul hd2.exp).deriv, hode₁ t, hode₂ t]; ring
  have hzero : (y₁ x - y₂ x) * Real.exp (-(Real.exp (2 * x) - 1) / 2) = 0 := by
    simpa [h, hy0] using is_const_of_deriv_eq_zero hh_diff hh_deriv x 0
  exact (mul_eq_zero.mp hzero).elim sub_eq_zero.mp fun hexp ↦ absurd hexp (Real.exp_ne_zero _)

private lemma hasDerivAt_exp_half_exp_two (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp ((Real.exp (2 * t) - 1) / 2))
      (Real.exp ((Real.exp (2 * x) - 1) / 2) * Real.exp (2 * x)) x := by
  have he2 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (Real.exp (2 * x) * 2) x := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
  convert (((he2.sub_const 1).div_const 2).exp) using 1; ring

/-- The exponential generating function $D(x) = e^{(e^{2x} - 1)/2}(e^x - x)$ satisfies the initial
condition $D(0) = 1$ and the linear ODE $D'(x) = e^{(e^{2x} - 1)/2 + x} - e^{(e^{2x} - 1)/2} +
e^{2x} D(x)$ for all $x \in \mathbb{R}$. -/
theorem real_bellTypeD_egf_ivp :
    let D_fn : ℝ → ℝ := fun x ↦ Real.exp ((Real.exp (2 * x) - 1) / 2) * (Real.exp x - x)
    D_fn 0 = 1 ∧ ∀ x : ℝ, deriv D_fn x =
      Real.exp ((Real.exp (2 * x) - 1) / 2 + x) - Real.exp ((Real.exp (2 * x) - 1) / 2) +
        Real.exp (2 * x) * D_fn x := by
  intro D_fn
  refine ⟨by simp [D_fn], fun x ↦ ?_⟩
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp t - t) (Real.exp x - 1) x :=
    (Real.hasDerivAt_exp x).sub (hasDerivAt_id x)
  dsimp [D_fn]; rw [((hasDerivAt_exp_half_exp_two x).fun_mul h2).deriv, Real.exp_add]; ring

/-- Uniqueness for the real exponential generating function initial value problem: any
differentiable function $y : \mathbb{R} \to \mathbb{R}$ with $y(0) = 1$ and
$y'(x) = e^{(e^{2x} - 1)/2 + x} - e^{(e^{2x} - 1)/2} + e^{2x} y(x)$ equals
$e^{(e^{2x} - 1)/2}(e^x - x)$ everywhere. -/
theorem eq_bellTypeD_egf_of_ivp {y : ℝ → ℝ} (hy_diff : Differentiable ℝ y) (hy0 : y 0 = 1)
    (hy_ode : ∀ x : ℝ, deriv y x =
      Real.exp ((Real.exp (2 * x) - 1) / 2 + x) - Real.exp ((Real.exp (2 * x) - 1) / 2) +
        Real.exp (2 * x) * y x) (x : ℝ) :
    y x = Real.exp ((Real.exp (2 * x) - 1) / 2) * (Real.exp x - x) :=
  eq_of_exp_two_ode hy_diff (by fun_prop) (by simp [hy0]) hy_ode real_bellTypeD_egf_ivp.2 x

/-- Counterexample for the sign misprint $+ e^{(e^{2x} - 1)/2}$ in the differential equation:
$D(x) = e^{(e^{2x} - 1)/2}(e^x - x)$ violates the $+$-sign ODE at $x = 0$ since $D'(0) = 1 \ne 3$,
whereas the unique differentiable solution $y_+(x) = e^{(e^{2x} - 1)/2}(e^x + x)$ to the $+$-sign
initial value problem satisfies $y_+(0) = 1$ and $y_+'(0) = 3 \ne D(1)$. -/
theorem erratum_plus_ode_counterexample :
    let D_fn : ℝ → ℝ := fun x ↦ Real.exp ((Real.exp (2 * x) - 1) / 2) * (Real.exp x - x)
    let y_plus : ℝ → ℝ := fun x ↦ Real.exp ((Real.exp (2 * x) - 1) / 2) * (Real.exp x + x)
    (deriv D_fn 0 = 1 ∧
      Real.exp ((Real.exp (2 * 0) - 1) / 2 + 0) + Real.exp ((Real.exp (2 * 0) - 1) / 2) +
        Real.exp (2 * 0) * D_fn 0 = 3 ∧
      deriv D_fn 0 ≠
        Real.exp ((Real.exp (2 * 0) - 1) / 2 + 0) + Real.exp ((Real.exp (2 * 0) - 1) / 2) +
          Real.exp (2 * 0) * D_fn 0) ∧
    (y_plus 0 = 1 ∧
      (∀ x : ℝ, deriv y_plus x =
        Real.exp ((Real.exp (2 * x) - 1) / 2 + x) + Real.exp ((Real.exp (2 * x) - 1) / 2) +
          Real.exp (2 * x) * y_plus x) ∧
      (∀ y : ℝ → ℝ, Differentiable ℝ y → y 0 = 1 →
        (∀ x : ℝ, deriv y x =
          Real.exp ((Real.exp (2 * x) - 1) / 2 + x) + Real.exp ((Real.exp (2 * x) - 1) / 2) +
            Real.exp (2 * x) * y x) →
        ∀ x : ℝ, y x = y_plus x) ∧
      deriv y_plus 0 = 3 ∧ deriv y_plus 0 ≠ (bellTypeD 1 : ℝ)) := by
  intro D_fn y_plus
  have hD_deriv0 : deriv D_fn 0 = 1 := by
    have h := real_bellTypeD_egf_ivp.2 0
    simp only [mul_zero, Real.exp_zero, sub_self, zero_div, add_zero, one_mul, sub_zero] at h
    linarith
  have hrhs0 : Real.exp ((Real.exp (2 * 0) - 1) / 2 + 0) +
      Real.exp ((Real.exp (2 * 0) - 1) / 2) + Real.exp (2 * 0) * D_fn 0 = 3 := by
    norm_num [D_fn]
  have hy_ode : ∀ x : ℝ, deriv y_plus x =
      Real.exp ((Real.exp (2 * x) - 1) / 2 + x) + Real.exp ((Real.exp (2 * x) - 1) / 2) +
        Real.exp (2 * x) * y_plus x := fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp t + t) (Real.exp x + 1) x :=
      (Real.hasDerivAt_exp x).add (hasDerivAt_id x)
    dsimp [y_plus]; rw [((hasDerivAt_exp_half_exp_two x).fun_mul h2).deriv, Real.exp_add]; ring
  have hy0 : y_plus 0 = 1 := by simp [y_plus]
  have hy_deriv0 : deriv y_plus 0 = 3 := by
    have h := hy_ode 0
    simp only [y_plus, mul_zero, Real.exp_zero, sub_self, zero_div, add_zero, one_mul] at h
    linarith
  refine ⟨⟨hD_deriv0, hrhs0, by rw [hD_deriv0, hrhs0]; norm_num⟩,
    ⟨hy0, hy_ode, fun y hy_diff hy_0 hy_ode' x ↦
      eq_of_exp_two_ode hy_diff (by fun_prop) (hy_0.trans hy0.symm) hy_ode' hy_ode x,
      hy_deriv0, by rw [hy_deriv0, bellTypeD_one]; norm_num⟩⟩

/-! ### Dobiński-type explicit formula for type D Bell numbers -/

private lemma hasSum_descFactorial_div_two_pow_factorial (k : ℕ) :
    HasSum (fun r : ℕ ↦ (r.descFactorial k : ℝ) / (2 ^ r * (r.factorial : ℝ)))
      (Real.exp (1 / 2) / (2 : ℝ) ^ k) := by
  have hbase : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) (Real.exp (1 / 2)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)
  have hshift :
      HasSum ((fun r : ℕ ↦ (r.descFactorial k : ℝ) / (2 ^ r * (r.factorial : ℝ))) ∘
          fun m : ℕ ↦ m + k) (Real.exp (1 / 2) / (2 : ℝ) ^ k) := by
    refine (hbase.div_const _).congr_fun fun m ↦ ?_
    have hdesc : ((m + k).descFactorial k : ℝ) * (m.factorial : ℝ) = ((m + k).factorial : ℝ) := by
      exact_mod_cast (show (m + k).descFactorial k * m.factorial = (m + k).factorial by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm,
          ← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)]; simp; ring)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmkf : ((m + k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
    have h2 : (2 : ℝ) ^ (m + k) ≠ 0 := by positivity
    dsimp; rw [pow_add, ← hdesc, div_pow, one_pow]; field_simp [hmf, hmkf, h2]
  rw [← (add_left_injective k).hasSum_iff]
  · exact hshift
  · intro r hr
    have hlt : r < k := not_le.mp fun hge ↦ hr ⟨r - k, Nat.sub_add_cancel hge⟩
    simp [Nat.descFactorial_of_lt hlt]

/-- Explicit series evaluation $\sum_{r=0}^{\infty} \frac{(2r)^m}{2^r r!} = e^{1/2}
\sum_{k=0}^{m} 2^{m - k} S(m, k)$ for every $m \in \mathbb{N}$. -/
theorem hasSum_two_mul_pow_div_two_pow_factorial (m : ℕ) :
    HasSum (fun r : ℕ ↦ (2 * (r : ℝ)) ^ m / (2 ^ r * (r.factorial : ℝ)))
      (Real.exp (1 / 2) *
        ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - k) * (m.stirlingSecond k : ℝ)) := by
  have hsum :
      HasSum (fun r : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
          ((2 : ℝ) ^ m * (m.stirlingSecond k : ℝ)) *
            ((r.descFactorial k : ℝ) / (2 ^ r * (r.factorial : ℝ))))
        (∑ k ∈ Finset.range (m + 1),
          ((2 : ℝ) ^ m * (m.stirlingSecond k : ℝ)) * (Real.exp (1 / 2) / (2 : ℝ) ^ k)) :=
    hasSum_sum fun k _ ↦ (hasSum_descFactorial_div_two_pow_factorial k).mul_left _
  have hsum_eq :
      (∑ k ∈ Finset.range (m + 1),
          ((2 : ℝ) ^ m * (m.stirlingSecond k : ℝ)) * (Real.exp (1 / 2) / (2 : ℝ) ^ k)) =
        Real.exp (1 / 2) *
          ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (m - k) * (m.stirlingSecond k : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkm]
    have hpow : (2 : ℝ) ^ m / (2 : ℝ) ^ k = (2 : ℝ) ^ (m - k) := by
      rw [h2m, mul_div_cancel_left₀ _ (by positivity)]
    rw [← hpow]; ring
  rw [← hsum_eq]; refine hsum.congr_fun fun r ↦ ?_
  have hr : (r : ℝ) ^ m =
      ∑ k ∈ Finset.range (m + 1), (m.stirlingSecond k : ℝ) * (r.descFactorial k : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial r m
  rw [mul_pow, hr, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private noncomputable def doubleTerm (z : ℂ) (m r : ℕ) : ℂ :=
  ((2 * (r : ℂ)) ^ m * z ^ m) / ((m.factorial : ℂ) * 2 ^ r * (r.factorial : ℂ))

private lemma summable_doubleTerm (z : ℂ) :
    Summable (fun p : ℕ × ℕ ↦ doubleTerm z p.1 p.2) := by
  let g : ℕ × ℕ → ℝ := fun p ↦ ‖doubleTerm z p.2 p.1‖
  have hg_norm : ∀ m r : ℕ, g (r, m) =
      ((2 * (r : ℝ) * ‖z‖) ^ m / (m.factorial : ℝ)) / (2 ^ r * (r.factorial : ℝ)) := fun m r ↦ by
    simp only [g, doubleTerm, norm_div, norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_natCast]
    rw [mul_pow]; ring
  have hg_row : ∀ r : ℕ, HasSum (fun m : ℕ ↦ g (r, m))
      (Real.exp (2 * (r : ℝ) * ‖z‖) / (2 ^ r * (r.factorial : ℝ))) := fun r ↦ by
    have h0 : HasSum (fun m : ℕ ↦ (2 * (r : ℝ) * ‖z‖) ^ m / (m.factorial : ℝ))
        (Real.exp (2 * (r : ℝ) * ‖z‖)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (2 * (r : ℝ) * ‖z‖)
    exact (h0.div_const (2 ^ r * (r.factorial : ℝ))).congr_fun fun m ↦ hg_norm m r
  have hg_outer : HasSum (fun r : ℕ ↦ ∑' m : ℕ, g (r, m))
      (Real.exp (Real.exp (2 * ‖z‖) / 2)) := by
    have hexp : HasSum (fun r : ℕ ↦ (Real.exp (2 * ‖z‖) / 2) ^ r / (r.factorial : ℝ))
        (Real.exp (Real.exp (2 * ‖z‖) / 2)) := by
      simpa [Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (Real.exp (2 * ‖z‖) / 2)
    refine hexp.congr_fun fun r ↦ ?_
    rw [(hg_row r).tsum_eq, div_pow,
      show 2 * (r : ℝ) * ‖z‖ = (r : ℝ) * (2 * ‖z‖) by ring, Real.exp_nat_mul]; ring
  have hg_prod : Summable g :=
    (summable_prod_of_nonneg fun p ↦ norm_nonneg _).mpr
      ⟨fun r ↦ (hg_row r).summable, hg_outer.summable⟩
  exact Summable.of_norm hg_prod.prod_symm

private lemma doubleTerm_hasSum_col (z : ℂ) (r : ℕ) :
    HasSum (fun m : ℕ ↦ doubleTerm z m r)
      ((Complex.exp (2 * z) / 2) ^ r / (r.factorial : ℂ)) := by
  have hexp : HasSum (fun m : ℕ ↦ (2 * (r : ℂ) * z) ^ m / (m.factorial : ℂ))
      (Complex.exp (2 * (r : ℂ) * z)) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (2 * (r : ℂ) * z)
  have hcol_eq : Complex.exp (2 * (r : ℂ) * z) / (2 ^ r * (r.factorial : ℂ)) =
      (Complex.exp (2 * z) / 2) ^ r / (r.factorial : ℂ) := by
    rw [div_pow, show (2 : ℂ) * (r : ℂ) * z = (r : ℂ) * (2 * z) by ring,
      Complex.exp_nat_mul]
    ring
  rw [← hcol_eq]
  refine (hexp.div_const (2 ^ r * (r.factorial : ℂ))).congr_fun fun m ↦ ?_
  dsimp [doubleTerm]; rw [mul_pow]; ring

private lemma hasSum_row_of_prod_col {f : ℕ → ℕ → ℂ} {c : ℕ → ℂ} {S : ℂ}
    (hs : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2))
    (hc : ∀ r : ℕ, HasSum (fun m : ℕ ↦ f m r) (c r)) (houter : HasSum c S) :
    HasSum (fun m : ℕ ↦ ∑' r : ℕ, f m r) S := by
  have hf_row : ∀ m : ℕ, Summable (f m) := fun m ↦ hs.comp_injective (Prod.mk_right_injective m)
  have hrow := hs.hasSum.prod_fiberwise fun m ↦ (hf_row m).hasSum
  have hswap : HasSum (fun p : ℕ × ℕ ↦ f p.2 p.1) (∑' p : ℕ × ℕ, f p.1 p.2) :=
    (Equiv.hasSum_iff (Equiv.prodComm ℕ ℕ)).mpr hs.hasSum
  rwa [← (hswap.prod_fiberwise hc).unique houter]

private lemma doubleTerm_hasSum_m (z : ℂ) :
    HasSum (fun m : ℕ ↦ ∑' r : ℕ, doubleTerm z m r) (Complex.exp (Complex.exp (2 * z) / 2)) := by
  have hexp : HasSum (fun r : ℕ ↦ (Complex.exp (2 * z) / 2) ^ r / (r.factorial : ℂ))
      (Complex.exp (Complex.exp (2 * z) / 2)) := by
    simpa [Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp (Complex.exp (2 * z) / 2)
  exact hasSum_row_of_prod_col (summable_doubleTerm z) (doubleTerm_hasSum_col z) hexp

private lemma complex_hasSum_exp_half_exp_two (z : ℂ) :
    HasSum (fun m : ℕ ↦
        ((Real.exp (-1 / 2) *
            ∑' r : ℕ, (2 * (r : ℝ)) ^ m / (2 ^ r * (r.factorial : ℝ)) : ℝ) : ℂ) *
          z ^ m / (m.factorial : ℂ))
      (Complex.exp ((Complex.exp (2 * z) - 1) / 2)) := by
  have hexp_eq : Complex.exp (-1 / 2) * Complex.exp (Complex.exp (2 * z) / 2) =
      Complex.exp ((Complex.exp (2 * z) - 1) / 2) := by rw [← Complex.exp_add]; congr 1; ring
  rw [← hexp_eq]
  refine ((doubleTerm_hasSum_m z).mul_left (Complex.exp (-1 / 2))).congr_fun fun m ↦ ?_
  have hreal : (∑' r : ℕ, doubleTerm z m r) =
      ((∑' r : ℕ, (2 * (r : ℝ)) ^ m / (2 ^ r * (r.factorial : ℝ)) : ℝ) : ℂ) *
        (z ^ m / (m.factorial : ℂ)) := by
    have hterm : ∀ r : ℕ, doubleTerm z m r =
        (((2 * (r : ℝ)) ^ m / (2 ^ r * (r.factorial : ℝ)) : ℝ) : ℂ) *
          (z ^ m / (m.factorial : ℂ)) := fun r ↦ by dsimp [doubleTerm]; push_cast; ring
    simp_rw [hterm]; rw [tsum_mul_right, ← Complex.ofReal_tsum]
  have hexp_c : ((Real.exp (-1 / 2) : ℝ) : ℂ) = Complex.exp (-1 / 2) := by
    rw [Complex.ofReal_exp]; norm_num
  rw [hreal, ← hexp_c, ← mul_assoc, ← Complex.ofReal_mul]; ring

private lemma coeff_eq_of_forall_hasSum {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ z : ℂ, HasSum (fun n : ℕ ↦ a n * z ^ n / (n.factorial : ℂ)) (f z))
    (hb : ∀ z : ℂ, HasSum (fun n : ℕ ↦ b n * z ^ n / (n.factorial : ℂ)) (f z)) (n : ℕ) :
    a n = b n := by
  let p₁ : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k ↦ a k / (k.factorial : ℂ)
  let p₂ : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k ↦ b k / (k.factorial : ℂ)
  have hp₁ : HasFPowerSeriesAt f p₁ 0 := hasFPowerSeriesAt_iff.mpr
    (Filter.Eventually.of_forall fun z ↦ by
      simpa [p₁, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] using
        (ha z).congr_fun fun k ↦ by ring)
  have hp₂ : HasFPowerSeriesAt f p₂ 0 := hasFPowerSeriesAt_iff.mpr
    (Filter.Eventually.of_forall fun z ↦ by
      simpa [p₂, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] using
        (hb z).congr_fun fun k ↦ by ring)
  have heq := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n)
    (hp₁.eq_formalMultilinearSeries hp₂)
  simp only [p₁, p₂, FormalMultilinearSeries.coeff_ofScalars] at heq
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hnf] at heq; exact heq

private lemma cast_bellTypeD_eq_bellB_sub (n : ℕ) :
    (bellTypeD n : ℝ) = (Nat.bellB n : ℝ) -
      if n = 0 then (0 : ℝ) else
        (n : ℝ) * (Real.exp (-1 / 2) *
          ∑' r : ℕ, (2 * (r : ℝ)) ^ (n - 1) / (2 ^ r * (r.factorial : ℝ))) := by
  let c : ℕ → ℝ := fun m ↦
    Real.exp (-1 / 2) * ∑' r : ℕ, (2 * (r : ℝ)) ^ m / (2 ^ r * (r.factorial : ℝ))
  have hshift : ∀ z : ℂ,
      HasSum (fun k : ℕ ↦
          (if k = 0 then (0 : ℂ) else (k : ℂ) * ((c (k - 1) : ℝ) : ℂ)) *
            z ^ k / (k.factorial : ℂ))
        (z * Complex.exp ((Complex.exp (2 * z) - 1) / 2)) := fun z ↦ by
    have hmul := (complex_hasSum_exp_half_exp_two z).mul_left z
    have hsucc : HasSum (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℂ) * ((c m : ℝ) : ℂ) * z ^ (m + 1) / ((m + 1).factorial : ℂ))
        (z * Complex.exp ((Complex.exp (2 * z) - 1) / 2)) := by
      refine hmul.congr_fun fun m ↦ ?_
      rw [Nat.factorial_succ, pow_succ']
      have hm1 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      dsimp [c]; push_cast; field_simp [hm1]
    exact (hasSum_nat_add_iff' 1).mp (by simpa using hsucc)
  have hsub : ∀ z : ℂ,
      HasSum (fun k : ℕ ↦
          ((Nat.bellB k : ℂ) -
              if k = 0 then (0 : ℂ) else (k : ℂ) * ((c (k - 1) : ℝ) : ℂ)) *
            z ^ k / (k.factorial : ℂ))
        (Complex.exp ((Complex.exp (2 * z) - 1) / 2) * (Complex.exp z - z)) := fun z ↦ by
    have hsum_eq : Complex.exp ((Complex.exp (2 * z) - 1) / 2 + z) -
        z * Complex.exp ((Complex.exp (2 * z) - 1) / 2) =
        Complex.exp ((Complex.exp (2 * z) - 1) / 2) * (Complex.exp z - z) := by
      rw [Complex.exp_add]; ring
    rw [← hsum_eq]
    exact ((Complex.hasSum_bellB_div_factorial z).sub (hshift z)).congr_fun fun k ↦ by ring
  have heqR := congrArg Complex.re
    (coeff_eq_of_forall_hasSum complex_hasSum_bellTypeD_div_factorial hsub n)
  rcases n with _ | m
  · simp
  · simp only [Nat.cast_add, Nat.cast_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel, Complex.natCast_re, Complex.add_re, Complex.one_re,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.natCast_im, Complex.add_im,
      Complex.one_im, add_zero, Complex.ofReal_im, mul_zero, sub_zero] at heqR
    simpa [c] using heqR

/-- Dobiński-type convergent series identity for all $n \in \mathbb{N}$:
$\sum_{r=0}^{\infty} \frac{(2r + 1)^n - \mathbf{1}_{n > 0} n (2r)^{n - 1}}{2^r r!} =
e^{1/2} D(n)$. -/
theorem hasSum_bellTypeD_dobinski (n : ℕ) :
    HasSum (fun r : ℕ ↦ ((2 * (r : ℝ) + 1) ^ n -
        (if n = 0 then (0 : ℝ) else (n : ℝ) * (2 * (r : ℝ)) ^ (n - 1))) /
          (2 ^ r * (r.factorial : ℝ)))
      (Real.exp (1 / 2) * (bellTypeD n : ℝ)) := by
  have hB : HasSum (fun r : ℕ ↦ (2 * (r : ℝ) + 1) ^ n / (2 ^ r * (r.factorial : ℝ)))
      (Real.exp (1 / 2) * (Nat.bellB n : ℝ)) := Real.hasSum_bellB_dobinski n
  have htail :
      HasSum (fun r : ℕ ↦ (if n = 0 then (0 : ℝ) else (n : ℝ) * (2 * (r : ℝ)) ^ (n - 1)) /
          (2 ^ r * (r.factorial : ℝ)))
        (if n = 0 then (0 : ℝ) else
          (n : ℝ) * ∑' r : ℕ, (2 * (r : ℝ)) ^ (n - 1) / (2 ^ r * (r.factorial : ℝ))) := by
    by_cases hn : n = 0
    · simp [hn, hasSum_zero]
    · simp only [hn, ↓reduceIte]
      exact (((hasSum_two_mul_pow_div_two_pow_factorial (n - 1)).summable.hasSum).mul_left
        (n : ℝ)).congr_fun fun r ↦ by ring
  have hrhs : Real.exp (1 / 2) * (Nat.bellB n : ℝ) -
      (if n = 0 then (0 : ℝ) else
        (n : ℝ) * ∑' r : ℕ, (2 * (r : ℝ)) ^ (n - 1) / (2 ^ r * (r.factorial : ℝ))) =
      Real.exp (1 / 2) * (bellTypeD n : ℝ) := by
    rw [cast_bellTypeD_eq_bellB_sub n]
    by_cases hn : n = 0
    · simp [hn]
    · have h0 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      simp only [hn, ↓reduceIte, mul_sub]
      calc Real.exp (1 / 2) * (Nat.bellB n : ℝ) -
            (n : ℝ) * ∑' r : ℕ, (2 * (r : ℝ)) ^ (n - 1) / (2 ^ r * (r.factorial : ℝ))
          = Real.exp (1 / 2) * (Nat.bellB n : ℝ) - (Real.exp (1 / 2) * Real.exp (-1 / 2)) *
              ((n : ℝ) * ∑' r : ℕ, (2 * (r : ℝ)) ^ (n - 1) / (2 ^ r * (r.factorial : ℝ))) := by
            rw [h0, one_mul]
        _ = _ := by ring
  rw [← hrhs]
  exact (hB.sub htail).congr_fun fun r ↦ by ring

/-- Explicit `tsum` Dobiński-type formula for all $n \in \mathbb{N}$:
$D(n) = e^{-1/2} \sum_{r \ge 0} \frac{(2r + 1)^n - \mathbf{1}_{n > 0} n (2r)^{n - 1}}{2^r r!}$. -/
theorem bellTypeD_eq_exp_neg_half_tsum (n : ℕ) :
    (bellTypeD n : ℝ) =
      Real.exp (-1 / 2) * ∑' r : ℕ, ((2 * (r : ℝ) + 1) ^ n -
        (if n = 0 then (0 : ℝ) else (n : ℝ) * (2 * (r : ℝ)) ^ (n - 1))) /
          (2 ^ r * (r.factorial : ℝ)) := by
  rw [(hasSum_bellTypeD_dobinski n).tsum_eq, ← mul_assoc, ← Real.exp_add]
  have h0 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
  rw [h0, Real.exp_zero, one_mul]

/-- Dobiński-type convergent series identity at $n + 1$:
$\sum_{r=0}^{\infty} \frac{(2r + 1)^{n + 1} - (n + 1)(2r)^n}{2^r r!} = e^{1/2} D(n + 1)$. -/
theorem hasSum_bellTypeD_dobinski_succ (n : ℕ) :
    HasSum (fun r : ℕ ↦ ((2 * (r : ℝ) + 1) ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * (2 * (r : ℝ)) ^ n) /
        (2 ^ r * (r.factorial : ℝ)))
      (Real.exp (1 / 2) * (bellTypeD (n + 1) : ℝ)) := by
  simpa using hasSum_bellTypeD_dobinski (n + 1)

/-- Explicit `tsum` Dobiński-type formula at $n + 1$:
$D(n + 1) = e^{-1/2} \sum_{r \ge 0} \frac{(2r + 1)^{n + 1} - (n + 1)(2r)^n}{2^r r!}$. -/
theorem bellTypeD_succ_eq_exp_neg_half_tsum (n : ℕ) :
    (bellTypeD (n + 1) : ℝ) =
      Real.exp (-1 / 2) * ∑' r : ℕ, ((2 * (r : ℝ) + 1) ^ (n + 1) -
        ((n + 1 : ℕ) : ℝ) * (2 * (r : ℝ)) ^ n) / (2 ^ r * (r.factorial : ℝ)) := by
  simpa using bellTypeD_eq_exp_neg_half_tsum (n + 1)

/-- Equivalence of the guarded Dobiński summand with $(2r + 1)^n - n (2r)^{n - 1}$ in $\mathbb{R}$
and resulting unguarded `tsum` identity $D(n) = e^{-1/2} \sum_{r \ge 0}
\frac{(2r + 1)^n - n(2r)^{n - 1}}{2^r r!}$ for all $n \in \mathbb{N}$. -/
theorem bellTypeD_eq_exp_neg_half_tsum_uncond (n : ℕ) :
    (bellTypeD n : ℝ) =
      Real.exp (-1 / 2) * ∑' r : ℕ,
        ((2 * (r : ℝ) + 1) ^ n - (n : ℝ) * (2 * (r : ℝ)) ^ (n - 1)) /
          (2 ^ r * (r.factorial : ℝ)) := by
  rw [bellTypeD_eq_exp_neg_half_tsum n]
  congr 1; exact tsum_congr fun r ↦ by cases n <;> simp

end Papers.arxiv_2504_16522
