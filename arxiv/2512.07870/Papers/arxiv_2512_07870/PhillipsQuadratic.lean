module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07870.PhillipsMoments

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Quadratic Corollary and Examples 5–6 for Phillips-Type Structures (`arXiv:2512.07870`, Section 3)

Formalizes the Quadratic Corollary (`phillipsCentralMoment_quadratic_rec`,
`phillipsCentralMoment_two_eq`, `phillipsCentralMoment_two_expanded`) and Examples 5 and 6
(`matstud__6_.tex:464-509`, eq. `(8)`) for Phillips-type statistical structures whose auxiliary
covariance characteristic is quadratic (`h(t) = a t^2 + b t + c`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2512_07870

open scoped Topology

public section

private theorem probDeriv_eq_zero_of_forall_prob_eq_zero_q (B : StatisticalStructureB)
    {n k : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : x ∈ B.domain) (h0 : ∀ y ∈ B.domain, B.prob n k y = 0) :
    B.probDeriv n k x = 0 := by
  have hev : (fun y ↦ B.prob n k y) =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [B.domain_open.mem_nhds hx] with y hy; exact h0 y hy
  exact ((B.hasDerivAt_prob hn hx).congr_of_eventuallyEq hev.symm).unique
    (hasDerivAt_const x (0 : ℝ))

private theorem probDeriv_eq_zero_of_prob_eq_zero_q (B : StatisticalStructureB)
    {n k : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : x ∈ B.domain) (hp0 : B.prob n k x = 0) :
    B.probDeriv n k x = 0 := by
  have hmin : IsLocalMin (fun y : ℝ ↦ B.prob n k y) x := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [B.domain_open.mem_nhds hx] with y hy
    rw [hp0]; exact B.prob_nonneg hn hy
  exact hmin.hasDerivAt_eq_zero (B.hasDerivAt_prob hn hx)

private theorem integral_sum_range_eq_q {r : ℕ} (g : ℕ → ℝ → ℝ)
    (hg : ∀ i ∈ Finset.range r, MeasureTheory.Integrable (g i)) :
    (∫ t : ℝ, ∑ i ∈ Finset.range r, g i t) = ∑ i ∈ Finset.range r, ∫ t : ℝ, g i t := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hg_prev : ∀ i ∈ Finset.range r, MeasureTheory.Integrable (g i) := fun i hi ↦
      hg i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hint_prev : MeasureTheory.Integrable (fun t : ℝ ↦ ∑ i ∈ Finset.range r, g i t) := by
      clear ih hg
      induction r with
      | zero => simp
      | succ r' ihr =>
        have h1 := ihr fun i hi ↦ hg_prev i
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
        refine (h1.add (hg_prev r' (Finset.self_mem_range_succ r'))).congr
          (Filter.Eventually.of_forall fun t ↦ ?_)
        simp [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    rw [MeasureTheory.integral_add hint_prev (hg r (Finset.self_mem_range_succ r)), ih hg_prev]

private theorem poly_eval_eq_sum_taylor_q (f : Polynomial ℝ) {r : ℕ} (hr : f.natDegree ≤ r)
    (x t : ℝ) :
    f.eval t = ∑ i ∈ Finset.range (r + 1),
      ((Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ)) * (t - x) ^ i := by
  have hsum := congrArg (fun p : Polynomial ℝ ↦ p.eval t) (Polynomial.sum_taylor_eq f x)
  have hcoeff : ∀ i : ℕ, (f.taylor x).coeff i =
      (Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ) := by
    intro i
    have hfac : ((i.factorial : ℝ)) * (Polynomial.hasseDeriv i f).eval x =
        (Polynomial.derivative^[i] f).eval x := by
      have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval x)
        (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := i)) f)
      simpa [Polynomial.smul_eq_C_mul] using h1
    rw [Polynomial.taylor_coeff, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
      mul_comm]
    exact hfac
  have hdeg : (f.taylor x).natDegree ≤ r := by rwa [Polynomial.natDegree_taylor]
  rw [← hsum]
  simp only [Polynomial.eval_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X]
  rw [← Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hdeg)))
    (fun i _ hi ↦ by
      have hc0 : (f.taylor x).coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      have hder0 : (Polynomial.derivative^[i] f).eval x / (i.factorial : ℝ) = 0 := by
        rw [← hcoeff i, hc0]
      rw [hder0, zero_mul])]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]

private theorem sub_mul_choose_eq_q (n j : ℕ) (hj : j ≤ n) :
    (n + 1 - j) * (n + 1).choose j = (n + 1) * n.choose j := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0; simp
  | succ n ih =>
    rcases j with _ | j'
    · simp
    · rcases eq_or_lt_of_le hj with h_eq | hlt
      · have hjn : j' = n := by omega
        subst hjn; simp
      · have hj' : j' ≤ n := by omega
        have hsub1 : n + 1 + 1 - (j' + 1) = n + 1 - j' := by omega
        have hsub2 : n + 1 - (j' + 1) + 1 = n + 1 - j' := by omega
        rw [hsub1, Nat.choose_succ_succ (n + 1) j', Nat.mul_add, ih j' hj']
        have h2 := ih (j' + 1) (by omega)
        have hadd : (n + 1 - j') * (n + 1).choose (j' + 1) =
            (n + 1 - (j' + 1)) * (n + 1).choose (j' + 1) + (n + 1).choose (j' + 1) := by
          rw [← hsub2, Nat.add_mul, one_mul]
        rw [hadd, h2, Nat.choose_succ_succ n j']; ring

private theorem integral_sub_pow_mul_density_eq_sum_q (H : StatisticalStructureH)
    {n k q : ℕ} (hnH : H.minOrder ≤ n) (hk : H.validIndex n k)
    (hadm : H.momentAdmissible n q) (z : ℝ) :
    (∫ t : ℝ, (t - z) ^ q * H.density n k t) =
      ∑ j ∈ Finset.range (q + 1),
        ((-z) ^ (q - j) * (Nat.choose q j : ℝ)) * ∫ t : ℝ, t ^ j * H.density n k t := by
  have hfn : (fun t : ℝ ↦ (t - z) ^ q * H.density n k t) =
      fun t ↦ ∑ j ∈ Finset.range (q + 1),
        ((-z) ^ (q - j) * (Nat.choose q j : ℝ)) * (t ^ j * H.density n k t) := by
    ext t; rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn, integral_sum_range_eq_q _ fun j hj ↦
    (H.integrable_pow_mul_density hnH hk
      (H.momentAdmissible_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hadm)).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [MeasureTheory.integral_const_mul]

/-- Polynomial representation of raw moments `∫ t, t ^ j * h_{n,k}(t) dt = P.eval k`
for a statistical structure **H** with quadratic covariance characteristic `h(t) = a t^2 + b t + c`
(`arXiv:2512.07870`, Section 3). -/
theorem quadratic_rawMomentH_isPoly (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n m : ℕ} (hn : H.minOrder ≤ n) (hadm : H.momentAdmissible n m)
    (hna : ∀ j : ℕ, 1 ≤ j → j ≤ m → (n : ℝ) - ((j + 1 : ℕ) : ℝ) * a ≠ 0) :
    ∀ j : ℕ, j ≤ m → ∃ P : Polynomial ℝ, ∀ k : ℕ, H.validIndex n k →
      ∫ t : ℝ, t ^ j * H.density n k t = P.eval (k : ℝ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjm
    rcases j with _ | j'
    · refine ⟨1, fun k hk ↦ ?_⟩
      simpa using H.integral_density_eq_one hn hk
    · obtain ⟨P₁, hP₁⟩ := ih j' (by omega) (by omega)
      obtain ⟨P₀, hP₀⟩ := ih (j' - 1) (by omega) (by omega)
      let denom : ℝ := (n : ℝ) - ((j' + 2 : ℕ) : ℝ) * a
      have hdenom : denom ≠ 0 := by
        simpa [denom, Nat.add_assoc] using hna (j' + 1) (by omega) hjm
      let P : Polynomial ℝ := Polynomial.C denom⁻¹ *
        ((Polynomial.X + Polynomial.C (((j' + 1 : ℕ) : ℝ) * b)) * P₁ +
          Polynomial.C ((j' : ℝ) * c) * P₀)
      refine ⟨P, fun k hk ↦ ?_⟩
      let Hpoly : Polynomial ℝ :=
        Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
      let Q : Polynomial ℝ := Polynomial.X ^ j'
      have hHcov : ∀ t ∈ H.support, H.covChar t = Hpoly.eval t := fun t ht ↦ by
        simp [Hpoly, hcov t ht]
      have hQdeg : Q.natDegree + 1 ≤ m := by
        have : Q.natDegree ≤ j' := Polynomial.natDegree_X_pow_le j'; omega
      have hibp := H.integral_covChar_mul_poly_mul_densityDeriv hn hk Hpoly Q hHcov
        (H.momentAdmissible_anti hQdeg hadm)
      have hL : (∫ t in interior H.support, (Hpoly * Q).eval t * H.densityDeriv n k t) =
          ∫ t : ℝ, ((k : ℝ) - (n : ℝ) * t) * t ^ j' * H.density n k t := by
        rw [← H.setIntegral_interior_mul_density hn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_interior fun t ht ↦ ?_
        simp only [Polynomial.eval_mul, Q, Polynomial.eval_pow, Polynomial.eval_X,
          ← hHcov t (interior_subset ht)]
        calc H.covChar t * t ^ j' * H.densityDeriv n k t
            = t ^ j' * (H.covChar t * H.densityDeriv n k t) := by ring
          _ = t ^ j' * (((k : ℝ) - (n : ℝ) * t) * H.density n k t) := by rw [H.ode_eq hn ht]
          _ = ((k : ℝ) - (n : ℝ) * t) * t ^ j' * H.density n k t := by ring
      have hR : (∫ t in interior H.support,
            (Polynomial.derivative (Hpoly * Q)).eval t * H.density n k t) =
          ∫ t : ℝ, (((j' + 2 : ℕ) : ℝ) * a * t ^ (j' + 1) +
            ((j' + 1 : ℕ) : ℝ) * b * t ^ j' + (j' : ℝ) * c * t ^ (j' - 1)) * H.density n k t := by
        rw [← H.setIntegral_interior_mul_density hn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_interior fun t _ ↦ ?_
        congr 1
        rw [Polynomial.derivative_mul]
        simp only [Hpoly, Q, Polynomial.derivative_add, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X,
          Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero,
          Polynomial.eval_one]
        rcases j' with _ | j₀
        · simp; ring
        · have hp1 : t ^ (j₀ + 1 + 1) = t ^ 2 * t ^ j₀ := by ring
          have hp2 : t ^ (j₀ + 1) = t * t ^ j₀ := pow_succ' _ _
          simp only [Nat.succ_sub_one, hp1, hp2]; push_cast; ring
      rw [hL, hR] at hibp
      have hi1 := H.integrable_pow_mul_density hn hk (H.momentAdmissible_anti hjm hadm)
      have hi0 := H.integrable_pow_mul_density hn hk
        (H.momentAdmissible_anti (by omega : j' ≤ m) hadm)
      have him1 := H.integrable_pow_mul_density hn hk
        (H.momentAdmissible_anti (by omega : j' - 1 ≤ m) hadm)
      have hlinL : (∫ t : ℝ, ((k : ℝ) - (n : ℝ) * t) * t ^ j' * H.density n k t) =
          (k : ℝ) * (∫ t : ℝ, t ^ j' * H.density n k t) -
            (n : ℝ) * (∫ t : ℝ, t ^ (j' + 1) * H.density n k t) := by
        have hfn : (fun t : ℝ ↦ ((k : ℝ) - (n : ℝ) * t) * t ^ j' * H.density n k t) =
            fun t ↦ (k : ℝ) * (t ^ j' * H.density n k t) -
              (n : ℝ) * (t ^ (j' + 1) * H.density n k t) := by ext t; rw [pow_succ']; ring
        rw [hfn, MeasureTheory.integral_sub (hi0.const_mul _) (hi1.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have hlinR : (∫ t : ℝ, (((j' + 2 : ℕ) : ℝ) * a * t ^ (j' + 1) +
          ((j' + 1 : ℕ) : ℝ) * b * t ^ j' + (j' : ℝ) * c * t ^ (j' - 1)) * H.density n k t) =
          ((j' + 2 : ℕ) : ℝ) * a * (∫ t : ℝ, t ^ (j' + 1) * H.density n k t) +
            ((j' + 1 : ℕ) : ℝ) * b * (∫ t : ℝ, t ^ j' * H.density n k t) +
            (j' : ℝ) * c * (∫ t : ℝ, t ^ (j' - 1) * H.density n k t) := by
        have hfn : (fun t : ℝ ↦ (((j' + 2 : ℕ) : ℝ) * a * t ^ (j' + 1) +
            ((j' + 1 : ℕ) : ℝ) * b * t ^ j' + (j' : ℝ) * c * t ^ (j' - 1)) * H.density n k t) =
            fun t ↦ (((j' + 2 : ℕ) : ℝ) * a * (t ^ (j' + 1) * H.density n k t) +
              ((j' + 1 : ℕ) : ℝ) * b * (t ^ j' * H.density n k t)) +
              (j' : ℝ) * c * (t ^ (j' - 1) * H.density n k t) := by ext t; ring
        have h12 := MeasureTheory.integral_add (hi1.const_mul (((j' + 2 : ℕ) : ℝ) * a))
          (hi0.const_mul (((j' + 1 : ℕ) : ℝ) * b))
        have h123 := MeasureTheory.integral_add
          ((hi1.const_mul (((j' + 2 : ℕ) : ℝ) * a)).add
            (hi0.const_mul (((j' + 1 : ℕ) : ℝ) * b)))
          (him1.const_mul ((j' : ℝ) * c))
        simp only [Pi.add_apply] at h12 h123
        rw [hfn, h123, h12, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hlinL, hlinR, hP₁ k hk, hP₀ k hk] at hibp
      simp only [P, denom, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hdenom]
      linear_combination hibp

private theorem summable_prob_mul_poly (B : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ B.domain) (P : Polynomial ℝ) :
    Summable (fun k : ℕ ↦ B.prob n k x * P.eval (k : ℝ)) := by
  have hexp : ∀ k : ℕ, B.prob n k x * P.eval (k : ℝ) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        ((Polynomial.derivative^[i] P).eval ((n : ℝ) * x) / (i.factorial : ℝ)) *
          (B.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ i) := by
    intro k
    rw [poly_eval_eq_sum_taylor_q P le_rfl ((n : ℝ) * x) (k : ℝ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hexp]
  exact summable_sum fun i _ ↦ (B.summable_moment hn hx i).mul_left _

private theorem summable_probDeriv_mul_sub_pow (B : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ B.domain) (i : ℕ) :
    Summable (fun k : ℕ ↦ B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i) := by
  by_cases hb : B.covChar x = 0
  · refine summable_of_ne_finset_zero (s := {Nat.floor ((n : ℝ) * x)}) fun k hk ↦ ?_
    have hk_ne : (k : ℝ) - (n : ℝ) * x ≠ 0 := by
      intro h0
      apply hk
      simp only [Finset.mem_singleton]
      have hkx : (n : ℝ) * x = (k : ℝ) := by linarith
      rw [hkx, Nat.floor_natCast]
    have hp0 : B.prob n k x = 0 := by
      have hode := B.ode_eq hn hx (k := k)
      rw [hb, zero_mul] at hode
      exact (mul_eq_zero.mp hode.symm).resolve_left hk_ne
    rw [probDeriv_eq_zero_of_prob_eq_zero_q B hn hx hp0, zero_mul]
  · have hfn : (fun k : ℕ ↦ B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i) =
        fun k ↦ (B.covChar x)⁻¹ * (B.prob n k x * ((k : ℝ) - (n : ℝ) * x) ^ (i + 1)) := by
      ext k
      have hp : B.probDeriv n k x =
          (B.covChar x)⁻¹ * (((k : ℝ) - (n : ℝ) * x) * B.prob n k x) := by
        rw [← B.ode_eq hn hx, inv_mul_cancel_left₀ hb]
      rw [hp, pow_succ']; ring
    rw [hfn]
    exact (B.summable_moment hn hx (i + 1)).mul_left _

private theorem hasDerivAt_tsum_prob_mul_poly (B : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ B.domain) (P : Polynomial ℝ) :
    Summable (fun k : ℕ ↦ B.probDeriv n k x * P.eval (k : ℝ)) ∧
    HasDerivAt (fun y : ℝ ↦ ∑' k : ℕ, B.prob n k y * P.eval (k : ℝ))
      (∑' k : ℕ, B.probDeriv n k x * P.eval (k : ℝ)) x := by
  have hsum_deriv : Summable (fun k : ℕ ↦ B.probDeriv n k x * P.eval (k : ℝ)) := by
    have hexp : ∀ k : ℕ, B.probDeriv n k x * P.eval (k : ℝ) =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          ((Polynomial.derivative^[i] P).eval ((n : ℝ) * x) / (i.factorial : ℝ)) *
            (B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i) := by
      intro k
      rw [poly_eval_eq_sum_taylor_q P le_rfl ((n : ℝ) * x) (k : ℝ), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hexp]
    exact summable_sum fun i _ ↦ (summable_probDeriv_mul_sub_pow B hn hx i).mul_left _
  refine ⟨hsum_deriv, ?_⟩
  let c : ℕ → ℝ → ℝ := fun i y ↦
    ((Polynomial.derivative^[i] P).eval ((n : ℝ) * y)) / (i.factorial : ℝ)
  let M : ℕ → ℝ → ℝ := fun i y ↦
    ∑' k : ℕ, B.prob n k y * ((k : ℝ) - (n : ℝ) * y) ^ i
  let M' : ℕ → ℝ := fun i ↦
    ∑' k : ℕ, (B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i -
      B.prob n k x * ((i : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ (i - 1)))
  have hc_deriv : ∀ i : ℕ, HasDerivAt (c i) ((n : ℝ) * ((i + 1 : ℕ) : ℝ) * c (i + 1) x) x := by
    intro i
    have hpoly_d := hasDerivAt_poly_eval (Polynomial.derivative^[i] P) ((n : ℝ) * x)
    have hlin_d : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * y) (n : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    refine ((hpoly_d.comp x hlin_d).div_const (i.factorial : ℝ)).congr_deriv ?_
    dsimp [c]
    have hfac : (((i + 1).factorial : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) := by
      simp [Nat.factorial_succ]
    have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hcomm : Polynomial.derivative ((Polynomial.derivative^[i]) P) =
        (Polynomial.derivative^[i]) (Polynomial.derivative P) :=
      (Function.iterate_succ_apply' Polynomial.derivative i P).symm.trans
        (Function.iterate_succ_apply Polynomial.derivative i P)
    rw [hcomm, hfac]
    field_simp [hif, hi1]
  have hsum_eq : ∀ y ∈ B.domain, (∑' k : ℕ, B.prob n k y * P.eval (k : ℝ)) =
      ∑ i ∈ Finset.range (P.natDegree + 1), c i y * M i y := by
    intro y hy
    have hpoint : ∀ k : ℕ, B.prob n k y * P.eval (k : ℝ) =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          c i y * (B.prob n k y * ((k : ℝ) - (n : ℝ) * y) ^ i) := by
      intro k
      rw [poly_eval_eq_sum_taylor_q P le_rfl ((n : ℝ) * y) (k : ℝ), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; ring
    simp_rw [hpoint]
    rw [Summable.tsum_finsetSum fun i _ ↦ (B.summable_moment hn hy i).mul_left _]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [M]; rw [tsum_mul_left]
  have hderiv_sum : HasDerivAt (fun y : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), c i y * M i y)
      (∑ i ∈ Finset.range (P.natDegree + 1),
        (((n : ℝ) * ((i + 1 : ℕ) : ℝ) * c (i + 1) x) * M i x + c i x * M' i)) x :=
    HasDerivAt.fun_sum fun i _ ↦ (hc_deriv i).mul (B.hasDerivAt_centralMoment hn hx i)
  have hM'_split : ∀ i : ℕ,
      M' i = (∑' k : ℕ, B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i) -
        (i : ℝ) * (n : ℝ) * M (i - 1) x := by
    intro i
    have hs1 := summable_probDeriv_mul_sub_pow B hn hx i
    have hs2 : Summable (fun k : ℕ ↦
        B.prob n k x * ((i : ℝ) * (n : ℝ) * ((k : ℝ) - (n : ℝ) * x) ^ (i - 1))) :=
      ((B.summable_moment hn hx (i - 1)).mul_left ((i : ℝ) * (n : ℝ))).congr fun k ↦ by ring
    dsimp [M', M]
    rw [hs1.tsum_sub hs2]; congr 1; rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  have htele : (∑ i ∈ Finset.range (P.natDegree + 1),
      (((n : ℝ) * ((i + 1 : ℕ) : ℝ) * c (i + 1) x) * M i x + c i x * M' i)) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        c i x * (∑' k : ℕ, B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i) := by
    let F : ℕ → ℝ := fun i ↦ ((n : ℝ) * (i : ℝ) * c i x) * M (i - 1) x
    have hrewrite : (fun i : ℕ ↦
        (((n : ℝ) * ((i + 1 : ℕ) : ℝ) * c (i + 1) x) * M i x + c i x * M' i)) =
        fun i ↦ c i x * (∑' k : ℕ, B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i) +
          (F (i + 1) - F i) := by
      ext i
      have hFsucc : F (i + 1) = (n : ℝ) * ((i + 1 : ℕ) : ℝ) * c (i + 1) x * M i x := by
        dsimp [F]
      rw [hFsucc, hM'_split i]; dsimp [F]; ring
    rw [hrewrite, Finset.sum_add_distrib, Finset.sum_range_sub F (P.natDegree + 1)]
    have hF0 : F 0 = 0 := by simp [F]
    have hFtop : F (P.natDegree + 1) = 0 := by
      have hzero : (Polynomial.derivative^[P.natDegree + 1]) P = 0 :=
        Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self P.natDegree)
      have hc0 : c (P.natDegree + 1) x = 0 := by simp [c, hzero]
      dsimp [F]; rw [hc0]; ring
    rw [hF0, hFtop, sub_zero, add_zero]
  have hrhs_eq : (∑ i ∈ Finset.range (P.natDegree + 1),
      c i x * (∑' k : ℕ, B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i)) =
      ∑' k : ℕ, B.probDeriv n k x * P.eval (k : ℝ) := by
    have hfn : (fun i : ℕ ↦ c i x * (∑' k : ℕ, B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i)) =
        fun i ↦ ∑' k : ℕ, c i x * (B.probDeriv n k x * ((k : ℝ) - (n : ℝ) * x) ^ i) := by
      ext i; rw [tsum_mul_left]
    rw [hfn, ← Summable.tsum_finsetSum fun i _ ↦
      (summable_probDeriv_mul_sub_pow B hn hx i).mul_left _]
    refine tsum_congr fun k ↦ ?_
    rw [poly_eval_eq_sum_taylor_q P le_rfl ((n : ℝ) * x) (k : ℝ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; ring
  refine (hderiv_sum.congr_of_eventuallyEq ?_).congr_deriv (htele.trans hrhs_eq)
  filter_upwards [B.domain_open.mem_nhds hx] with y hy
  exact hsum_eq y hy

/-- Quadratic Corollary (`arXiv:2512.07870`, Section 3, Corollary): central-moment recurrence
when `h(t) = a t^2 + b t + c`, proved with no extra series or domination hypotheses. -/
theorem phillipsCentralMoment_quadratic_rec
    (B : StatisticalStructureB) (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n m : ℕ} {α : ℝ → ℝ} {α' x : ℝ}
    (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n)
    (hvalid : ∀ k, (∀ y ∈ B.domain, B.prob n k y = 0) ∨ H.validIndex n k)
    (hadm : H.momentAdmissible n (m + 1))
    (hna : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → (n : ℝ) - ((j + 1 : ℕ) : ℝ) * a ≠ 0)
    (hx : x ∈ B.domain) (hα : HasDerivAt α α' x) :
    ((n : ℝ) - a * ((m : ℝ) + 2)) * phillipsCentralMoment B H α n (m + 1) x =
      B.covChar x * deriv (phillipsCentralMoment B H α n m) x +
        phillipsCentralMoment B H α n m x *
          (((m : ℝ) + 1) * (2 * a * α x + b) - (n : ℝ) * (α x - x)) +
        phillipsCentralMoment B H α n (m - 1) x *
          ((m : ℝ) * (a * α x ^ 2 + b * α x + c) + (m : ℝ) * B.covChar x * α') := by
  let Hpoly : Polynomial ℝ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hHcov : ∀ t ∈ H.support, H.covChar t = Hpoly.eval t := fun t ht ↦ by simp [Hpoly, hcov t ht]
  have hHdeg : Hpoly.natDegree ≤ 2 := by
    have h1 : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_C_mul_X_pow_le a 2)
        ((Polynomial.natDegree_C_mul_le b Polynomial.X).trans (by simp)))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 (by simp))
  have hadm_max : H.momentAdmissible n (max (m + 1) (m + 2 - 1)) := by
    simpa [show max (m + 1) (m + 2 - 1) = m + 1 by omega] using hadm
  have hraw := quadratic_rawMomentH_isPoly H hcov hnH hadm hna
  have hex_P : ∀ j : ℕ, ∃ P : Polynomial ℝ,
      j ≤ m + 1 → ∀ k : ℕ, H.validIndex n k →
        ∫ t : ℝ, t ^ j * H.density n k t = P.eval (k : ℝ) := by
    intro j
    by_cases hjm : j ≤ m + 1
    · obtain ⟨P, hP⟩ := hraw j hjm; exact ⟨P, fun _ ↦ hP⟩
    · exact ⟨0, fun hj ↦ absurd hj hjm⟩
  choose P hP using hex_P
  have hvalid_y : ∀ {y}, y ∈ B.domain → ∀ k, B.prob n k y = 0 ∨ H.validIndex n k := fun {y} hy k ↦
    (hvalid k).imp (fun h0 ↦ h0 y hy) id
  have hmom_poly : ∀ (q : ℕ), q ≤ m + 1 → ∀ z : ℝ, ∃ Q : Polynomial ℝ,
      ∀ {y}, y ∈ B.domain → ∀ k : ℕ,
        B.prob n k y * ∫ t : ℝ, (t - z) ^ q * H.density n k t = B.prob n k y * Q.eval (k : ℝ) := by
    intro q hq z
    let Q : Polynomial ℝ := ∑ j ∈ Finset.range (q + 1),
      Polynomial.C ((-z) ^ (q - j) * (Nat.choose q j : ℝ)) * P j
    refine ⟨Q, fun {y} hy k ↦ ?_⟩
    rcases hvalid_y hy k with hp | hk
    · simp [hp]
    · congr 1
      rw [integral_sub_pow_mul_density_eq_sum_q H hnH hk (H.momentAdmissible_anti hq hadm) z]
      have heval_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℝ),
          (∑ j ∈ s, g j).eval (k : ℝ) = ∑ j ∈ s, (g j).eval (k : ℝ) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [ha, ih]
      rw [heval_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [hP j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hq) k hk]
  have hsum_q : ∀ (q : ℕ), q ≤ m + 1 → ∀ z : ℝ,
      Summable (fun k : ℕ ↦ B.prob n k x * ∫ t : ℝ, (t - z) ^ q * H.density n k t) := by
    intro q hq z
    obtain ⟨Q, hQ⟩ := hmom_poly q hq z
    exact (summable_prob_mul_poly B hnB hx Q).congr fun k ↦ (hQ hx k).symm
  have hsum_succ := hsum_q (m + 1) le_rfl (α x)
  have hsum_curr := hsum_q m (Nat.le_succ m) (α x)
  have hsum_range : ∀ i ∈ Finset.range (2 + 1), Summable (fun k : ℕ ↦
      B.prob n k x * ∫ t : ℝ, (t - α x) ^ (m + i - 1) * H.density n k t) := by
    intro i hi
    have hi2 : i ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact hsum_q (m + i - 1) (by omega) (α x)
  have hsum_prev : Summable (fun k : ℕ ↦
      B.prob n k x * ((m : ℝ) * α' * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t)) :=
    ((hsum_q (m - 1) (by omega) (α x)).mul_left ((m : ℝ) * α')).congr fun k ↦ by ring
  obtain ⟨Qm, hQm⟩ := hmom_poly m (Nat.le_succ m) (α x)
  have hderiv_Qm := hasDerivAt_tsum_prob_mul_poly B hnB hx Qm
  have hsum_deriv : Summable (fun k : ℕ ↦
      B.probDeriv n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t) := by
    refine hderiv_Qm.1.congr fun k ↦ ?_
    rcases hvalid k with h0 | hk
    · rw [probDeriv_eq_zero_of_forall_prob_eq_zero_q B hnB hx h0]; simp
    · have hQk := hQm hx k
      by_cases hp : B.prob n k x = 0
      · rw [probDeriv_eq_zero_of_prob_eq_zero_q B hnB hx hp]; simp
      · congr 1; exact mul_left_cancel₀ hp hQk.symm
  have hderiv_mom : HasDerivAt (phillipsCentralMoment B H α n m)
      (∑' k : ℕ, (B.probDeriv n k x * (∫ t : ℝ, (t - α x) ^ m * H.density n k t) -
        B.prob n k x * ((m : ℝ) * α' * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t))) x := by
    let f_j : ℕ → ℝ → ℝ := fun j y ↦ (-α y) ^ (m - j) * (Nat.choose m j : ℝ)
    let g_j : ℕ → ℝ → ℝ := fun j y ↦ ∑' k : ℕ, B.prob n k y * (P j).eval (k : ℝ)
    have hf_d : ∀ j : ℕ, HasDerivAt (f_j j)
        (-(((m - j : ℕ) : ℝ) * (-α x) ^ (m - j - 1) * (Nat.choose m j : ℝ) * α')) x := by
      intro j
      have h1 : HasDerivAt (fun y : ℝ ↦ (-α y) ^ (m - j))
          (((m - j : ℕ) : ℝ) * (-α x) ^ (m - j - 1) * (-α')) x :=
        (hasDerivAt_pow (m - j) (-α x)).comp x hα.neg
      refine (h1.mul_const (Nat.choose m j : ℝ)).congr_deriv ?_; ring
    have hg_d : ∀ j : ℕ, HasDerivAt (g_j j) (∑' k : ℕ, B.probDeriv n k x * (P j).eval (k : ℝ)) x :=
      fun j ↦ (hasDerivAt_tsum_prob_mul_poly B hnB hx (P j)).2
    have hmom_decomp : ∀ y ∈ B.domain, phillipsCentralMoment B H α n m y =
        ∑ j ∈ Finset.range (m + 1), f_j j y * g_j j y := by
      intro y hy
      rw [phillipsCentralMoment_def]
      have hterm_y : ∀ k : ℕ, B.prob n k y * ∫ t : ℝ, (t - α y) ^ m * H.density n k t =
          ∑ j ∈ Finset.range (m + 1), f_j j y * (B.prob n k y * (P j).eval (k : ℝ)) := by
        intro k
        rcases hvalid_y hy k with hp | hk
        · simp [hp]
        · rw [integral_sub_pow_mul_density_eq_sum_q H hnH hk
            (H.momentAdmissible_anti (Nat.le_succ m) hadm) (α y), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hP j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ m)) k hk]
          dsimp [f_j]; ring
      simp_rw [hterm_y]
      rw [Summable.tsum_finsetSum fun j _ ↦ (summable_prob_mul_poly B hnB hy (P j)).mul_left _]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g_j]; rw [tsum_mul_left]
    have hsum_d := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range (m + 1)) ↦
      (hf_d j).mul (hg_d j)
    refine (hsum_d.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [B.domain_open.mem_nhds hx] with y hy; exact hmom_decomp y hy
    · have hpart1 : (∑ j ∈ Finset.range (m + 1),
          f_j j x * (∑' k : ℕ, B.probDeriv n k x * (P j).eval (k : ℝ))) =
          ∑' k : ℕ, B.probDeriv n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t := by
        have hfn : (fun j : ℕ ↦ f_j j x * (∑' k : ℕ, B.probDeriv n k x * (P j).eval (k : ℝ))) =
            fun j ↦ ∑' k : ℕ, f_j j x * (B.probDeriv n k x * (P j).eval (k : ℝ)) := by
          ext j; rw [tsum_mul_left]
        rw [hfn, ← Summable.tsum_finsetSum fun j _ ↦
          (hasDerivAt_tsum_prob_mul_poly B hnB hx (P j)).1.mul_left _]
        refine tsum_congr fun k ↦ ?_
        rcases hvalid k with h0 | hk
        · rw [probDeriv_eq_zero_of_forall_prob_eq_zero_q B hnB hx h0]; simp
        · rw [integral_sub_pow_mul_density_eq_sum_q H hnH hk
            (H.momentAdmissible_anti (Nat.le_succ m) hadm) (α x), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hP j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ m)) k hk]
          dsimp [f_j]; ring
      have hpart2 : (∑ j ∈ Finset.range (m + 1),
          (-(((m - j : ℕ) : ℝ) * (-α x) ^ (m - j - 1) * (Nat.choose m j : ℝ) * α')) * g_j j x) =
          -(∑' k : ℕ,
            B.prob n k x * ((m : ℝ) * α' * ∫ t : ℝ, (t - α x) ^ (m - 1) * H.density n k t)) := by
        rcases m with _ | m'
        · simp
        · simp only [Nat.succ_sub_one]
          rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul,
            zero_mul, neg_zero, zero_mul, add_zero]
          have hfn : (fun j : ℕ ↦
              (-(((m' + 1 - j : ℕ) : ℝ) * (-α x) ^ (m' + 1 - j - 1) *
                (Nat.choose (m' + 1) j : ℝ) * α')) * g_j j x) =
              fun j ↦ ∑' k : ℕ, -(((m' + 1 : ℕ) : ℝ) * α' *
                (((-α x) ^ (m' - j) * (Nat.choose m' j : ℝ)) *
                  (B.prob n k x * (P j).eval (k : ℝ)))) := by
            ext j; dsimp [g_j]; rw [← tsum_mul_left]
            refine tsum_congr fun k ↦ ?_
            by_cases hjle : j ≤ m'
            · have hchoose : ((m' + 1 - j : ℕ) : ℝ) * (Nat.choose (m' + 1) j : ℝ) =
                  ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' j : ℝ) := by
                exact_mod_cast sub_mul_choose_eq_q m' j hjle
              rw [show m' + 1 - j - 1 = m' - j by omega]
              calc -(((m' + 1 - j : ℕ) : ℝ) * (-α x) ^ (m' - j) *
                      (Nat.choose (m' + 1) j : ℝ) * α') * (B.prob n k x * (P j).eval (k : ℝ))
                  = -((((m' + 1 - j : ℕ) : ℝ) * (Nat.choose (m' + 1) j : ℝ)) *
                      (-α x) ^ (m' - j) * α' * (B.prob n k x * (P j).eval (k : ℝ))) := by ring
                _ = -(((m' + 1 : ℕ) : ℝ) * α' * (((-α x) ^ (m' - j) * (Nat.choose m' j : ℝ)) *
                      (B.prob n k x * (P j).eval (k : ℝ)))) := by rw [hchoose]; ring
            · have hlt : m' < j := Nat.lt_of_not_ge hjle
              by_cases hjeq : j = m' + 1
              · subst hjeq; simp
              · have hch1 : ((m' + 1).choose j : ℝ) = 0 := by
                  exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
                have hch2 : (m'.choose j : ℝ) = 0 := by
                  exact_mod_cast Nat.choose_eq_zero_of_lt hlt
                rw [hch1, hch2]; ring
          rw [hfn, ← Summable.tsum_finsetSum fun j _ ↦
            ((summable_prob_mul_poly B hnB hx (P j)).mul_left _).mul_left _ |>.neg,
            ← tsum_neg]
          refine tsum_congr fun k ↦ ?_
          rw [Finset.sum_neg_distrib, neg_inj]
          simp_rw [show ∀ j : ℕ, ((m' + 1 : ℕ) : ℝ) * α' *
              (((-α x) ^ (m' - j) * (Nat.choose m' j : ℝ)) *
                (B.prob n k x * (P j).eval (k : ℝ))) =
              (B.prob n k x * (((m' + 1 : ℕ) : ℝ) * α')) *
                ((-α x) ^ (m' - j) * (Nat.choose m' j : ℝ) * (P j).eval (k : ℝ)) by
            intro j; ring]
          rw [← Finset.mul_sum]
          rcases hvalid_y hx k with hp | hk
          · simp [hp]
          · rw [mul_assoc (B.prob n k x)]
            congr 1
            push_cast
            congr 1
            rw [integral_sub_pow_mul_density_eq_sum_q H hnH hk
              (H.momentAdmissible_anti (by omega : m' ≤ m' + 2) hadm) (α x)]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hP j
              ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (by omega : m' ≤ m' + 1 + 1))
              k hk]
      rw [Finset.sum_add_distrib, add_comm, hpart1, hpart2, ← sub_eq_add_neg,
        ← hsum_deriv.tsum_sub hsum_prev]
  have hrec := phillipsCentralMoment_rec_of_hasDerivAt B H hHdeg hHcov hnB hnH hvalid hadm_max
    hx hderiv_mom hsum_deriv hsum_prev hsum_succ hsum_curr hsum_range
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrec
  have hD0 : (Polynomial.derivative^[0] Hpoly).eval (α x) = a * α x ^ 2 + b * α x + c := by
    simp [Hpoly]
  have hD1 : (Polynomial.derivative^[1] Hpoly).eval (α x) = 2 * a * α x + b := by
    simp [Hpoly]; ring
  have hD2 : (Polynomial.derivative^[2] Hpoly).eval (α x) = 2 * a := by
    simp [Hpoly]; ring
  rw [hD0, hD1, hD2] at hrec
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, add_zero,
    show (2 : ℕ).factorial = 2 by rfl, Nat.cast_ofNat,
    show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega] at hrec
  push_cast at hrec
  linear_combination -hrec

/-- Second central moment `μ_2(x) = (h(α(x)) + b(x) α'(x)) / (n - 3 a)` for quadratic
`h(t) = a t^2 + b t + c` (`arXiv:2512.07870`, Section 3). -/
theorem phillipsCentralMoment_two_eq
    (B : StatisticalStructureB) (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n)
    (hvalid : ∀ k, (∀ y ∈ B.domain, B.prob n k y = 0) ∨ H.validIndex n k)
    (hadm : H.momentAdmissible n 2)
    (hna2 : (n : ℝ) - 2 * a ≠ 0) (hna3 : (n : ℝ) - 3 * a ≠ 0)
    (hx : x ∈ B.domain) :
    phillipsCentralMoment B H (phillipsMean a b n) n 2 x =
      (1 / ((n : ℝ) - 3 * a)) *
        (a * (phillipsMean a b n x) ^ 2 + b * phillipsMean a b n x + c +
          B.covChar x * ((n : ℝ) / ((n : ℝ) - 2 * a))) := by
  have hvalid_x : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k := fun k ↦
    (hvalid k).imp (fun h0 ↦ h0 x hx) id
  have hna : ∀ j : ℕ, 1 ≤ j → j ≤ 1 + 1 → (n : ℝ) - ((j + 1 : ℕ) : ℝ) * a ≠ 0 := by
    intro j hj1 hj2
    have hcase : j = 1 ∨ j = 2 := by omega
    rcases hcase with rfl | rfl <;> push_cast <;> assumption
  have hrec := phillipsCentralMoment_quadratic_rec B H hcov hnB hnH hvalid hadm hna hx
    (hasDerivAt_phillipsMean a b n x)
  have hev1 : phillipsCentralMoment B H (phillipsMean a b n) n 1 =ᶠ[nhds x]
      fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [B.domain_open.mem_nhds hx] with y hy
    exact phillipsCentralMoment_one_quadratic B H hcov hnB hnH hy
      (fun k ↦ (hvalid k).imp (· y hy) id) hna2
  rw [hev1.deriv_eq, deriv_const,
    phillipsCentralMoment_one_quadratic B H hcov hnB hnH hx hvalid_x hna2,
    Nat.sub_self, phillipsCentralMoment_zero B H (phillipsMean a b n) hnB hnH hx hvalid_x,
    phillipsMeanDeriv_def] at hrec
  norm_num at hrec
  rw [one_div_mul_eq_div, eq_div_iff hna3]
  linarith

/-- Expanded second central moment `μ_2(x)` substituting `α(x) = (n x + b) / (n - 2 a)`
(`arXiv:2512.07870`, Section 3). -/
theorem phillipsCentralMoment_two_expanded
    (B : StatisticalStructureB) (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n)
    (hvalid : ∀ k, (∀ y ∈ B.domain, B.prob n k y = 0) ∨ H.validIndex n k)
    (hadm : H.momentAdmissible n 2)
    (hna2 : (n : ℝ) - 2 * a ≠ 0) (hna3 : (n : ℝ) - 3 * a ≠ 0)
    (hx : x ∈ B.domain) :
    phillipsCentralMoment B H (phillipsMean a b n) n 2 x =
      (1 / ((n : ℝ) - 3 * a)) *
        (a * (((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)) ^ 2 +
          b * (((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)) + c +
          B.covChar x * ((n : ℝ) / ((n : ℝ) - 2 * a))) := by
  rw [phillipsCentralMoment_two_eq B H hcov hnB hnH hvalid hadm hna2 hna3 hx, phillipsMean_def]

/-! ### Examples 5 and 6 (`arXiv:2512.07870`, Section 3, eq. `(8)`) -/

/-- Example 5 (`arXiv:2512.07870`, Section 3): first moment `P_n(id, x) = x + 1 / n`
for Gamma continuous kernel `gammaStructureH` (`a = 0, b = 1, c = 0`). -/
theorem phillipsOp_gamma_id (B : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ B.domain) :
    phillipsOp B gammaStructureH n id x = x + 1 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := phillipsOp_id_eq B gammaStructureH (a := 0) (b := 1) (c := 0)
    (fun t _ ↦ by simp) hn (by simp [hn]) hx (fun _ ↦ Or.inr (by simp))
    (by simp [hn0])
  rw [h, phillipsMean_def]; field_simp [hn0]; ring

/-- Example 5 (`arXiv:2512.07870`, Section 3, eq. `(8)`): central-moment recurrence
`μ_{m+1}(x) = (1 / n) (b(x) μ'_m(x) + m μ_m(x) + m μ_{m-1}(x) (b(x) + x + 1 / n))`
for `gammaStructureH`. -/
theorem phillipsCentralMoment_gamma_succ (B : StatisticalStructureB) {n m : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ B.domain) :
    phillipsCentralMoment B gammaStructureH (fun y ↦ y + 1 / (n : ℝ)) n (m + 1) x =
      (1 / (n : ℝ)) *
        (B.covChar x *
            deriv (phillipsCentralMoment B gammaStructureH (fun y ↦ y + 1 / (n : ℝ)) n m) x +
          (m : ℝ) * phillipsCentralMoment B gammaStructureH (fun y ↦ y + 1 / (n : ℝ)) n m x +
          (m : ℝ) * phillipsCentralMoment B gammaStructureH (fun y ↦ y + 1 / (n : ℝ)) n (m - 1) x *
            (B.covChar x + x + 1 / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean_eq : phillipsMean 0 1 n = fun y ↦ y + 1 / (n : ℝ) := by
    ext y; rw [phillipsMean_def]; field_simp [hn0]; ring
  have hrec := phillipsCentralMoment_quadratic_rec B gammaStructureH (a := 0) (b := 1) (c := 0)
    (m := m) (fun t _ ↦ by simp) hn (by simp [hn]) (fun _ ↦ Or.inr (by simp)) (by simp)
    (fun j _ _ ↦ by simp [hn0]) hx (hasDerivAt_phillipsMean 0 1 n x)
  rw [hmean_eq, phillipsMeanDeriv_def] at hrec
  simp only [zero_mul, mul_zero, sub_zero, zero_add, add_zero, one_mul] at hrec
  rw [show (n : ℝ) / (n : ℝ) = 1 from div_self hn0] at hrec
  have h1 : (n : ℝ) * (x + 1 / (n : ℝ) - x) = 1 := by
    rw [add_sub_cancel_left, mul_one_div_cancel hn0]
  rw [h1] at hrec
  rw [one_div_mul_eq_div, eq_div_iff hn0, mul_comm _ (n : ℝ)]
  linear_combination hrec

/-- Example 5 (`arXiv:2512.07870`, Section 3): second central moment
`μ_2(x) = (x + b(x)) / n + 1 / n^2` for `gammaStructureH`. -/
theorem phillipsCentralMoment_gamma_two (B : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hx : x ∈ B.domain) :
    phillipsCentralMoment B gammaStructureH (fun y ↦ y + 1 / (n : ℝ)) n 2 x =
      (x + B.covChar x) / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean_eq : phillipsMean 0 1 n = fun y ↦ y + 1 / (n : ℝ) := by
    ext y; rw [phillipsMean_def]; field_simp [hn0]; ring
  have h := phillipsCentralMoment_two_eq B gammaStructureH (a := 0) (b := 1) (c := 0)
    (fun t _ ↦ by simp) hn (by simp [hn]) (fun _ ↦ Or.inr (by simp)) (by simp)
    (by simp [hn0]) (by simp [hn0]) hx
  rw [hmean_eq] at h
  rw [h]; field_simp [hn0]; ring

/-- Example 6 (`arXiv:2512.07870`, Section 3): first moment `P_n(id, x) = (n x + 1) / (n - 2)`
for Beta-prime continuous kernel `betaPrimeStructureH` (`a = 1, b = 1, c = 0`, `n ≥ 4`). -/
theorem phillipsOp_betaPrime_id (B : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 4 ≤ n) (hx : x ∈ B.domain) :
    phillipsOp B betaPrimeStructureH n id x = ((n : ℝ) * x + 1) / ((n : ℝ) - 2) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have h := phillipsOp_id_eq B betaPrimeStructureH (a := 1) (b := 1) (c := 0)
    (fun t _ ↦ by simp; ring) hn1 (by simp [hn]) hx
    (fun _ ↦ Or.inr (by simp)) (by simpa using hn2)
  rw [h, phillipsMean_def]; ring_nf

/-- Example 6 (`arXiv:2512.07870`, Section 3): central-moment recurrence
`μ_{m+1}(x) = (1 / (n - m - 2)) (b(x) μ'_m(x) + (n m (2 x + 1) / (n - 2)) μ_m(x) + ...)`
for `betaPrimeStructureH` (`m + 3 ≤ n`, `4 ≤ n`). -/
theorem phillipsCentralMoment_betaPrime_succ (B : StatisticalStructureB) {n m : ℕ} {x : ℝ}
    (hn : 4 ≤ n) (hnm : m + 3 ≤ n) (hx : x ∈ B.domain) :
    phillipsCentralMoment B betaPrimeStructureH
        (fun y ↦ ((n : ℝ) * y + 1) / ((n : ℝ) - 2)) n (m + 1) x =
      (1 / ((n : ℝ) - (m : ℝ) - 2)) *
        (B.covChar x *
            deriv (phillipsCentralMoment B betaPrimeStructureH
              (fun y ↦ ((n : ℝ) * y + 1) / ((n : ℝ) - 2)) n m) x +
          ((n : ℝ) * (m : ℝ) * (2 * x + 1) / ((n : ℝ) - 2)) *
            phillipsCentralMoment B betaPrimeStructureH
              (fun y ↦ ((n : ℝ) * y + 1) / ((n : ℝ) - 2)) n m x +
          ((((n : ℝ) * x + 1) / ((n : ℝ) - 2)) ^ 2 +
            (((n : ℝ) * x + 1) / ((n : ℝ) - 2)) +
            ((n : ℝ) / ((n : ℝ) - 2)) * B.covChar x) *
            ((m : ℝ) *
              phillipsCentralMoment B betaPrimeStructureH
                (fun y ↦ ((n : ℝ) * y + 1) / ((n : ℝ) - 2)) n (m - 1) x)) := by
  have hn1 : 1 ≤ n := by omega
  have hadm : betaPrimeStructureH.momentAdmissible n (m + 1) := by simp; omega
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnm_cast : (m : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hnm
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hnm2 : (n : ℝ) - (m : ℝ) - 2 ≠ 0 := by linarith
  have hmean_eq : phillipsMean 1 1 n = fun y ↦ ((n : ℝ) * y + 1) / ((n : ℝ) - 2) := by
    ext y; rw [phillipsMean_def]; ring_nf
  have hrec := phillipsCentralMoment_quadratic_rec B betaPrimeStructureH (a := 1) (b := 1) (c := 0)
    (fun t _ ↦ by simp; ring) hn1 (by simp [hn])
    (fun _ ↦ Or.inr (by simp)) hadm
    (fun j _ hj2 ↦ by
      have hj_cast : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hj2
      push_cast; linarith)
    hx (hasDerivAt_phillipsMean 1 1 n x)
  rw [hmean_eq, phillipsMeanDeriv_def] at hrec
  rw [one_div_mul_eq_div, eq_div_iff hnm2]
  have h1 : ((n : ℝ) - 1 * ((m : ℝ) + 2)) *
      phillipsCentralMoment B betaPrimeStructureH
        (fun y ↦ ((n : ℝ) * y + 1) / ((n : ℝ) - 2)) n (m + 1) x =
      phillipsCentralMoment B betaPrimeStructureH
        (fun y ↦ ((n : ℝ) * y + 1) / ((n : ℝ) - 2)) n (m + 1) x * ((n : ℝ) - (m : ℝ) - 2) := by
    ring
  rw [← h1, hrec]; field_simp [hn2]; ring

/-- Example 6 (`arXiv:2512.07870`, Section 3): second central moment
`μ_2(x) = (1 / (n - 3)) (((n x + 1) / (n - 2))^2 + (n x + 1) / (n - 2) + (n / (n - 2)) b(x))`
for `betaPrimeStructureH` (`4 ≤ n`). -/
theorem phillipsCentralMoment_betaPrime_two (B : StatisticalStructureB) {n : ℕ} {x : ℝ}
    (hn : 4 ≤ n) (hx : x ∈ B.domain) :
    phillipsCentralMoment B betaPrimeStructureH
        (fun y ↦ ((n : ℝ) * y + 1) / ((n : ℝ) - 2)) n 2 x =
      (1 / ((n : ℝ) - 3)) *
        ((((n : ℝ) * x + 1) / ((n : ℝ) - 2)) ^ 2 +
          (((n : ℝ) * x + 1) / ((n : ℝ) - 2)) +
          ((n : ℝ) / ((n : ℝ) - 2)) * B.covChar x) := by
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by linarith
  have hmean_eq : phillipsMean 1 1 n = fun y ↦ ((n : ℝ) * y + 1) / ((n : ℝ) - 2) := by
    ext y; rw [phillipsMean_def]; ring_nf
  have h := phillipsCentralMoment_two_eq B betaPrimeStructureH (a := 1) (b := 1) (c := 0)
    (fun t _ ↦ by simp; ring) hn1 (by simp [hn])
    (fun _ ↦ Or.inr (by simp)) (by simp [hn])
    (by simpa using hn2) (by simpa using hn3) hx
  rw [hmean_eq] at h
  rw [h]; field_simp [hn2, hn3]; ring

end

end Papers.arxiv_2512_07870
