module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Harmonic–Binomial Identities and Extinction-Time Integrals (Appendix A)

Formalizes Appendix A of Cinque and Orsingher (*Interacting point processes*, `arXiv:2510.12531`):
- the alternating binomial–harmonic identity
  $\sum_{k=1}^{n} \binom{n}{k} \frac{(-1)^k}{k} = -H_n$ (Appendix A / Eq. `(3.28)`), proved via the
  Pascal-recurrence telescoping argument in Appendix A;
- the shifted second-order reciprocal identity
  $n \sum_{k=0}^{n-1} \binom{n-1}{k} \frac{(-1)^k}{(k+1)^2} = H_n$ for $n \ge 1$;
- the improper gamma-type integrals $\int_0^\infty t e^{-c t}\,dt = c^{-2}$ and
  $\int_0^\infty t \cdot n\mu e^{-\mu t}(1 - e^{-\mu t})^{n-1}\,dt = H_n/\mu$ used in
  Remark 3.2 (Eq. `(3.27)`).

## Main declarations

- `sum_Icc_choose_neg_one_div_eq_neg_harmonic`
- `sum_Icc_choose_neg_one_div_eq_neg_harmonic_real`
- `sum_range_choose_sub_one_neg_one_div_sq`
- `integrableOn_mul_exp_neg_mul_Ioi`
- `integral_Ioi_mul_exp_neg_mul`
- `integral_Ioi_death_extinction_time`

## Source correspondence

- Appendix A, `CinqueOrsingher_InteractingPointProcesses_03.tex` lines 924–933.
- Remark 3.2, Eqs. `(3.27)`–`(3.28)`, lines 680–687.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_12531

private lemma sum_Icc_choose_neg_one_rat (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℚ) * (-1 : ℚ) ^ k = -1 := by
  have hfull : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℚ) * (-1 : ℚ) ^ k =
      ((-1 : ℚ) + 1) ^ n := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (add_pow (-1 : ℚ) 1 n).symm
  have hzero : ((-1 : ℚ) + 1) ^ n = 0 := by
    rw [neg_add_cancel, zero_pow (Nat.ne_of_gt hn)]
  have hIco : Finset.Ico 1 n.succ = Finset.Icc 1 n := by ext k; simp
  rw [hzero, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.choose_zero_right, pow_zero,
    Nat.cast_one, one_mul, hIco] at hfull
  linarith

private lemma sum_choose_step_rat (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) -
      ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) =
      -((n : ℚ) + 1)⁻¹ := by
  have hsplit : ∑ k ∈ Finset.Icc 1 (n + 1),
      (Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) =
      (∑ k ∈ Finset.Icc 1 n, (Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ)) +
        (-1 : ℚ) ^ (n + 1) / ((n : ℚ) + 1) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    simp [Nat.choose_self]
  have hdiff_icc : ∑ k ∈ Finset.Icc 1 n,
      ((Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) -
        (Nat.choose n k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ)) =
      ∑ k ∈ Finset.Icc 1 n, (Nat.choose n (k - 1) : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hpas : (Nat.choose (n + 1) (m + 1) : ℚ) =
        (Nat.choose n m : ℚ) + (Nat.choose n (m + 1) : ℚ) := by
      exact_mod_cast Nat.choose_succ_succ n m
    rw [hpas]
    ring
  have hrew : ∑ k ∈ Finset.Icc 1 (n + 1),
      (Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) -
        ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) =
      ∑ k ∈ Finset.Icc 1 (n + 1), (Nat.choose n (k - 1) : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) := by
    rw [hsplit, add_sub_right_comm, ← Finset.sum_sub_distrib, hdiff_icc]
    symm
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    simp [Nat.choose_self]
  have hid : ∑ k ∈ Finset.Icc 1 (n + 1), (Nat.choose n (k - 1) : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) =
      ((n : ℚ) + 1)⁻¹ *
        ∑ k ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) k : ℚ) * (-1 : ℚ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hmul : ((n : ℚ) + 1) * (Nat.choose n m : ℚ) =
        (Nat.choose (n + 1) (m + 1) : ℚ) * ((m : ℚ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n m
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    rw [mul_comm (Nat.choose n m : ℚ), hmul]
    ring
  rw [hrew, hid, sum_Icc_choose_neg_one_rat (n + 1) (Nat.succ_pos n)]
  ring

/-- **Appendix A**: alternating binomial–harmonic identity over `ℚ`,
$\sum_{k=1}^{n} \binom{n}{k} \frac{(-1)^k}{k} = -H_n$. -/
theorem sum_Icc_choose_neg_one_div_eq_neg_harmonic (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ) = -harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := sum_choose_step_rat n
    rw [ih] at hstep
    rw [harmonic_succ, neg_add]
    push_cast
    linarith

/-- Real-valued version of Appendix A (Eq. `(3.28)`):
$\sum_{k=1}^{n} \binom{n}{k} \frac{(-1)^k}{k} = -H_n$ in `ℝ`. -/
theorem sum_Icc_choose_neg_one_div_eq_neg_harmonic_real (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k / (k : ℝ) = -(harmonic n : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (sum_Icc_choose_neg_one_div_eq_neg_harmonic n)
  push_cast at h
  exact h

/-- Shifted second-order binomial–harmonic identity from Eq. `(3.27)`: for every $n \ge 1$,
$n \sum_{k=0}^{n-1} \binom{n-1}{k} \frac{(-1)^k}{(k+1)^2}
= \sum_{k=1}^n \binom{n}{k}\frac{(-1)^{k+1}}{k} = H_n$. -/
theorem sum_range_choose_sub_one_neg_one_div_sq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ∑ k ∈ Finset.range n,
        (Nat.choose (n - 1) k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 = (harmonic n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  push_cast
  have hmul : ((m : ℝ) + 1) * ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (m + 1) (k + 1) : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : ((m : ℝ) + 1) * (Nat.choose m k : ℝ) =
        (Nat.choose (m + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    rw [hch, mul_comm]
  rw [hmul]
  have hshift : ∑ k ∈ Finset.range (m + 1),
      (Nat.choose (m + 1) (k + 1) : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) =
      -∑ j ∈ Finset.Icc 1 (m + 1),
        (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ j / (j : ℝ) := by
    have hIcc : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) := by ext j; simp; omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range, ← Finset.sum_neg_distrib]
    have hlen : m + 2 - 1 = m + 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [add_comm 1 k, pow_succ]
    push_cast
    ring
  rw [hshift, sum_Icc_choose_neg_one_div_eq_neg_harmonic_real, neg_neg]

/-- For $c > 0$, $t \mapsto t e^{-c t}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(c * t))) (Ioi 0) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hdom : IntegrableOn (fun t : ℝ ↦ (c / 2)⁻¹ * Real.exp (-(c / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc2) 0).const_mul (c / 2)⁻¹
  have hcont : Continuous fun t : ℝ ↦ t * Real.exp (-(c * t)) := by fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
  have hlin : (c / 2) * t ≤ Real.exp ((c / 2) * t) := by
    linarith [Real.add_one_le_exp ((c / 2) * t)]
  have ht_le : t ≤ (c / 2)⁻¹ * Real.exp ((c / 2) * t) := by
    calc t = (c / 2)⁻¹ * ((c / 2) * t) := by field_simp [hc2.ne']
      _ ≤ (c / 2)⁻¹ * Real.exp ((c / 2) * t) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
  calc t * Real.exp (-(c * t))
      ≤ ((c / 2)⁻¹ * Real.exp ((c / 2) * t)) * Real.exp (-(c * t)) :=
        mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
    _ = (c / 2)⁻¹ * Real.exp (-(c / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- For $c > 0$, $\int_0^\infty t e^{-c t}\,dt = c^{-2}$. -/
theorem integral_Ioi_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-(c * t)) = 1 / c ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ -(t * c⁻¹ + c⁻¹ ^ 2) * Real.exp (-(c * t))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (t * Real.exp (-(c * t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(x * c⁻¹ + c⁻¹ ^ 2)) (-c⁻¹) t := by
      convert (((hasDerivAt_id' t).mul_const c⁻¹).add_const (c⁻¹ ^ 2)).neg using 1
      simp
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(c * x)))
        (Real.exp (-(c * t)) * (-c)) t := by
      convert (((hasDerivAt_id' t).const_mul c).neg).exp using 1
      simp [mul_comm]
    refine (hlin.mul hexp).congr_deriv ?_
    field_simp [hc.ne']
    ring
  have hlim_top : Tendsto F atTop (𝓝 0) := by
    have hpow1 : Tendsto (fun t : ℝ ↦ c * t * Real.exp (-(c * t))) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc)
      refine h0.congr fun t ↦ ?_
      simp [pow_one]
    have ht1 : Tendsto (fun t : ℝ ↦ c⁻¹ ^ 2 * (c * t * Real.exp (-(c * t)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow1.const_mul (c⁻¹ ^ 2)
    have hexp0 : Tendsto (fun t : ℝ ↦ -(c⁻¹ ^ 2 * Real.exp (-(c * t)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(c * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hc)
          tendsto_id |>.congr fun t ↦ by simp [neg_mul])
      simpa only [mul_zero, neg_zero] using (h0.const_mul (c⁻¹ ^ 2)).neg
    have hsum : Tendsto (fun t : ℝ ↦ -(c⁻¹ ^ 2 * (c * t * Real.exp (-(c * t)))) +
        -(c⁻¹ ^ 2 * Real.exp (-(c * t)))) atTop (𝓝 0) := by
      simpa only [neg_zero, add_zero] using ht1.neg.add hexp0
    refine hsum.congr fun t ↦ ?_
    dsimp only [F]
    field_simp [hc.ne']
    ring
  have hint := integrableOn_mul_exp_neg_mul_Ioi hc
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hF_deriv x) hint hlim_top
  rw [hres]
  dsimp only [F]
  simp [one_div, inv_pow]

private lemma integrable_and_integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hsum, hint⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert has]
      exact ha.add hsum
    · simp only [Finset.sum_insert has]
      rw [integral_add ha hsum, hint]

/-- **Extinction-time expectation integral (Eq. `(3.27)`)**: for $n \ge 1$ and $\mu > 0$,
$\int_0^\infty t \cdot n\mu e^{-\mu t} (1 - e^{-\mu t})^{n-1}\,dt = \frac{H_n}{\mu}$. -/
theorem integral_Ioi_death_extinction_time {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in Ioi (0 : ℝ),
      t * ((n : ℝ) * μ * Real.exp (-(μ * t)) * (1 - Real.exp (-(μ * t))) ^ (n - 1)) =
      (harmonic n : ℝ) / μ := by
  have hexpand : ∀ t : ℝ,
      t * ((n : ℝ) * μ * Real.exp (-(μ * t)) * (1 - Real.exp (-(μ * t))) ^ (n - 1)) =
      ∑ k ∈ Finset.range n,
        ((n : ℝ) * μ * (Nat.choose (n - 1) k : ℝ) * (-1 : ℝ) ^ k) *
          (t * Real.exp (-(((k : ℝ) + 1) * μ * t))) := by
    intro t
    have hpow := add_pow (-Real.exp (-(μ * t))) (1 : ℝ) (n - 1)
    rw [sub_eq_add_neg, add_comm 1 (-Real.exp (-(μ * t))), hpow, Finset.mul_sum, Finset.mul_sum]
    have hrange : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hrange]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp_mul : Real.exp (-(μ * t)) * (-Real.exp (-(μ * t))) ^ k =
        (-1 : ℝ) ^ k * Real.exp (-(((k : ℝ) + 1) * μ * t)) := by
      rw [neg_eq_neg_one_mul (Real.exp (-(μ * t))), mul_pow, ← Real.exp_nat_mul]
      calc Real.exp (-(μ * t)) * ((-1 : ℝ) ^ k * Real.exp ((k : ℝ) * -(μ * t)))
          = (-1 : ℝ) ^ k * (Real.exp (-(μ * t)) * Real.exp ((k : ℝ) * -(μ * t))) := by ring
        _ = (-1 : ℝ) ^ k * Real.exp (-(μ * t) + (k : ℝ) * -(μ * t)) := by rw [← Real.exp_add]
        _ = (-1 : ℝ) ^ k * Real.exp (-(((k : ℝ) + 1) * μ * t)) := by
            congr 2; ring
    simp only [one_pow, mul_one]
    calc t * ((n : ℝ) * μ * Real.exp (-(μ * t)) *
          ((-Real.exp (-(μ * t))) ^ k * (Nat.choose (n - 1) k : ℝ)))
        = (n : ℝ) * μ * (Nat.choose (n - 1) k : ℝ) *
            (t * (Real.exp (-(μ * t)) * (-Real.exp (-(μ * t))) ^ k)) := by ring
      _ = ((n : ℝ) * μ * (Nat.choose (n - 1) k : ℝ) * (-1 : ℝ) ^ k) *
            (t * Real.exp (-(((k : ℝ) + 1) * μ * t))) := by rw [hexp_mul]; ring
  have hint_term : ∀ k ∈ Finset.range n,
      IntegrableOn (fun t : ℝ ↦
        ((n : ℝ) * μ * (Nat.choose (n - 1) k : ℝ) * (-1 : ℝ) ^ k) *
          (t * Real.exp (-(((k : ℝ) + 1) * μ * t)))) (Ioi 0) := fun k _ ↦ by
    have hc : 0 < ((k : ℝ) + 1) * μ := mul_pos (by positivity) hμ
    exact (integrableOn_mul_exp_neg_mul_Ioi hc).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hexpand t,
    (integrable_and_integral_finset_sum_real (Finset.range n) hint_term).2]
  have hterm_eq : ∀ k ∈ Finset.range n,
      ∫ t in Ioi (0 : ℝ),
        ((n : ℝ) * μ * (Nat.choose (n - 1) k : ℝ) * (-1 : ℝ) ^ k) *
          (t * Real.exp (-(((k : ℝ) + 1) * μ * t))) =
        ((n : ℝ) * ((Nat.choose (n - 1) k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2)) / μ := by
    intro k _
    have hc : 0 < ((k : ℝ) + 1) * μ := mul_pos (by positivity) hμ
    rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul hc]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hμ.ne', hk1]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div, ← Finset.mul_sum,
    sum_range_choose_sub_one_neg_one_div_sq hn]

end Papers.arxiv_2510_12531
