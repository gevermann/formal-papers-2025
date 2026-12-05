module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Mirjanić, Daattavya Aggarwal,
   Challenger Mishra, "A remark on weighted average multiplicities in prime factorisation",
   arXiv:2510.06993, https://arxiv.org/abs/2510.06993. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06993.Defs
public import Papers.arxiv_2510_06993.CriticalAbscissa
public import Papers.arxiv_2510_06993.SchanuelCrit
public import Papers.arxiv_2510_06993.CriticalPoles
public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Critical-Line Properties and Upper Bound for $\Re(s) > a_{\mathrm{crit}}$

This module formalizes the critical-line and half-plane upper-bound results of Section 4.3
(`4_Numerical.tex`, lines 325–332) of Viktor Mirjanić, Daattavya Aggarwal, and Challenger Mishra,
*A remark on weighted average multiplicities in prime factorisation* (`arXiv:2510.06993`):

1. **Absence of zeros and unboundedness on $\Re(s) = a_{\mathrm{crit}}$ (`4_Numerical.tex:325`)**:
   under `LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log p))` (and
   conditionally under `Complex.SchanuelConjecture`), `natWamDenom n` has no zeros on the line
   $\Re(s) = a_{\mathrm{crit}}(n)$, while `‖natWam n (aCrit n + i b)‖` is unbounded in `b : ℝ`
   whenever `3 ≤ n.primeFactors.card` and `n` is not a power of a squarefree number.
2. **Upper bound (`4_Numerical.tex:327-332`, `\eqref{eq:abs_wam_bound_for_a>a_crit}`)**:
   definition of `wamUpperBound n a`, proof of `‖natWam n s‖ ≤ wamUpperBound n s.re`, strict
   monotonic decrease on `(aCrit n, +∞)`, and limit
   $\lim_{a \to +\infty} \mathfrak{W}^{\mathrm{upper}}(n, a) = e_m = \mathrm{maxPrimeMult}(n)$.

## Main declarations

* `Papers.arxiv_2510_06993.natWamDenom_aCrit_ne_zero`,
  `Papers.arxiv_2510_06993.natWamDenom_aCrit_ne_zero_of_schanuel`: no denominator zeros on
  $\Re(s) = a_{\mathrm{crit}}(n)$.
* `Papers.arxiv_2510_06993.unbounded_norm_natWam_on_aCrit`,
  `Papers.arxiv_2510_06993.unbounded_norm_natWam_on_aCrit_of_schanuel`: unboundedness of
  `‖natWam n‖` along $\Re(s) = a_{\mathrm{crit}}(n)$.
* `Papers.arxiv_2510_06993.wamUpperBound`,
  `Papers.arxiv_2510_06993.norm_natWam_le_wamUpperBound`,
  `Papers.arxiv_2510_06993.wamUpperBound_strictAntiOn`,
  `Papers.arxiv_2510_06993.tendsto_wamUpperBound_atTop`: upper bound for
  $\Re(s) > a_{\mathrm{crit}}$, strict decrease, and limit $e_m$.

## Source correspondence

* `4_Numerical.tex` line 325: `natWamDenom_aCrit_ne_zero`, `unbounded_norm_natWam_on_aCrit`.
* `4_Numerical.tex` lines 327–332: `wamUpperBound`,
  `norm_natWam_le_wamUpperBound`, `wamUpperBound_strictAntiOn`, `tendsto_wamUpperBound_atTop`.
-/

public section

noncomputable section

open Complex Filter Finset Topology

namespace Papers.arxiv_2510_06993

/-! ### Private Utilities -/

private lemma two_le_of_three_le' {n : ℕ} (hn : 3 ≤ n.primeFactors.card) : 2 ≤ n := by
  rcases n with _ | _ | n <;> simp at hn ⊢

private lemma log_prime_pos_ub {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private lemma log_prime_lt_maxPrime_ub {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase (maxPrimeFactor n)) :
    Real.log (p : ℝ) < Real.log (maxPrimeFactor n : ℝ) := by
  have hmem := Finset.mem_of_mem_erase hp
  exact Real.log_lt_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hmem).pos)
    (Nat.cast_lt.mpr (lt_of_le_of_ne (le_maxPrimeFactor_of_mem_primeFactors hmem)
      (Finset.mem_erase.mp hp).1))

private lemma two_le_erase_card_ub {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    2 ≤ (n.primeFactors.erase (maxPrimeFactor n)).card := by
  rw [Finset.card_erase_of_mem
    (maxPrimeFactor_mem_primeFactors (two_le_of_three_le' hn))]
  omega

private lemma cpow_log_prime_ub {p : ℕ} (hp : p.Prime) (a b : ℝ) :
    ((Real.log (p : ℝ) : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ))) =
      ((Real.log (p : ℝ) ^ a : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((b * Real.log (Real.log (p : ℝ)) : ℝ) : ℂ)) := by
  have hpos := log_prime_pos_ub hp
  have hcne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [Complex.cpow_def_of_ne_zero hcne, Real.rpow_def_of_pos hpos, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.ofReal_log hpos.le]
  congr 1; push_cast; ring

private lemma finset_sum_tendsto_ub {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset β) {f : β → α → M} {a : β → M}
    (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (a b))) :
    Tendsto (fun x ↦ ∑ b ∈ s, f b x) l (𝓝 (∑ b ∈ s, a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hf b (Finset.mem_insert_self b s)).add
        (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-! ### 1. Absence of Poles and Unboundedness on $\Re(s) = a_{\mathrm{crit}}$ -/

/-- **No poles on the critical line (`4_Numerical.tex:325`)**: assuming `3 ≤ n.primeFactors.card`
and $\mathbb{Q}$-linear independence of $\{\log \log p\}_{p \mid n}$, `natWamDenom n` has no
zeros on $\Re(s) = a_{\mathrm{crit}}(n)$. -/
theorem natWamDenom_aCrit_ne_zero {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    (b : ℝ) :
    natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ)) ≠ 0 := by
  intro hzero
  have h2 := two_le_of_three_le' hn
  let pm := maxPrimeFactor n
  have hpm_mem := maxPrimeFactor_mem_primeFactors h2
  have hpm_prime := maxPrimeFactor_prime h2
  have hpm_pos := log_prime_pos_ub hpm_prime
  let E : Finset ℕ := n.primeFactors.erase pm
  let r : ℕ → ℝ := fun p ↦ (Real.log (p : ℝ) / Real.log (pm : ℝ)) ^ (aCrit n)
  let z : ℕ → ℂ := fun p ↦
    Complex.exp (Complex.I * ((b * (Real.log (Real.log (p : ℝ)) -
      Real.log (Real.log (pm : ℝ))) : ℝ) : ℂ))
  have hpm_cpow_ne :
      ((Real.log (pm : ℝ) : ℂ) ^ ((aCrit n : ℂ) + Complex.I * (b : ℂ))) ≠ 0 := by
    rw [cpow_log_prime_ub hpm_prime (aCrit n) b]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpm_pos _).ne')
      (Complex.exp_ne_zero _)
  have hdiv : 1 + ∑ p ∈ E, (r p : ℂ) * z p = 0 := by
    have hsplit : natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ)) =
        ((Real.log (pm : ℝ) : ℂ) ^ ((aCrit n : ℂ) + Complex.I * (b : ℂ))) +
          ∑ p ∈ E, ((Real.log (p : ℝ) : ℂ) ^ ((aCrit n : ℂ) + Complex.I * (b : ℂ))) := by
      rw [natWamDenom_def, ← Finset.add_sum_erase _ _ hpm_mem]
    have hq := congrArg (· / ((Real.log (pm : ℝ) : ℂ) ^ ((aCrit n : ℂ) + Complex.I * (b : ℂ))))
      (hsplit.symm.trans hzero)
    rw [zero_div, add_div, div_self hpm_cpow_ne, Finset.sum_div] at hq
    refine hq.symm.trans (congrArg (1 + ·) (Finset.sum_congr rfl fun p hp ↦ ?_)) |>.symm
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp_pos := log_prime_pos_ub hp_prime
    rw [cpow_log_prime_ub hp_prime (aCrit n) b, cpow_log_prime_ub hpm_prime (aCrit n) b,
      mul_div_mul_comm, ← Complex.ofReal_div,
      ← Real.div_rpow hp_pos.le hpm_pos.le (aCrit n), ← Complex.exp_sub]
    dsimp [r, z]
    exact congrArg (((Real.log (p : ℝ) / Real.log (pm : ℝ)) ^ aCrit n : ℝ) * Complex.exp ·)
      (by push_cast; ring)
  have hsum_r : ∑ p ∈ E, r p = 1 := by
    have h := aCrit_spec hn
    have hpm_rpow_ne : (Real.log (pm : ℝ) ^ aCrit n) ≠ 0 :=
      (Real.rpow_pos_of_pos hpm_pos _).ne'
    calc ∑ p ∈ E, r p
        = ∑ p ∈ E, (Real.log (p : ℝ)) ^ aCrit n / (Real.log (pm : ℝ)) ^ aCrit n :=
          Finset.sum_congr rfl fun p hp ↦ Real.div_rpow (log_prime_pos_ub
            (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))).le hpm_pos.le _
      _ = (∑ p ∈ E, (Real.log (p : ℝ)) ^ aCrit n) / (Real.log (pm : ℝ)) ^ aCrit n :=
          (Finset.sum_div _ _ _).symm
      _ = 1 := by rw [h, div_self hpm_rpow_ne]
  have hre0 : ∑ p ∈ E, r p * (1 + (z p).re) = 0 := by
    have hre := congrArg Complex.re hdiv
    rw [Complex.add_re, Complex.one_re, Complex.re_sum, Complex.zero_re] at hre
    have h1 : ∀ p ∈ E, r p + r p * (z p).re = r p * (1 + (z p).re) := fun p _ ↦ by ring
    have hre2 : ∑ p ∈ E, (r p + r p * (z p).re) = 0 := by
      rw [Finset.sum_add_distrib, hsum_r]
      refine hre.symm.trans (congrArg (1 + ·) (Finset.sum_congr rfl fun p _ ↦ ?_)) |>.symm
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact (Finset.sum_congr rfl h1).symm.trans hre2
  have hterm_nonneg : ∀ p ∈ E, 0 ≤ r p * (1 + (z p).re) := fun p hp ↦ by
    have hr_pos : 0 < r p := Real.rpow_pos_of_pos (div_pos (log_prime_pos_ub
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))) hpm_pos) _
    have hnorm : ‖z p‖ = 1 := by
      simp only [z, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hre_ge : -1 ≤ (z p).re := by
      have h := Complex.re_le_norm (-z p)
      rw [Complex.neg_re, norm_neg, hnorm] at h
      linarith
    exact mul_nonneg hr_pos.le (by linarith)
  have hcos_neg_one : ∀ p ∈ E,
      Real.cos (b * (Real.log (Real.log (p : ℝ)) - Real.log (Real.log (pm : ℝ)))) = -1 := by
    intro p hp
    have hzero_p := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hre0 p hp
    have hr_pos : 0 < r p := Real.rpow_pos_of_pos (div_pos (log_prime_pos_ub
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))) hpm_pos) _
    have hre_neg1 : (z p).re = -1 := by
      linarith [(mul_eq_zero.mp hzero_p).resolve_left hr_pos.ne']
    have hz_re : (z p).re =
        Real.cos (b * (Real.log (Real.log (p : ℝ)) - Real.log (Real.log (pm : ℝ)))) := by
      simp only [z, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
    exact hz_re.symm.trans hre_neg1
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (two_le_erase_card_ub hn))
  obtain ⟨p₂, hp₂, hp₂₁⟩ := Finset.exists_mem_ne (two_le_erase_card_ub hn) p₁
  obtain ⟨k₁, hk₁⟩ := Real.cos_eq_neg_one_iff.mp (hcos_neg_one p₁ hp₁)
  obtain ⟨k₂, hk₂⟩ := Real.cos_eq_neg_one_iff.mp (hcos_neg_one p₂ hp₂)
  have hk₁_mul : (1 + 2 * (k₁ : ℝ)) * Real.pi =
      b * (Real.log (Real.log (p₁ : ℝ)) - Real.log (Real.log (pm : ℝ))) := by
    linarith
  have hk₂_mul : (1 + 2 * (k₂ : ℝ)) * Real.pi =
      b * (Real.log (Real.log (p₂ : ℝ)) - Real.log (Real.log (pm : ℝ))) := by
    linarith
  have hrel : (((1 + 2 * k₂ : ℤ) : ℚ) • Real.log (Real.log (p₁ : ℝ)) -
      ((1 + 2 * k₁ : ℤ) : ℚ) • Real.log (Real.log (p₂ : ℝ)) +
      (((2 * (k₁ - k₂) : ℤ) : ℚ) • Real.log (Real.log (pm : ℝ)))) = 0 := by
    simp only [Rat.smul_def, Rat.cast_intCast]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hb_ne : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, zero_mul] at hk₁_mul
      have h0 := (mul_eq_zero.mp hk₁_mul).resolve_right hpi_ne
      have hk1 : (1 + 2 * k₁ : ℤ) = 0 := by
        exact_mod_cast (by push_cast; linarith : ((1 + 2 * k₁ : ℤ) : ℝ) = 0)
      omega
    have hcross : (1 + 2 * (k₂ : ℝ)) * (Real.log (Real.log (p₁ : ℝ)) -
        Real.log (Real.log (pm : ℝ))) -
        (1 + 2 * (k₁ : ℝ)) * (Real.log (Real.log (p₂ : ℝ)) -
        Real.log (Real.log (pm : ℝ))) = 0 := by
      have h1 : b * ((1 + 2 * (k₂ : ℝ)) * (Real.log (Real.log (p₁ : ℝ)) -
          Real.log (Real.log (pm : ℝ))) -
          (1 + 2 * (k₁ : ℝ)) * (Real.log (Real.log (p₂ : ℝ)) -
          Real.log (Real.log (pm : ℝ)))) = 0 := by
        calc b * ((1 + 2 * (k₂ : ℝ)) * (Real.log (Real.log (p₁ : ℝ)) -
                Real.log (Real.log (pm : ℝ))) -
              (1 + 2 * (k₁ : ℝ)) * (Real.log (Real.log (p₂ : ℝ)) -
                Real.log (Real.log (pm : ℝ))))
            = (1 + 2 * (k₂ : ℝ)) * (b * (Real.log (Real.log (p₁ : ℝ)) -
                Real.log (Real.log (pm : ℝ)))) -
              (1 + 2 * (k₁ : ℝ)) * (b * (Real.log (Real.log (p₂ : ℝ)) -
                Real.log (Real.log (pm : ℝ)))) := by ring
          _ = (1 + 2 * (k₂ : ℝ)) * ((1 + 2 * (k₁ : ℝ)) * Real.pi) -
              (1 + 2 * (k₁ : ℝ)) * ((1 + 2 * (k₂ : ℝ)) * Real.pi) := by
              rw [hk₁_mul, hk₂_mul]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h1).resolve_left hb_ne
    push_cast; linear_combination hcross
  let q : n.primeFactors → ℚ := fun p ↦
    if p.1 = p₁ then (1 + 2 * k₂ : ℤ)
    else if p.1 = p₂ then -(1 + 2 * k₁ : ℤ)
    else if p.1 = pm then (2 * (k₁ - k₂) : ℤ)
    else 0
  have hp₁_ne : p₁ ≠ pm := (Finset.mem_erase.mp hp₁).1
  have hp₂_ne : p₂ ≠ pm := (Finset.mem_erase.mp hp₂).1
  have hp₁_mem : p₁ ∈ n.primeFactors := Finset.mem_of_mem_erase hp₁
  have hp₂_mem : p₂ ∈ n.primeFactors := Finset.mem_of_mem_erase hp₂
  have hsum_q : ∑ p : n.primeFactors, q p • Real.log (Real.log (p.1 : ℝ)) = 0 := by
    rw [Finset.sum_coe_sort n.primeFactors
      (fun p ↦ (if p = p₁ then ((1 + 2 * k₂ : ℤ) : ℚ)
        else if p = p₂ then (-(1 + 2 * k₁ : ℤ) : ℚ)
        else if p = pm then ((2 * (k₁ - k₂) : ℤ) : ℚ)
        else 0) • Real.log (Real.log (p : ℝ))),
      ← Finset.add_sum_erase _ _ hpm_mem]
    change _ + ∑ p ∈ E, _ = 0
    rw [← Finset.add_sum_erase E _ hp₁,
      ← Finset.add_sum_erase (E.erase p₁) _ (Finset.mem_erase.mpr ⟨hp₂₁, hp₂⟩)]
    have hrest : ∑ p ∈ (E.erase p₁).erase p₂,
        (if p = p₁ then ((1 + 2 * k₂ : ℤ) : ℚ)
          else if p = p₂ then (-(1 + 2 * k₁ : ℤ) : ℚ)
          else if p = pm then ((2 * (k₁ - k₂) : ℤ) : ℚ)
          else 0) • Real.log (Real.log (p : ℝ)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have h2' := (Finset.mem_erase.mp hp).1
        have h1' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1
        have hm' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase hp))).1
        simp [hm', h1', h2']
    have hqm : (if pm = p₁ then ((1 + 2 * k₂ : ℤ) : ℚ)
        else if pm = p₂ then (-(1 + 2 * k₁ : ℤ) : ℚ)
        else if pm = pm then ((2 * (k₁ - k₂) : ℤ) : ℚ)
        else 0) = ((2 * (k₁ - k₂) : ℤ) : ℚ) := by simp [hp₁_ne.symm, hp₂_ne.symm]
    have hqp₁ : (if p₁ = p₁ then ((1 + 2 * k₂ : ℤ) : ℚ)
        else if p₁ = p₂ then (-(1 + 2 * k₁ : ℤ) : ℚ)
        else if p₁ = pm then ((2 * (k₁ - k₂) : ℤ) : ℚ)
        else 0) = ((1 + 2 * k₂ : ℤ) : ℚ) := by simp
    have hqp₂ : (if p₂ = p₁ then ((1 + 2 * k₂ : ℤ) : ℚ)
        else if p₂ = p₂ then (-(1 + 2 * k₁ : ℤ) : ℚ)
        else if p₂ = pm then ((2 * (k₁ - k₂) : ℤ) : ℚ)
        else 0) = (-(1 + 2 * k₁ : ℤ) : ℚ) := by simp [hp₂₁]
    rw [hrest, add_zero, hqm, hqp₁, hqp₂, neg_smul, ← sub_eq_add_neg]
    linear_combination hrel
  have hqp₁ := Fintype.linearIndependent_iff.mp hlin q hsum_q ⟨p₁, hp₁_mem⟩
  simp only [q, ↓reduceIte] at hqp₁
  have hk2 : (1 + 2 * k₂ : ℤ) = 0 := by exact_mod_cast hqp₁
  omega

/-- Conditional on `Complex.SchanuelConjecture`, `natWamDenom n` has no zeros on
$\Re(s) = a_{\mathrm{crit}}(n)$. -/
theorem natWamDenom_aCrit_ne_zero_of_schanuel (hSc : Complex.SchanuelConjecture)
    {n : ℕ} (hn : 3 ≤ n.primeFactors.card) (b : ℝ) :
    natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ)) ≠ 0 :=
  natWamDenom_aCrit_ne_zero hn (linearIndependent_log_log_of_schanuelConjecture hSc n) b

private lemma exists_large_natWam_simul_approx {n : ℕ}
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    (a : ℝ) (θ : n.primeFactors → ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ b : ℝ, B ≤ b ∧
      ‖natWamDenom n ((a : ℂ) + Complex.I * (b : ℂ)) -
        ∑ p : n.primeFactors,
          ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)‖ < ε ∧
      ‖natWamNum n ((a : ℂ) + Complex.I * (b : ℂ)) -
        ∑ p : n.primeFactors, (n.factorization p.1 : ℂ) *
          ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)‖ < ε := by
  let W : ℝ :=
    1 + ∑ p : n.primeFactors, (1 + (n.factorization p.1 : ℝ)) * Real.log (p.1 : ℝ) ^ a
  have hW_pos : 0 < W := by
    have hnn : 0 ≤ ∑ p : n.primeFactors,
        (1 + (n.factorization p.1 : ℝ)) * Real.log (p.1 : ℝ) ^ a :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (Real.rpow_pos_of_pos
        (log_prime_pos_ub (Nat.prime_of_mem_primeFactors p.2)) a).le
    linarith
  obtain ⟨b, hb_ge, hb⟩ := exists_large_kronecker_log_log hlin θ (div_pos hε hW_pos) B
  refine ⟨b, hb_ge, ?_, ?_⟩
  · rw [natWamDenom_def, ← Finset.sum_coe_sort n.primeFactors, ← Finset.sum_sub_distrib]
    have hterm : ∑ p : n.primeFactors,
        ‖((Real.log (p.1 : ℝ) : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ))) -
          ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)‖ ≤
        ∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a * (ε / W) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hp := Nat.prime_of_mem_primeFactors p.2
      have hr_pos := Real.rpow_pos_of_pos (log_prime_pos_ub hp) a
      rw [cpow_log_prime_ub hp a b, ← Complex.ofReal_cpow (log_prime_pos_ub hp).le a, ← mul_sub,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hbp : ‖Complex.exp (Complex.I * ((b * Real.log (Real.log (p.1 : ℝ)) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * θ p)‖ ≤ ε / W := by
        simpa [Complex.ofReal_mul] using (hb p).le
      exact mul_le_mul_of_nonneg_left hbp hr_pos.le
    have hlt : (∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a * (ε / W)) < ε := by
      rw [← Finset.sum_mul]
      have hsum_lt : ∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a < W := by
        have hle : ∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a ≤
            ∑ p : n.primeFactors, (1 + (n.factorization p.1 : ℝ)) * Real.log (p.1 : ℝ) ^ a :=
          Finset.sum_le_sum fun p _ ↦ le_mul_of_one_le_left (Real.rpow_pos_of_pos
            (log_prime_pos_ub (Nat.prime_of_mem_primeFactors p.2)) a).le
            (by linarith [show (0 : ℝ) ≤ n.factorization p.1 from Nat.cast_nonneg _])
        have hW_eq : W = 1 + ∑ p : n.primeFactors,
            (1 + (n.factorization p.1 : ℝ)) * Real.log (p.1 : ℝ) ^ a := rfl
        linarith [hle, hW_eq]
      calc (∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a) * (ε / W)
          < W * (ε / W) := mul_lt_mul_of_pos_right hsum_lt (div_pos hε hW_pos)
        _ = ε := mul_div_cancel₀ ε hW_pos.ne'
    exact ((norm_sum_le _ _).trans hterm).trans_lt hlt
  · rw [natWamNum_def, ← Finset.sum_coe_sort n.primeFactors, ← Finset.sum_sub_distrib]
    have hterm : ∑ p : n.primeFactors,
        ‖(n.factorization p.1 : ℂ) * ((Real.log (p.1 : ℝ) : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ))) -
          (n.factorization p.1 : ℂ) * ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) *
            Complex.exp (Complex.I * θ p)‖ ≤
        ∑ p : n.primeFactors, (n.factorization p.1 : ℝ) * Real.log (p.1 : ℝ) ^ a * (ε / W) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hp := Nat.prime_of_mem_primeFactors p.2
      have hr_pos := Real.rpow_pos_of_pos (log_prime_pos_ub hp) a
      rw [cpow_log_prime_ub hp a b, ← Complex.ofReal_cpow (log_prime_pos_ub hp).le a]
      have hfac : (n.factorization p.1 : ℂ) * (((Real.log (p.1 : ℝ) ^ a : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((b * Real.log (Real.log (p.1 : ℝ)) : ℝ) : ℂ))) -
          (n.factorization p.1 : ℂ) * ((Real.log (p.1 : ℝ) ^ a : ℝ) : ℂ) *
            Complex.exp (Complex.I * θ p) =
          (((n.factorization p.1 : ℝ) * Real.log (p.1 : ℝ) ^ a : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((b * Real.log (Real.log (p.1 : ℝ)) : ℝ) : ℂ)) -
              Complex.exp (Complex.I * θ p)) := by push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hr_pos.le)]
      have hbp : ‖Complex.exp (Complex.I * ((b * Real.log (Real.log (p.1 : ℝ)) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * θ p)‖ ≤ ε / W := by
        simpa [Complex.ofReal_mul] using (hb p).le
      exact mul_le_mul_of_nonneg_left hbp (mul_nonneg (Nat.cast_nonneg _) hr_pos.le)
    have hlt : (∑ p : n.primeFactors,
        (n.factorization p.1 : ℝ) * Real.log (p.1 : ℝ) ^ a * (ε / W)) < ε := by
      rw [← Finset.sum_mul]
      have hsum_lt : ∑ p : n.primeFactors,
          (n.factorization p.1 : ℝ) * Real.log (p.1 : ℝ) ^ a < W := by
        have hle : ∑ p : n.primeFactors, (n.factorization p.1 : ℝ) * Real.log (p.1 : ℝ) ^ a ≤
            ∑ p : n.primeFactors, (1 + (n.factorization p.1 : ℝ)) * Real.log (p.1 : ℝ) ^ a :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (by linarith)
            (Real.rpow_pos_of_pos (log_prime_pos_ub
              (Nat.prime_of_mem_primeFactors p.2)) a).le
        have hW_eq : W = 1 + ∑ p : n.primeFactors,
            (1 + (n.factorization p.1 : ℝ)) * Real.log (p.1 : ℝ) ^ a := rfl
        linarith [hle, hW_eq]
      calc (∑ p : n.primeFactors, (n.factorization p.1 : ℝ) * Real.log (p.1 : ℝ) ^ a) * (ε / W)
          < W * (ε / W) := mul_lt_mul_of_pos_right hsum_lt (div_pos hε hW_pos)
        _ = ε := mul_div_cancel₀ ε hW_pos.ne'
    exact ((norm_sum_le _ _).trans hterm).trans_lt hlt

/-- **Unboundedness on the critical line (`4_Numerical.tex:325`)**: assuming
`3 ≤ n.primeFactors.card`, `n` is not a perfect power of a squarefree number, and
$\mathbb{Q}$-linear independence of $\{\log \log p\}_{p \mid n}$, `‖natWam n (aCrit n + i b)‖`
is unbounded as `b : ℝ` varies. -/
theorem unbounded_norm_natWam_on_aCrit {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    (hnot : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, n.factorization p ≠ n.factorization q)
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    (M : ℝ) :
    ∃ b : ℝ, M < ‖natWam n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ := by
  have h2 := two_le_of_three_le' hn
  let pm := maxPrimeFactor n
  have hpm_mem := maxPrimeFactor_mem_primeFactors h2
  have hpm_pos := log_prime_pos_ub (maxPrimeFactor_prime h2)
  let E : Finset ℕ := n.primeFactors.erase pm
  let θ₀ : ℕ → ℝ := fun p ↦ if p = pm then Real.pi else 0
  let N₀ : ℂ := ∑ p : n.primeFactors, (n.factorization p.1 : ℂ) *
    ((Real.log (p.1 : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p.1)
  have hD₀ : (∑ p : n.primeFactors,
      ((Real.log (p.1 : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p.1)) = 0 := by
    rw [Finset.sum_coe_sort n.primeFactors (fun p ↦
        ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p)),
      ← Finset.add_sum_erase _ _ hpm_mem]
    have hpm_t : ((Real.log (pm : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
        Complex.exp (Complex.I * (θ₀ pm : ℂ)) =
        -((Real.log (pm : ℝ) : ℂ) ^ (aCrit n : ℂ)) := by
      simp only [θ₀, ↓reduceIte]; rw [mul_comm Complex.I _, Complex.exp_pi_mul_I, mul_neg_one]
    have hE_t : ∑ p ∈ E, ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
        Complex.exp (Complex.I * θ₀ p) =
        ∑ p ∈ E, ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) :=
      Finset.sum_congr rfl fun p hp ↦ by simp [θ₀, (Finset.mem_erase.mp hp).1]
    rw [hpm_t, hE_t, neg_add_eq_zero]
    have hcast := congrArg (Complex.ofReal : ℝ → ℂ) (aCrit_spec hn).symm
    rw [Complex.ofReal_cpow hpm_pos.le (aCrit n), Complex.ofReal_sum] at hcast
    exact hcast.trans (Finset.sum_congr rfl fun p hp ↦ Complex.ofReal_cpow (log_prime_pos_ub
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))).le (aCrit n))
  by_cases hN₀ : N₀ ≠ 0
  · let ε : ℝ := min (‖N₀‖ / 2) ((‖N₀‖ / 2) / (max M 0 + 1))
    have hε_pos : 0 < ε := lt_min (half_pos (norm_pos_iff.mpr hN₀))
      (div_pos (half_pos (norm_pos_iff.mpr hN₀)) (by positivity))
    obtain ⟨b, _, hden, hnum⟩ := exists_large_natWam_simul_approx hlin (aCrit n) (fun p ↦ θ₀ p.1)
      hε_pos 0
    refine ⟨b, ?_⟩
    rw [hD₀, sub_zero] at hden
    have hden_ne := natWamDenom_aCrit_ne_zero hn hlin b
    have hden_pos : 0 < ‖natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ :=
      norm_pos_iff.mpr hden_ne
    have hnum_ge : ‖N₀‖ / 2 < ‖natWamNum n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ := by
      have htri := norm_sub_norm_le N₀ (natWamNum n ((aCrit n : ℂ) + Complex.I * (b : ℂ)))
      have hnum' : ‖N₀ - natWamNum n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ < ε := by
        rw [norm_sub_rev]; exact hnum
      linarith [hnum'.trans_le (min_le_left _ _)]
    have hden_lt : ‖natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ <
        (‖N₀‖ / 2) / (max M 0 + 1) := hden.trans_le (min_le_right _ _)
    rw [natWam_def, norm_div]
    calc M < max M 0 + 1 := by linarith [le_max_left M 0]
      _ = (‖N₀‖ / 2) / ((‖N₀‖ / 2) / (max M 0 + 1)) := by
          field_simp [(by positivity : max M 0 + 1 ≠ 0), (norm_pos_iff.mpr hN₀).ne']
      _ < ‖natWamNum n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ /
            ‖natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ :=
          div_lt_div₀ hnum_ge hden_lt.le (by positivity) hden_pos
  · push Not at hN₀
    have hpair : ∃ p₁ ∈ E, ∃ p₂ ∈ E, p₁ ≠ p₂ ∧ n.factorization p₁ ≠ n.factorization p₂ := by
      by_contra hcon; push Not at hcon
      obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num)
        (two_le_erase_card_ub hn))
      have hallE : ∀ q ∈ E, n.factorization q = n.factorization p₁ := fun q hq ↦
        if hqp : q = p₁ then hqp ▸ rfl else (hcon p₁ hp₁ q hq (Ne.symm hqp)).symm
      have hN₀_eq : N₀ = ((((n.factorization p₁ : ℝ) - (n.factorization pm : ℝ)) *
          (Real.log (pm : ℝ)) ^ (aCrit n) : ℝ) : ℂ) := by
        rw [show N₀ = ∑ p : n.primeFactors, (n.factorization p.1 : ℂ) *
            ((Real.log (p.1 : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p.1) from rfl,
          Finset.sum_coe_sort n.primeFactors (fun p ↦ (n.factorization p : ℂ) *
            ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p)),
          ← Finset.add_sum_erase _ _ hpm_mem]
        have hpm_t : (n.factorization pm : ℂ) * ((Real.log (pm : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
            Complex.exp (Complex.I * θ₀ pm) =
            -(n.factorization pm : ℂ) * ((Real.log (pm : ℝ) : ℂ) ^ (aCrit n : ℂ)) := by
          simp only [θ₀, ↓reduceIte]; rw [mul_comm Complex.I _, Complex.exp_pi_mul_I]; ring
        have hE_t : ∑ p ∈ E, (n.factorization p : ℂ) *
            ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p) =
            (n.factorization p₁ : ℂ) * ((Real.log (pm : ℝ) : ℂ) ^ (aCrit n : ℂ)) := by
          calc ∑ p ∈ E, (n.factorization p : ℂ) * ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
                  Complex.exp (Complex.I * θ₀ p)
              = ∑ p ∈ E, (n.factorization p₁ : ℂ) * ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) :=
                Finset.sum_congr rfl fun p hp ↦ by
                  simp [θ₀, (Finset.mem_erase.mp hp).1, hallE p hp]
            _ = (n.factorization p₁ : ℂ) * ∑ p ∈ E, ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) :=
                (Finset.mul_sum _ _ _).symm
            _ = (n.factorization p₁ : ℂ) * ((Real.log (pm : ℝ) : ℂ) ^ (aCrit n : ℂ)) := by
                have hcast := congrArg (Complex.ofReal : ℝ → ℂ) (aCrit_spec hn)
                rw [Complex.ofReal_cpow hpm_pos.le (aCrit n), Complex.ofReal_sum] at hcast
                congr 1
                exact (Finset.sum_congr rfl fun p hp ↦ (Complex.ofReal_cpow (log_prime_pos_ub
                  (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))).le
                  (aCrit n)).symm).trans hcast
        rw [hpm_t, hE_t, ← Complex.ofReal_cpow hpm_pos.le (aCrit n)]; push_cast; ring
      rw [hN₀_eq] at hN₀
      have hre := congrArg Complex.re hN₀; simp only [Complex.ofReal_re, Complex.zero_re] at hre
      have he_eq : (n.factorization p₁ : ℝ) = (n.factorization pm : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right (Real.rpow_pos_of_pos hpm_pos _).ne')
      have hpm_eq : n.factorization pm = n.factorization p₁ := by exact_mod_cast he_eq.symm
      obtain ⟨p, hp, q, hq, hpq⟩ := hnot
      have hall : ∀ x ∈ n.primeFactors, n.factorization x = n.factorization p₁ := fun x hx ↦
        if hxm : x = pm then hxm ▸ hpm_eq else hallE x (Finset.mem_erase.mpr ⟨hxm, hx⟩)
      exact hpq ((hall p hp).trans (hall q hq).symm)
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂, he₁₂⟩ := hpair
    have hp₁_ne : p₁ ≠ pm := (Finset.mem_erase.mp hp₁).1
    have hp₂_ne : p₂ ≠ pm := (Finset.mem_erase.mp hp₂).1
    have hp₁_pos := log_prime_pos_ub (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp₁))
    have hp₂_pos := log_prime_pos_ub (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp₂))
    let A : ℝ := (Real.log (p₁ : ℝ)) ^ (aCrit n)
    let B : ℝ := (Real.log (p₂ : ℝ)) ^ (aCrit n)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hp₁_pos _
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hp₂_pos _
    let C₂ : ℝ := A / 2 + A ^ 2 / B
    have hC₂_pos : 0 < C₂ := by positivity
    let δ : ℝ := min 1 (min (B / (2 * A)) (A / (4 * (max M 0 + 1) * (2 * C₂))))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_1 : δ ≤ 1 := min_le_left _ _
    have hδ_le_pi2 : δ ≤ Real.pi / 2 := hδ_le_1.trans (by linarith [Real.pi_gt_three])
    have hAB_le : (A / B) * Real.sin δ ≤ 1 / 2 := by
      have hsin_le : Real.sin δ ≤ δ := (Real.sin_le hδ_pos.le).trans_eq rfl
      calc (A / B) * Real.sin δ ≤ (A / B) * δ :=
            mul_le_mul_of_nonneg_left hsin_le (div_nonneg hA_pos.le hB_pos.le)
        _ ≤ (A / B) * (B / (2 * A)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
              (div_nonneg hA_pos.le hB_pos.le)
        _ = 1 / 2 := by field_simp [hA_pos.ne', hB_pos.ne']
    have hsinδ_pos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ_pos (hδ_le_pi2.trans_lt (by linarith [Real.pi_pos]))
    have hAB_pos : 0 < (A / B) * Real.sin δ := mul_pos (div_pos hA_pos hB_pos) hsinδ_pos
    let η : ℝ := Real.arcsin ((A / B) * Real.sin δ)
    have hsinη : Real.sin η = (A / B) * Real.sin δ := Real.sin_arcsin (by linarith) (by linarith)
    have hcosη_nonneg : 0 ≤ Real.cos η := Real.cos_arcsin_nonneg _
    let θ : ℕ → ℝ := fun p ↦ if p = pm then Real.pi else if p = p₁ then δ else if p = p₂ then -η
      else 0
    let D₁ : ℂ := ∑ p : n.primeFactors,
      ((Real.log (p.1 : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ p.1)
    let N₁ : ℂ := ∑ p : n.primeFactors, (n.factorization p.1 : ℂ) *
      ((Real.log (p.1 : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ p.1)
    have hdiff_split : ∀ (c : ℕ → ℂ),
        (∑ p : n.primeFactors, c p.1 * ((Real.log (p.1 : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
          Complex.exp (Complex.I * θ p.1)) -
        (∑ p : n.primeFactors, c p.1 * ((Real.log (p.1 : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
          Complex.exp (Complex.I * θ₀ p.1)) =
        c p₁ * (A : ℂ) * (Complex.exp (Complex.I * δ) - 1) +
        c p₂ * (B : ℂ) * (Complex.exp (Complex.I * (-η : ℂ)) - 1) := fun c ↦ by
      rw [Finset.sum_coe_sort n.primeFactors (fun p ↦ c p * ((Real.log (p : ℝ) : ℂ) ^
          (aCrit n : ℂ)) * Complex.exp (Complex.I * θ p)),
        Finset.sum_coe_sort n.primeFactors (fun p ↦ c p * ((Real.log (p : ℝ) : ℂ) ^
          (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p)),
        ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hpm_mem]
      have hpm_zero : c pm * ((Real.log (pm : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
          Complex.exp (Complex.I * θ pm) -
          c pm * ((Real.log (pm : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
          Complex.exp (Complex.I * θ₀ pm) = 0 := by simp [θ, θ₀]
      rw [hpm_zero, zero_add]
      change ∑ p ∈ E, _ = _
      rw [← Finset.add_sum_erase E _ hp₁,
        ← Finset.add_sum_erase (E.erase p₁) _ (Finset.mem_erase.mpr ⟨hp₁₂.symm, hp₂⟩)]
      have hrest : ∑ p ∈ (E.erase p₁).erase p₂,
          (c p * ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ p) -
            c p * ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
              Complex.exp (Complex.I * θ₀ p)) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have h2' := (Finset.mem_erase.mp hp).1
          have h1' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1
          have hm' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase hp))).1
          simp [θ, θ₀, hm', h1', h2']
      have ht₁ : c p₁ * ((Real.log (p₁ : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
          Complex.exp (Complex.I * θ p₁) -
          c p₁ * ((Real.log (p₁ : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
          Complex.exp (Complex.I * θ₀ p₁) =
          c p₁ * (A : ℂ) * (Complex.exp (Complex.I * δ) - 1) := by
        simp only [θ, θ₀, hp₁_ne, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        rw [← Complex.ofReal_cpow hp₁_pos.le (aCrit n)]; ring
      have ht₂ : c p₂ * ((Real.log (p₂ : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
          Complex.exp (Complex.I * θ p₂) -
          c p₂ * ((Real.log (p₂ : ℝ) : ℂ) ^ (aCrit n : ℂ)) *
          Complex.exp (Complex.I * θ₀ p₂) =
          c p₂ * (B : ℂ) * (Complex.exp (Complex.I * (-η : ℂ)) - 1) := by
        simp only [θ, θ₀, hp₂_ne, hp₁₂.symm, ↓reduceIte, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, Complex.ofReal_neg]
        rw [← Complex.ofReal_cpow hp₂_pos.le (aCrit n)]; ring
      rw [hrest, add_zero, ht₁, ht₂]
    have hD₁_eq : D₁ = (((A * (Real.cos δ - 1) + B * (Real.cos η - 1)) : ℝ) : ℂ) := by
      have hs := hdiff_split (fun _ ↦ 1)
      simp only [one_mul] at hs
      change D₁ - _ = _ at hs
      rw [hD₀, sub_zero] at hs
      rw [hs, mul_comm Complex.I (δ : ℂ), Complex.exp_ofReal_mul_I,
        show Complex.I * (-η : ℂ) = ((-η : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      have hsin_eq : A * Real.sin δ + B * Real.sin (-η) = 0 := by
        rw [Real.sin_neg, hsinη]; field_simp [hB_pos.ne']; ring
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Real.cos_neg, mul_zero,
          zero_mul, sub_zero, add_zero, mul_one]
      · simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, zero_mul,
          add_zero, zero_add, sub_zero, mul_one]
        linarith
    have hD₁_norm : ‖D₁‖ ≤ C₂ * δ ^ 2 := by
      rw [hD₁_eq, Complex.norm_real, Real.norm_eq_abs]
      have hcosδ_le : 1 - Real.cos δ ≤ δ ^ 2 / 2 :=
        by linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]
      have hcosη_le : 1 - Real.cos η ≤ (A / B) ^ 2 * δ ^ 2 := by
        have h1 : (1 - Real.cos η) * (1 + Real.cos η) = Real.sin η ^ 2 := by
          have := Real.sin_sq_add_cos_sq η; nlinarith
        have h2 : 1 - Real.cos η ≤ Real.sin η ^ 2 := by nlinarith
        have h3 : Real.sin η ^ 2 ≤ (A / B) ^ 2 * δ ^ 2 := by
          rw [hsinη, mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hsinδ_pos.le (Real.sin_le hδ_pos.le) 2) (sq_nonneg _)
        exact h2.trans h3
      have hnonpos : A * (Real.cos δ - 1) + B * (Real.cos η - 1) ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA_pos.le (sub_nonpos.mpr (Real.cos_le_one δ)))
          (mul_nonpos_of_nonneg_of_nonpos hB_pos.le (sub_nonpos.mpr (Real.cos_le_one η)))
      rw [abs_of_nonpos hnonpos]
      calc -(A * (Real.cos δ - 1) + B * (Real.cos η - 1))
          = A * (1 - Real.cos δ) + B * (1 - Real.cos η) := by ring
        _ ≤ A * (δ ^ 2 / 2) + B * ((A / B) ^ 2 * δ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hcosδ_le hA_pos.le)
              (mul_le_mul_of_nonneg_left hcosη_le hB_pos.le)
        _ = C₂ * δ ^ 2 := by dsimp [C₂]; field_simp [hB_pos.ne']
    have hN₁_im : N₁.im = ((n.factorization p₁ : ℝ) - (n.factorization p₂ : ℝ)) * A *
        Real.sin δ := by
      have hs := hdiff_split (fun p ↦ (n.factorization p : ℂ))
      change N₁ - N₀ = _ at hs
      rw [hN₀, sub_zero] at hs
      have him := congrArg Complex.im hs
      rw [Complex.add_im] at him
      have h1 : ((n.factorization p₁ : ℂ) * (A : ℂ) * (Complex.exp (Complex.I * δ) - 1)).im =
          (n.factorization p₁ : ℝ) * A * Real.sin δ := by
        rw [← Complex.ofReal_natCast, mul_comm Complex.I (δ : ℂ), Complex.exp_ofReal_mul_I]
        simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.add_re,
          Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]
        ring
      have h2 : ((n.factorization p₂ : ℂ) * (B : ℂ) *
          (Complex.exp (Complex.I * (-η : ℂ)) - 1)).im =
          -(n.factorization p₂ : ℝ) * B * Real.sin η := by
        rw [← Complex.ofReal_natCast,
          show Complex.I * (-η : ℂ) = ((-η : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.sin_neg]
        simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.add_re,
          Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]
        ring
      rw [h1, h2, hsinη] at him
      have h3 : -(n.factorization p₂ : ℝ) * B * (A / B * Real.sin δ) =
          -(n.factorization p₂ : ℝ) * A * Real.sin δ := by field_simp [hB_pos.ne']
      linarith
    have hN₁_norm : (2 / Real.pi) * A * δ ≤ ‖N₁‖ := by
      have h1 : |((n.factorization p₁ : ℝ) - (n.factorization p₂ : ℝ))| ≥ 1 := by
        have hne : (n.factorization p₁ : ℤ) ≠ (n.factorization p₂ : ℤ) := by exact_mod_cast he₁₂
        have habs : (1 : ℤ) ≤ |(n.factorization p₁ : ℤ) - (n.factorization p₂ : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast habs
      have hsin_lb : (2 / Real.pi) * δ ≤ Real.sin δ := Real.mul_le_sin hδ_pos.le hδ_le_pi2
      have hcalc : (2 / Real.pi) * A * δ ≤ |N₁.im| := by
        rw [hN₁_im, abs_mul, abs_mul, abs_of_pos hA_pos, abs_of_pos hsinδ_pos]
        calc (2 / Real.pi) * A * δ = 1 * A * ((2 / Real.pi) * δ) := by ring
          _ ≤ |((n.factorization p₁ : ℝ) - (n.factorization p₂ : ℝ))| * A * Real.sin δ :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 hA_pos.le) hsin_lb (by positivity)
                (by positivity)
      exact hcalc.trans (Complex.abs_im_le_norm N₁)
    have hN₁_half : A * δ / 2 ≤ ‖N₁‖ := by
      have hpi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
        linarith [Real.pi_lt_four]
      have hmul : A * δ / 2 ≤ (2 / Real.pi) * A * δ := by nlinarith [mul_pos hA_pos hδ_pos]
      exact hmul.trans hN₁_norm
    let ε : ℝ := min (A * δ / 4) (C₂ * δ ^ 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    obtain ⟨b, _, hden, hnum⟩ := exists_large_natWam_simul_approx hlin (aCrit n) (fun p ↦ θ p.1)
      hε_pos 0
    refine ⟨b, ?_⟩
    have hden_ne := natWamDenom_aCrit_ne_zero hn hlin b
    have hden_pos : 0 < ‖natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ :=
      norm_pos_iff.mpr hden_ne
    have hden_lt : ‖natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ < 2 * C₂ * δ ^ 2 := by
      calc ‖natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖
          ≤ ‖natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ)) - D₁‖ + ‖D₁‖ := by
              have h := norm_add_le (natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ)) - D₁) D₁
              simpa [sub_add_cancel] using h
        _ < ε + C₂ * δ ^ 2 := add_lt_add_of_lt_of_le hden hD₁_norm
        _ ≤ C₂ * δ ^ 2 + C₂ * δ ^ 2 := add_le_add_left (min_le_right _ _) _
        _ = 2 * C₂ * δ ^ 2 := by ring
    have hnum_gt : A * δ / 4 < ‖natWamNum n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ := by
      have htri := norm_sub_norm_le N₁ (natWamNum n ((aCrit n : ℂ) + Complex.I * (b : ℂ)))
      have hnum' : ‖N₁ - natWamNum n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ < ε := by
        rw [norm_sub_rev]; exact hnum
      linarith [hnum'.trans_le (min_le_left _ _), hN₁_half]
    have hratio : max M 0 + 1 ≤ (A * δ / 4) / (2 * C₂ * δ ^ 2) := by
      have hδ_le' : δ ≤ A / (4 * (max M 0 + 1) * (2 * C₂)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h4 : (A * δ / 4) / (2 * C₂ * δ ^ 2) = A / (4 * (2 * C₂) * δ) := by
        field_simp [hδ_pos.ne', hC₂_pos.ne']
      rw [h4, le_div_iff₀ (by positivity)]
      calc (max M 0 + 1) * (4 * (2 * C₂) * δ)
          = (4 * (max M 0 + 1) * (2 * C₂)) * δ := by ring
        _ ≤ (4 * (max M 0 + 1) * (2 * C₂)) * (A / (4 * (max M 0 + 1) * (2 * C₂))) :=
            mul_le_mul_of_nonneg_left hδ_le' (by positivity)
        _ = A := by field_simp [(by positivity : 4 * (max M 0 + 1) * (2 * C₂) ≠ 0)]
    rw [natWam_def, norm_div]
    calc M < max M 0 + 1 := by linarith [le_max_left M 0]
      _ ≤ (A * δ / 4) / (2 * C₂ * δ ^ 2) := hratio
      _ < ‖natWamNum n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ /
            ‖natWamDenom n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ :=
          div_lt_div₀ hnum_gt hden_lt.le (by positivity) hden_pos

/-- Conditional on `Complex.SchanuelConjecture`, `‖natWam n (aCrit n + i b)‖` is unbounded on
the critical line whenever `3 ≤ n.primeFactors.card` and `n` is not a power of a squarefree
number. -/
theorem unbounded_norm_natWam_on_aCrit_of_schanuel (hSc : Complex.SchanuelConjecture) {n : ℕ}
    (hn : 3 ≤ n.primeFactors.card)
    (hnot : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, n.factorization p ≠ n.factorization q)
    (M : ℝ) :
    ∃ b : ℝ, M < ‖natWam n ((aCrit n : ℂ) + Complex.I * (b : ℂ))‖ :=
  unbounded_norm_natWam_on_aCrit hn hnot (linearIndependent_log_log_of_schanuelConjecture hSc n) M

/-! ### 2. Upper Bound for $\Re(s) > a_{\mathrm{crit}}$ (`\eqref{eq:abs_wam_bound_for_a>a_crit}`) -/

/-- The triangle-inequality upper bound
$\mathfrak{W}^{\mathrm{upper}}(n, a) =
\frac{\sum_{p \mid n} e_p (\log p)^a}{(\log p_m)^a - \sum_{p \mid n, p < p_m} (\log p)^a}$
from `4_Numerical.tex:329` (`\eqref{eq:abs_wam_bound_for_a>a_crit}`). -/
@[expose] def wamUpperBound (n : ℕ) (a : ℝ) : ℝ :=
  (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (Real.log (p : ℝ)) ^ a) /
    ((Real.log (maxPrimeFactor n : ℝ)) ^ a -
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a)

theorem wamUpperBound_def (n : ℕ) (a : ℝ) :
    wamUpperBound n a =
      (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (Real.log (p : ℝ)) ^ a) /
        ((Real.log (maxPrimeFactor n : ℝ)) ^ a -
          ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a) :=
  rfl

private lemma wamUpperBound_denom_pos {n : ℕ} (hn : 3 ≤ n.primeFactors.card) {a : ℝ}
    (ha : aCrit n < a) :
    0 < (Real.log (maxPrimeFactor n : ℝ)) ^ a -
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a :=
  sub_pos.mpr (sum_erase_rpow_lt_maxPrime_rpow_of_aCrit_lt hn ha)

/-- **Upper bound for $\Re(s) > a_{\mathrm{crit}}$ (`4_Numerical.tex:327-330`,
`\eqref{eq:abs_wam_bound_for_a>a_crit}`)**: for `3 ≤ n.primeFactors.card` and `aCrit n < s.re`,
`‖natWam n s‖ ≤ wamUpperBound n s.re`. -/
theorem norm_natWam_le_wamUpperBound {n : ℕ} (hn : 3 ≤ n.primeFactors.card) {s : ℂ}
    (hs : aCrit n < s.re) :
    ‖natWam n s‖ ≤ wamUpperBound n s.re := by
  have h2 := two_le_of_three_le' hn
  have hpm := maxPrimeFactor_mem_primeFactors h2
  have hpm_pos := log_prime_pos_ub (maxPrimeFactor_prime h2)
  have hden_pos := wamUpperBound_denom_pos hn hs
  have hnum_le : ‖natWamNum n s‖ ≤
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (Real.log (p : ℝ)) ^ s.re := by
    rw [natWamNum_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have hp_pos := log_prime_pos_ub (Nat.prime_of_mem_primeFactors hp)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos s]
  have hden_ge : (Real.log (maxPrimeFactor n : ℝ)) ^ s.re -
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ s.re ≤
      ‖natWamDenom n s‖ := by
    rw [natWamDenom_def, ← Finset.add_sum_erase _ _ hpm]
    set A : ℂ := (Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s
    set B : ℂ := ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ) : ℂ) ^ s
    have hA : ‖A‖ = (Real.log (maxPrimeFactor n : ℝ)) ^ s.re :=
      Complex.norm_cpow_eq_rpow_re_of_pos hpm_pos s
    have hB : ‖B‖ ≤ ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ s.re :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos
          (log_prime_pos_ub (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))) s])
    have htri := norm_sub_le (A + B) B
    rw [add_sub_cancel_right] at htri
    linarith
  rw [natWam_def, norm_div, wamUpperBound_def]
  exact div_le_div₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hnum_le hden_pos hden_ge

private lemma wamUpperBound_eq_ratio {n : ℕ} (hn : 3 ≤ n.primeFactors.card) (a : ℝ) :
    wamUpperBound n a =
      ((maxPrimeMult n : ℝ) + ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (n.factorization p : ℝ) * (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ a) /
      (1 - ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ a) := by
  have h2 := two_le_of_three_le' hn
  have hpm := maxPrimeFactor_mem_primeFactors h2
  have hpm_pos := log_prime_pos_ub (maxPrimeFactor_prime h2)
  have hpm_rpow_pos : 0 < (Real.log (maxPrimeFactor n : ℝ)) ^ a := Real.rpow_pos_of_pos hpm_pos a
  have hnum_eq : ((maxPrimeMult n : ℝ) + ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
      (n.factorization p : ℝ) * (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ a) *
      (Real.log (maxPrimeFactor n : ℝ)) ^ a =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (Real.log (p : ℝ)) ^ a := by
    rw [add_mul, Finset.sum_mul, ← Finset.add_sum_erase _ _ hpm]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos := log_prime_pos_ub (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    rw [mul_assoc, Real.div_rpow hp_pos.le hpm_pos.le, div_mul_cancel₀ _ hpm_rpow_pos.ne']
  have hden_eq : (1 - ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
      (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ a) *
      (Real.log (maxPrimeFactor n : ℝ)) ^ a =
      (Real.log (maxPrimeFactor n : ℝ)) ^ a -
        ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a := by
    rw [sub_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos := log_prime_pos_ub (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    rw [Real.div_rpow hp_pos.le hpm_pos.le, div_mul_cancel₀ _ hpm_rpow_pos.ne']
  rw [wamUpperBound_def, ← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hpm_rpow_pos.ne']

/-- **Strict decrease of `wamUpperBound` (`4_Numerical.tex:332`)**: on `(aCrit n, +∞)`,
`wamUpperBound n` is strictly decreasing. -/
theorem wamUpperBound_strictAntiOn {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    StrictAntiOn (wamUpperBound n) (Set.Ioi (aCrit n)) := by
  intro a ha b hb hab
  have h2 := two_le_of_three_le' hn
  have hpm := maxPrimeFactor_mem_primeFactors h2
  have hpm_pos := log_prime_pos_ub (maxPrimeFactor_prime h2)
  have hne : (n.primeFactors.erase (maxPrimeFactor n)).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (two_le_erase_card_ub hn))
  let Rnum : ℝ → ℝ := fun x ↦ (maxPrimeMult n : ℝ) +
    ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
      (n.factorization p : ℝ) * (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ x
  let Rden : ℝ → ℝ := fun x ↦ 1 - ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
    (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ x
  have hRnum_lt : Rnum b < Rnum a := by
    have hsum_lt : ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (n.factorization p : ℝ) * (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ b <
        ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (n.factorization p : ℝ) * (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ a := by
      refine Finset.sum_lt_sum_of_nonempty hne fun p hp ↦ ?_
      have hmem := Finset.mem_of_mem_erase hp
      have he_pos : (0 : ℝ) < n.factorization p := Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem)))
      have hp_pos := log_prime_pos_ub (Nat.prime_of_mem_primeFactors hmem)
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt (div_pos hp_pos hpm_pos)
        ((div_lt_one hpm_pos).mpr (log_prime_lt_maxPrime_ub hp)) hab) he_pos
    exact add_lt_add_right hsum_lt (maxPrimeMult n : ℝ)
  have hRden_lt : Rden a < Rden b := by
    refine sub_lt_sub_left (Finset.sum_lt_sum_of_nonempty hne fun p hp ↦ ?_) 1
    have hp_pos := log_prime_pos_ub (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    exact Real.rpow_lt_rpow_of_exponent_gt (div_pos hp_pos hpm_pos)
      ((div_lt_one hpm_pos).mpr (log_prime_lt_maxPrime_ub hp)) hab
  have hRden_a_pos : 0 < Rden a := by
    have h := wamUpperBound_denom_pos hn ha
    have hpm_rpow_pos : 0 < (Real.log (maxPrimeFactor n : ℝ)) ^ a := Real.rpow_pos_of_pos hpm_pos a
    have hden_eq : Rden a * (Real.log (maxPrimeFactor n : ℝ)) ^ a =
        (Real.log (maxPrimeFactor n : ℝ)) ^ a -
          ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a := by
      dsimp [Rden]; rw [sub_mul, one_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun p hp ↦ by
        have hp_pos := log_prime_pos_ub
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
        rw [Real.div_rpow hp_pos.le hpm_pos.le, div_mul_cancel₀ _ hpm_rpow_pos.ne']
    nlinarith
  have hRnum_b_pos : 0 < Rnum b := by
    have h1 : (0 : ℝ) < maxPrimeMult n := Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpm)))
    have h2' : 0 ≤ ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (n.factorization p : ℝ) * (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ b :=
      Finset.sum_nonneg fun p hp ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos
        (div_pos (log_prime_pos_ub (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)))
          hpm_pos) b).le
    dsimp [Rnum]; linarith
  rw [wamUpperBound_eq_ratio hn b, wamUpperBound_eq_ratio hn a]
  change Rnum b / Rden b < Rnum a / Rden a
  exact div_lt_div₀ hRnum_lt hRden_lt.le (hRnum_b_pos.trans hRnum_lt).le hRden_a_pos

/-- **Asymptotic limit of `wamUpperBound` (`4_Numerical.tex:332`)**: as `a → +∞`,
`wamUpperBound n a → maxPrimeMult n`. -/
theorem tendsto_wamUpperBound_atTop {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    Tendsto (wamUpperBound n) atTop (𝓝 (maxPrimeMult n : ℝ)) := by
  have h2 := two_le_of_three_le' hn
  have hpm_pos := log_prime_pos_ub (maxPrimeFactor_prime h2)
  have hnum_lim : Tendsto (fun a : ℝ ↦ (maxPrimeMult n : ℝ) +
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (n.factorization p : ℝ) *
        (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ a)
      atTop (𝓝 (maxPrimeMult n : ℝ)) := by
    have h0 : ((maxPrimeMult n : ℝ)) = (maxPrimeMult n : ℝ) +
        ∑ _p ∈ n.primeFactors.erase (maxPrimeFactor n), (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_const_nhds.add (finset_sum_tendsto_ub _ fun p hp ↦ ?_)
    have hp_pos := log_prime_pos_ub (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    simpa using (tendsto_const_nhds (x := (n.factorization p : ℝ))).mul
      (tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_pos hp_pos hpm_pos])
        ((div_lt_one hpm_pos).mpr (log_prime_lt_maxPrime_ub hp)))
  have hden_lim : Tendsto (fun a : ℝ ↦ 1 -
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ a)
      atTop (𝓝 (1 : ℝ)) := by
    have h0 : (1 : ℝ) = 1 - ∑ _p ∈ n.primeFactors.erase (maxPrimeFactor n), (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_const_nhds.sub (finset_sum_tendsto_ub _ fun p hp ↦ ?_)
    have hp_pos := log_prime_pos_ub (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_pos hp_pos hpm_pos])
      ((div_lt_one hpm_pos).mpr (log_prime_lt_maxPrime_ub hp))
  have hlim := hnum_lim.div hden_lim one_ne_zero
  rw [div_one] at hlim
  exact hlim.congr' (Eventually.of_forall fun a ↦ (wamUpperBound_eq_ratio hn a).symm)

end Papers.arxiv_2510_06993

end
