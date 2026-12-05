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
public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Schanuel
public import TauCeti.Analysis.Complex.Conformal.Rouche

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Derivative Lower Bound, Rouché Zero-Finding, and Poles Near `aCrit`

This module formalizes the second half of Section 4.3 (`4_Numerical.tex`, lines 150–311) of
Viktor Mirjanić, Daattavya Aggarwal, and Challenger Mishra, *A remark on weighted average
multiplicities in prime factorisation* (`arXiv:2510.06993`):

1. **Holomorphicity and derivative lower bound (`4_Numerical.tex:150-190`)**: computation of
   $\frac{d}{ds} \sum_{p \mid n} (\log p)^s$, global holomorphicity of `natWamDenom n`, a
   uniform positive lower bound $\Vert f'(s)\Vert \ge M > 0$ on $(a_{\mathrm{crit}} - \varepsilon,
   a_{\mathrm{crit}}]$, and a compiling counterexample at $n = 60$ to the unguarded unsigned
   triangle inequality when $p_1 = 2$ ($\log\log 2 < 0$).
2. **Rouché phase-picking (`4_Numerical.tex:196-233`)**:
   assuming $\mathbb{Q}$-linear independence of $\{\log\log p\}_{p \mid n}$, zeros `s t` of
   `natWamDenom n` approach any $a \in (a_{\mathrm{crit}} - \varepsilon, a_{\mathrm{crit}}]$
   solving $\sum (\log p)^a e^{i\theta_p} = 0$ with $(\log p)^{s_t} \to (\log p)^a e^{i\theta_p}$.
3. **Zeros and poles near `aCrit` (`4_Numerical.tex:235-311`)**: `natWamDenom n` has zeros
   arbitrarily close to $\Re(s) = a_{\mathrm{crit}}$, and `natWam n` has genuine poles whenever
   `n` is not a perfect power of a squarefree number (both unconditionally under
   `LinearIndependent ℚ (log ∘ log ∘ p)` and conditionally on `Complex.SchanuelConjecture`).

## Main declarations

* `Papers.arxiv_2510_06993.hasDerivAt_natWamDenom`,
  `Papers.arxiv_2510_06993.deriv_natWamDenom_eq`,
  `Papers.arxiv_2510_06993.analyticOnNhd_natWamDenom`: derivative and holomorphicity of
  `natWamDenom n`.
* `Papers.arxiv_2510_06993.deriv_natWamDenom_norm_ge`: uniform lower bound on
  $\Vert f'(s)\Vert$ near $a_{\mathrm{crit}}$.
* `Papers.arxiv_2510_06993.erratum4_unsigned_triangle_counterexample`: counterexample at
  $n = 60$ to the unsigned derivative triangle inequality.
* `Papers.arxiv_2510_06993.picking_phases`: Rouché zero-finding with prescribed phases.
* `Papers.arxiv_2510_06993.exists_natWamDenom_eq_zero_near_aCrit`,
  `Papers.arxiv_2510_06993.exists_natWamDenom_eq_zero_near_aCrit_of_schanuel`,
  `Papers.arxiv_2510_06993.exists_pole_near_aCrit`,
  `Papers.arxiv_2510_06993.exists_pole_near_aCrit_of_schanuel`: zeros and poles arbitrarily
  close to $\Re(s) = a_{\mathrm{crit}}$.

## Source correspondence & errata

* `4_Numerical.tex` lines 150–190: `deriv_natWamDenom_norm_ge`.
* `4_Numerical.tex` lines 196–233: `picking_phases`.
* `4_Numerical.tex` lines 235–311: `exists_natWamDenom_eq_zero_near_aCrit`,
  `exists_pole_near_aCrit`, `exists_pole_near_aCrit_of_schanuel`.
* Erratum 4 (`4_Numerical.tex:179-180`): the unsigned lower bound omits $|\log\log p_k|$ when
  $p_1 = 2$ ($\log\log 2 < 0$); see `erratum4_unsigned_triangle_counterexample`.
-/

public section

noncomputable section

open Complex Filter Finset Metric Topology

namespace Papers.arxiv_2510_06993

/-! ### Private Utilities -/

private lemma two_le_of_three_le_primeFactors'' {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    2 ≤ n := by
  rcases n with _ | _ | n <;> simp at hn ⊢

private lemma five_le_maxPrimeFactor {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    5 ≤ maxPrimeFactor n := by
  by_contra hlt
  have hsub : n.primeFactors ⊆ (Finset.range 5).filter Nat.Prime := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((le_maxPrimeFactor_of_mem_primeFactors hp).trans_lt (by omega)),
      Nat.prime_of_mem_primeFactors hp⟩
  have hcard : n.primeFactors.card ≤ 2 := (Finset.card_le_card hsub).trans_eq (by decide)
  omega

private lemma log_prime_pos''' {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private lemma log_prime_lt_maxPrime' {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase (maxPrimeFactor n)) :
    Real.log (p : ℝ) < Real.log (maxPrimeFactor n : ℝ) := by
  have hmem := Finset.mem_of_mem_erase hp
  exact Real.log_lt_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hmem).pos)
    (Nat.cast_lt.mpr (lt_of_le_of_ne (le_maxPrimeFactor_of_mem_primeFactors hmem)
      (Finset.mem_erase.mp hp).1))

private lemma two_le_erase_card' {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    2 ≤ (n.primeFactors.erase (maxPrimeFactor n)).card := by
  rw [Finset.card_erase_of_mem
    (maxPrimeFactor_mem_primeFactors (two_le_of_three_le_primeFactors'' hn))]
  omega

private lemma cpow_log_prime_eq'' {p : ℕ} (hp : p.Prime) (a b : ℝ) :
    ((Real.log (p : ℝ) : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ))) =
      ((Real.log (p : ℝ) ^ a : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((b * Real.log (Real.log (p : ℝ)) : ℝ) : ℂ)) := by
  have hpos : 0 < Real.log (p : ℝ) := log_prime_pos''' hp
  have hcne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [Complex.cpow_def_of_ne_zero hcne, Real.rpow_def_of_pos hpos, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.ofReal_log hpos.le]
  congr 1; push_cast; ring

private lemma norm_cexp_I_mul_sub_cexp_I_mul_le' (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have hsq : ‖Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |x - y| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hid : (Real.cos (x - y) - 1) * (Real.cos (x - y) - 1) +
        Real.sin (x - y) * Real.sin (x - y) = 2 * (1 - Real.cos (x - y)) := by
      have := Real.sin_sq_add_cos_sq (x - y); nlinarith
    rw [hid, sq_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := x - y)]
  have h1 := le_of_sq_le_sq hsq (abs_nonneg (x - y))
  have heq : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [heq, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact h1

private lemma finset_sum_tendsto {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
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

private lemma finset_sum_continuous {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) (f : β → α → M)
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (hf b (Finset.mem_insert_self b s)).add
        (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-! ### 1. Derivative Lower Bound and Erratum 4 -/

private lemma hasDerivAt_cpow_log_prime {p : ℕ} (hp : p.Prime) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ((Real.log (p : ℝ) : ℂ) ^ z))
      (((Real.log (p : ℝ) : ℂ) ^ s) * (Real.log (Real.log (p : ℝ)) : ℂ)) s := by
  have hpos := log_prime_pos''' hp
  have hcne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hfun : (fun z : ℂ ↦ ((Real.log (p : ℝ) : ℂ) ^ z)) =
      fun z : ℂ ↦ Complex.exp (z * (Real.log (Real.log (p : ℝ)) : ℂ)) := funext fun z ↦ by
    rw [Complex.cpow_def_of_ne_zero hcne, ← Complex.ofReal_log hpos.le, mul_comm]
  rw [hfun]
  refine ((hasDerivAt_id s).mul_const (Real.log (Real.log (p : ℝ)) : ℂ)).cexp.congr_deriv ?_
  rw [Complex.cpow_def_of_ne_zero hcne, ← Complex.ofReal_log hpos.le, mul_comm]
  simp [mul_comm]

/-- Derivative formula for `natWamDenom n` (`HasDerivAt`). -/
theorem hasDerivAt_natWamDenom (n : ℕ) (s : ℂ) :
    HasDerivAt (natWamDenom n)
      (∑ p ∈ n.primeFactors,
        ((Real.log (p : ℝ) : ℂ) ^ s) * (Real.log (Real.log (p : ℝ)) : ℂ)) s :=
  HasDerivAt.fun_sum fun _ hp ↦ hasDerivAt_cpow_log_prime (Nat.prime_of_mem_primeFactors hp) s

/-- Explicit formula for `deriv (natWamDenom n) s`. -/
theorem deriv_natWamDenom_eq (n : ℕ) (s : ℂ) :
    deriv (natWamDenom n) s =
      ∑ p ∈ n.primeFactors,
        ((Real.log (p : ℝ) : ℂ) ^ s) * (Real.log (Real.log (p : ℝ)) : ℂ) :=
  (hasDerivAt_natWamDenom n s).deriv

private lemma hasDerivAt_deriv_natWamDenom (n : ℕ) (s : ℂ) :
    HasDerivAt (deriv (natWamDenom n))
      (∑ p ∈ n.primeFactors,
        ((Real.log (p : ℝ) : ℂ) ^ s) * (Real.log (Real.log (p : ℝ)) : ℂ) ^ 2) s := by
  rw [show deriv (natWamDenom n) = fun z : ℂ ↦ ∑ p ∈ n.primeFactors,
    ((Real.log (p : ℝ) : ℂ) ^ z) * (Real.log (Real.log (p : ℝ)) : ℂ) from
    funext (deriv_natWamDenom_eq n)]
  refine HasDerivAt.fun_sum fun _ hp ↦ ?_
  exact ((hasDerivAt_cpow_log_prime (Nat.prime_of_mem_primeFactors hp) s).mul_const _).congr_deriv
    (by ring)

/-- `natWamDenom n` is entire (`AnalyticOnNhd ℂ` on `Set.univ`). -/
theorem analyticOnNhd_natWamDenom (n : ℕ) : AnalyticOnNhd ℂ (natWamDenom n) Set.univ := by
  have hfun : natWamDenom n = fun z : ℂ ↦ ∑ p ∈ n.primeFactors,
      Complex.exp (z * (Real.log (Real.log (p : ℝ)) : ℂ)) := funext fun z ↦ by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpos := log_prime_pos''' (Nat.prime_of_mem_primeFactors hp)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, mul_comm]
  rw [hfun]
  exact Finset.analyticOnNhd_fun_sum _ fun _ _ ↦ (analyticOnNhd_id.mul analyticOnNhd_const).cexp

private lemma abs_log_log_lt_maxPrime {n p : ℕ} (hn : 3 ≤ n.primeFactors.card)
    (hp : p ∈ n.primeFactors.erase (maxPrimeFactor n)) :
    |Real.log (Real.log (p : ℝ))| < Real.log (Real.log (maxPrimeFactor n : ℝ)) := by
  have h5 := five_le_maxPrimeFactor hn
  have hlog5_le : Real.log 5 ≤ Real.log (maxPrimeFactor n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h5)
  have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hp_pos := log_prime_pos''' hp_prime
  rcases eq_or_ne p 2 with rfl | hp2
  · norm_num at hp_pos ⊢
    have hll2_neg : Real.log (Real.log 2) < 0 :=
      Real.log_neg hp_pos (by linarith [Real.log_two_lt_d9])
    rw [abs_of_neg hll2_neg, ← Real.log_inv]
    refine Real.log_lt_log (inv_pos.mpr hp_pos) ?_
    rw [inv_lt_iff_one_lt_mul₀ hp_pos, mul_comm]
    calc 1 < Real.log 2 * Real.log 5 := by nlinarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
      _ ≤ Real.log 2 * Real.log (maxPrimeFactor n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog5_le hp_pos.le
  · have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hlog3_le : Real.log 3 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp_ge3)
    have hllp_pos : 0 < Real.log (Real.log (p : ℝ)) :=
      Real.log_pos (by linarith [Real.log_three_gt_d9])
    rw [abs_of_pos hllp_pos]
    exact Real.log_lt_log hp_pos (log_prime_lt_maxPrime' hp)

/-- **Derivative lower bound (`4_Numerical.tex:150`)**: for `3 ≤ n.primeFactors.card`, there exist
`ε > 0` and `M > 0` such that `M ≤ ‖deriv (natWamDenom n) s‖` whenever
`aCrit n - ε < s.re ≤ aCrit n`. -/
theorem deriv_natWamDenom_norm_ge {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    ∃ ε > 0, ∃ M > 0, ∀ s : ℂ, aCrit n - ε < s.re → s.re ≤ aCrit n →
      M ≤ ‖deriv (natWamDenom n) s‖ := by
  have h2 := two_le_of_three_le_primeFactors'' hn
  have hpm := maxPrimeFactor_mem_primeFactors h2
  have hpm_pos := log_prime_pos''' (maxPrimeFactor_prime h2)
  have h5_le : Real.log 5 ≤ Real.log (maxPrimeFactor n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast five_le_maxPrimeFactor hn)
  have hloglog_pm_pos : 0 < Real.log (Real.log (maxPrimeFactor n : ℝ)) :=
    Real.log_pos (by linarith [Real.log_five_gt_d9])
  let ψ : ℝ → ℝ := fun a ↦
    (Real.log (maxPrimeFactor n : ℝ)) ^ a * Real.log (Real.log (maxPrimeFactor n : ℝ)) -
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (Real.log (p : ℝ)) ^ a * |Real.log (Real.log (p : ℝ))|
  have hψ_cont : Continuous ψ :=
    ((Continuous.rpow continuous_const continuous_id (fun _ ↦ Or.inl hpm_pos.ne')).mul
      continuous_const).sub (finset_sum_continuous _ _ fun p hp ↦ (Continuous.rpow continuous_const
        continuous_id (fun _ ↦ Or.inl (log_prime_pos'''
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))).ne')).mul continuous_const)
  have hψ_pos : 0 < ψ (aCrit n) := by
    have heq : ψ (aCrit n) = ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (Real.log (p : ℝ)) ^ (aCrit n) *
          (Real.log (Real.log (maxPrimeFactor n : ℝ)) - |Real.log (Real.log (p : ℝ))|) := by
      dsimp [ψ]; rw [← aCrit_spec hn, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [heq]
    exact Finset.sum_pos (fun p hp ↦ mul_pos (Real.rpow_pos_of_pos (log_prime_pos'''
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))) _)
      (sub_pos.mpr (abs_log_log_lt_maxPrime hn hp)))
      (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (two_le_erase_card' hn)))
  let M : ℝ := ψ (aCrit n) / 2
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt M (half_pos hψ_pos)
  refine ⟨ε, hε_pos, M, half_pos hψ_pos, fun s hs_gt hs_le ↦ ?_⟩
  have hdist : dist s.re (aCrit n) < ε := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_le)]; linarith
  have hψ_ge : M ≤ ψ s.re := by
    have h := hε hdist; rw [Real.dist_eq] at h; dsimp [M] at h ⊢; linarith [(abs_lt.mp h).1]
  have hderiv_ge : ψ s.re ≤ ‖deriv (natWamDenom n) s‖ := by
    rw [deriv_natWamDenom_eq, ← Finset.add_sum_erase _ _ hpm]
    set A : ℂ := ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s) *
      (Real.log (Real.log (maxPrimeFactor n : ℝ)) : ℂ)
    set B : ℂ := ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
      ((Real.log (p : ℝ) : ℂ) ^ s) * (Real.log (Real.log (p : ℝ)) : ℂ)
    have hA_norm : ‖A‖ = (Real.log (maxPrimeFactor n : ℝ)) ^ s.re *
        Real.log (Real.log (maxPrimeFactor n : ℝ)) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpm_pos s, Complex.norm_real,
        Real.norm_of_nonneg hloglog_pm_pos.le]
    have hB_norm : ‖B‖ ≤ ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (Real.log (p : ℝ)) ^ s.re * |Real.log (Real.log (p : ℝ))| :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (log_prime_pos'''
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))) s,
          Complex.norm_real, Real.norm_eq_abs])
    have hsub : ‖A‖ - ‖B‖ ≤ ‖A + B‖ := by
      have htri := norm_sub_le (A + B) B
      rw [add_sub_cancel_right] at htri; linarith
    dsimp [ψ]; linarith
  exact hψ_ge.trans hderiv_ge

private lemma prime_five' : Nat.Prime 5 := by decide

private lemma sixty_primeFactors_eq' : (60 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (60 : ℕ) = 2 ^ 2 * (3 * 5) by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.prime_three.primeFactors, prime_five'.primeFactors]
  ext x; simp; tauto

/-- **Erratum 4 counterexample (`4_Numerical.tex:179-180`)**: at `n = 60` (`p₁ = 2, p₂ = 3, p₃ = 5`)
and `a = aCrit 60`, the norm `‖deriv (natWamDenom 60) (a : ℂ)‖` is strictly less than the
unsigned expression `(log 5)^a log(log 5) - ((log 2)^a log(log 2) + (log 3)^a log(log 3))`
because `Real.log (Real.log 2) < 0`. -/
theorem erratum4_unsigned_triangle_counterexample :
    let a := aCrit 60
    Real.log (Real.log 2) < 0 ∧
      ‖deriv (natWamDenom 60) (a : ℂ)‖ <
        (Real.log 5) ^ a * Real.log (Real.log 5) -
          ((Real.log 2) ^ a * Real.log (Real.log 2) +
            (Real.log 3) ^ a * Real.log (Real.log 3)) := by
  intro a
  have hcard : 3 ≤ (60 : ℕ).primeFactors.card := by rw [sixty_primeFactors_eq']; decide
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hll2_neg : Real.log (Real.log 2) < 0 := Real.log_neg hl2_pos hl2_lt1
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl3_gt1 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hpm : maxPrimeFactor 60 = 5 := by
    have hmem := maxPrimeFactor_mem_primeFactors (two_le_of_three_le_primeFactors'' hcard)
    have hle := le_maxPrimeFactor_of_mem_primeFactors (p := 5)
      (by rw [sixty_primeFactors_eq']; decide)
    rw [sixty_primeFactors_eq'] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have ha_spec : (Real.log 2) ^ a + (Real.log 3) ^ a = (Real.log 5) ^ a := by
    have h := aCrit_spec hcard
    rw [sixty_primeFactors_eq', hpm, show ({2, 3, 5} : Finset ℕ).erase 5 = {2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton] at h
    norm_num at h
    exact h
  have ha_lt2 : a < 2 := by
    by_contra hge; push Not at hge
    have hl2_le5 : Real.log 2 / Real.log 5 ≤ 1 := (div_le_one hl5_pos).mpr
      (Real.log_le_log (by norm_num) (by norm_num))
    have hl3_le5 : Real.log 3 / Real.log 5 ≤ 1 := (div_le_one hl5_pos).mpr
      (Real.log_le_log (by norm_num) (by norm_num))
    have h2pow : (Real.log 2 / Real.log 5) ^ a ≤ (Real.log 2 / Real.log 5) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hl2_pos hl5_pos) hl2_le5 hge
    have h3pow : (Real.log 3 / Real.log 5) ^ a ≤ (Real.log 3 / Real.log 5) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hl3_pos hl5_pos) hl3_le5 hge
    have hdiv_eq : (Real.log 2 / Real.log 5) ^ a + (Real.log 3 / Real.log 5) ^ a = 1 := by
      rw [Real.div_rpow hl2_pos.le hl5_pos.le, Real.div_rpow hl3_pos.le hl5_pos.le,
        ← add_div, ha_spec, div_self (Real.rpow_pos_of_pos hl5_pos a).ne']
    have hsq_lt : (Real.log 2 / Real.log 5) ^ (2 : ℝ) +
        (Real.log 3 / Real.log 5) ^ (2 : ℝ) < 1 := by
      norm_num
      rw [div_pow, div_pow, ← add_div, div_lt_one (sq_pos_of_pos hl5_pos)]
      nlinarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
    linarith
  let D : ℝ := (Real.log 2) ^ a * Real.log (Real.log 2) +
    (Real.log 3) ^ a * Real.log (Real.log 3) + (Real.log 5) ^ a * Real.log (Real.log 5)
  have hD_pos : 0 < D := by
    have h5_gt_neg2 : -Real.log (Real.log 2) < Real.log (Real.log 5) := by
      have h := abs_log_log_lt_maxPrime hcard (p := 2) (by rw [sixty_primeFactors_eq', hpm]; decide)
      norm_num at h
      rwa [hpm, abs_of_neg hll2_neg] at h
    have h3_pos : 0 < (Real.log 3) ^ a * (Real.log (Real.log 5) + Real.log (Real.log 3)) :=
      mul_pos (Real.rpow_pos_of_pos hl3_pos a)
        (add_pos (Real.log_pos (by linarith [Real.log_five_gt_d9])) (Real.log_pos hl3_gt1))
    have h2_pos : 0 < (Real.log 2) ^ a * (Real.log (Real.log 5) + Real.log (Real.log 2)) :=
      mul_pos (Real.rpow_pos_of_pos hl2_pos a) (by linarith)
    dsimp [D]; rw [← ha_spec]; nlinarith
  have hderiv_eq : deriv (natWamDenom 60) (a : ℂ) = (D : ℂ) := by
    rw [deriv_natWamDenom_eq, sixty_primeFactors_eq', Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.cast_ofNat]
    rw [← Complex.ofReal_cpow hl2_pos.le a, ← Complex.ofReal_cpow hl3_pos.le a,
      ← Complex.ofReal_cpow hl5_pos.le a]
    simp only [D, Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hneg : (Real.log 2) ^ a * Real.log (Real.log 2) +
      (Real.log 3) ^ a * Real.log (Real.log 3) < 0 := by
    have hl2_pow : (0.6931 : ℝ) ^ (2 : ℝ) < (Real.log 2) ^ a :=
      (by norm_num; nlinarith [Real.log_two_gt_d9] :
        (0.6931 : ℝ) ^ (2 : ℝ) < (Real.log 2) ^ (2 : ℝ)).trans
        (Real.rpow_lt_rpow_of_exponent_gt hl2_pos hl2_lt1 ha_lt2)
    have hll2_b : Real.log (Real.log 2) < -0.3068 := by
      linarith [Real.log_le_sub_one_of_pos hl2_pos, Real.log_two_lt_d9]
    have hl3_pow : (Real.log 3) ^ a < (1.0987 : ℝ) ^ (2 : ℝ) :=
      (Real.rpow_lt_rpow_of_exponent_lt hl3_gt1 ha_lt2).trans
        (by norm_num; nlinarith [Real.log_three_lt_d9])
    have hll3_b : Real.log (Real.log 3) < 0.0987 := by
      linarith [Real.log_le_sub_one_of_pos hl3_pos, Real.log_three_lt_d9]
    nlinarith [Real.rpow_pos_of_pos hl2_pos a, Real.rpow_pos_of_pos hl3_pos a]
  refine ⟨hll2_neg, ?_⟩
  rw [hderiv_eq, Complex.norm_real, Real.norm_of_nonneg hD_pos.le]
  dsimp [D]; linarith

/-! ### 2. Rouché Zero-Finding, Zeros and Poles Near `aCrit` -/

private def secondDerivBound (n : ℕ) (a : ℝ) : ℝ :=
  1 + ∑ p ∈ n.primeFactors, (Real.log (Real.log (p : ℝ))) ^ 2 *
    max ((Real.log (p : ℝ)) ^ (a - 1)) ((Real.log (p : ℝ)) ^ (a + 1))

private lemma secondDerivBound_pos (n : ℕ) (a : ℝ) : 0 < secondDerivBound n a := by
  have hnonneg : 0 ≤ ∑ p ∈ n.primeFactors, (Real.log (Real.log (p : ℝ))) ^ 2 *
      max ((Real.log (p : ℝ)) ^ (a - 1)) ((Real.log (p : ℝ)) ^ (a + 1)) :=
    Finset.sum_nonneg fun p hp ↦ mul_nonneg (sq_nonneg _) (le_max_of_le_left
      (Real.rpow_pos_of_pos (log_prime_pos''' (Nat.prime_of_mem_primeFactors hp)) _).le)
  dsimp [secondDerivBound]; linarith

private lemma norm_secondDeriv_le {n : ℕ} {z₀ w : ℂ} (hw : w ∈ closedBall z₀ 1) :
    ‖∑ p ∈ n.primeFactors,
        ((Real.log (p : ℝ) : ℂ) ^ w) * (Real.log (Real.log (p : ℝ)) : ℂ) ^ 2‖ ≤
      secondDerivBound n z₀.re := by
  have hw_re : z₀.re - 1 ≤ w.re ∧ w.re ≤ z₀.re + 1 := by
    have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
    have h2 : ‖w - z₀‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have := abs_le.mp (h1.trans h2); exact ⟨by linarith, by linarith⟩
  have hsum : ‖∑ p ∈ n.primeFactors, ((Real.log (p : ℝ) : ℂ) ^ w) *
      (Real.log (Real.log (p : ℝ)) : ℂ) ^ 2‖ ≤ ∑ p ∈ n.primeFactors,
      (Real.log (Real.log (p : ℝ))) ^ 2 * max ((Real.log (p : ℝ)) ^ (z₀.re - 1))
        ((Real.log (p : ℝ)) ^ (z₀.re + 1)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ by
      have hp_pos := log_prime_pos''' (Nat.prime_of_mem_primeFactors hp)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos w, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rcases le_total 1 (Real.log (p : ℝ)) with h1 | h1
      · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le h1 hw_re.2)
      · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hp_pos h1 hw_re.1))
  exact hsum.trans (by dsimp [secondDerivBound]; linarith)

private lemma norm_natWamDenom_sub_linear_le {n : ℕ} (z₀ : ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {z : ℂ} (hz : z ∈ closedBall z₀ r) :
    ‖natWamDenom n z - (natWamDenom n z₀ + deriv (natWamDenom n) z₀ * (z - z₀))‖ ≤
      secondDerivBound n z₀.re * r ^ 2 := by
  let C : ℝ := secondDerivBound n z₀.re
  let h : ℂ → ℂ :=
    fun w ↦ natWamDenom n w - (natWamDenom n z₀ + deriv (natWamDenom n) z₀ * (w - z₀))
  have hderiv_h : ∀ w : ℂ, HasDerivAt h (deriv (natWamDenom n) w - deriv (natWamDenom n) z₀) w :=
    fun w ↦ by
      have hlin : HasDerivAt (fun u : ℂ ↦ natWamDenom n z₀ + deriv (natWamDenom n) z₀ * (u - z₀))
          (deriv (natWamDenom n) z₀) w := by
        simpa using (hasDerivAt_const w (natWamDenom n z₀)).fun_add
          (((hasDerivAt_id w).sub_const z₀).const_mul (deriv (natWamDenom n) z₀))
      exact ((hasDerivAt_natWamDenom n w).fun_sub hlin).congr_deriv
        (by simp_rw [deriv_natWamDenom_eq])
  have hbound_dh : ∀ w ∈ closedBall z₀ r,
      ‖deriv (natWamDenom n) w - deriv (natWamDenom n) z₀‖ ≤ C * r := fun w hw ↦ by
    have hmvi := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hasDerivAt_deriv_natWamDenom n u).differentiableAt)
      (fun u hu ↦ by rw [(hasDerivAt_deriv_natWamDenom n u).deriv]
                     exact norm_secondDeriv_le (closedBall_subset_closedBall hr1 hu))
      (mem_closedBall_self hr0) hw
    exact hmvi.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hw)
      (secondDerivBound_pos n z₀.re).le)
  have hmvi2 := (convex_closedBall z₀ r).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ (hderiv_h w).differentiableAt)
    (fun w hw ↦ by rw [(hderiv_h w).deriv]; exact hbound_dh w hw)
    (mem_closedBall_self hr0) hz
  have hz0 : h z₀ = 0 := by simp [h]
  rw [hz0, sub_zero] at hmvi2
  calc ‖h z‖ ≤ (C * r) * ‖z - z₀‖ := hmvi2
    _ ≤ (C * r) * r := mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz)
        (mul_nonneg (secondDerivBound_pos _ _).le hr0)
    _ = C * r ^ 2 := by ring

private lemma exists_natWamDenom_eq_zero_ball_of_small {n : ℕ} {z₀ : ℂ} {M r : ℝ}
    (hM_pos : 0 < M) (hM_le : M ≤ ‖deriv (natWamDenom n) z₀‖)
    (hr_pos : 0 < r) (hr1 : r ≤ 1) (hrC : r ≤ M / (2 * secondDerivBound n z₀.re))
    (hf0 : ‖natWamDenom n z₀‖ < M * r / 2) :
    ∃ z ∈ ball z₀ r, natWamDenom n z = 0 := by
  let C : ℝ := secondDerivBound n z₀.re
  have hC_pos := secondDerivBound_pos n z₀.re
  let g : ℂ → ℂ := fun z ↦ natWamDenom n z₀ + deriv (natWamDenom n) z₀ * (z - z₀)
  let h : ℂ → ℂ := fun z ↦ natWamDenom n z - g z
  have hg_an : AnalyticOnNhd ℂ g (closedBall z₀ r) :=
    analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
  have hh_an : AnalyticOnNhd ℂ h (closedBall z₀ r) :=
    ((analyticOnNhd_natWamDenom n).mono (Set.subset_univ _)).sub hg_an
  have hrouche : ∀ z ∈ sphere z₀ r, ‖h z‖ < ‖g z‖ := fun z hz ↦ by
    have hzn : ‖z - z₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
    have hh_le : ‖h z‖ ≤ C * r ^ 2 :=
      norm_natWamDenom_sub_linear_le z₀ hr_pos.le hr1 (sphere_subset_closedBall hz)
    have hCr : C * r ≤ M / 2 := (mul_le_mul_of_nonneg_left hrC hC_pos.le).trans_eq
      (by field_simp [hC_pos.ne'])
    have hCr_le : C * r ^ 2 ≤ M * r / 2 := by nlinarith
    have hg_gt : M * r / 2 < ‖g z‖ := by
      have hsub := norm_sub_le (g z) (natWamDenom n z₀)
      simp only [g, add_sub_cancel_left] at hsub
      have hmul : M * r ≤ ‖deriv (natWamDenom n) z₀ * (z - z₀)‖ := by
        rw [norm_mul, hzn]; exact mul_le_mul_of_nonneg_right hM_le hr_pos.le
      linarith
    exact hh_le.trans_lt (hCr_le.trans_lt hg_gt)
  have hd_ne : deriv (natWamDenom n) z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hM_le; linarith
  have hzero_g : ∃ z ∈ ball z₀ r, g z = 0 :=
    ⟨z₀ - natWamDenom n z₀ / deriv (natWamDenom n) z₀, by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_div]
      calc ‖natWamDenom n z₀‖ / ‖deriv (natWamDenom n) z₀‖
          ≤ ‖natWamDenom n z₀‖ / M := div_le_div_of_nonneg_left (norm_nonneg _) hM_pos hM_le
        _ < (M * r / 2) / M := div_lt_div_of_pos_right hf0 hM_pos
        _ = r / 2 := by field_simp [hM_pos.ne']
        _ < r := half_lt_self hr_pos,
      by simp [g, mul_div_cancel₀ _ hd_ne]⟩
  obtain ⟨z, hz_ball, hz0⟩ := (TauCeti.rouche_add_exists_eq_zero_iff hg_an hh_an hrouche).mp hzero_g
  exact ⟨z, hz_ball, by simpa [h] using hz0⟩

/-- **Rouché phase-picking proposition (`4_Numerical.tex:196-233`)**,
repaired for $\log \log p_k$: assuming `3 ≤ n.primeFactors.card` and $\mathbb{Q}$-linear
independence of $\{\log \log p\}_{p \mid n}$, there exists `ε > 0` such that for any
`a ∈ (aCrit n - ε, aCrit n]` and phases `θ` satisfying
$\sum_{p \mid n} (\log p)^a e^{i \theta_p} = 0$, there is a sequence of zeros `s t` of
`natWamDenom n` with `(s t).re → a`, `(s t).im → +∞`, and
`(Real.log p : ℂ) ^ (s t) → ((Real.log p : ℂ) ^ (a : ℂ)) * exp (I * θ p)` for all `p`. -/
theorem picking_phases {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ)))) :
    ∃ ε > 0, ∀ (a : ℝ), aCrit n - ε < a → a ≤ aCrit n → ∀ (θ : n.primeFactors → ℝ),
      (∑ p : n.primeFactors,
        ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)) = 0 →
      ∃ s : ℕ → ℂ, Tendsto (fun t ↦ (s t).re) atTop (𝓝 a) ∧
        Tendsto (fun t ↦ (s t).im) atTop atTop ∧
        (∀ p : n.primeFactors,
          Tendsto (fun t ↦ Complex.exp (Complex.I * ((s t).im * Real.log (Real.log (p.1 : ℝ)))))
            atTop (𝓝 (Complex.exp (Complex.I * θ p))) ∧
          Tendsto (fun t ↦ (Real.log (p.1 : ℝ) : ℂ) ^ (s t))
            atTop (𝓝 (((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)))) ∧
        ∀ t : ℕ, natWamDenom n (s t) = 0 := by
  obtain ⟨ε, hε_pos, M, hM_pos, hderiv⟩ := deriv_natWamDenom_norm_ge hn
  refine ⟨ε, hε_pos, fun a ha_gt ha_le θ hsum0 ↦ ?_⟩
  let C : ℝ := secondDerivBound n a
  have hC_pos := secondDerivBound_pos n a
  let r : ℕ → ℝ := fun t ↦ min (1 / ((t : ℝ) + 1)) (min (M / (2 * C)) 1)
  have hr_pos : ∀ t : ℕ, 0 < r t :=
    fun t ↦ lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  have hstep : ∀ t : ℕ, ∃ b : ℝ, (t : ℝ) ≤ b ∧
      ‖natWamDenom n ((a : ℂ) + Complex.I * (b : ℂ))‖ < M * r t / 2 ∧
      ∀ p : n.primeFactors, ‖Complex.exp (Complex.I * (b * Real.log (Real.log (p.1 : ℝ)))) -
        Complex.exp (Complex.I * θ p)‖ < 1 / ((t : ℝ) + 1) := fun t ↦ by
    let W : ℝ := 1 + ∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a
    have hW_pos : 0 < W := by
      have : 0 ≤ ∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a := Finset.sum_nonneg fun p _ ↦
        (Real.rpow_pos_of_pos (log_prime_pos''' (Nat.prime_of_mem_primeFactors p.2)) a).le
      linarith
    let δ : ℝ := min (1 / ((t : ℝ) + 1)) ((M * r t / 2) / W)
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (by positivity) hW_pos)
    obtain ⟨b, hb_ge, hb⟩ := exists_large_kronecker_log_log hlin θ hδ_pos (t : ℝ)
    refine ⟨b, hb_ge, ?_, fun p ↦ (hb p).trans_le (min_le_left _ _)⟩
    have hsub_eq : natWamDenom n ((a : ℂ) + Complex.I * (b : ℂ)) =
        natWamDenom n ((a : ℂ) + Complex.I * (b : ℂ)) -
          ∑ p : n.primeFactors,
            ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p) := by
      rw [hsum0, sub_zero]
    rw [hsub_eq, natWamDenom_def, ← Finset.sum_coe_sort n.primeFactors, ← Finset.sum_sub_distrib]
    have hnorm : ‖∑ p : n.primeFactors,
        ((Real.log (p.1 : ℝ) : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ)) -
          ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p))‖ ≤
        ∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a * δ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      have hp := Nat.prime_of_mem_primeFactors p.2
      rw [cpow_log_prime_eq'' hp a b, ← Complex.ofReal_cpow (log_prime_pos''' hp).le a, ← mul_sub,
        norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos (log_prime_pos''' hp) a).le]
      have hbp : ‖Complex.exp (Complex.I * ((b * Real.log (Real.log (p.1 : ℝ)) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * θ p)‖ ≤ δ := by
        simpa [Complex.ofReal_mul] using (hb p).le
      exact mul_le_mul_of_nonneg_left hbp (Real.rpow_pos_of_pos (log_prime_pos''' hp) a).le
    have hsum_lt : (∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a * δ) < M * r t / 2 := by
      rw [← Finset.sum_mul]
      calc (∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a) * δ
          ≤ (∑ p : n.primeFactors, Real.log (p.1 : ℝ) ^ a) * ((M * r t / 2) / W) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (Finset.sum_nonneg fun p _ ↦
                (Real.rpow_pos_of_pos (log_prime_pos''' (Nat.prime_of_mem_primeFactors p.2)) a).le)
        _ < W * ((M * r t / 2) / W) :=
            mul_lt_mul_of_pos_right (by dsimp [W]; linarith) (div_pos (by positivity) hW_pos)
        _ = M * r t / 2 := by field_simp [hW_pos.ne']
    exact hnorm.trans_lt hsum_lt
  choose b hb_ge hf_small hb using hstep
  have hzero : ∀ t : ℕ, ∃ z ∈ ball ((a : ℂ) + Complex.I * (b t : ℂ)) (r t),
      natWamDenom n z = 0 := fun t ↦ by
    have hre_z₀ : ((a : ℂ) + Complex.I * (b t : ℂ)).re = a := by simp
    have h2C : r t ≤ M / (2 * secondDerivBound n ((a : ℂ) + Complex.I * (b t : ℂ)).re) := by
      rw [hre_z₀]
      exact (min_le_right (1 / ((t : ℝ) + 1)) (min (M / (2 * C)) 1)).trans (min_le_left _ _)
    exact exists_natWamDenom_eq_zero_ball_of_small hM_pos (hderiv _ (by simpa using ha_gt)
      (by simpa using ha_le)) (hr_pos t) ((min_le_right _ _).trans (min_le_right _ _))
      h2C (hf_small t)
  choose s hs_ball hs_zero using hzero
  have hre_dist : ∀ t : ℕ, |(s t).re - a| < 1 / ((t : ℝ) + 1) := fun t ↦ by
    have h1 : |(s t).re - a| ≤ ‖s t - ((a : ℂ) + Complex.I * (b t : ℂ))‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (s t - ((a : ℂ) + Complex.I * (b t : ℂ)))
    exact h1.trans_lt ((by simpa [mem_ball, dist_eq_norm] using hs_ball t : _ < r t).trans_le
      (min_le_left _ _))
  have him_dist : ∀ t : ℕ, |(s t).im - b t| < 1 / ((t : ℝ) + 1) := fun t ↦ by
    have h1 : |(s t).im - b t| ≤ ‖s t - ((a : ℂ) + Complex.I * (b t : ℂ))‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (s t - ((a : ℂ) + Complex.I * (b t : ℂ)))
    exact h1.trans_lt ((by simpa [mem_ball, dist_eq_norm] using hs_ball t : _ < r t).trans_le
      (min_le_left _ _))
  have hre_lim : Tendsto (fun t ↦ (s t).re) atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    exact ⟨N, fun t ht ↦ (hre_dist t).trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right ht 1)).trans_lt hN)⟩
  have him_lim : Tendsto (fun t ↦ (s t).im) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (B + 1)
      exact ⟨N, fun t ht ↦ by
        have h1 : |(s t).im - b t| < 1 :=
          (him_dist t).trans_le (div_le_one_of_le₀ (by linarith) (by positivity))
        have h2 : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        linarith [(abs_lt.mp h1).1, hb_ge t]⟩
  refine ⟨s, hre_lim, him_lim, fun p ↦ ?_, hs_zero⟩
  have hphase_lim : Tendsto (fun t ↦
      Complex.exp (Complex.I * ((s t).im * Real.log (Real.log (p.1 : ℝ)))))
      atTop (𝓝 (Complex.exp (Complex.I * θ p))) := by
    rw [Metric.tendsto_atTop]; intro η hη
    let K : ℝ := 1 + |Real.log (Real.log (p.1 : ℝ))|
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hη (by positivity : 0 < K + 1))
    refine ⟨N, fun t ht ↦ ?_⟩
    have hle_t : (1 : ℝ) / ((t : ℝ) + 1) < η / (K + 1) :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right ht 1)).trans_lt hN
    have hdiff1 : ‖Complex.exp (Complex.I * ((s t).im * Real.log (Real.log (p.1 : ℝ)))) -
        Complex.exp (Complex.I * ((b t : ℂ) * Real.log (Real.log (p.1 : ℝ))))‖ ≤
        |Real.log (Real.log (p.1 : ℝ))| * (η / (K + 1)) := by
      have hle := norm_cexp_I_mul_sub_cexp_I_mul_le'
        ((s t).im * Real.log (Real.log (p.1 : ℝ))) (b t * Real.log (Real.log (p.1 : ℝ)))
      have h0 : |((s t).im * Real.log (Real.log (p.1 : ℝ))) -
          b t * Real.log (Real.log (p.1 : ℝ))| =
          |Real.log (Real.log (p.1 : ℝ))| * |(s t).im - b t| := by
        rw [← sub_mul, abs_mul, mul_comm]
      have hle' : ‖Complex.exp (Complex.I * ((s t).im * Real.log (Real.log (p.1 : ℝ)))) -
          Complex.exp (Complex.I * ((b t : ℂ) * Real.log (Real.log (p.1 : ℝ))))‖ ≤
          |Real.log (Real.log (p.1 : ℝ))| * |(s t).im - b t| := by
        simpa [Complex.ofReal_mul] using hle.trans_eq h0
      exact hle'.trans (mul_le_mul_of_nonneg_left ((him_dist t).trans hle_t).le (abs_nonneg _))
    have hbp : ‖Complex.exp (Complex.I * ((b t : ℂ) * Real.log (Real.log (p.1 : ℝ)))) -
        Complex.exp (Complex.I * θ p)‖ < η / (K + 1) := by
      simpa [Complex.ofReal_mul] using (hb t p).trans hle_t
    rw [dist_eq_norm]
    calc _ = ‖(Complex.exp (Complex.I * ((s t).im * Real.log (Real.log (p.1 : ℝ)))) -
            Complex.exp (Complex.I * ((b t : ℂ) * Real.log (Real.log (p.1 : ℝ))))) +
            (Complex.exp (Complex.I * ((b t : ℂ) * Real.log (Real.log (p.1 : ℝ)))) -
              Complex.exp (Complex.I * θ p))‖ := by congr 1; ring
      _ ≤ _ + _ := norm_add_le _ _
      _ < |Real.log (Real.log (p.1 : ℝ))| * (η / (K + 1)) + η / (K + 1) :=
          add_lt_add_of_le_of_lt hdiff1 hbp
      _ ≤ (K + 1) * (η / (K + 1)) := by
          dsimp [K]; nlinarith [div_pos hη (by positivity : 0 < K + 1)]
      _ = η := by field_simp [(by positivity : K + 1 ≠ 0)]
  refine ⟨hphase_lim, ?_⟩
  have hp := Nat.prime_of_mem_primeFactors p.2
  have hrpow_lim : Tendsto (fun t ↦ ((Real.log (p.1 : ℝ) ^ (s t).re : ℝ) : ℂ))
      atTop (𝓝 ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ))) := by
    rw [← Complex.ofReal_cpow (log_prime_pos''' hp).le a]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Continuous.rpow continuous_const continuous_id
        (fun _ ↦ Or.inl (log_prime_pos''' hp).ne')).continuousAt.tendsto.comp hre_lim)
  refine (hrpow_lim.mul hphase_lim).congr fun t ↦ ?_
  have hst : s t = ((s t).re : ℂ) + Complex.I * ((s t).im : ℂ) := by apply Complex.ext <;> simp
  conv_rhs => rw [hst, cpow_log_prime_eq'' hp (s t).re (s t).im]
  simp [Complex.ofReal_mul]

/-- Zeros of `natWamDenom n` exist arbitrarily close to $\Re(s) = a_{\mathrm{crit}}(n)$
(`4_Numerical.tex:235-241`), under `LinearIndependent ℚ (log ∘ log ∘ p)`. -/
theorem exists_natWamDenom_eq_zero_near_aCrit {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℂ, aCrit n - ε < s.re ∧ s.re ≤ aCrit n ∧ natWamDenom n s = 0 := by
  obtain ⟨ε₀, hε₀_pos, hpick⟩ := picking_phases hn hlin
  have h2 := two_le_of_three_le_primeFactors'' hn
  have hpm := maxPrimeFactor_mem_primeFactors h2
  let θ₀ : ℕ → ℝ := fun p ↦ if p = maxPrimeFactor n then 0 else Real.pi
  have hsum0 : (∑ p : n.primeFactors,
      ((Real.log (p.1 : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p.1)) = 0 := by
    rw [Finset.sum_coe_sort n.primeFactors (fun p ↦
        ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p)),
      ← Finset.add_sum_erase _ _ hpm]
    have hpm_t : Complex.exp (Complex.I * (θ₀ (maxPrimeFactor n) : ℂ)) = 1 := by simp [θ₀]
    have her_t : (∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ)) * Complex.exp (Complex.I * θ₀ p)) =
        -(∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
          ((Real.log (p : ℝ) : ℂ) ^ (aCrit n : ℂ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_ne := (Finset.mem_erase.mp hp).1
      simp only [θ₀, hp_ne, ↓reduceIte]
      rw [mul_comm Complex.I _, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hpm_t, mul_one, her_t, add_neg_eq_zero]
    have hcast := congrArg (Complex.ofReal : ℝ → ℂ) (aCrit_spec hn).symm
    rw [Complex.ofReal_cpow (log_prime_pos''' (maxPrimeFactor_prime h2)).le (aCrit n),
      Complex.ofReal_sum] at hcast
    refine hcast.trans (Finset.sum_congr rfl fun p hp ↦ ?_)
    exact Complex.ofReal_cpow (log_prime_pos''' (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hp))).le (aCrit n)
  obtain ⟨s, hre_lim, _, _, hs_zero⟩ :=
    hpick (aCrit n) (by linarith) le_rfl (fun p ↦ θ₀ p.1) hsum0
  obtain ⟨t, ht⟩ := (hre_lim.eventually (eventually_gt_nhds (sub_lt_self _ hε))).exists
  exact ⟨s t, ht, re_le_aCrit_of_natWamDenom_eq_zero hn (hs_zero t), hs_zero t⟩

/-- Conditional on `Complex.SchanuelConjecture`, zeros of `natWamDenom n` exist arbitrarily close
to $\Re(s) = a_{\mathrm{crit}}(n)$. -/
theorem exists_natWamDenom_eq_zero_near_aCrit_of_schanuel (hSc : Complex.SchanuelConjecture)
    {n : ℕ} (hn : 3 ≤ n.primeFactors.card) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℂ, aCrit n - ε < s.re ∧ s.re ≤ aCrit n ∧ natWamDenom n s = 0 :=
  exists_natWamDenom_eq_zero_near_aCrit hn
    (linearIndependent_log_log_of_schanuelConjecture hSc n) hε

private lemma exists_triangle_phases_of_strict {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : A < B + C) (h2 : B < A + C) (h3 : C < A + B) :
    ∃ θ₁ θ₂ : ℝ, (A : ℂ) * Complex.exp (Complex.I * θ₁) +
      (B : ℂ) * Complex.exp (Complex.I * θ₂) - (C : ℂ) = 0 ∧
      (Complex.exp (Complex.I * θ₂)).im < 0 := by
  let x : ℝ := (A ^ 2 + C ^ 2 - B ^ 2) / (2 * A * C)
  have hx_lt1 : x < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hx_gt_neg1 : -1 < x := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  let θ₁ : ℝ := Real.arccos x
  have hcos : Real.cos θ₁ = x := Real.cos_arccos hx_gt_neg1.le hx_lt1.le
  have hsin_pos : 0 < Real.sin θ₁ := by rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith)
  let z₂ : ℂ := ((C : ℂ) - (A : ℂ) * Complex.exp (Complex.I * θ₁)) / (B : ℂ)
  have hz₂_norm : ‖z₂‖ = 1 := by
    have hnum_sq : ‖(C : ℂ) - (A : ℂ) * Complex.exp (Complex.I * θ₁)‖ ^ 2 = B ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((C : ℂ) - (A : ℂ) * Complex.exp (Complex.I * θ₁)).re = C - A * x := by
        rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
        simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
          mul_one, hcos]
      have him : ((C : ℂ) - (A : ℂ) * Complex.exp (Complex.I * θ₁)).im = -A * Real.sin θ₁ := by
        rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
        simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
          mul_one]
        ring
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ₁
      rw [hcos] at hsc
      have hax : 2 * A * C * x = A ^ 2 + C ^ 2 - B ^ 2 := by dsimp [x]; field_simp [hA.ne', hC.ne']
      nlinarith
    have hnum_norm : ‖(C : ℂ) - (A : ℂ) * Complex.exp (Complex.I * θ₁)‖ = B :=
      (sq_eq_sq₀ (norm_nonneg _) hB.le).mp hnum_sq
    rw [norm_div, hnum_norm, Complex.norm_real, Real.norm_of_nonneg hB.le, div_self hB.ne']
  let θ₂ : ℝ := Complex.arg z₂
  have hexp₂ : Complex.exp (Complex.I * θ₂) = z₂ := by
    have h := Complex.norm_mul_exp_arg_mul_I z₂
    rwa [hz₂_norm, Complex.ofReal_one, one_mul, mul_comm] at h
  refine ⟨θ₁, θ₂, ?_, ?_⟩
  · rw [hexp₂]; dsimp [z₂]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hB.ne')]; ring
  · have him : z₂.im = -(A * Real.sin θ₁) / B := by
      dsimp [z₂]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm Complex.I _,
        Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
        mul_one]
      ring
    rw [hexp₂, him]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hA hsin_pos)) hB

/-- **Poles near the critical line (`4_Numerical.tex:245-311`)**: if `3 ≤ n.primeFactors.card`,
`n` is not a perfect power of a squarefree number (`∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors,
n.factorization p ≠ n.factorization q`), and $\{\log \log p\}_{p \mid n}$ is $\mathbb{Q}$-linearly
independent, then `natWam n` has a pole (`natWamDenom n s = 0 ∧ natWamNum n s ≠ 0`) in every
strip `aCrit n - ε < s.re ≤ aCrit n`. -/
theorem exists_pole_near_aCrit {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    (hnot : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, n.factorization p ≠ n.factorization q)
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℂ, aCrit n - ε < s.re ∧ s.re ≤ aCrit n ∧
      natWamDenom n s = 0 ∧ natWamNum n s ≠ 0 := by
  by_contra hcon; push Not at hcon
  obtain ⟨ε₀, hε₀_pos, hpick⟩ := picking_phases hn hlin
  let ε₁ : ℝ := min ε ε₀
  have hε₁_pos : 0 < ε₁ := lt_min hε hε₀_pos
  have h2 := two_le_of_three_le_primeFactors'' hn
  let pm := maxPrimeFactor n
  have hpm : pm ∈ n.primeFactors := maxPrimeFactor_mem_primeFactors h2
  have hpm_pos := log_prime_pos''' (maxPrimeFactor_prime h2)
  let E : Finset ℕ := n.primeFactors.erase pm
  have himpl : ∀ (a : ℝ), aCrit n - ε₁ < a → a ≤ aCrit n → ∀ (θ : n.primeFactors → ℝ),
      (∑ p : n.primeFactors, ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)) =
        0 →
      (∑ p : n.primeFactors, (n.factorization p.1 : ℂ) *
        ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)) = 0 :=
    fun a ha_gt ha_le θ hsum0 ↦ by
      obtain ⟨s, hre_lim, _, hterm_lim, hs_zero⟩ :=
        hpick a (lt_of_le_of_lt (sub_le_sub_left (min_le_right ε ε₀) _) ha_gt) ha_le θ hsum0
      have hnum_zero : ∀ᶠ t in atTop, natWamNum n (s t) = 0 := by
        have hlt : aCrit n - ε < a := by linarith [min_le_left ε ε₀]
        filter_upwards [hre_lim.eventually (eventually_gt_nhds hlt)] with t ht
        exact hcon (s t) ht (re_le_aCrit_of_natWamDenom_eq_zero hn (hs_zero t)) (hs_zero t)
      have hnum_lim : Tendsto (fun t ↦ natWamNum n (s t)) atTop
          (𝓝 (∑ p : n.primeFactors, (n.factorization p.1 : ℂ) *
            ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p))) := by
        simp_rw [natWamNum_def, ← Finset.sum_coe_sort n.primeFactors]
        exact finset_sum_tendsto _ fun p _ ↦ by
          simpa [mul_assoc] using tendsto_const_nhds.mul (hterm_lim p).2
      exact tendsto_nhds_unique hnum_lim
        (tendsto_const_nhds.congr' (hnum_zero.mono fun _ h ↦ h.symm))
  have hpair_step : ∀ p₁ ∈ E, ∀ p₂ ∈ E, p₁ ≠ p₂ →
      n.factorization p₁ = n.factorization p₂ ∧
        ((∀ q ∈ E, n.factorization q = n.factorization p₁) →
          n.factorization pm = n.factorization p₁) := fun p₁ hp₁ p₂ hp₂ hp₁₂ ↦ by
    have hp₁_ne : p₁ ≠ pm := (Finset.mem_erase.mp hp₁).1
    have hp₂_ne : p₂ ≠ pm := (Finset.mem_erase.mp hp₂).1
    have hp₁_pos := log_prime_pos''' (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp₁))
    have hp₂_pos := log_prime_pos''' (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp₂))
    let R := (E.erase p₁).erase p₂
    let A : ℝ → ℝ := fun a ↦ (Real.log (p₁ : ℝ)) ^ a
    let B : ℝ → ℝ := fun a ↦ (Real.log (p₂ : ℝ)) ^ a
    let S : ℝ → ℝ := fun a ↦ ∑ q ∈ R, (Real.log (q : ℝ)) ^ a
    let C : ℝ → ℝ := fun a ↦ (Real.log (pm : ℝ)) ^ a - S a
    have hsplit_E : ∀ a : ℝ, A a + B a + S a = ∑ q ∈ E, (Real.log (q : ℝ)) ^ a := fun a ↦ by
      rw [← Finset.add_sum_erase E _ hp₁, ← Finset.add_sum_erase (E.erase p₁) _
        (Finset.mem_erase.mpr ⟨hp₁₂.symm, hp₂⟩)]
      dsimp [A, B, S, R]; ring
    have hC_cont : Continuous C :=
      (Continuous.rpow continuous_const continuous_id (fun _ ↦ Or.inl hpm_pos.ne')).sub
        (finset_sum_continuous _ _ fun q hq ↦ Continuous.rpow continuous_const continuous_id
          (fun _ ↦ Or.inl (log_prime_pos''' (Nat.prime_of_mem_primeFactors
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))))).ne'))
    have hcond_cont : Continuous (fun a ↦ min (C a) (min (B a + C a - A a) (A a + C a - B a))) :=
      hC_cont.min (((Continuous.rpow continuous_const continuous_id (fun _ ↦ Or.inl hp₂_pos.ne')
        |>.add hC_cont).sub (Continuous.rpow continuous_const continuous_id
        (fun _ ↦ Or.inl hp₁_pos.ne'))).min ((Continuous.rpow continuous_const continuous_id
        (fun _ ↦ Or.inl hp₁_pos.ne') |>.add hC_cont).sub (Continuous.rpow continuous_const
        continuous_id (fun _ ↦ Or.inl hp₂_pos.ne'))))
    have hC_acrit : C (aCrit n) = A (aCrit n) + B (aCrit n) := by
      dsimp [C]; have hs := aCrit_spec hn; rw [← hsplit_E (aCrit n)] at hs; linarith
    have hcond_pos : 0 < min (C (aCrit n))
        (min (B (aCrit n) + C (aCrit n) - A (aCrit n))
          (A (aCrit n) + C (aCrit n) - B (aCrit n))) := by
      rw [hC_acrit]; simp only [lt_min_iff]
      refine ⟨add_pos (Real.rpow_pos_of_pos hp₁_pos _) (Real.rpow_pos_of_pos hp₂_pos _),
        by linarith [Real.rpow_pos_of_pos hp₂_pos (aCrit n)],
        by linarith [Real.rpow_pos_of_pos hp₁_pos (aCrit n)]⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcond_cont.continuousAt _ hcond_pos
    have hmin_pos : 0 < min ε₁ δ := lt_min hε₁_pos hδ_pos
    let a : ℝ := aCrit n - (min ε₁ δ) / 2
    have ha_lt : a < aCrit n := by dsimp [a]; linarith
    have ha_gt : aCrit n - ε₁ < a := by dsimp [a]; linarith [min_le_left ε₁ δ]
    have ha_dist : dist a (aCrit n) < δ := by
      dsimp [a]; rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_right ε₁ δ]
    have hcond_a : 0 < min (C a) (min (B a + C a - A a) (A a + C a - B a)) := by
      have h := hδ ha_dist; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
    have h3_tri : C a < A a + B a := by
      have hlt := maxPrime_rpow_lt_sum_erase_rpow_of_lt_aCrit hn ha_lt
      rw [← hsplit_E a] at hlt; dsimp [C]; linarith
    obtain ⟨θ₁, θ₂, htri0, him_neg⟩ := exists_triangle_phases_of_strict
      (Real.rpow_pos_of_pos hp₁_pos a) (Real.rpow_pos_of_pos hp₂_pos a)
      (lt_of_lt_of_le hcond_a (min_le_left _ _))
      (sub_pos.mp (lt_of_lt_of_le hcond_a ((min_le_right _ _).trans (min_le_left _ _))))
      (sub_pos.mp (lt_of_lt_of_le hcond_a ((min_le_right _ _).trans (min_le_right _ _)))) h3_tri
    let θ₀ : ℕ → ℝ := fun p ↦
      if p = pm then Real.pi else if p = p₁ then θ₁ else if p = p₂ then θ₂ else 0
    have hsum_split : ∀ (c : ℕ → ℂ),
        (∑ p : n.primeFactors, c p.1 * ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) *
          Complex.exp (Complex.I * θ₀ p.1)) =
        c p₁ * (A a : ℂ) * Complex.exp (Complex.I * θ₁) +
        c p₂ * (B a : ℂ) * Complex.exp (Complex.I * θ₂) +
        (∑ q ∈ R, c q * ((Real.log (q : ℝ) : ℂ) ^ (a : ℂ))) -
        c pm * ((Real.log (pm : ℝ) : ℂ) ^ (a : ℂ)) := fun c ↦ by
      rw [Finset.sum_coe_sort n.primeFactors (fun p ↦ c p * ((Real.log (p : ℝ) : ℂ) ^ (a : ℂ)) *
        Complex.exp (Complex.I * θ₀ p)), ← Finset.add_sum_erase _ _ hpm]
      change _ + ∑ q ∈ E, _ = _
      rw [← Finset.add_sum_erase E _ hp₁, ← Finset.add_sum_erase (E.erase p₁) _
        (Finset.mem_erase.mpr ⟨hp₁₂.symm, hp₂⟩)]
      have ht₁ : c p₁ * ((Real.log (p₁ : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ₀ p₁) =
          c p₁ * (A a : ℂ) * Complex.exp (Complex.I * θ₁) := by
        simp only [θ₀, hp₁_ne, ↓reduceIte]
        rw [← Complex.ofReal_cpow hp₁_pos.le a]
      have ht₂ : c p₂ * ((Real.log (p₂ : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ₀ p₂) =
          c p₂ * (B a : ℂ) * Complex.exp (Complex.I * θ₂) := by
        simp only [θ₀, hp₂_ne, hp₁₂.symm, ↓reduceIte]
        rw [← Complex.ofReal_cpow hp₂_pos.le a]
      have hR_t : (∑ q ∈ R, c q * ((Real.log (q : ℝ) : ℂ) ^ (a : ℂ)) *
          Complex.exp (Complex.I * θ₀ q)) = ∑ q ∈ R, c q * ((Real.log (q : ℝ) : ℂ) ^ (a : ℂ)) :=
        Finset.sum_congr rfl fun q hq ↦ by
          have hq₂ := (Finset.mem_erase.mp hq).1
          have hq₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq)).1
          have hqm := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase hq))).1
          simp [θ₀, hqm, hq₁, hq₂]
      have ht_pm : c pm * ((Real.log (pm : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ₀ pm) =
          -(c pm * ((Real.log (pm : ℝ) : ℂ) ^ (a : ℂ))) := by
        simp only [θ₀, ↓reduceIte]; rw [mul_comm Complex.I _, Complex.exp_pi_mul_I]; ring
      rw [ht₁, ht₂, hR_t, ht_pm]; ring
    have hdenom_zero : (∑ p : n.primeFactors,
        ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ₀ p.1)) = 0 := by
      have hs := hsum_split (fun _ ↦ 1); simp only [one_mul] at hs; rw [hs]
      have hSR : (∑ q ∈ R, ((Real.log (q : ℝ) : ℂ) ^ (a : ℂ))) = (S a : ℂ) := by
        dsimp [S]; rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun q hq ↦ (Complex.ofReal_cpow (log_prime_pos'''
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase hq))))).le a).symm
      rw [hSR, ← Complex.ofReal_cpow hpm_pos.le a]
      have hC_eq : (S a : ℂ) - ((Real.log (pm : ℝ) ^ a : ℝ) : ℂ) = -(C a : ℂ) := by
        dsimp [C]; push_cast; ring
      linear_combination htri0 + hC_eq
    have hnum_zero := himpl a ha_gt ha_lt.le (fun p ↦ θ₀ p.1) hdenom_zero
    have hdiff_zero : (∑ p : n.primeFactors,
        ((n.factorization p.1 : ℂ) - (n.factorization p₁ : ℂ)) *
        ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ₀ p.1)) = 0 := by
      have hs : (∑ p : n.primeFactors,
          ((n.factorization p.1 : ℂ) - (n.factorization p₁ : ℂ)) *
          ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ₀ p.1)) =
          (∑ p : n.primeFactors, (n.factorization p.1 : ℂ) *
            ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ₀ p.1)) -
          (n.factorization p₁ : ℂ) * (∑ p : n.primeFactors,
            ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ₀ p.1)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hs, hnum_zero, hdenom_zero, mul_zero, sub_zero]
    rw [hsum_split (fun q ↦ (n.factorization q : ℂ) - (n.factorization p₁ : ℂ)),
      sub_self, zero_mul, zero_mul, zero_add] at hdiff_zero
    have hre_R : (∑ q ∈ R, ((n.factorization q : ℂ) - (n.factorization p₁ : ℂ)) *
        ((Real.log (q : ℝ) : ℂ) ^ (a : ℂ))).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun q hq ↦ by
        have hq_real : ((n.factorization q : ℂ) - (n.factorization p₁ : ℂ)) *
            ((Real.log (q : ℝ) : ℂ) ^ (a : ℂ)) =
            ((((n.factorization q : ℝ) - (n.factorization p₁ : ℝ)) *
              (Real.log (q : ℝ) ^ a) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_cpow (log_prime_pos''' (Nat.prime_of_mem_primeFactors
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase hq))))).le a]
          push_cast; rfl
        rw [hq_real, Complex.ofReal_im]
    have hre_pm : (((n.factorization pm : ℂ) - (n.factorization p₁ : ℂ)) *
        ((Real.log (pm : ℝ) : ℂ) ^ (a : ℂ))).im = 0 := by
      have hpm_real : ((n.factorization pm : ℂ) - (n.factorization p₁ : ℂ)) *
          ((Real.log (pm : ℝ) : ℂ) ^ (a : ℂ)) =
          ((((n.factorization pm : ℝ) - (n.factorization p₁ : ℝ)) *
            (Real.log (pm : ℝ) ^ a) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cpow hpm_pos.le a]; push_cast; rfl
      rw [hpm_real, Complex.ofReal_im]
    have him := congrArg Complex.im hdiff_zero
    rw [Complex.sub_im, Complex.add_im, hre_R, hre_pm, add_zero, sub_zero, Complex.zero_im] at him
    have him_eq : ((n.factorization p₂ : ℝ) - (n.factorization p₁ : ℝ)) *
        B a * (Complex.exp (Complex.I * θ₂)).im = 0 := by
      have hre_coef : (((n.factorization p₂ : ℂ) - (n.factorization p₁ : ℂ)) * (B a : ℂ)) =
          ((((n.factorization p₂ : ℝ) - (n.factorization p₁ : ℝ)) * B a : ℝ) : ℂ) := by
        push_cast; ring
      rwa [hre_coef, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] at him
    have he12 : n.factorization p₁ = n.factorization p₂ := by
      have hdiff0 := ((mul_eq_zero.mp him_eq).resolve_right him_neg.ne)
        |> (mul_eq_zero.mp · |>.resolve_right (Real.rpow_pos_of_pos hp₂_pos a).ne')
      exact_mod_cast (sub_eq_zero.mp hdiff0).symm
    refine ⟨he12, fun hallE ↦ ?_⟩
    have hterm2 : ((n.factorization p₂ : ℂ) - (n.factorization p₁ : ℂ)) * (B a : ℂ) *
        Complex.exp (Complex.I * θ₂) = 0 := by simp [he12]
    have hR0 : ∑ q ∈ R, ((n.factorization q : ℂ) - (n.factorization p₁ : ℂ)) *
        ((Real.log (q : ℝ) : ℂ) ^ (a : ℂ)) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        simp [hallE q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))]
    rw [hterm2, hR0, add_zero, zero_sub, neg_eq_zero] at hdiff_zero
    have hpm_ne : ((Real.log (pm : ℝ) : ℂ) ^ (a : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_cpow hpm_pos.le a]
      exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpm_pos a).ne'
    have hcast : (n.factorization pm : ℝ) = (n.factorization p₁ : ℝ) := by
      simpa using sub_eq_zero.mp
        (congrArg Complex.re ((mul_eq_zero.mp hdiff_zero).resolve_right hpm_ne))
    exact_mod_cast hcast
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (two_le_erase_card' hn))
  obtain ⟨p₂, hp₂, hp₂₁⟩ := Finset.exists_mem_ne (two_le_erase_card' hn) p₁
  have hallE : ∀ q ∈ E, n.factorization q = n.factorization p₁ := fun q hq ↦
    if hqp : q = p₁ then hqp ▸ rfl else (hpair_step p₁ hp₁ q hq (Ne.symm hqp)).1.symm
  have hpm_eq : n.factorization pm = n.factorization p₁ :=
    (hpair_step p₁ hp₁ p₂ hp₂ hp₂₁.symm).2 hallE
  have hall : ∀ q ∈ n.primeFactors, n.factorization q = n.factorization p₁ := fun q hq ↦
    if hqm : q = pm then hqm ▸ hpm_eq else hallE q (Finset.mem_erase.mpr ⟨hqm, hq⟩)
  obtain ⟨p, hp, q, hq, hpq⟩ := hnot
  exact hpq ((hall p hp).trans (hall q hq).symm)

/-- Conditional on `Complex.SchanuelConjecture`, `natWam n` has poles arbitrarily close to
$\Re(s) = a_{\mathrm{crit}}(n)$ whenever `3 ≤ n.primeFactors.card` and `n` is not a perfect power
of a squarefree number. -/
theorem exists_pole_near_aCrit_of_schanuel (hSc : Complex.SchanuelConjecture) {n : ℕ}
    (hn : 3 ≤ n.primeFactors.card)
    (hnot : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, n.factorization p ≠ n.factorization q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℂ, aCrit n - ε < s.re ∧ s.re ≤ aCrit n ∧
      natWamDenom n s = 0 ∧ natWamNum n s ≠ 0 :=
  exists_pole_near_aCrit hn hnot (linearIndependent_log_log_of_schanuelConjecture hSc n) hε

end Papers.arxiv_2510_06993

end
