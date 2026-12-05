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
public import PaperLib.NumberTheory.Transcendental.ElementaryValues
public import PaperLib.Analysis.DirichletGroup.Ergodic

import PaperLib.NumberTheory.Transcendental.GelfondSchneider
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Critical Abscissa, Equidistribution, and Kronecker Phase Approximation

This module formalizes the first half of Section 4.3 (`4_Numerical.tex`, lines 78–146) of
Viktor Mirjanić, Daattavya Aggarwal, and Challenger Mishra, *A remark on weighted average
multiplicities in prime factorisation* (`arXiv:2510.06993`):

1. **Critical abscissa `aCrit n` and zero-free region**: unique existence and positivity of
   $a_{\mathrm{crit}}(n) > 0$ satisfying
   $\sum_{p \mid n, p < p_m} (\log p)^{a_{\mathrm{crit}}} = (\log p_m)^{a_{\mathrm{crit}}}$
   when $3 \le \omega(n)$, together with the zero-free half-plane $\Re(s) > a_{\mathrm{crit}}$.
2. **Equidistribution and prime-logarithm independence**: Kronecker density of fractional parts
   $(\{\alpha_i k\})_{i \in \iota}$ in the unit hypercube `[0, 1]^ι` when $\{1\} \cup \{\alpha_i\}$
   is $\mathbb{Q}$-linearly independent, and elementary $\mathbb{Q}$-linear independence of
   $\log p$ and $\log q$ for distinct primes $p \ne q$.
3. **Kronecker phase approximations**: unconditional approximation of $(b_t \log p \bmod 2\pi)$
   using `1, log p_1, ..., log p_m` (`kronecker_prime_log_nat_approx`), and repaired phase
   approximations for $\log\log p_k$ under $\mathbb{Q}$-linear independence of
   $\{\log\log p\}_{p \mid n}$ (`exists_large_kronecker_log_log`,
   `exists_large_natWamDenom_approx`, `exists_large_natWamNum_approx`).

## Main declarations

* `Papers.arxiv_2510_06993.existsUnique_aCrit`, `Papers.arxiv_2510_06993.aCrit`,
  `Papers.arxiv_2510_06993.aCrit_pos`, `Papers.arxiv_2510_06993.aCrit_spec`,
  `Papers.arxiv_2510_06993.aCrit_unique`: existence, positivity, and uniqueness of
  $a_{\mathrm{crit}}(n)$.
* `Papers.arxiv_2510_06993.natWamDenom_ne_zero_of_aCrit_lt`: zero-free half-plane
  $\Re(s) > a_{\mathrm{crit}}(n)$.
* `Papers.arxiv_2510_06993.dense_fract_nat_of_linearIndependent`,
  `Papers.arxiv_2510_06993.denseRange_fract_nat_of_linearIndependent`: Equidistribution lemma
  for fractional parts on the unit hypercube.
* `Papers.arxiv_2510_06993.linearIndependent_rat_log_pair_of_primes`: $\mathbb{Q}$-linear
  independence of $\log p$ and $\log q$ for distinct primes $p \ne q$.
* `Papers.arxiv_2510_06993.kronecker_prime_log_nat_approx`,
  `Papers.arxiv_2510_06993.exists_large_kronecker_log_log`,
  `Papers.arxiv_2510_06993.exists_large_natWamDenom_approx`,
  `Papers.arxiv_2510_06993.exists_large_natWamNum_approx`: Kronecker phase approximations.

## Source correspondence

* `4_Numerical.tex` lines 78–105: `existsUnique_aCrit`, `aCrit`,
  `natWamDenom_ne_zero_of_aCrit_lt`.
* `4_Numerical.tex` lines 109–117: `dense_fract_nat_of_linearIndependent`,
  `denseRange_fract_nat_of_linearIndependent`.
* `4_Numerical.tex` lines 119–124: `linearIndependent_rat_log_pair_of_primes`.
* `4_Numerical.tex` lines 127–142: `kronecker_prime_log_nat_approx`.
* `4_Numerical.tex` lines 144–146 (repaired): `exists_large_kronecker_log_log`,
  `exists_large_natWamDenom_approx`, `exists_large_natWamNum_approx`,
  `tendsto_natWamDenom_of_linearIndependent_log_log`.
-/

public section

noncomputable section

open Complex Filter Finset Metric Topology

namespace Papers.arxiv_2510_06993

/-! ### Shared Private Utilities -/

private lemma clear_rat_denominators {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ (D : ℕ) (m : ι → ℤ), 0 < D ∧ ∀ i, (m i : ℚ) = (D : ℚ) * q i := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let D : ℕ := ∏ i : ι, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  refine ⟨D, fun i ↦ (q i).num * ((D / (q i).den : ℕ) : ℤ), hD_pos, fun i ↦ ?_⟩
  have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i)
  have hD_eq : ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hden : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
  calc (((q i).num * ((D / (q i).den : ℕ) : ℤ) : ℤ) : ℚ)
      = ((q i).num : ℚ) * ((D / (q i).den : ℕ) : ℚ) := by push_cast; rfl
    _ = (D : ℚ) * (((q i).num : ℚ) / ((q i).den : ℚ)) := by
        field_simp [hden]; linear_combination ((q i).num : ℚ) * hD_eq
    _ = (D : ℚ) * q i := by rw [(q i).num_div_den]

private lemma linearIndependent_rat_const_mul {ι : Type*} {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℚ (fun i ↦ c * s i) := by
  let f : ℝ →ₗ[ℚ] ℝ :=
    { toFun := (c * ·)
      map_add' := mul_add c
      map_smul' := fun q x ↦ by simp [Rat.smul_def]; ring }
  exact hs.map' f (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc))

private lemma log_prime_pos' {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private lemma two_le_of_three_le_primeFactors' {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    2 ≤ n := by
  rcases n with _ | _ | n <;> simp at hn ⊢

private lemma log_prime_lt_maxPrime {n p : ℕ}
    (hp : p ∈ n.primeFactors.erase (maxPrimeFactor n)) :
    Real.log (p : ℝ) < Real.log (maxPrimeFactor n : ℝ) := by
  have hmem := Finset.mem_of_mem_erase hp
  exact Real.log_lt_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hmem).pos)
    (Nat.cast_lt.mpr (lt_of_le_of_ne (le_maxPrimeFactor_of_mem_primeFactors hmem)
      (Finset.mem_erase.mp hp).1))

private lemma two_le_erase_card {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    2 ≤ (n.primeFactors.erase (maxPrimeFactor n)).card := by
  rw [Finset.card_erase_of_mem
    (maxPrimeFactor_mem_primeFactors (two_le_of_three_le_primeFactors' hn))]
  omega

private lemma cpow_log_prime_eq {p : ℕ} (hp : p.Prime) (a b : ℝ) :
    ((Real.log (p : ℝ) : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ))) =
      ((Real.log (p : ℝ) ^ a : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((b * Real.log (Real.log (p : ℝ)) : ℝ) : ℂ)) := by
  have hpos : 0 < Real.log (p : ℝ) := log_prime_pos' hp
  have hcne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [Complex.cpow_def_of_ne_zero hcne, Real.rpow_def_of_pos hpos, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.ofReal_log hpos.le]
  congr 1; push_cast; ring

/-! ### 1. Critical Abscissa `aCrit` and Zero-Free Region -/

private def critRatio (n : ℕ) (a : ℝ) : ℝ :=
  ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
    (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ a

private lemma critRatio_zero {n : ℕ} (hn : 3 ≤ n.primeFactors.card) : 2 ≤ critRatio n 0 := by
  dsimp [critRatio]
  simp only [Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast two_le_erase_card hn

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

private lemma critRatio_continuous {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    Continuous (critRatio n) := by
  have hpm_pos := log_prime_pos' (maxPrimeFactor_prime (two_le_of_three_le_primeFactors' hn))
  unfold critRatio
  refine finset_sum_continuous _ _ fun p hp ↦ Continuous.rpow continuous_const continuous_id
    fun _ ↦ Or.inl (div_pos (log_prime_pos' (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase hp))) hpm_pos).ne'

private lemma critRatio_strictAnti {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    StrictAnti (critRatio n) := by
  intro a b hab
  have hpm_pos := log_prime_pos' (maxPrimeFactor_prime (two_le_of_three_le_primeFactors' hn))
  refine Finset.sum_lt_sum_of_nonempty
    (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (two_le_erase_card hn)))
    fun p hp ↦ Real.rpow_lt_rpow_of_exponent_gt ?_ ?_ hab
  · exact div_pos (log_prime_pos' (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)))
      hpm_pos
  · exact (div_lt_one hpm_pos).mpr (log_prime_lt_maxPrime hp)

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

private lemma critRatio_tendsto_atTop {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    Tendsto (critRatio n) atTop (𝓝 0) := by
  have hpm_pos := log_prime_pos' (maxPrimeFactor_prime (two_le_of_three_le_primeFactors' hn))
  have h0 : (0 : ℝ) = ∑ _p ∈ n.primeFactors.erase (maxPrimeFactor n), (0 : ℝ) := by simp
  rw [h0]
  refine finset_sum_tendsto _ fun p hp ↦ ?_
  have hr_pos := div_pos
    (log_prime_pos' (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))) hpm_pos
  exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith) ((div_lt_one hpm_pos).mpr
    (log_prime_lt_maxPrime hp))

private lemma critRatio_eq_div {n : ℕ} (hn : 3 ≤ n.primeFactors.card) (a : ℝ) :
    critRatio n a = (∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a) /
      (Real.log (maxPrimeFactor n : ℝ)) ^ a := by
  have hpm_pos := log_prime_pos' (maxPrimeFactor_prime (two_le_of_three_le_primeFactors' hn))
  rw [critRatio, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ Real.div_rpow
    (log_prime_pos' (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))).le hpm_pos.le a

private lemma critRatio_eq_one_iff {n : ℕ} (hn : 3 ≤ n.primeFactors.card) (a : ℝ) :
    critRatio n a = 1 ↔
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a =
        (Real.log (maxPrimeFactor n : ℝ)) ^ a := by
  have hpm_pos := log_prime_pos' (maxPrimeFactor_prime (two_le_of_three_le_primeFactors' hn))
  rw [critRatio_eq_div hn a, div_eq_one_iff_eq (Real.rpow_pos_of_pos hpm_pos a).ne']

/-- For `n : ℕ` with at least three distinct prime factors, there exists a unique real number
`a > 0` satisfying $\sum_{p \mid n, p < p_m} (\log p)^a = (\log p_m)^a$. -/
theorem existsUnique_aCrit {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    ∃! a : ℝ, 0 < a ∧
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a =
        (Real.log (maxPrimeFactor n : ℝ)) ^ a := by
  obtain ⟨A, hA⟩ := ((critRatio_tendsto_atTop hn).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  have hA0 : critRatio n (max A 1) < 1 / 2 := hA (max A 1) (le_max_left A 1)
  have h1_mem : (1 : ℝ) ∈ Set.Icc (critRatio n (max A 1)) (critRatio n 0) :=
    ⟨by linarith, by linarith [critRatio_zero hn]⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' (le_trans zero_le_one (le_max_right A 1))
    (critRatio_continuous hn).continuousOn h1_mem
  have ha_pos : 0 < a := lt_of_le_of_ne ha_mem.1 fun h0 ↦ by
    rw [← h0] at ha_eq; linarith [critRatio_zero hn]
  refine ⟨a, ⟨ha_pos, (critRatio_eq_one_iff hn a).mp ha_eq⟩, fun b ⟨_, hb⟩ ↦ ?_⟩
  exact (critRatio_strictAnti hn).injective (((critRatio_eq_one_iff hn b).mpr hb).trans ha_eq.symm)

/-- The critical abscissa $a_{\mathrm{crit}}(n)$ for `n : ℕ` with `3 ≤ n.primeFactors.card`,
characterized by $\sum_{p \mid n, p < p_m} (\log p)^{a_{\mathrm{crit}}} =
(\log p_m)^{a_{\mathrm{crit}}}$ (defaulting to `0` when `n.primeFactors.card < 3`). -/
def aCrit (n : ℕ) : ℝ :=
  if h : 3 ≤ n.primeFactors.card then Classical.choose (existsUnique_aCrit h).exists else 0

theorem aCrit_def {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    aCrit n = Classical.choose (existsUnique_aCrit hn).exists := by
  unfold aCrit; split_ifs; rfl

/-- Positivity of $a_{\mathrm{crit}}(n)$ when `3 ≤ n.primeFactors.card`. -/
theorem aCrit_pos {n : ℕ} (hn : 3 ≤ n.primeFactors.card) : 0 < aCrit n :=
  aCrit_def hn ▸ (Classical.choose_spec (existsUnique_aCrit hn).exists).1

/-- Defining equation $\sum_{p \mid n, p < p_m} (\log p)^{a_{\mathrm{crit}}} =
(\log p_m)^{a_{\mathrm{crit}}}$ for $a_{\mathrm{crit}}(n)$. -/
theorem aCrit_spec {n : ℕ} (hn : 3 ≤ n.primeFactors.card) :
    ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ (aCrit n) =
      (Real.log (maxPrimeFactor n : ℝ)) ^ (aCrit n) :=
  aCrit_def hn ▸ (Classical.choose_spec (existsUnique_aCrit hn).exists).2

/-- Uniqueness of $a_{\mathrm{crit}}(n)$ among real exponents satisfying the defining balance
equation. -/
theorem aCrit_unique {n : ℕ} (hn : 3 ≤ n.primeFactors.card) {a : ℝ}
    (ha : ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a =
      (Real.log (maxPrimeFactor n : ℝ)) ^ a) : a = aCrit n :=
  (critRatio_strictAnti hn).injective
    (((critRatio_eq_one_iff hn a).mpr ha).trans
      ((critRatio_eq_one_iff hn (aCrit n)).mpr (aCrit_spec hn)).symm)

/-- Strict inequality $\sum_{p \mid n, p < p_m} (\log p)^a < (\log p_m)^a$ for
$a > a_{\mathrm{crit}}(n)$. -/
theorem sum_erase_rpow_lt_maxPrime_rpow_of_aCrit_lt {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    {a : ℝ} (ha : aCrit n < a) :
    ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a <
      (Real.log (maxPrimeFactor n : ℝ)) ^ a := by
  have hpm_pos := log_prime_pos' (maxPrimeFactor_prime (two_le_of_three_le_primeFactors' hn))
  have hlt : critRatio n a < 1 :=
    (critRatio_strictAnti hn ha).trans_eq ((critRatio_eq_one_iff hn (aCrit n)).mpr (aCrit_spec hn))
  rwa [critRatio_eq_div hn a, div_lt_one (Real.rpow_pos_of_pos hpm_pos a)] at hlt

/-- Strict inequality $(\log p_m)^a < \sum_{p \mid n, p < p_m} (\log p)^a$ for
$a < a_{\mathrm{crit}}(n)$. -/
theorem maxPrime_rpow_lt_sum_erase_rpow_of_lt_aCrit {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    {a : ℝ} (ha : a < aCrit n) :
    (Real.log (maxPrimeFactor n : ℝ)) ^ a <
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ a := by
  have hpm_pos := log_prime_pos' (maxPrimeFactor_prime (two_le_of_three_le_primeFactors' hn))
  have hgt : 1 < critRatio n a :=
    ((critRatio_eq_one_iff hn (aCrit n)).mpr (aCrit_spec hn)).symm.trans_lt
      (critRatio_strictAnti hn ha)
  rwa [critRatio_eq_div hn a, one_lt_div (Real.rpow_pos_of_pos hpm_pos a)] at hgt

/-- **Zero-free half-plane (`4_Numerical.tex:103-105`)**: for `3 ≤ n.primeFactors.card` and
`aCrit n < s.re`, `natWamDenom n s ≠ 0`. -/
theorem natWamDenom_ne_zero_of_aCrit_lt {n : ℕ} (hn : 3 ≤ n.primeFactors.card) {s : ℂ}
    (hs : aCrit n < s.re) : natWamDenom n s ≠ 0 := by
  have h2 := two_le_of_three_le_primeFactors' hn
  have hpm_pos := log_prime_pos' (maxPrimeFactor_prime h2)
  intro h0
  rw [natWamDenom_def, ← Finset.add_sum_erase _ _ (maxPrimeFactor_mem_primeFactors h2)] at h0
  have heq := eq_neg_of_add_eq_zero_left h0
  have hnorm : (Real.log (maxPrimeFactor n : ℝ)) ^ s.re ≤
      ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ s.re := by
    calc (Real.log (maxPrimeFactor n : ℝ)) ^ s.re
        = ‖((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)‖ :=
            (Complex.norm_cpow_eq_rpow_re_of_pos hpm_pos s).symm
      _ = ‖∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), ((Real.log (p : ℝ) : ℂ) ^ s)‖ := by
            rw [heq, norm_neg]
      _ ≤ ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), ‖((Real.log (p : ℝ) : ℂ) ^ s)‖ :=
            norm_sum_le _ _
      _ = ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n), (Real.log (p : ℝ)) ^ s.re :=
            Finset.sum_congr rfl fun p hp ↦ Complex.norm_cpow_eq_rpow_re_of_pos
              (log_prime_pos' (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))) s
  exact absurd hnorm (not_le_of_gt (sum_erase_rpow_lt_maxPrime_rpow_of_aCrit_lt hn hs))

/-- Every zero `s` of `natWamDenom n` satisfies `s.re ≤ aCrit n` when
`3 ≤ n.primeFactors.card`. -/
theorem re_le_aCrit_of_natWamDenom_eq_zero {n : ℕ} (hn : 3 ≤ n.primeFactors.card) {s : ℂ}
    (hs : natWamDenom n s = 0) : s.re ≤ aCrit n :=
  not_lt.mp fun hlt ↦ natWamDenom_ne_zero_of_aCrit_lt hn hlt hs

/-! ### 2. Equidistribution and Kronecker Phase Approximations -/

private lemma norm_cexp_ofReal_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hid : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        2 * (1 - Real.cos t) := by
      have := Real.sin_sq_add_cos_sq t; nlinarith
    rw [hid, sq_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  exact le_of_sq_le_sq hsq (abs_nonneg t)

private lemma norm_cexp_I_mul_sub_cexp_I_mul_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have heq : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [heq, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_cexp_ofReal_mul_I_sub_one_le (x - y)

private lemma sq_le_norm_cexp_ofReal_mul_I_sub_one {r : ℝ} (hr : |r| ≤ Real.pi) :
    2 / Real.pi ^ 2 * r ^ 2 ≤ ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ := by
  have hre : (1 - Complex.exp ((r : ℂ) * Complex.I)).re = 1 - Real.cos r := by
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  calc 2 / Real.pi ^ 2 * r ^ 2 ≤ 1 - Real.cos r := by linarith [Real.cos_le_one_sub_mul_cos_sq hr]
    _ = (1 - Complex.exp ((r : ℂ) * Complex.I)).re := hre.symm
    _ ≤ ‖1 - Complex.exp ((r : ℂ) * Complex.I)‖ := Complex.re_le_norm _
    _ = ‖Complex.exp ((r : ℂ) * Complex.I) - 1‖ := norm_sub_rev _ _

private lemma kroneckerTorusMap_sub {ι : Type*} (s : ι → ℝ) (u v : ℝ) :
    DirichletGroup.kroneckerTorusMap s (u - v) =
      DirichletGroup.kroneckerTorusMap s u * (DirichletGroup.kroneckerTorusMap s v)⁻¹ := by
  ext j
  simp only [Pi.mul_apply, Pi.inv_apply, DirichletGroup.kroneckerTorusMap_apply, Circle.coe_mul,
    Circle.coe_inv, Circle.coe_exp]
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma exists_large_kronecker {ι : Type*} [Finite ι] {s : ι → ℝ}
    (hs : LinearIndependent ℚ s) (y : ι → Circle) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ b : ℝ, B ≤ b ∧ ∀ i : ι,
      ‖((DirichletGroup.kroneckerTorusMap s b i : Circle) : ℂ) - (y i : ℂ)‖ < ε := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let U : Set (ι → Circle) := ⋂ i : ι, {x | ‖(x i : ℂ) - (y i : ℂ)‖ < ε / 2}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).norm
      continuous_const
  have hyU : U.Nonempty := ⟨y, Set.mem_iInter.mpr fun i ↦ by simpa using half_pos hε⟩
  have hdir := DirichletGroup.isDirichletMap_kroneckerTorusMap hs
  obtain ⟨t₀, ht₀⟩ := hdir.denseRange_map.exists_mem_open hU_open hyU
  rw [Set.mem_iInter] at ht₀
  set R : ℝ := max 1 (B - t₀)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let f : ℕ → (ι → Circle) := fun k ↦ DirichletGroup.kroneckerTorusMap s ((k : ℝ) * R)
  obtain ⟨_, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq f
  have hdiff_lim : Tendsto (fun m ↦ f (φ (m + 1)) * (f (φ m))⁻¹) atTop (𝓝 1) := by
    simpa [mul_inv_cancel] using (hφ_lim.comp (tendsto_add_atTop_nat 1)).mul hφ_lim.inv
  have hcoord : ∀ i : ι, Tendsto (fun m ↦
      ‖((DirichletGroup.kroneckerTorusMap s (((φ (m + 1) - φ m : ℕ) : ℝ) * R) i : Circle) : ℂ) -
        1‖) atTop (𝓝 0) := fun i ↦ by
    have h1 := (tendsto_pi_nhds.mp hdiff_lim) i
    have hci : Tendsto (fun m ↦ ((f (φ (m + 1)) i * (f (φ m) i)⁻¹ : Circle) : ℂ)) atTop (𝓝 1) :=
      continuous_subtype_val.continuousAt.tendsto.comp h1
    have hsub := (hci.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    simp only [sub_self, norm_zero] at hsub
    refine hsub.congr fun m ↦ ?_
    have hcast : (((φ (m + 1) - φ m : ℕ) : ℝ) * R) = (φ (m + 1) : ℝ) * R - (φ m : ℝ) * R := by
      rw [Nat.cast_sub (hφ_mono (Nat.lt_succ_self m)).le, sub_mul]
    rw [hcast, kroneckerTorusMap_sub]; rfl
  obtain ⟨m, hm⟩ := (Filter.eventually_all.mpr fun i ↦
    (hcoord i).eventually (eventually_lt_nhds (half_pos hε))).exists
  set d : ℝ := ((φ (m + 1) - φ m : ℕ) : ℝ) * R
  have hd_ge : R ≤ d := by
    have h1 : (1 : ℝ) ≤ ((φ (m + 1) - φ m : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (hφ_mono (Nat.lt_succ_self m))
    simpa [d] using mul_le_mul_of_nonneg_right h1 hR_pos.le
  refine ⟨t₀ + d, by linarith [le_max_right 1 (B - t₀)], fun i ↦ ?_⟩
  have hmul : ((DirichletGroup.kroneckerTorusMap s (t₀ + d) i : Circle) : ℂ) =
      ((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) *
        ((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) := by
    rw [DirichletGroup.kroneckerTorusMap_add]; rfl
  rw [hmul]
  calc ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) *
          ((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) - (y i : ℂ)‖
      = ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) *
          (((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) - 1) +
          (((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) - (y i : ℂ))‖ := by
          congr 1; ring
    _ ≤ ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ)‖ *
          ‖((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) - 1‖ +
          ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) - (y i : ℂ)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
    _ = 1 * ‖((DirichletGroup.kroneckerTorusMap s d i : Circle) : ℂ) - 1‖ +
          ‖((DirichletGroup.kroneckerTorusMap s t₀ i : Circle) : ℂ) - (y i : ℂ)‖ := by
          rw [Circle.norm_coe]
    _ < 1 * (ε / 2) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left (hm i) zero_lt_one) (ht₀ i)
    _ = ε := by ring

private lemma dist_fract_lt_of_norm_cexp_lt {r y δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hy : y ∈ Set.Icc δ (1 - δ))
    (hnorm : ‖Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ))‖ < 8 * δ ^ 2) :
    |Int.fract r - y| < δ := by
  let d : ℝ := Int.fract r - y
  let m : ℤ := round d
  let z : ℝ := d - (m : ℝ)
  have hd_lt1 : d < 1 - δ := by linarith [Int.fract_lt_one r, hy.1]
  have hd_ge_neg1 : -(1 - δ) ≤ d := by linarith [Int.fract_nonneg r, hy.2]
  have hz_half : |z| ≤ 1 / 2 := abs_sub_round d
  have hz_norm : ‖Complex.exp (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) - 1‖ < 8 * δ ^ 2 := by
    have hmul : Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) *
          (Complex.exp (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      have hexp1 : Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) +
          ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ)) := by
        have hid : Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) +
            ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I =
            Complex.I * ((2 * Real.pi * r : ℝ) : ℂ) +
              ((-(⌊r⌋ + m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hreal : (2 * Real.pi * y : ℝ) + 2 * Real.pi * z =
              2 * Real.pi * r + ((-(⌊r⌋ + m) : ℤ) : ℝ) * (2 * Real.pi) := by
            have h1 : r - y = d + (⌊r⌋ : ℤ) := by dsimp [d]; linarith [Int.fract_add_floor r]
            have h2 : z = d - (m : ℝ) := rfl
            rw [Int.cast_neg, Int.cast_add]; linear_combination 2 * Real.pi * (h2 - h1)
          have hc := congrArg (fun u : ℝ ↦ Complex.I * (u : ℂ)) hreal
          simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
            Complex.ofReal_ofNat] at hc ⊢
          linear_combination hc
        rw [hid, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp1]
    rw [hmul, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul] at hnorm
    exact hnorm
  have hz_pi : |2 * Real.pi * z| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos, hz_half]
  have hz_sq : 8 * z ^ 2 < 8 * δ ^ 2 := by
    have h1 := sq_le_norm_cexp_ofReal_mul_I_sub_one hz_pi
    have h2 : 2 / Real.pi ^ 2 * (2 * Real.pi * z) ^ 2 = 8 * z ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hz_abs : |z| < δ := abs_lt.mpr (abs_lt_of_sq_lt_sq' (by nlinarith) hδ0.le)
  have hm_bounds : -1 ≤ m ∧ m ≤ 1 := by
    have hlow : (-2 : ℝ) < (m : ℝ) := by
      have := (abs_lt.mp hz_abs).2; linarith [abs_le.mp hz_half]
    have hup : (m : ℝ) < 2 := by
      have := (abs_lt.mp hz_abs).1; linarith [abs_le.mp hz_half]
    have hm1 : (-2 : ℤ) < m := by exact_mod_cast hlow
    have hm2 : m < 2 := by exact_mod_cast hup
    omega
  have hm0 : m = 0 := by
    by_contra hm_ne
    rcases (by omega : m = -1 ∨ m = 1) with hm_eq | hm_eq
    · have : z = d + 1 := by dsimp [z]; rw [hm_eq]; push_cast; ring
      have : δ ≤ z := by linarith
      linarith [(abs_lt.mp hz_abs).2]
    · have : z = d - 1 := by dsimp [z]; rw [hm_eq]; push_cast; ring
      have : z < -δ := by linarith
      linarith [(abs_lt.mp hz_abs).1]
  simpa [z, hm0] using hz_abs

/-- **Equidistribution lemma (`4_Numerical.tex:109-117`)**: if $\{1\} \cup \{\alpha_i\}$
is $\mathbb{Q}$-linearly independent (on a finite index type `ι`), then the fractional parts
`(fun i ↦ Int.fract (α i * (k : ℝ)))` for `k : ℕ` (`N ≤ k`) come arbitrarily close in `ℓ∞`
norm to any point in the unit hypercube `[0, 1]^ι`. -/
theorem dense_fract_nat_of_linearIndependent {ι : Type*} [Finite ι] {α : ι → ℝ}
    (hlin : LinearIndependent ℚ (Option.elim · (1 : ℝ) α)) (N : ℕ) :
    ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ {ε : ℝ}, 0 < ε →
      ∃ k : ℕ, N ≤ k ∧ ∀ i, |Int.fract (α i * (k : ℝ)) - x i| < ε := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro x hx ε hε
  let δ₀ : ℝ := min (ε / 4) (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_right _ _
  let y : ι → ℝ := fun i ↦ min (max (x i) δ₀) (1 - δ₀)
  have hy_mem : ∀ i, y i ∈ Set.Icc δ₀ (1 - δ₀) := fun i ↦
    ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have hy_close : ∀ i, |y i - x i| ≤ δ₀ := fun i ↦ by
    have hxi := hx i
    dsimp [y]
    rcases le_total (x i) δ₀ with h1 | h1
    · rw [max_eq_right h1, min_eq_left (by linarith)]
      rw [abs_of_nonneg (by linarith)]; linarith [hxi.1]
    · rw [max_eq_left h1]
      rcases le_total (x i) (1 - δ₀) with h2 | h2
      · rw [min_eq_left h2, sub_self, abs_zero]; exact hδ₀_pos.le
      · rw [min_eq_right h2, abs_of_nonpos (by linarith)]; linarith [hxi.2]
  let s : Option ι → ℝ :=
    fun j ↦ Option.elim j (2 * Real.pi) (fun i ↦ -(2 * Real.pi * α i))
  have hs_lin : LinearIndependent ℚ s := by
    let u₀ : Option ι → ℚˣ := fun j ↦ Option.elim j (1 : ℚˣ) (fun _ ↦ (-1 : ℚˣ))
    have h1 := hlin.units_smul u₀
    have h2 := linearIndependent_rat_const_mul h1 (c := 2 * Real.pi) (by positivity)
    have hs_eq : (fun j : Option ι ↦ 2 * Real.pi * (u₀ j • Option.elim j (1 : ℝ) α)) = s :=
      funext fun j ↦ by cases j <;> simp [u₀, s, Units.smul_def]
    exact hs_eq ▸ h2
  let M : ℝ := 1 + 2 * Real.pi * ((∑ i : ι, |α i|) + 1)
  have hM_pos : 0 < M := by positivity
  let η : ℝ := min (4 * δ₀ ^ 2) (8 * (min (δ₀ ^ 2 / M) (1 / (2 * M))) ^ 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let yC : Option ι → Circle :=
    fun j ↦ Option.elim j 1 (fun i ↦ Circle.exp (2 * Real.pi * y i))
  obtain ⟨u, hu_ge, hu⟩ := exists_large_kronecker hs_lin yC hη_pos ((N : ℝ) + 1)
  let kℤ : ℤ := round u
  have hk_diff : |u - (kℤ : ℝ)| ≤ 1 / 2 := abs_sub_round u
  have hk_ge : (N : ℤ) ≤ kℤ := by
    have hk_lt : (N : ℤ) < kℤ + 1 := by
      exact_mod_cast (by linarith [(abs_le.mp hk_diff).2] : (N : ℝ) < (kℤ : ℝ) + 1)
    omega
  have hk_nonneg : 0 ≤ kℤ := le_trans (Int.natCast_nonneg N) hk_ge
  let k : ℕ := kℤ.toNat
  have hk_eq : (k : ℝ) = (kℤ : ℝ) := by
    change ((kℤ.toNat : ℤ) : ℝ) = (kℤ : ℝ); rw [Int.toNat_of_nonneg hk_nonneg]
  refine ⟨k, Int.ofNat_le.mp (by dsimp [k]; rwa [Int.toNat_of_nonneg hk_nonneg]), fun i ↦ ?_⟩
  have hnone := hu none
  have hnone_eq : ((DirichletGroup.kroneckerTorusMap s u none : Circle) : ℂ) =
      Complex.exp (((-2 * Real.pi * (u - (kℤ : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [DirichletGroup.kroneckerTorusMap_apply, Circle.coe_exp]
    have hmul : (-s none * u : ℝ) =
        (-2 * Real.pi * (u - (kℤ : ℝ))) + ((-kℤ : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [s, Option.elim_none, Int.cast_neg]; ring
    rw [hmul]; push_cast; rw [add_mul, Complex.exp_add]
    have h1 : Complex.exp ((-(kℤ : ℂ)) * (2 * Real.pi : ℂ) * Complex.I) = 1 := by
      simpa [mul_assoc, Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-kℤ)
    rw [h1, mul_one]
  rw [hnone_eq] at hnone
  change _ < η at hnone
  simp only [yC, Option.elim_none, Circle.coe_one] at hnone
  have hr_le : |-2 * Real.pi * (u - (kℤ : ℝ))| ≤ Real.pi := by
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos, hk_diff]
  have hsq_bound : 8 * (u - (kℤ : ℝ)) ^ 2 < η := by
    have h1 := sq_le_norm_cexp_ofReal_mul_I_sub_one hr_le
    have h2 : 2 / Real.pi ^ 2 * (-2 * Real.pi * (u - (kℤ : ℝ))) ^ 2 = 8 * (u - (kℤ : ℝ)) ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  have hsq8 : 8 * (u - (kℤ : ℝ)) ^ 2 < 8 * (min (δ₀ ^ 2 / M) (1 / (2 * M))) ^ 2 :=
    lt_of_lt_of_le hsq_bound (min_le_right _ _)
  have hdiff_lt : |u - (k : ℝ)| < δ₀ ^ 2 / M := by
    rw [hk_eq]
    have hsq : (u - (kℤ : ℝ)) ^ 2 < (min (δ₀ ^ 2 / M) (1 / (2 * M))) ^ 2 := by linarith
    exact (abs_lt.mpr (abs_lt_of_sq_lt_sq' (by simpa [sq_abs] using hsq)
      (le_min (by positivity) (by positivity)))).trans_le (min_le_left _ _)
  have ha_le : |α i| ≤ ∑ j : ι, |α j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (α j)) (Finset.mem_univ i)
  have hcoef_lt : 2 * Real.pi * |α i| < M := by
    calc 2 * Real.pi * |α i| ≤ 2 * Real.pi * (∑ j : ι, |α j|) :=
          mul_le_mul_of_nonneg_left ha_le (by positivity)
      _ < M := by dsimp [M]; linarith [Real.pi_pos]
  have hphase1 : ‖Complex.exp (Complex.I * ((2 * Real.pi * (α i * (k : ℝ)) : ℝ) : ℂ)) -
      ((DirichletGroup.kroneckerTorusMap s u (some i) : Circle) : ℂ)‖ < 4 * δ₀ ^ 2 := by
    rw [DirichletGroup.kroneckerTorusMap_apply, Circle.coe_exp]
    have hcoe : (Complex.exp ((-s (some i) * u : ℝ) * Complex.I) : ℂ) =
        Complex.exp (Complex.I * ((2 * Real.pi * (α i * u) : ℝ) : ℂ)) := by
      congr 1; simp only [s, Option.elim_some]; push_cast; ring
    rw [hcoe]
    have hle := norm_cexp_I_mul_sub_cexp_I_mul_le
      (2 * Real.pi * (α i * (k : ℝ))) (2 * Real.pi * (α i * u))
    have habs : |2 * Real.pi * (α i * (k : ℝ)) - 2 * Real.pi * (α i * u)| =
        (2 * Real.pi * |α i|) * |u - (k : ℝ)| := by
      rw [show 2 * Real.pi * (α i * (k : ℝ)) - 2 * Real.pi * (α i * u) =
        (-(2 * Real.pi)) * α i * (u - (k : ℝ)) by ring, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hmul_lt : M * |u - (k : ℝ)| < δ₀ ^ 2 := by
      have := mul_lt_mul_of_pos_left hdiff_lt hM_pos
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
    calc _ ≤ (2 * Real.pi * |α i|) * |u - (k : ℝ)| := hle.trans_eq habs
      _ ≤ M * |u - (k : ℝ)| := mul_le_mul_of_nonneg_right hcoef_lt.le (abs_nonneg _)
      _ < δ₀ ^ 2 := hmul_lt
      _ ≤ 4 * δ₀ ^ 2 := by nlinarith
  have hsome' : ‖((DirichletGroup.kroneckerTorusMap s u (some i) : Circle) : ℂ) -
      Complex.exp (Complex.I * ((2 * Real.pi * y i : ℝ) : ℂ))‖ < 4 * δ₀ ^ 2 := by
    have hy_eq : (yC (some i) : ℂ) = Complex.exp (Complex.I * ((2 * Real.pi * y i : ℝ) : ℂ)) := by
      simp [yC, Circle.coe_exp, mul_comm]
    exact hy_eq ▸ (hu (some i)).trans_le (min_le_left _ _)
  have hnorm_tot : ‖Complex.exp (Complex.I * ((2 * Real.pi * (α i * (k : ℝ)) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((2 * Real.pi * y i : ℝ) : ℂ))‖ < 8 * δ₀ ^ 2 := by
    calc _ = ‖(Complex.exp (Complex.I * ((2 * Real.pi * (α i * (k : ℝ)) : ℝ) : ℂ)) -
            ((DirichletGroup.kroneckerTorusMap s u (some i) : Circle) : ℂ)) +
            (((DirichletGroup.kroneckerTorusMap s u (some i) : Circle) : ℂ) -
              Complex.exp (Complex.I * ((2 * Real.pi * y i : ℝ) : ℂ)))‖ := by congr 1; ring
      _ ≤ _ + _ := norm_add_le _ _
      _ < 4 * δ₀ ^ 2 + 4 * δ₀ ^ 2 := add_lt_add hphase1 hsome'
      _ = 8 * δ₀ ^ 2 := by ring
  have hfract := dist_fract_lt_of_norm_cexp_lt hδ₀_pos hδ₀_le (hy_mem i) hnorm_tot
  have h1 := (abs_sub_le (Int.fract (α i * (k : ℝ))) (y i) (x i)).trans_lt
    (add_lt_add_of_lt_of_le hfract (hy_close i))
  have hδ₀_lt : 2 * δ₀ < ε := by
    have : δ₀ ≤ ε / 4 := min_le_left _ _
    linarith
  linarith

/-- Topological formulation of the Equidistribution lemma (`4_Numerical.tex:109-117`): the map
`k ↦ fun i ↦ ⟨Int.fract (α i * k), ...⟩` has dense range in the unit hypercube
`ι → Set.Icc (0 : ℝ) 1`. -/
theorem denseRange_fract_nat_of_linearIndependent {ι : Type*} [Finite ι] {α : ι → ℝ}
    (hlin : LinearIndependent ℚ (Option.elim · (1 : ℝ) α)) :
    DenseRange (fun k : ℕ ↦ fun i : ι ↦
      (⟨Int.fract (α i * (k : ℝ)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ :
        Set.Icc (0 : ℝ) 1)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨k, _, hk⟩ := dense_fract_nat_of_linearIndependent hlin 0 (fun i ↦ (x i).1)
    (fun i ↦ (x i).2) hε
  refine ⟨k, ?_⟩
  rw [dist_pi_lt_iff hε]
  exact fun i ↦ by simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hk i

/-- **Elementary linear independence of distinct prime logarithms (`4_Numerical.tex:119-124`)**:
for distinct primes `p ≠ q`, `Real.log p` and `Real.log q` are linearly independent over `ℚ`. -/
theorem linearIndependent_rat_log_pair_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : LinearIndependent ℚ ![Real.log (p : ℝ), Real.log (q : ℝ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨D, m, hD_pos, hm_cast⟩ := clear_rat_denominators c
  have hsum : (m 0 : ℝ) * Real.log (p : ℝ) + (m 1 : ℝ) * Real.log (q : ℝ) = 0 := by
    have hmul : (D : ℝ) * (c 0 • Real.log (p : ℝ) + c 1 • Real.log (q : ℝ)) = 0 := by
      have hc' : c 0 • Real.log (p : ℝ) + c 1 • Real.log (q : ℝ) = 0 := by
        simpa [Fin.sum_univ_two] using hc
      rw [hc', mul_zero]
    have h0 : (D : ℝ) * (c 0 : ℝ) = (m 0 : ℝ) := by exact_mod_cast (hm_cast 0).symm
    have h1 : (D : ℝ) * (c 1 : ℝ) = (m 1 : ℝ) := by exact_mod_cast (hm_cast 1).symm
    simp only [Rat.smul_def] at hmul
    rw [mul_add, ← mul_assoc, ← mul_assoc, h0, h1] at hmul
    exact hmul
  have hexp_eq : (p : ℝ) ^ (m 0) = (q : ℝ) ^ (-m 1) := by
    have h1 : (m 0 : ℝ) * Real.log (p : ℝ) = ((-m 1 : ℤ) : ℝ) * Real.log (q : ℝ) := by
      push_cast; linarith
    have h2 := congrArg Real.exp h1
    rw [mul_comm (m 0 : ℝ), ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hp.pos), Real.rpow_intCast,
      mul_comm ((-m 1 : ℤ) : ℝ), ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hq.pos),
      Real.rpow_intCast] at h2
    simpa [Int.cast_neg] using h2
  have hm0 : m 0 = 0 := by
    by_contra hm0_ne
    have hpow_eq : p ^ (m 0).natAbs = q ^ (m 1).natAbs := by
      rcases le_or_gt 0 (m 0) with h0ge | h0lt
      · have h1le : m 1 ≤ 0 := by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ (m 0) := by
            have h0eq : m 0 = ((m 0).natAbs : ℤ) := (Int.natAbs_of_nonneg h0ge).symm
            rw [h0eq, zpow_natCast]; exact_mod_cast Nat.one_le_pow _ _ hp.pos
          have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (-m 1) := hexp_eq ▸ hp1
          by_contra hlt; push Not at hlt
          have hql1 : (q : ℝ) ^ (-m 1) < 1 := by
            have h1eq : m 1 = ((m 1).natAbs : ℤ) := (Int.natAbs_of_nonneg hlt.le).symm
            have hq_gt : (1 : ℝ) < (q : ℝ) ^ (m 1) := by
              rw [h1eq, zpow_natCast]
              exact_mod_cast Nat.one_lt_pow (by omega : (m 1).natAbs ≠ 0) hq.one_lt
            rw [zpow_neg]; exact inv_lt_one_of_one_lt₀ hq_gt
          linarith
        have hnat : ((p ^ (m 0).natAbs : ℕ) : ℝ) = ((q ^ (m 1).natAbs : ℕ) : ℝ) := by
          have h0eq : m 0 = ((m 0).natAbs : ℤ) := (Int.natAbs_of_nonneg h0ge).symm
          have h1eq : -m 1 = ((m 1).natAbs : ℤ) := by omega
          calc ((p ^ (m 0).natAbs : ℕ) : ℝ) = (p : ℝ) ^ (m 0) := by
                push_cast; rw [← zpow_natCast, ← h0eq]
            _ = (q : ℝ) ^ (-m 1) := hexp_eq
            _ = ((q ^ (m 1).natAbs : ℕ) : ℝ) := by
                push_cast; rw [← zpow_natCast, ← h1eq]
        exact_mod_cast hnat
      · have h1gt : 0 < m 1 := by
          have hp1 : (p : ℝ) ^ (m 0) < 1 := by
            have h0eq : m 0 = -((m 0).natAbs : ℤ) := by omega
            rw [h0eq, zpow_neg, zpow_natCast]
            exact inv_lt_one_of_one_lt₀ (by
              exact_mod_cast Nat.one_lt_pow (Int.natAbs_pos.mpr hm0_ne).ne' hp.one_lt)
          have hq1 : (q : ℝ) ^ (-m 1) < 1 := hexp_eq ▸ hp1
          by_contra hle; push Not at hle
          have h1eq : -m 1 = ((m 1).natAbs : ℤ) := by omega
          have hq_ge : (1 : ℝ) ≤ (q : ℝ) ^ (-m 1) := by
            rw [h1eq, zpow_natCast]; exact_mod_cast Nat.one_le_pow _ _ hq.pos
          linarith
        have hinv := congrArg Inv.inv hexp_eq
        rw [← zpow_neg, ← zpow_neg, neg_neg] at hinv
        have hnat : ((p ^ (m 0).natAbs : ℕ) : ℝ) = ((q ^ (m 1).natAbs : ℕ) : ℝ) := by
          have h0eq : -m 0 = ((m 0).natAbs : ℤ) := by omega
          have h1eq : m 1 = ((m 1).natAbs : ℤ) := (Int.natAbs_of_nonneg h1gt.le).symm
          calc ((p ^ (m 0).natAbs : ℕ) : ℝ) = (p : ℝ) ^ (-m 0) := by
                push_cast; rw [← zpow_natCast, ← h0eq]
            _ = (q : ℝ) ^ (m 1) := hinv
            _ = ((q ^ (m 1).natAbs : ℕ) : ℝ) := by
                push_cast; rw [← zpow_natCast, ← h1eq]
        exact_mod_cast hnat
    have hdvd : p ∣ q ^ (m 1).natAbs := hpow_eq ▸ dvd_pow_self p (Int.natAbs_pos.mpr hm0_ne).ne'
    have hp_eq_q : p = q := ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hdvd)).symm
    exact hpq hp_eq_q
  have hm1 : m 1 = 0 := by
    rw [hm0, Int.cast_zero, zero_mul, zero_add] at hsum
    have hq_ne : Real.log (q : ℝ) ≠ 0 := (log_prime_pos' hq).ne'
    exact_mod_cast (mul_eq_zero.mp hsum).resolve_right hq_ne
  have hc0 : c 0 = 0 :=
    (mul_eq_zero.mp (by rw [← hm_cast 0, hm0, Int.cast_zero] : (D : ℚ) * c 0 = 0)).resolve_left
      (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (by rw [← hm_cast 1, hm1, Int.cast_zero] : (D : ℚ) * c 1 = 0)).resolve_left
      (Nat.cast_ne_zero.mpr hD_pos.ne')
  intro i; fin_cases i <;> assumption

private lemma linearIndependent_rat_one_insert_log_prime (n : ℕ) :
    LinearIndependent ℚ
      (Option.elim · (1 : ℝ) (fun p : n.primeFactors ↦ Real.log (p.1 : ℝ))) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hlog : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (p.1 : ℝ)) :=
    Real.linearIndependent_rat_log_of_prime (fun p ↦ Nat.prime_of_mem_primeFactors p.2)
      Subtype.val_injective
  have hq0 : q none = 0 := by
    by_contra hne
    obtain ⟨D, m, hD_pos, hm_cast⟩ := clear_rat_denominators q
    have hm0_ne : m none ≠ 0 := fun h0 ↦ hne <|
      ((mul_eq_zero.mp (by rw [← hm_cast none, h0, Int.cast_zero] :
        (D : ℚ) * q none = 0)).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
    have hsumR : (m none : ℝ) +
        ∑ p : n.primeFactors, (m (some p) : ℝ) * Real.log (p.1 : ℝ) = 0 := by
      have hD_mul : (D : ℝ) * ∑ j : Option n.primeFactors,
          q j • Option.elim j (1 : ℝ) (fun p ↦ Real.log (p.1 : ℝ)) = 0 := by rw [hq, mul_zero]
      rw [Fintype.sum_option, mul_add, Finset.mul_sum] at hD_mul
      simp only [Option.elim_none, Option.elim_some, Rat.smul_def, mul_one] at hD_mul
      have h1 : (D : ℝ) * (q none : ℝ) = (m none : ℝ) := by exact_mod_cast (hm_cast none).symm
      rw [h1] at hD_mul
      refine (congrArg ((m none : ℝ) + ·) (Finset.sum_congr rfl fun p _ ↦ ?_)).symm.trans
        hD_mul
      rw [← mul_assoc]; congr 1; exact_mod_cast (hm_cast (some p)).symm
    have hexp_eq : Real.exp (m none : ℝ) = ∏ p : n.primeFactors, (p.1 : ℝ) ^ (-m (some p)) := by
      have h0 : (m none : ℝ) =
          ∑ p : n.primeFactors, ((-m (some p) : ℤ) : ℝ) * Real.log (p.1 : ℝ) := by
        rw [eq_neg_of_add_eq_zero_left hsumR, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by push_cast; ring
      rw [h0, Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [mul_comm, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr
        (Nat.prime_of_mem_primeFactors p.2).pos), Real.rpow_intCast]
    have halg : IsAlgebraic ℚ (Real.exp ((m none : ℚ) : ℝ)) := by
      have hrat : Real.exp ((m none : ℚ) : ℝ) =
          ((∏ p : n.primeFactors, ((p.1 : ℚ) ^ (-m (some p))) : ℚ) : ℝ) := by
        rw [Rat.cast_intCast, hexp_eq]; push_cast; rfl
      rw [hrat]; exact isAlgebraic_ratCast ℚ _
    exact Real.transcendental_rat_exp_ratCast (Int.cast_ne_zero.mpr hm0_ne) halg
  have hqp : ∀ p : n.primeFactors, q (some p) = 0 :=
    Fintype.linearIndependent_iff.mp hlog _ (by simpa [Fintype.sum_option, hq0] using hq)
  rintro (_ | p) <;> [exact hq0; exact hqp p]

/-- **Kronecker phase approximation for prime logarithms (`4_Numerical.tex:127-142`)**:
for any `n : ℕ`, phases `θ : n.primeFactors → ℝ`, `ε > 0`, and `N : ℕ`, there exists `t : ℕ` with
`N ≤ t` such that `b = 2 * Real.pi * t` satisfies
`‖Complex.exp (Complex.I * (b * Real.log (p.1 : ℝ))) - Complex.exp (Complex.I * θ p)‖ < ε`
for all `p : n.primeFactors`. -/
theorem kronecker_prime_log_nat_approx (n : ℕ) (θ : n.primeFactors → ℝ) {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ ∀ p : n.primeFactors,
      ‖Complex.exp (Complex.I * (2 * Real.pi * (t : ℝ) * Real.log (p.1 : ℝ))) -
        Complex.exp (Complex.I * θ p)‖ < ε := by
  let x : n.primeFactors → ℝ := fun p ↦ Int.fract (θ p / (2 * Real.pi))
  have hx : ∀ p, x p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨t, htN, ht⟩ := dense_fract_nat_of_linearIndependent
    (linearIndependent_rat_one_insert_log_prime n) N x hx (div_pos hε (by positivity :
      0 < 2 * Real.pi))
  refine ⟨t, htN, fun p ↦ ?_⟩
  let q : ℝ := Real.log (p.1 : ℝ) * (t : ℝ)
  have hdiff : θ p + 2 * Real.pi * (Int.fract q - x p) -
      2 * Real.pi * (t : ℝ) * Real.log (p.1 : ℝ) =
      ((-(⌊q⌋ - ⌊θ p / (2 * Real.pi)⌋) : ℤ) : ℝ) * (2 * Real.pi) := by
    have hq : q = Int.fract q + (⌊q⌋ : ℤ) := (Int.fract_add_floor q).symm
    have hth : θ p / (2 * Real.pi) = x p + (⌊θ p / (2 * Real.pi)⌋ : ℤ) :=
      (Int.fract_add_floor _).symm
    have hth2 := congrArg (2 * Real.pi * ·) hth
    rw [mul_div_cancel₀ _ (by positivity)] at hth2
    have hq2 := congrArg (2 * Real.pi * ·) hq
    push_cast
    linear_combination hth2 - hq2
  have hexp_eq : Complex.exp (Complex.I * (2 * Real.pi * (t : ℝ) * Real.log (p.1 : ℝ))) -
      Complex.exp (Complex.I * θ p) =
      Complex.exp (Complex.I * θ p) *
        (Complex.exp (((2 * Real.pi * (Int.fract q - x p) : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have h1 : Complex.exp (Complex.I * θ p +
        ((2 * Real.pi * (Int.fract q - x p) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (2 * Real.pi * (t : ℝ) * Real.log (p.1 : ℝ))) := by
      have hc : Complex.I * θ p + ((2 * Real.pi * (Int.fract q - x p) : ℝ) : ℂ) * Complex.I =
          Complex.I * (2 * Real.pi * (t : ℝ) * Real.log (p.1 : ℝ)) +
            ((-(⌊q⌋ - ⌊θ p / (2 * Real.pi)⌋) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hd := congrArg (fun u : ℝ ↦ Complex.I * (u : ℂ)) hdiff
        push_cast at hd ⊢
        linear_combination hd
      rw [hc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1]
  rw [hexp_eq, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖Complex.exp (((2 * Real.pi * (Int.fract q - x p) : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (Int.fract q - x p)| := norm_cexp_ofReal_mul_I_sub_one_le _
    _ = (2 * Real.pi) * |Int.fract q - x p| := by
        rw [abs_mul, abs_of_pos (by positivity)]
    _ < (2 * Real.pi) * (ε / (2 * Real.pi)) :=
        mul_lt_mul_of_pos_left (ht p) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Repaired Kronecker phase approximation for `Real.log (Real.log (p : ℝ))`: assuming
$\mathbb{Q}$-linear independence of $\{\log \log p\}_{p \mid n}$, we can approximate arbitrary
phases `(θ p)` at arbitrarily large imaginary parts `b ≥ B`. -/
theorem exists_large_kronecker_log_log {n : ℕ}
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    (θ : n.primeFactors → ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ b : ℝ, B ≤ b ∧ ∀ p : n.primeFactors,
      ‖Complex.exp (Complex.I * (b * Real.log (Real.log (p.1 : ℝ)))) -
        Complex.exp (Complex.I * θ p)‖ < ε := by
  let s : n.primeFactors → ℝ := fun p ↦ (-1 : ℝ) * Real.log (Real.log (p.1 : ℝ))
  have hs_lin : LinearIndependent ℚ s :=
    linearIndependent_rat_const_mul hlin (c := -1) (by norm_num)
  obtain ⟨b, hb_ge, hb⟩ := exists_large_kronecker hs_lin (fun p ↦ Circle.exp (θ p)) hε B
  refine ⟨b, hb_ge, fun p ↦ ?_⟩
  have h1 : ((DirichletGroup.kroneckerTorusMap s b p : Circle) : ℂ) =
      Complex.exp (Complex.I * (b * Real.log (Real.log (p.1 : ℝ)))) := by
    rw [DirichletGroup.kroneckerTorusMap_apply, Circle.coe_exp]
    congr 1; simp only [s]; push_cast; ring
  have h2 : (Circle.exp (θ p) : ℂ) = Complex.exp (Complex.I * θ p) := by
    simp [Circle.coe_exp, mul_comm]
  exact h1 ▸ h2 ▸ hb p

private lemma exists_large_weighted_prime_approx {n : ℕ}
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    (w : n.primeFactors → ℝ) (hw : ∀ p, 0 ≤ w p) (a : ℝ) (θ : n.primeFactors → ℝ)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ b : ℝ, B ≤ b ∧
      ‖∑ p : n.primeFactors,
          (w p : ℂ) * ((Real.log (p.1 : ℝ) : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ))) -
        ∑ p : n.primeFactors, (w p : ℂ) * ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) *
          Complex.exp (Complex.I * θ p)‖ < ε := by
  let W : ℝ := 1 + ∑ p : n.primeFactors, w p * Real.log (p.1 : ℝ) ^ a
  have hW_pos : 0 < W := by
    have : 0 ≤ ∑ p : n.primeFactors, w p * Real.log (p.1 : ℝ) ^ a := Finset.sum_nonneg fun p _ ↦
      mul_nonneg (hw p)
        (Real.rpow_pos_of_pos (log_prime_pos' (Nat.prime_of_mem_primeFactors p.2)) a).le
    linarith
  obtain ⟨b, hb_ge, hb⟩ := exists_large_kronecker_log_log hlin θ (div_pos hε hW_pos) B
  refine ⟨b, hb_ge, ?_⟩
  rw [← Finset.sum_sub_distrib]
  have hnorm : ‖∑ p : n.primeFactors,
      ((w p : ℂ) * ((Real.log (p.1 : ℝ) : ℂ) ^ ((a : ℂ) + Complex.I * (b : ℂ))) -
        (w p : ℂ) * ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p))‖ ≤
      ∑ p : n.primeFactors, w p * Real.log (p.1 : ℝ) ^ a * (ε / W) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    have hp := Nat.prime_of_mem_primeFactors p.2
    have hrpow_pos := Real.rpow_pos_of_pos (log_prime_pos' hp) a
    rw [cpow_log_prime_eq hp a b, ← Complex.ofReal_cpow (log_prime_pos' hp).le a]
    have hfac : (w p : ℂ) * (((Real.log (p.1 : ℝ) ^ a : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((b * Real.log (Real.log (p.1 : ℝ)) : ℝ) : ℂ))) -
        (w p : ℂ) * ((Real.log (p.1 : ℝ) ^ a : ℝ) : ℂ) * Complex.exp (Complex.I * θ p) =
        ((w p * Real.log (p.1 : ℝ) ^ a : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((b * Real.log (Real.log (p.1 : ℝ)) : ℝ) : ℂ)) -
            Complex.exp (Complex.I * θ p)) := by push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hw p) hrpow_pos.le)]
    have hbp : ‖Complex.exp (Complex.I * ((b * Real.log (Real.log (p.1 : ℝ)) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * θ p)‖ ≤ ε / W := by
      simpa using (hb p).le
    exact mul_le_mul_of_nonneg_left hbp (mul_nonneg (hw p) hrpow_pos.le)
  have hsum_lt : (∑ p : n.primeFactors, w p * Real.log (p.1 : ℝ) ^ a * (ε / W)) < ε := by
    rw [← Finset.sum_mul]
    calc (∑ p : n.primeFactors, w p * Real.log (p.1 : ℝ) ^ a) * (ε / W)
        < W * (ε / W) := mul_lt_mul_of_pos_right (by dsimp [W]; linarith) (div_pos hε hW_pos)
      _ = ε := mul_div_cancel₀ ε hW_pos.ne'
  exact hnorm.trans_lt hsum_lt

/-- Repaired phase approximation for `natWamDenom n (a + i b)` under `LinearIndependent ℚ` of
`Real.log (Real.log (p : ℝ))`. -/
theorem exists_large_natWamDenom_approx {n : ℕ}
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    (a : ℝ) (θ : n.primeFactors → ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ b : ℝ, B ≤ b ∧
      ‖natWamDenom n ((a : ℂ) + Complex.I * (b : ℂ)) -
        ∑ p : n.primeFactors,
          ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)‖ < ε := by
  simpa [natWamDenom_def, ← Finset.sum_coe_sort n.primeFactors] using
    exists_large_weighted_prime_approx hlin (fun _ ↦ 1) (fun _ ↦ zero_le_one) a θ hε B

/-- Sequential Corollary (`4_Numerical.tex:144-146`, repaired for $\log \log p_k$): under
$\mathbb{Q}$-linear independence of $\{\log \log p\}_{p \mid n}$, there exists `b : ℕ → ℝ`
tending to `+∞` such that `natWamDenom n (a + I * b t)` converges to
`∑ p : n.primeFactors, ((Real.log p : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)`. -/
theorem tendsto_natWamDenom_of_linearIndependent_log_log {n : ℕ}
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    (a : ℝ) (θ : n.primeFactors → ℝ) :
    ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧
      Tendsto (fun t ↦ natWamDenom n ((a : ℂ) + Complex.I * (b t : ℂ))) atTop
        (𝓝 (∑ p : n.primeFactors,
          ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p))) := by
  have hstep : ∀ t : ℕ, ∃ b : ℝ, (t : ℝ) ≤ b ∧
      ‖natWamDenom n ((a : ℂ) + Complex.I * (b : ℂ)) -
        ∑ p : n.primeFactors,
          ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)‖ <
        1 / ((t : ℝ) + 1) :=
    fun t ↦ exists_large_natWamDenom_approx hlin a θ (by positivity) (t : ℝ)
  choose b hb_ge hb using hstep
  refine ⟨b, tendsto_atTop_atTop.mpr fun B ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge B
    exact ⟨N, fun t ht ↦ hN.trans ((Nat.cast_le.mpr ht).trans (hb_ge t))⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun t ht ↦ by
      rw [dist_eq_norm]
      exact (hb t).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right ht 1)).trans_lt hN)⟩

/-- Repaired phase approximation for `natWamNum n (a + i b)` under `LinearIndependent ℚ` of
`Real.log (Real.log (p : ℝ))`. -/
theorem exists_large_natWamNum_approx {n : ℕ}
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    (a : ℝ) (θ : n.primeFactors → ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ b : ℝ, B ≤ b ∧
      ‖natWamNum n ((a : ℂ) + Complex.I * (b : ℂ)) -
        ∑ p : n.primeFactors, (n.factorization p.1 : ℂ) *
          ((Real.log (p.1 : ℝ) : ℂ) ^ (a : ℂ)) * Complex.exp (Complex.I * θ p)‖ < ε := by
  simpa [natWamNum_def, ← Finset.sum_coe_sort n.primeFactors] using
    exists_large_weighted_prime_approx hlin (fun p ↦ (n.factorization p.1 : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) a θ hε B

end Papers.arxiv_2510_06993

end
