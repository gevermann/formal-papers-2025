module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Integer Encoding
   via Integral Balance", arXiv:2505.02259v1, https://arxiv.org/abs/2505.02259. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02259.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Series Convergence, Oscillation, Sharp Asymptotics, and Note 1

Formalizes Sections 3 and 4 of `arXiv:2505.02259v1`: the classical series identities yielding
$\sum_{n=1}^\infty a_n = 0$, the alternating sign structure of $a_n$ and $S(N)$, the sharp
$\Theta(1/N)$ asymptotic bounds and strict monotonicity of $|S(N)|$ for $N \ge 3$, convergence and
bounded-$\delta$ uniformity of $I(N) \to 0$, $\delta$-perturbation stability, and explicit
counterexamples refuting the claimed exponential decay bounds $|a_n| \le C\rho^n$ and
$|I(N)| \le \delta\sqrt{2\pi} C\rho^{N+1}/(1-\rho)$.

## Main declarations

- `Papers.arxiv_2505_02259.hasSum_geomHarmonic`,
  `Papers.arxiv_2505_02259.tendsto_geomHarmonic_sum`: $\sum_{n=1}^\infty (1/2)^n / n = \ln 2$.
- `Papers.arxiv_2505_02259.tendsto_altHarmonic_sum`: $\sum_{n=1}^N (-1)^n / n \to -\ln 2$.
- `Papers.arxiv_2505_02259.tendsto_partialSum_zero`: $\sum_{n=1}^N a_n \to 0$.
- `Papers.arxiv_2505_02259.coeff_pos_of_even`, `Papers.arxiv_2505_02259.coeff_neg_of_odd`,
  `Papers.arxiv_2505_02259.coeff_abs_lower`, `Papers.arxiv_2505_02259.coeff_abs_upper`:
  alternating signs and $\Theta(1/n)$ bounds on $a_n$.
- `Papers.arxiv_2505_02259.partialSum_neg_of_odd`,
  `Papers.arxiv_2505_02259.partialSum_pos_of_even`,
  `Papers.arxiv_2505_02259.abs_partialSum_le`, `Papers.arxiv_2505_02259.abs_partialSum_ge`,
  `Papers.arxiv_2505_02259.abs_partialSum_strictAnti_ge_three`,
  `Papers.arxiv_2505_02259.partialSum_injective`: sharp $\Theta(1/N)$ decay, oscillation,
  uniqueness of the local minimum at $N = 2$, and injectivity of $S$.
- `Papers.arxiv_2505_02259.tendsto_integralMap_zero`,
  `Papers.arxiv_2505_02259.tendstoUniformlyOn_integralMap_zero`,
  `Papers.arxiv_2505_02259.integralMap_delta_perturbation`,
  `Papers.arxiv_2505_02259.threshold_crossings_stable_of_delta_perturbation`: repaired
  Proposition 4.1 on convergence, bounded-$\delta$ uniformity, and $\delta$-stability.
- `Papers.arxiv_2505_02259.not_exp_decay_coeff`,
  `Papers.arxiv_2505_02259.not_exp_decay_integralMap`,
  `Papers.arxiv_2505_02259.not_tendstoUniformlyOn_integralMap_zero_Ioi`: Note 1 refutations
  of exponential decay and unbounded-$\delta$ uniform convergence.
- `Papers.arxiv_2505_02259.integralMap_injective`,
  `Papers.arxiv_2505_02259.tendsto_multiIntegralMap_zero`: discrete injectivity and multivariate
  convergence to zero.

## Source correspondence

Source file: `smooth_integer_encoding.tex` (`arXiv:2505.02259v1`):

- Section 3.1 (`lines 181–196`): `hasSum_geomHarmonic`, `tendsto_geomHarmonic_sum`,
  `tendsto_altHarmonic_sum`, `tendsto_partialSum_zero`.
- Sections 4.2–4.3 (`lines 274–286, 320`): `coeff_pos_of_even`, `coeff_neg_of_odd`,
  `partialSum_neg_of_odd`, `partialSum_pos_of_even`, `abs_partialSum_strictAnti_ge_three`,
  `unique_local_min_partialSum`, `partialSum_injective`.
- Section 4.1 & Proposition 4.1 (`lines 243–266, 291–318`): `abs_partialSum_le`,
  `abs_partialSum_ge`, `tendsto_integralMap_zero`, `tendstoUniformlyOn_integralMap_zero`,
  `integralMap_delta_perturbation`, `threshold_crossings_stable_of_delta_perturbation`.
- Section 10.2 (`lines 905–916`): `tendsto_multiIntegralMap_zero`.

## Formalization Notes

Section 4.1 (`lines 243–266`), Proposition 4.1 (`lines 291–318`), and Section 5.3
(`lines 373–384`) assert $a_n \sim \mathcal{O}(2^{-n}/n)$, $|a_n| \le C\rho^n$, and exponential
decay $|I(N)| \le \delta\sqrt{2\pi}\frac{C\rho^{N+1}}{1-\rho}$ for some $C > 0$,
$\rho \in (0, 1)$, and claim uniform convergence of $I(N) \to 0$ without bounding $\delta$.
Counterexamples `not_exp_decay_coeff`, `not_exp_decay_integralMap`, and
`not_tendstoUniformlyOn_integralMap_zero_Ioi` refute these claims, while `abs_partialSum_le` and
`abs_partialSum_ge` establish the sharp $\Theta(1/N)$ rate and `tendstoUniformlyOn_integralMap_zero`
establishes uniform convergence on bounded intervals $\delta \in (0, \delta_0]$.
-/

public section

namespace Papers.arxiv_2505_02259

open Filter MeasureTheory

open scoped Topology

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ i ∈ Finset.range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp),
      ih, Finset.sum_range_succ, add_comm]

/-- Geometric-harmonic series: `HasSum (fun n ↦ (1 / 2) ^ (n + 1) / (n + 1)) (Real.log 2)`. -/
theorem hasSum_geomHarmonic :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (Real.log 2) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg] at h
  exact_mod_cast h

/-- Partial sums of the geometric-harmonic series converge to `Real.log 2`. -/
theorem tendsto_geomHarmonic_sum :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ n / (n : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  have h := hasSum_geomHarmonic.summable.hasSum_iff_tendsto_nat.mp hasSum_geomHarmonic
  refine h.congr (fun N ↦ ?_)
  exact (sum_Icc_one_eq_sum_range (fun n ↦ (1 / 2 : ℝ) ^ n / (n : ℝ)) N).symm

/-- Finite algebraic identity relating even partial sums of the alternating harmonic series to
harmonic numbers: `∑_{n=1}^{2m} (-1)^(n+1)/n = harmonic (2*m) - harmonic m`. -/
private lemma sum_altHarmonic_two_mul (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (n + 1) / (n : ℝ) =
      (harmonic (2 * m) : ℝ) - (harmonic m : ℝ) := by
  induction m with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h1, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp),
      ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih]
    rw [harmonic_succ (2 * k + 1), harmonic_succ (2 * k), harmonic_succ k]
    have he1 : (-1 : ℝ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
    have ho2 : (-1 : ℝ) ^ (2 * k + 3) = -1 := Odd.neg_one_pow ⟨k + 1, by ring⟩
    have hp1 : (2 * k + 1 + 1 : ℕ) = 2 * k + 2 := by ring
    have hp2 : (2 * k + 1 + 1 + 1 : ℕ) = 2 * k + 3 := by ring
    simp only [hp1, hp2, he1, ho2]
    push_cast
    have hne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- Even partial sums `∑_{n=1}^{2m} (-1)^(n+1)/n` converge to `Real.log 2`. -/
private lemma tendsto_altHarmonic_pos_even :
    Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (n + 1) / (n : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  have hev :
      (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (n + 1) / (n : ℝ)) =ᶠ[atTop]
        fun m : ℕ ↦
          ((harmonic (2 * m) : ℝ) - Real.log ((2 * m : ℕ) : ℝ)) -
            ((harmonic m : ℝ) - Real.log (m : ℝ)) + Real.log 2 := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun m hm ↦ ?_⟩
    dsimp only
    have hm1 : 1 ≤ m := hm
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    rw [sum_altHarmonic_two_mul m]
    have hlog : Real.log ((2 * m : ℕ) : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
      push_cast
      exact Real.log_mul (by norm_num) hmpos.ne'
    rw [hlog]
    ring
  refine Tendsto.congr' hev.symm ?_
  have h2m :
      Tendsto (fun m : ℕ ↦ (harmonic (2 * m) : ℝ) - Real.log ((2 * m : ℕ) : ℝ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp
      (tendsto_atTop_mono (fun (m : ℕ) ↦ show m ≤ 2 * m by omega) tendsto_id)
  have hm :
      Tendsto (fun m : ℕ ↦ (harmonic m : ℝ) - Real.log (m : ℝ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  simpa using (h2m.sub hm).add_const (Real.log 2)

/-- Alternating harmonic series with alternating signs `(-1)^n / n` converges to `-Real.log 2`. -/
theorem tendsto_altHarmonic_sum :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ))
      atTop (𝓝 (-Real.log 2)) := by
  suffices hpos :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ))
        atTop (𝓝 (Real.log 2)) by
    have hneg :
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ)) =
          fun N : ℕ ↦ -∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) := by
      ext N
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      rw [pow_succ, mul_neg_one, neg_div, neg_neg]
    rw [hneg]
    exact hpos.neg
  have hodd :
      Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (n + 1) / (n : ℝ))
        atTop (𝓝 (Real.log 2)) := by
    have heq :
        (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (n + 1) / (n : ℝ)) =
          fun m : ℕ ↦
            (∑ n ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (n + 1) / (n : ℝ)) +
              (-1 : ℝ) ^ (2 * m + 1 + 1) / ((2 * m + 1 : ℕ) : ℝ) := by
      ext m
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp),
        add_comm]
    rw [heq]
    have hterm :
        Tendsto (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m + 1 + 1) / ((2 * m + 1 : ℕ) : ℝ))
          atTop (𝓝 0) := by
      have heven :
          ∀ m : ℕ, (-1 : ℝ) ^ (2 * m + 1 + 1) / ((2 * m + 1 : ℕ) : ℝ) =
            ((2 * (m : ℝ) + 1)⁻¹) := by
        intro m
        rw [Even.neg_one_pow (by use m + 1; ring)]
        push_cast
        rw [one_div]
      simp_rw [heven]
      refine Tendsto.inv_tendsto_atTop ?_
      exact tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
    simpa using tendsto_altHarmonic_pos_even.add hterm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp tendsto_altHarmonic_pos_even ε hε
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hodd ε hε
  refine ⟨2 * max M₁ M₂, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm' : N = 2 * m := by omega
    rw [hm']
    exact hM₁ m (by omega)
  · rw [hm]
    exact hM₂ m (by omega)

/-- Decomposition of `partialSum N` into geometric-harmonic and alternating-harmonic sums. -/
private lemma partialSum_eq_add (N : ℕ) :
    partialSum N =
      (∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ n / (n : ℝ)) +
        ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ) := by
  rw [partialSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [coeff_eq_of_pos hn1, add_div]

/-- The infinite series of coefficients vanishes: `∑_{n=1}^N a_n → 0` as `N → ∞`. -/
theorem tendsto_partialSum_zero : Tendsto partialSum atTop (𝓝 0) := by
  have heq :
      partialSum =
        fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ n / (n : ℝ)) +
          ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ) := by
    ext N
    exact partialSum_eq_add N
  rw [heq]
  simpa using tendsto_geomHarmonic_sum.add tendsto_altHarmonic_sum

/-- For every even `n ≥ 1`, `coeff n > 0`. -/
theorem coeff_pos_of_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) : 0 < coeff n := by
  rw [coeff_eq_of_pos hn, he.neg_one_pow]
  positivity

/-- For every odd `n`, `coeff n < 0`. -/
theorem coeff_neg_of_odd {n : ℕ} (ho : Odd n) : coeff n < 0 := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact Nat.not_odd_zero ho)
  rw [coeff_eq_of_pos hn, ho.neg_one_pow]
  refine div_neg_of_neg_of_pos ?_ (Nat.cast_pos.mpr hn)
  have hpow : (1 / 2 : ℝ) ^ n ≤ 1 / 2 :=
    pow_le_of_le_one (by positivity) (by norm_num) (Nat.ne_of_gt hn)
  linarith

/-- For every `n ≥ 1`, `coeff n ≠ 0`. -/
theorem coeff_ne_zero {n : ℕ} (hn : 1 ≤ n) : coeff n ≠ 0 := by
  rcases Nat.even_or_odd n with he | ho
  · exact (coeff_pos_of_even hn he).ne'
  · exact (coeff_neg_of_odd ho).ne

/-- Adjacent coefficients strictly differ for every `n ≥ 1`. -/
theorem coeff_ne_coeff_succ {n : ℕ} (hn : 1 ≤ n) : coeff n ≠ coeff (n + 1) := by
  rcases Nat.even_or_odd n with he | ho
  · have hp : 0 < coeff n := coeff_pos_of_even hn he
    have hq : coeff (n + 1) < 0 := coeff_neg_of_odd he.add_one
    linarith
  · have hp : coeff n < 0 := coeff_neg_of_odd ho
    have hq : 0 < coeff (n + 1) := coeff_pos_of_even (by omega) ho.add_one
    linarith

/-- Lower bound `1 / (2 * n) ≤ |coeff n|` for every `n ≥ 1`, showing `a_n` decays only
harmonically and never exponentially. -/
theorem coeff_abs_lower {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ)) ≤ |coeff n| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (1 / 2 : ℝ) ^ n ≤ 1 / 2 :=
    pow_le_of_le_one (by positivity) (by norm_num) (Nat.ne_of_gt hn)
  rw [coeff_eq_of_pos hn, abs_div, abs_of_pos hn_pos]
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, abs_of_pos (by positivity)]
    have hnum : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ n + 1 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    calc
      1 / (2 * (n : ℝ)) = (1 / 2 : ℝ) / n := by ring
      _ ≤ ((1 / 2 : ℝ) ^ n + 1) / n := div_le_div_of_nonneg_right hnum hn_pos.le
  · rw [ho.neg_one_pow, abs_of_neg (by linarith)]
    calc
      1 / (2 * (n : ℝ)) = (1 / 2 : ℝ) / n := by ring
      _ ≤ (1 - (1 / 2 : ℝ) ^ n) / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ = -((1 / 2 : ℝ) ^ n + -1) / n := by ring

/-- Upper bound `|coeff n| ≤ (1 + (1 / 2) ^ n) / n` for every `n ≥ 1`. -/
theorem coeff_abs_upper {n : ℕ} (hn : 1 ≤ n) :
    |coeff n| ≤ (1 + (1 / 2 : ℝ) ^ n) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [coeff_eq_of_pos hn, abs_div, abs_of_pos hn_pos]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  calc
    |(1 / 2 : ℝ) ^ n + (-1 : ℝ) ^ n| ≤ |(1 / 2 : ℝ) ^ n| + |(-1 : ℝ) ^ n| := abs_add_le _ _
    _ = (1 / 2 : ℝ) ^ n + 1 := by simp [abs_of_nonneg]
    _ = 1 + (1 / 2 : ℝ) ^ n := add_comm _ _

/-- Geometric tail `∑' i, (1 / 2) ^ (N + i + 1) / (N + i + 1)`. -/
private noncomputable def geomTail (N : ℕ) : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + i + 1) / ((N + i + 1 : ℕ) : ℝ)

private lemma summable_geomTail (N : ℕ) :
    Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (N + i + 1) / ((N + i + 1 : ℕ) : ℝ)) := by
  simpa [add_assoc, add_comm, add_left_comm] using
    (summable_nat_add_iff N).mpr hasSum_geomHarmonic.summable

private lemma geomTail_pos (N : ℕ) : 0 < geomTail N := by
  have hsum := summable_geomTail N
  have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 0 + 1) / ((N + 0 + 1 : ℕ) : ℝ) := by positivity
  exact h0.trans_le (hsum.le_tsum 0 (fun _ _ ↦ by positivity))

private lemma geomTail_le (N : ℕ) : geomTail N ≤ (1 / 2 : ℝ) ^ N / ((N : ℝ) + 1) := by
  have hsum := summable_geomTail N
  have hbound :
      Summable (fun i : ℕ ↦ ((1 / 2 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)) * (1 / 2 : ℝ) ^ i) :=
    summable_geometric_two.mul_left _
  have hle :
      ∀ i : ℕ,
        (1 / 2 : ℝ) ^ (N + i + 1) / ((N + i + 1 : ℕ) : ℝ) ≤
          ((1 / 2 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)) * (1 / 2 : ℝ) ^ i := by
    intro i
    have hN : (N : ℝ) + 1 ≤ ((N + i + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpow : (1 / 2 : ℝ) ^ (N + i + 1) = (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    calc
      (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ i / ((N + i + 1 : ℕ) : ℝ)
          ≤ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ i / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hN
      _ = ((1 / 2 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)) * (1 / 2 : ℝ) ^ i := by ring
  calc
    geomTail N ≤ ∑' i : ℕ, ((1 / 2 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)) * (1 / 2 : ℝ) ^ i :=
      hsum.tsum_le_tsum hle hbound
    _ = ((1 / 2 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := tsum_mul_left
    _ = ((1 / 2 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)) * 2 := by rw [tsum_geometric_two]
    _ = (1 / 2 : ℝ) ^ N / ((N : ℝ) + 1) := by rw [pow_succ]; ring

private lemma geomPart_eq_log_sub_tail (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ n / (n : ℝ)) = Real.log 2 - geomTail N := by
  rw [sum_Icc_one_eq_sum_range]
  have hsplit := hasSum_geomHarmonic.summable.sum_add_tsum_nat_add N
  rw [hasSum_geomHarmonic.tsum_eq] at hsplit
  have htail :
      (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + N + 1) / ((i + N + 1 : ℕ) : ℝ)) = geomTail N := by
    rw [geomTail]
    congr 1
    ext i
    simp [add_comm]
  rw [htail] at hsplit
  linarith

/-- Positive alternating harmonic partial sum `A(N) = ∑_{i=0}^{N-1} (-1)^i / (i + 1)`. -/
private noncomputable def altPart (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1))

private lemma altPart_eq_neg_sum (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ)) = -altPart N := by
  rw [sum_Icc_one_eq_sum_range, altPart, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  push_cast
  rw [pow_succ, mul_neg_one, neg_div, mul_one_div]

private lemma tendsto_altPart : Tendsto altPart atTop (𝓝 (Real.log 2)) := by
  have heq :
      altPart = fun N : ℕ ↦ -(∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n / (n : ℝ)) := by
    ext N
    rw [altPart_eq_neg_sum, neg_neg]
  rw [heq]
  simpa using tendsto_altHarmonic_sum.neg

private lemma antitone_inv_succ : Antitone (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) := by
  intro a b hab
  dsimp
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private lemma altPart_even_le_log (k : ℕ) : altPart (2 * k) ≤ Real.log 2 :=
  antitone_inv_succ.alternating_series_le_tendsto tendsto_altPart k

private lemma log_le_altPart_odd (k : ℕ) : Real.log 2 ≤ altPart (2 * k + 1) :=
  antitone_inv_succ.tendsto_le_alternating_series tendsto_altPart k

private lemma altPart_succ_even (k : ℕ) :
    altPart (2 * k + 1) = altPart (2 * k) + 1 / ((2 * k : ℝ) + 1) := by
  rw [altPart, altPart, Finset.sum_range_succ, Even.neg_one_pow ⟨k, two_mul k⟩, one_mul]
  push_cast
  ring

private lemma altPart_succ_odd (k : ℕ) :
    altPart (2 * k + 2) = altPart (2 * k + 1) - 1 / ((2 * k : ℝ) + 2) := by
  rw [altPart, altPart, Finset.sum_range_succ, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]
  push_cast
  ring

/-- Midpoint averages `B(N) = (A(N) + A(N + 1)) / 2` used to prove tight remainder bounds and
strict monotonicity of `|S(N)|`. -/
private noncomputable def altMid (N : ℕ) : ℝ :=
  (altPart N + altPart (N + 1)) / 2

private lemma tendsto_altMid : Tendsto altMid atTop (𝓝 (Real.log 2)) := by
  have heq : altMid = fun N : ℕ ↦ (altPart N + altPart (N + 1)) / 2 := rfl
  rw [heq]
  have h1 := tendsto_altPart.comp (tendsto_add_atTop_nat 1)
  have havg := (tendsto_altPart.add h1).div_const 2
  simpa using havg

private lemma altMid_even_succ_sub (k : ℕ) :
    altMid (2 * (k + 1)) - altMid (2 * k) =
      1 / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2) * ((2 * k : ℝ) + 3)) := by
  have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [altMid, altMid, h2]
  have ha1 := altPart_succ_even k
  have ha2 := altPart_succ_odd k
  have ha3 : altPart (2 * k + 3) = altPart (2 * k + 2) + 1 / ((2 * k : ℝ) + 3) := by
    have h := altPart_succ_even (k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) = 2 * k + 2 by ring] at h
    push_cast at h
    convert h using 3
    ring
  rw [ha3, ha2, ha1]
  have hne1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hne3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  ring

private lemma altMid_odd_sub_succ (k : ℕ) :
    altMid (2 * k + 1) - altMid (2 * (k + 1) + 1) =
      1 / (((2 * k : ℝ) + 2) * ((2 * k : ℝ) + 3) * ((2 * k : ℝ) + 4)) := by
  have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
  rw [altMid, altMid, h2]
  have ha2 := altPart_succ_odd k
  have ha3 : altPart (2 * k + 3) = altPart (2 * k + 2) + 1 / ((2 * k : ℝ) + 3) := by
    have h := altPart_succ_even (k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) = 2 * k + 2 by ring] at h
    push_cast at h
    convert h using 3
    ring
  have ha4 : altPart (2 * k + 4) = altPart (2 * k + 3) - 1 / ((2 * k : ℝ) + 4) := by
    have h := altPart_succ_odd (k + 1)
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring,
      show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at h
    push_cast at h
    convert h using 3
    ring
  rw [ha4, ha3, ha2]
  have hne2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hne3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hne4 : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
  field_simp
  ring

private lemma altMid_even_lt_log (k : ℕ) : altMid (2 * k) < Real.log 2 := by
  have hmono : Monotone (fun j : ℕ ↦ altMid (2 * j)) := by
    refine monotone_nat_of_le_succ (fun j ↦ ?_)
    rw [← sub_nonneg, altMid_even_succ_sub]
    positivity
  have hlim : Tendsto (fun j : ℕ ↦ altMid (2 * j)) atTop (𝓝 (Real.log 2)) :=
    tendsto_altMid.comp (tendsto_atTop_mono (fun (j : ℕ) ↦ show j ≤ 2 * j by omega) tendsto_id)
  have hlt : altMid (2 * k) < altMid (2 * (k + 1)) := by
    rw [← sub_pos, altMid_even_succ_sub]
    positivity
  exact hlt.trans_le (hmono.ge_of_tendsto hlim (k + 1))

private lemma log_lt_altMid_odd (k : ℕ) : Real.log 2 < altMid (2 * k + 1) := by
  have hanti : Antitone (fun j : ℕ ↦ altMid (2 * j + 1)) := by
    refine antitone_nat_of_succ_le (fun j ↦ ?_)
    rw [← sub_nonneg, altMid_odd_sub_succ]
    positivity
  have hlim : Tendsto (fun j : ℕ ↦ altMid (2 * j + 1)) atTop (𝓝 (Real.log 2)) :=
    tendsto_altMid.comp
      (tendsto_atTop_mono (fun (j : ℕ) ↦ show j ≤ 2 * j + 1 by omega) tendsto_id)
  have hlt : altMid (2 * (k + 1) + 1) < altMid (2 * k + 1) := by
    rw [← sub_pos, altMid_odd_sub_succ]
    positivity
  exact (hanti.le_of_tendsto hlim (k + 1)).trans_lt hlt

private lemma partialSum_eq_alt_sub_geomTail (N : ℕ) :
    partialSum N = (Real.log 2 - altPart N) - geomTail N := by
  rw [partialSum_eq_add, geomPart_eq_log_sub_tail, altPart_eq_neg_sum]
  ring

/-- For every odd `N`, `partialSum N < 0`. -/
theorem partialSum_neg_of_odd {N : ℕ} (ho : Odd N) : partialSum N < 0 := by
  rcases ho with ⟨k, rfl⟩
  rw [partialSum_eq_alt_sub_geomTail]
  have h1 : Real.log 2 - altPart (2 * k + 1) ≤ 0 := sub_nonpos.mpr (log_le_altPart_odd k)
  have h2 : 0 < geomTail (2 * k + 1) := geomTail_pos (2 * k + 1)
  linarith

/-- For every even `N ≥ 2`, `0 < partialSum N`. -/
theorem partialSum_pos_of_even {N : ℕ} (hN : 2 ≤ N) (he : Even N) : 0 < partialSum N := by
  rcases he with ⟨k, hk⟩
  have hk' : N = 2 * k := by omega
  subst hk'
  have hlog :
      1 / (2 * ((2 * k : ℝ) + 1)) < Real.log 2 - altPart (2 * k) := by
    have hmid := altMid_even_lt_log k
    have ha := altPart_succ_even k
    have hhalf : (1 / ((2 * k : ℝ) + 1)) / 2 = 1 / (2 * ((2 * k : ℝ) + 1)) := by
      have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [altMid, ha] at hmid
    linarith
  have htail := geomTail_le (2 * k)
  push_cast at htail
  have hpow : (1 / 2 : ℝ) ^ (2 * k) < 1 / 2 := by
    have hk1 : 1 ≤ k := by omega
    have hsq : (1 / 2 : ℝ) ^ (2 * k) ≤ 1 / 4 := by
      rw [pow_mul]
      have hq : ((1 / 2 : ℝ) ^ 2) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    linarith
  have hgt : geomTail (2 * k) < 1 / (2 * ((2 * k : ℝ) + 1)) := by
    calc
      geomTail (2 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) / ((2 * k : ℝ) + 1) := htail
      _ < (1 / 2 : ℝ) / ((2 * k : ℝ) + 1) :=
        div_lt_div_of_pos_right hpow (by positivity)
      _ = 1 / (2 * ((2 * k : ℝ) + 1)) := by
        have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        field_simp
  rw [partialSum_eq_alt_sub_geomTail]
  linarith

/-- For every `N ≥ 1`, `partialSum N ≠ 0`. -/
theorem partialSum_ne_zero {N : ℕ} (hN : 1 ≤ N) : partialSum N ≠ 0 := by
  rcases Nat.even_or_odd N with he | ho
  · exact (partialSum_pos_of_even (by obtain ⟨k, rfl⟩ := he; omega) he).ne'
  · exact (partialSum_neg_of_odd ho).ne

/-- Sharp `O(1 / N)` upper bound on `|partialSum N|` for all `N ≥ 1`:
`|S(N)| ≤ (1 + (1 / 2) ^ N) / (N + 1)`. -/
theorem abs_partialSum_le {N : ℕ} (hN : 1 ≤ N) :
    |partialSum N| ≤ (1 + (1 / 2 : ℝ) ^ N) / ((N : ℝ) + 1) := by
  rcases Nat.even_or_odd N with he | ho
  · obtain ⟨k, hk⟩ := he
    have hN' : N = 2 * k := by omega
    subst hN'
    have hpos : 0 < partialSum (2 * k) :=
      partialSum_pos_of_even (by omega) ⟨k, two_mul k⟩
    rw [abs_of_pos hpos, partialSum_eq_alt_sub_geomTail]
    have ha := altPart_succ_even k
    have hdiff : Real.log 2 - altPart (2 * k) ≤ 1 / ((2 * k : ℝ) + 1) := by
      linarith [log_le_altPart_odd k, ha]
    have htail : 0 < geomTail (2 * k) := geomTail_pos (2 * k)
    have hdiv :
        1 / ((2 * k : ℝ) + 1) ≤ (1 + (1 / 2 : ℝ) ^ (2 * k)) / (((2 * k : ℕ) : ℝ) + 1) := by
      push_cast
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * k)]
    push_cast at hdiv ⊢
    linarith
  · obtain ⟨k, rfl⟩ := ho
    have hneg : partialSum (2 * k + 1) < 0 := partialSum_neg_of_odd ⟨k, rfl⟩
    rw [abs_of_neg hneg, partialSum_eq_alt_sub_geomTail]
    have ha := altPart_succ_odd k
    have heven2 := altPart_even_le_log (k + 1)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring] at heven2
    have hdiff : altPart (2 * k + 1) - Real.log 2 ≤ 1 / ((2 * k : ℝ) + 2) := by
      linarith [heven2, ha]
    have htail := geomTail_le (2 * k + 1)
    push_cast at htail ⊢
    have hadd :
        1 / ((2 * k : ℝ) + 2) + (1 / 2 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1 + 1) =
          (1 + (1 / 2 : ℝ) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1 + 1) := by
      have : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp
      ring
    linarith

/-- Sharp `Ω(1 / N)` lower bound on `|partialSum N|` for all `N ≥ 1`:
`1 / (4 * (N + 1)) ≤ |partialSum N|`. -/
theorem abs_partialSum_ge {N : ℕ} (hN : 1 ≤ N) :
    1 / (4 * ((N : ℝ) + 1)) ≤ |partialSum N| := by
  rcases Nat.even_or_odd N with he | ho
  · obtain ⟨k, hk⟩ := he
    have hN' : N = 2 * k := by omega
    subst hN'
    have hk1 : 1 ≤ k := by omega
    have hpos : 0 < partialSum (2 * k) :=
      partialSum_pos_of_even (by omega) ⟨k, two_mul k⟩
    rw [abs_of_pos hpos, partialSum_eq_alt_sub_geomTail]
    have hlog : 1 / (2 * ((2 * k : ℝ) + 1)) < Real.log 2 - altPart (2 * k) := by
      have hmid := altMid_even_lt_log k
      have ha := altPart_succ_even k
      have hhalf : (1 / ((2 * k : ℝ) + 1)) / 2 = 1 / (2 * ((2 * k : ℝ) + 1)) := by
        have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [altMid, ha] at hmid
      linarith
    have htail := geomTail_le (2 * k)
    push_cast at htail
    have hpow : (1 / 2 : ℝ) ^ (2 * k) ≤ 1 / 4 := by
      rw [pow_mul]
      have hq : ((1 / 2 : ℝ) ^ 2) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    have htail' : geomTail (2 * k) ≤ 1 / (4 * ((2 * k : ℝ) + 1)) := by
      calc
        geomTail (2 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) / ((2 * k : ℝ) + 1) := htail
        _ ≤ (1 / 4 : ℝ) / ((2 * k : ℝ) + 1) :=
          div_le_div_of_nonneg_right hpow (by positivity)
        _ = 1 / (4 * ((2 * k : ℝ) + 1)) := by
          have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          field_simp
    have hq :
        1 / (2 * ((2 * k : ℝ) + 1)) - 1 / (4 * ((2 * k : ℝ) + 1)) =
          1 / (4 * ((2 * k : ℝ) + 1)) := by
      have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      norm_num
    push_cast
    linarith
  · obtain ⟨k, rfl⟩ := ho
    have hneg : partialSum (2 * k + 1) < 0 := partialSum_neg_of_odd ⟨k, rfl⟩
    rw [abs_of_neg hneg, partialSum_eq_alt_sub_geomTail]
    have hlog : 1 / (2 * ((2 * k : ℝ) + 2)) < altPart (2 * k + 1) - Real.log 2 := by
      have hmid := log_lt_altMid_odd k
      have ha := altPart_succ_odd k
      have hhalf : (1 / ((2 * k : ℝ) + 2)) / 2 = 1 / (2 * ((2 * k : ℝ) + 2)) := by
        have : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
        field_simp
      rw [altMid, ha] at hmid
      linarith
    have htail : 0 < geomTail (2 * k + 1) := geomTail_pos (2 * k + 1)
    have hcmp :
        1 / (4 * (((2 * k + 1 : ℕ) : ℝ) + 1)) ≤ 1 / (2 * ((2 * k : ℝ) + 2)) := by
      push_cast
      refine one_div_le_one_div_of_le (by positivity) ?_
      linarith
    linarith

private lemma three_mul_quadratic_lt_pow {n : ℕ} (hn : 6 ≤ n) :
    3 * (n + 2) * (n + 3) < 2 ^ (n + 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 3 * (k + 1 + 2) * (k + 1 + 3) ≤ 2 * (3 * (k + 2) * (k + 3)) := by nlinarith
    have h2 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
    omega

/-- Strict decay of oscillation amplitude for all `N ≥ 3`: `|S(N + 1)| < |S(N)|`. -/
theorem abs_partialSum_strictAnti_ge_three {N : ℕ} (hN : 3 ≤ N) :
    |partialSum (N + 1)| < |partialSum N| := by
  rcases Nat.even_or_odd N with he | ho
  · obtain ⟨k, hk⟩ := he
    have hN' : N = 2 * k := by omega
    subst hN'
    have hpos : 0 < partialSum (2 * k) :=
      partialSum_pos_of_even (by omega) ⟨k, two_mul k⟩
    have hneg : partialSum (2 * k + 1) < 0 := partialSum_neg_of_odd ⟨k, rfl⟩
    rw [abs_of_pos hpos, abs_of_neg hneg]
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · have hk2 : k = 2 := by omega
      subst hk2
      simp only [partialSum_def]
      norm_num [Finset.sum_Icc_succ_top, coeff_eq_of_pos]
    · rw [partialSum_eq_alt_sub_geomTail, partialSum_eq_alt_sub_geomTail]
      have hmid_sub :
          1 / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2) * ((2 * k : ℝ) + 3)) <
            Real.log 2 - altMid (2 * k) := by
        rw [← altMid_even_succ_sub]
        have hlt := altMid_even_lt_log (k + 1)
        linarith
      have hmid_eq :
          Real.log 2 - altPart (2 * k) + (Real.log 2 - altPart (2 * k + 1)) =
            2 * (Real.log 2 - altMid (2 * k)) := by
        rw [altMid]
        ring
      have htail1 := geomTail_le (2 * k)
      have htail2 := geomTail_le (2 * k + 1)
      push_cast at htail1 htail2
      have htail_sum :
          geomTail (2 * k) + geomTail (2 * k + 1) ≤
            (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * k) / ((2 * k : ℝ) + 1) := by
        have h12 : (2 * k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 + 1 := by linarith
        have hle2 :
            geomTail (2 * k + 1) ≤ (1 / 2 : ℝ) ^ (2 * k + 1) / ((2 * k : ℝ) + 1) := by
          refine htail2.trans ?_
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) h12
        calc
          geomTail (2 * k) + geomTail (2 * k + 1)
              ≤ (1 / 2 : ℝ) ^ (2 * k) / ((2 * k : ℝ) + 1) +
                  (1 / 2 : ℝ) ^ (2 * k + 1) / ((2 * k : ℝ) + 1) := add_le_add htail1 hle2
          _ = (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * k) / ((2 * k : ℝ) + 1) := by
            rw [pow_succ]
            ring
      have hpow_cmp :
          (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * k) / ((2 * k : ℝ) + 1) <
            2 * (1 / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2) * ((2 * k : ℝ) + 3))) := by
        have hnat := three_mul_quadratic_lt_pow (n := 2 * k) (by omega)
        have hreal :
            (3 : ℝ) * ((2 * k : ℝ) + 2) * ((2 * k : ℝ) + 3) < (2 : ℝ) ^ (2 * k + 2) := by
          exact_mod_cast hnat
        have hpos1 : (0 : ℝ) < (2 * k : ℝ) + 1 := by positivity
        have hpos23 : (0 : ℝ) < ((2 * k : ℝ) + 2) * ((2 * k : ℝ) + 3) := by positivity
        have hpow2 : (1 / 2 : ℝ) ^ (2 * k) = 4 / ((2 : ℝ) ^ (2 * k + 2)) := by
          rw [pow_add, pow_two, one_div_pow]
          have : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
          field_simp
          norm_num
        rw [hpow2, ← mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 2))]
        have hlhs :
            (2 : ℝ) ^ (2 * k + 2) *
                ((3 / 2 : ℝ) * (4 / (2 : ℝ) ^ (2 * k + 2)) / ((2 * k : ℝ) + 1)) =
              6 / ((2 * k : ℝ) + 1) := by
          have : (2 : ℝ) ^ (2 * k + 2) ≠ 0 := by positivity
          field_simp
          norm_num
        have hrhs :
            (2 : ℝ) ^ (2 * k + 2) *
                (2 * (1 / (((2 * k : ℝ) + 1) * ((2 * k : ℝ) + 2) * ((2 * k : ℝ) + 3)))) =
              2 * (2 : ℝ) ^ (2 * k + 2) /
                (((2 * k : ℝ) + 1) * (((2 * k : ℝ) + 2) * ((2 * k : ℝ) + 3))) := by
          ring
        rw [hlhs, hrhs, div_lt_div_iff₀ hpos1 (by positivity)]
        nlinarith
      linarith
  · obtain ⟨k, hk⟩ := ho
    have hk' : N = 2 * k + 1 := by omega
    subst hk'
    have hneg : partialSum (2 * k + 1) < 0 := partialSum_neg_of_odd ⟨k, rfl⟩
    have hpos : 0 < partialSum (2 * k + 2) :=
      partialSum_pos_of_even (by omega) ⟨k + 1, by ring⟩
    rw [abs_of_neg hneg, abs_of_pos hpos, partialSum_eq_alt_sub_geomTail,
      partialSum_eq_alt_sub_geomTail]
    have hmid := log_lt_altMid_odd k
    have hmid_eq :
        altPart (2 * k + 1) - Real.log 2 + (altPart (2 * k + 2) - Real.log 2) =
          2 * (altMid (2 * k + 1) - Real.log 2) := by
      rw [altMid]
      ring
    have ht1 : 0 < geomTail (2 * k + 1) := geomTail_pos _
    have ht2 : 0 < geomTail (2 * k + 2) := geomTail_pos _
    linarith

/-- Concrete values showing `N = 2` is a strict local minimum of `N ↦ |partialSum N|` on `N ≥ 1`,
and the unique such local minimum since `|partialSum N|` strictly decreases for `N ≥ 3`. -/
theorem unique_local_min_partialSum :
    |partialSum 2| < |partialSum 1| ∧
      |partialSum 2| < |partialSum 3| ∧
      ∀ N, 3 ≤ N → |partialSum (N + 1)| < |partialSum N| := by
  refine ⟨?_, ?_, fun N hN ↦ abs_partialSum_strictAnti_ge_three hN⟩
  · simp only [partialSum_def]
    norm_num [Finset.sum_Icc_succ_top, coeff_eq_of_pos]
  · simp only [partialSum_def]
    norm_num [Finset.sum_Icc_succ_top, coeff_eq_of_pos]

private lemma abs_partialSum_lt_of_lt {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) :
    |partialSum b| < |partialSum a| := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact abs_partialSum_strictAnti_ge_three ha
    · exact (abs_partialSum_strictAnti_ge_three (ha.trans hlt.le)).trans (ih hlt)

private lemma partialSum_ne_of_lt {a b : ℕ} (hlt : a < b) : partialSum a ≠ partialSum b := by
  intro hab
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | ha3
  · rw [partialSum_zero] at hab
    exact partialSum_ne_zero hlt hab.symm
  · have hb_odd : Odd b := by
      rcases Nat.even_or_odd b with heb | hob
      · exfalso
        have hb2 : 2 ≤ b := by obtain ⟨k, rfl⟩ := heb; omega
        have hpos := partialSum_pos_of_even hb2 heb
        have h1 : partialSum 1 < 0 := partialSum_neg_of_odd (by decide)
        linarith
      · exact hob
    have hb3 : 3 ≤ b := by obtain ⟨k, rfl⟩ := hb_odd; omega
    have hlt1 : |partialSum 3| < |partialSum 1| := by
      simp only [partialSum_def]
      norm_num [Finset.sum_Icc_succ_top, coeff_eq_of_pos]
    have hle_b : |partialSum b| ≤ |partialSum 3| := by
      rcases eq_or_lt_of_le hb3 with rfl | hb3'
      · exact le_rfl
      · exact (abs_partialSum_lt_of_lt (by decide) hb3').le
    have hcontra := hle_b.trans_lt hlt1
    rw [hab] at hcontra
    exact lt_irrefl _ hcontra
  · have hb_even : Even b := by
      rcases Nat.even_or_odd b with heb | hob
      · exact heb
      · exfalso
        have hneg := partialSum_neg_of_odd hob
        have h2 : 0 < partialSum 2 := partialSum_pos_of_even (by decide) (by decide)
        linarith
    have hb4 : 4 ≤ b := by obtain ⟨k, rfl⟩ := hb_even; omega
    have hlt2 : |partialSum 4| < |partialSum 2| := by
      simp only [partialSum_def]
      norm_num [Finset.sum_Icc_succ_top, coeff_eq_of_pos]
    have hle_b : |partialSum b| ≤ |partialSum 4| := by
      rcases eq_or_lt_of_le hb4 with rfl | hb4'
      · exact le_rfl
      · exact (abs_partialSum_lt_of_lt (by decide) hb4').le
    have hcontra := hle_b.trans_lt hlt2
    rw [hab] at hcontra
    exact lt_irrefl _ hcontra
  · have hcontra := abs_partialSum_lt_of_lt ha3 hlt
    rw [hab] at hcontra
    exact lt_irrefl _ hcontra

/-- `partialSum : ℕ → ℝ` is globally injective on `ℕ`. -/
theorem partialSum_injective : Function.Injective partialSum := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab (partialSum_ne_of_lt hlt)
  · rfl
  · exact absurd hab.symm (partialSum_ne_of_lt hgt)

/-- Pointwise `O(1 / N)` convergence bound for the discrete integral map `I(N)` (`0 < δ`). -/
theorem abs_integralMap_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) :
    |integralMap δ N| ≤ δ * √(2 * Real.pi) * ((1 + (1 / 2 : ℝ) ^ N) / ((N : ℝ) + 1)) := by
  rw [integralMap_eq_mul_partialSum hδ, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_partialSum_le hN) (by positivity)

/-- Proposition (Part 1, pointwise convergence): for every `0 < δ`, `integralMap δ N → 0` as
`N → ∞`. -/
theorem tendsto_integralMap_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ integralMap δ N) atTop (𝓝 0) := by
  have heq : (fun N : ℕ ↦ integralMap δ N) = fun N ↦ (δ * √(2 * Real.pi)) * partialSum N := by
    ext N
    exact integralMap_eq_mul_partialSum hδ N
  rw [heq]
  simpa using tendsto_partialSum_zero.const_mul (δ * √(2 * Real.pi))

/-- Proposition (Part 1, uniform convergence on bounded `δ`-intervals): for every `δ₀ > 0`,
`integralMap δ N → 0` uniformly for `δ ∈ Set.Ioc 0 δ₀`. -/
theorem tendstoUniformlyOn_integralMap_zero {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    TendstoUniformlyOn (fun N : ℕ ↦ fun δ : ℝ ↦ integralMap δ N) (fun _ ↦ 0) atTop
      (Set.Ioc 0 δ₀) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc : 0 < δ₀ * √(2 * Real.pi) := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * δ₀ * √(2 * Real.pi) / ε)
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN δ hδ ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hbound := abs_integralMap_le hδ.1 hN1
  have hpow : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hNreal : 2 * δ₀ * √(2 * Real.pi) / ε < (N : ℝ) + 1 :=
    hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hNN₀)
  have hdiv : 2 / ((N : ℝ) + 1) < ε / (δ₀ * √(2 * Real.pi)) := by
    rw [div_lt_div_iff₀ (by positivity) hc]
    have h1 : 2 * δ₀ * √(2 * Real.pi) < ((N : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hNreal
    linarith
  rw [dist_zero_left, Real.norm_eq_abs]
  calc
    |integralMap δ N| ≤ δ * √(2 * Real.pi) * ((1 + (1 / 2 : ℝ) ^ N) / ((N : ℝ) + 1)) := hbound
    _ ≤ δ₀ * √(2 * Real.pi) * (2 / ((N : ℝ) + 1)) := by
      gcongr
      · exact hδ.2
      · linarith
    _ < δ₀ * √(2 * Real.pi) * (ε / (δ₀ * √(2 * Real.pi))) := mul_lt_mul_of_pos_left hdiv hc
    _ = ε := mul_div_cancel₀ ε hc.ne'

/-- Proposition (Part 2, stability under `δ`-perturbations): exact Lipschitz error identity
`|I(δ', N) - I(δ, N)| = |δ' - δ| * √(2π) * |S(N)|`. -/
theorem integralMap_delta_perturbation {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (N : ℕ) :
    |integralMap δ' N - integralMap δ N| = |δ' - δ| * √(2 * Real.pi) * |partialSum N| := by
  rw [integralMap_eq_mul_partialSum hδ', integralMap_eq_mul_partialSum hδ]
  rw [show δ' * √(2 * Real.pi) * partialSum N - δ * √(2 * Real.pi) * partialSum N =
    (δ' - δ) * √(2 * Real.pi) * partialSum N by ring]
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_mul, abs_mul, abs_of_pos hsqrt]

/-- Stability of threshold crossings under `δ`-perturbations: if `|I(δ, N)| < ε - η` and
`|δ' - δ| * √(2π) * |S(N)| ≤ η`, then `|I(δ', N)| < ε`. -/
theorem threshold_crossings_stable_of_delta_perturbation
    {δ δ' ε η : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') {N : ℕ}
    (hI : |integralMap δ N| < ε - η)
    (hpert : |δ' - δ| * √(2 * Real.pi) * |partialSum N| ≤ η) :
    |integralMap δ' N| < ε := by
  have htri : |integralMap δ' N| ≤ |integralMap δ N| + |integralMap δ' N - integralMap δ N| := by
    simpa [sub_eq_add_neg, add_comm] using abs_add_le (integralMap δ N)
      (integralMap δ' N - integralMap δ N)
  rw [integralMap_delta_perturbation hδ hδ'] at htri
  linarith

/-- Note 1 counterexample (coefficients): `|coeff n|` does NOT decay exponentially—for every
`C > 0` and `ρ ∈ (0, 1)`, there exists `n ≥ 1` with `C * ρ ^ n < |coeff n|`. -/
theorem not_exp_decay_coeff :
    ∀ C > 0, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ n ≥ 1, C * ρ ^ n < |coeff n| := by
  intro C hC ρ hρ
  have hlim : Tendsto (fun n : ℕ ↦ 2 * C * (n : ℝ) * ρ ^ n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ ^ n) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one hρ.1.le hρ.2
    simpa [mul_assoc] using h0.const_mul (2 * C)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₀, hN₀⟩ := hlim (1 / 2 : ℝ) (by norm_num)
  refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
  have hn1 : 1 ≤ max N₀ 1 := le_max_right _ _
  have hbound := hN₀ (max N₀ 1) (le_max_left _ _)
  have hpow_nonneg : 0 ≤ ρ ^ max N₀ 1 := pow_nonneg hρ.1.le _
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbound
  have hn_pos : (0 : ℝ) < ((max N₀ 1 : ℕ) : ℝ) := by positivity
  have hlt : C * ρ ^ max N₀ 1 < 1 / (2 * ((max N₀ 1 : ℕ) : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact hlt.trans_le (coeff_abs_lower hn1)

/-- Note 1 counterexample (integral map): `|integralMap δ N|` does NOT satisfy any
exponential bound `δ * √(2π) * (C * ρ ^ (N + 1) / (1 - ρ))` for `C > 0` and `ρ ∈ (0, 1)`. -/
theorem not_exp_decay_integralMap :
    ∀ δ > 0, ∀ C > 0, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ N ≥ 1,
      δ * √(2 * Real.pi) * (C * ρ ^ (N + 1) / (1 - ρ)) < |integralMap δ N| := by
  intro δ hδ C hC ρ hρ
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hlim : Tendsto (fun N : ℕ ↦ (4 * C / (1 - ρ)) * ((N : ℝ) + 1) * ρ ^ (N + 1))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ ^ n) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one hρ.1.le hρ.2
    have h1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ρ ^ (N + 1)) atTop (𝓝 0) :=
      h0.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * ρ ^ (N + 1)) atTop (𝓝 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using h1
    simpa [mul_assoc] using h2.const_mul (4 * C / (1 - ρ))
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₀, hN₀⟩ := hlim (1 / 2 : ℝ) (by norm_num)
  refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
  have hN1 : 1 ≤ max N₀ 1 := le_max_right _ _
  have hbound := hN₀ (max N₀ 1) (le_max_left _ _)
  have hpow_nonneg : 0 ≤ ρ ^ (max N₀ 1 + 1) := pow_nonneg hρ.1.le _
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbound
  have hltS : C * ρ ^ (max N₀ 1 + 1) / (1 - ρ) < |partialSum (max N₀ 1)| := by
    have hcmp : C * ρ ^ (max N₀ 1 + 1) / (1 - ρ) <
        1 / (4 * (((max N₀ 1 : ℕ) : ℝ) + 1)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hmul :
          C * ρ ^ (max N₀ 1 + 1) / (1 - ρ) * (4 * (((max N₀ 1 : ℕ) : ℝ) + 1)) =
            (4 * C / (1 - ρ)) * (((max N₀ 1 : ℕ) : ℝ) + 1) * ρ ^ (max N₀ 1 + 1) := by
        ring
      rw [hmul]
      linarith
    exact hcmp.trans_le (abs_partialSum_ge hN1)
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [integralMap_eq_mul_partialSum hδ, abs_mul, abs_of_pos (mul_pos hδ hsqrt)]
  exact mul_lt_mul_of_pos_left hltS (mul_pos hδ hsqrt)

/-- Note 1 counterexample (unbounded `δ`): convergence `integralMap δ N → 0` is NOT uniform
over the unbounded domain `δ ∈ Set.Ioi 0`. -/
theorem not_tendstoUniformlyOn_integralMap_zero_Ioi :
    ¬ TendstoUniformlyOn (fun N : ℕ ↦ fun δ : ℝ ↦ integralMap δ N) (fun _ ↦ 0) atTop
        (Set.Ioi 0) := by
  intro h
  rw [Metric.tendstoUniformlyOn_iff] at h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h 1 one_pos)
  set N := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hSpos : 0 < |partialSum N| := abs_pos.mpr (partialSum_ne_zero hN1)
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set δ : ℝ := 1 / (√(2 * Real.pi) * |partialSum N|) + 1
  have hδ : 0 < δ := by positivity
  have hlt := hN₀ N (le_max_left _ _) δ (Set.mem_Ioi.mpr hδ)
  rw [dist_zero_left, Real.norm_eq_abs, integralMap_eq_mul_partialSum hδ, abs_mul,
    abs_of_pos (mul_pos hδ hsqrt)] at hlt
  have hcalc : δ * √(2 * Real.pi) * |partialSum N| = 1 + √(2 * Real.pi) * |partialSum N| := by
    dsimp [δ]
    have hne : √(2 * Real.pi) * |partialSum N| ≠ 0 := (mul_pos hsqrt hSpos).ne'
    field_simp
  linarith [mul_pos hsqrt hSpos]

/-- For every `0 < δ`, the discrete integral map `integralMap δ : ℕ → ℝ` is injective. -/
theorem integralMap_injective {δ : ℝ} (hδ : 0 < δ) : Function.Injective (integralMap δ) := by
  intro a b hab
  rw [integralMap_eq_mul_partialSum hδ, integralMap_eq_mul_partialSum hδ] at hab
  have hne : δ * √(2 * Real.pi) ≠ 0 := by positivity
  exact partialSum_injective (mul_left_cancel₀ hne hab)

/-- For `d ≥ 1` and `0 < δ`, the separable multivariate integral map `multiIntegralMap δ N`
converges to `0` as `N → ∞` coordinatewise (`Pi.atTop`). -/
theorem tendsto_multiIntegralMap_zero {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : Fin d → ℕ ↦ multiIntegralMap δ N) atTop (𝓝 0) := by
  have heq :
      (fun N : Fin d → ℕ ↦ multiIntegralMap δ N) =
        fun N : Fin d → ℕ ↦ ∏ i : Fin d, integralMap δ (N i) := by
    ext N
    exact multiIntegralMap_eq_prod_integralMap hδ N
  rw [heq]
  have hcoord : ∀ i : Fin d,
      Tendsto (fun N : Fin d → ℕ ↦ integralMap δ (N i)) atTop (𝓝 0) :=
    fun i ↦ (tendsto_integralMap_zero hδ).comp
      (Filter.tendsto_atTop.mpr fun m ↦ Filter.eventually_atTop.mpr ⟨fun _ ↦ m, fun _ hN ↦ hN i⟩)
  have hprod : ∀ s : Finset (Fin d),
      Tendsto (fun N : Fin d → ℕ ↦ ∏ i ∈ s, integralMap δ (N i)) atTop
        (𝓝 (∏ _ ∈ s, (0 : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, tendsto_const_nhds]
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hcoord a).mul ih
  have hzero : (∏ _ : Fin d, (0 : ℝ)) = 0 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact zero_pow hd.ne'
  simpa [hzero] using hprod Finset.univ

end Papers.arxiv_2505_02259
