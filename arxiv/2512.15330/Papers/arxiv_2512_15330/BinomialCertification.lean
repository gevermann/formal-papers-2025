module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Bagourd, Julian Jang-Jaccard, Vincent
   Lenders, Alain Mermoud, Torsten Hoefler, Cornelius Hempel, "Practical Challenges in Executing
   Shor's Algorithm on Existing Quantum Platforms", arXiv:2512.15330,
   https://arxiv.org/abs/2512.15330. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum

/-!
# One-Sided Binomial Signal Certification and Experimental Verdicts

Formalizes the one-sided binomial hypothesis test $H_0 : p \le b$ vs. $H_1 : p > b$, its exact
Type-I error control, Chernoff and Stirling-KL tail bounds, and the formal PASS/FAIL certifications
for all four experimental runs reported in `arXiv:2512.15330` (§4.3 and Appendix A.4
eqs. `eq:hyp`–`eq:excess_mass`).

## Main definitions

* `Papers.arxiv_2512_15330.binomialPMF`: binomial point probability
  `C(n, k) * b ^ k * (1 - b) ^ (n - k)`.
* `Papers.arxiv_2512_15330.binomialPValue`: exact one-sided binomial upper-tail `p`-value
  `Pr[X ~ Bin(n, b) : X ≥ h]` (eq. `eq:pval`).
* `Papers.arxiv_2512_15330.empiricalHitRate`,
  `Papers.arxiv_2512_15330.empiricalExcessMass`: observed hit rate `h / n` and excess mass
  `h / n - b` (eq. `eq:excess_mass`).
* `Papers.arxiv_2512_15330.passesBinomialTest`: PASS criterion `p_val ≤ α` at significance
  level `α` (Appendix A.4).

## Main results

* `Papers.arxiv_2512_15330.binomialPValue_eq_probabilityTheory_binomial`: exact agreement with
  Mathlib's `ProbabilityTheory.binomial`.
* `Papers.arxiv_2512_15330.binomialPValue_antitone_hits` and
  `Papers.arxiv_2512_15330.binomialPValue_mono_prob`: monotonicity of the binomial upper tail
  in `h` and `b`.
* `Papers.arxiv_2512_15330.binomialTest_typeI_error_le`: exact Type-I error validity under the
  composite null hypothesis `H₀ : p ≤ b` (eq. `eq:hyp`).
* `Papers.arxiv_2512_15330.binomialPValue_le_chernoff`: Chernoff exponential upper bound on the
  binomial upper tail.
* `Papers.arxiv_2512_15330.binomialPMF_ge_stirling_kl`: Stirling–KL lower bound on a single
  binomial probability.
* `Papers.arxiv_2512_15330.experiment_N15_passes`,
  `Papers.arxiv_2512_15330.experiment_N21_passes`,
  `Papers.arxiv_2512_15330.experiment_N35_a8_passes`, and
  `Papers.arxiv_2512_15330.experiment_N35_a4_fails`: formal certification of all four
  `ibm_torino` experiments at significance level `α = 0.01` (§4.3).
-/

public section

namespace Papers.arxiv_2512_15330

open Finset MeasureTheory
open scoped Real unitInterval

/-! ### One-Sided Binomial `p`-Value and Decision Rule (Appendix A.4) -/

/-- Point probability `C(n, k) * b ^ k * (1 - b) ^ (n - k)` of `Bin(n, b)` at `k`. -/
def binomialPMF (n : ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * b ^ k * (1 - b) ^ (n - k)

theorem binomialPMF_nonneg {n k : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ binomialPMF n b k := by
  unfold binomialPMF
  have h1b : 0 ≤ 1 - b := by linarith
  positivity

/-- One-sided binomial upper-tail `p`-value `Pr[X ~ Bin(n, b) : X ≥ h]`
(Appendix A.4, eq. `eq:pval`, `main.tex:551`). -/
def binomialPValue (n : ℕ) (b : ℝ) (h : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc h n, binomialPMF n b k

/-- Empirical hit rate `\hat{p} = h / n` (Appendix A.4, `main.tex:549`). -/
noncomputable def empiricalHitRate (n h : ℕ) : ℝ :=
  (h : ℝ) / (n : ℝ)

/-- Empirical excess mass `\hat{\Delta} = h / n - b`
(Appendix A.4, eq. `eq:excess_mass`, `main.tex:555`). -/
noncomputable def empiricalExcessMass (n : ℕ) (b : ℝ) (h : ℕ) : ℝ :=
  empiricalHitRate n h - b

/-- Decision rule declaring **PASS** at significance level `α` iff `p_val ≤ α`
(Appendix A.4, `main.tex:553`). -/
def passesBinomialTest (n : ℕ) (b : ℝ) (h : ℕ) (α : ℝ) : Prop :=
  binomialPValue n b h ≤ α

/-- Exact bridge between `binomialPValue` and Mathlib's `ProbabilityTheory.binomial` measure:
`Bin(n, b).real (Set.Icc h n) = binomialPValue n b h`. -/
theorem binomialPValue_eq_probabilityTheory_binomial (n h : ℕ) (b : I) :
    (ProbabilityTheory.binomial n b).real (Set.Icc h n) = binomialPValue n (b : ℝ) h := by
  have hset : (Set.Icc h n : Set ℕ) = ⋃ k ∈ Finset.Icc h n, ({k} : Set ℕ) := by
    ext k; simp
  rw [hset, Measure.real, MeasureTheory.measure_biUnion_finset
    (fun i _ j _ hij => Set.disjoint_singleton.mpr hij) (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
  unfold binomialPValue binomialPMF
  refine Finset.sum_congr rfl fun k _ => ?_
  exact ProbabilityTheory.binomial_real_singleton n k b

/-- `p_val(n, b, 0) = 1`. -/
theorem binomialPValue_zero (n : ℕ) (b : ℝ) : binomialPValue n b 0 = 1 := by
  unfold binomialPValue binomialPMF
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc]
  have hbin := add_pow b (1 - b) n
  have h1 : b + (1 - b) = 1 := by ring
  rw [h1, one_pow] at hbin
  trans (∑ m ∈ Finset.range (n + 1), b ^ m * (1 - b) ^ (n - m) * (n.choose m : ℝ))
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · exact hbin.symm

/-- `p_val(n, b, h) = 0` when `n < h`. -/
theorem binomialPValue_eq_zero_of_gt {n h : ℕ} (b : ℝ) (hlt : n < h) :
    binomialPValue n b h = 0 := by
  unfold binomialPValue
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem binomialPValue_nonneg {n h : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ binomialPValue n b h :=
  Finset.sum_nonneg fun _ _ => binomialPMF_nonneg hb0 hb1

/-- Antitonicity of `binomialPValue` in the observed hit count `h`. -/
theorem binomialPValue_antitone_hits {n h₁ h₂ : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hle : h₁ ≤ h₂) :
    binomialPValue n b h₂ ≤ binomialPValue n b h₁ := by
  unfold binomialPValue
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc hle le_rfl)
    fun _ _ _ => binomialPMF_nonneg hb0 hb1

/-- Pascal recurrence for the binomial upper tail:
`p_val(n + 1, b, h + 1) = b * p_val(n, b, h) + (1 - b) * p_val(n, b, h + 1)`. -/
theorem binomialPValue_succ_eq (n h : ℕ) (b : ℝ) :
    binomialPValue (n + 1) b (h + 1) =
      b * binomialPValue n b h + (1 - b) * binomialPValue n b (h + 1) := by
  unfold binomialPValue binomialPMF
  have hsplit :
      ∑ k ∈ Finset.Icc (h + 1) (n + 1),
        ((n + 1).choose k : ℝ) * b ^ k * (1 - b) ^ (n + 1 - k) =
      (∑ k ∈ Finset.Icc (h + 1) (n + 1),
        (n.choose (k - 1) : ℝ) * b ^ k * (1 - b) ^ (n + 1 - k)) +
      (∑ k ∈ Finset.Icc (h + 1) (n + 1),
        (n.choose k : ℝ) * b ^ k * (1 - b) ^ (n + 1 - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.choose_succ_succ, Nat.succ_sub_one, Nat.cast_add]
    ring
  rw [hsplit]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ hEq
      have h1 := (Finset.mem_Icc.mp hk₁).1
      have h2 := (Finset.mem_Icc.mp hk₂).1
      omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hsub : n + 1 - k = n - (k - 1) := by omega
      have hpow : b ^ k = b * b ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hsub, hpow]
      ring
  · rw [Finset.mul_sum]
    by_cases hle : h + 1 ≤ n
    · have hIcc : Finset.Icc (h + 1) (n + 1) = insert (n + 1) (Finset.Icc (h + 1) n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · have h1 : Finset.Icc (h + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h1, Finset.sum_empty]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkgt : n < k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [Nat.choose_eq_zero_of_lt hkgt]
      simp

/-- Stochastic monotonicity of the binomial upper tail: for `0 ≤ p₁ ≤ p₂ ≤ 1`,
`Pr[Bin(n, p₁) ≥ h] ≤ Pr[Bin(n, p₂) ≥ h]`. -/
theorem binomialPValue_mono_prob (n h : ℕ) {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (hp : p₁ ≤ p₂)
    (hp2 : p₂ ≤ 1) :
    binomialPValue n p₁ h ≤ binomialPValue n p₂ h := by
  induction n generalizing h with
  | zero =>
    cases h with
    | zero => simp [binomialPValue_zero]
    | succ h => simp [binomialPValue_eq_zero_of_gt]
  | succ n ih =>
    cases h with
    | zero => simp [binomialPValue_zero]
    | succ h =>
      rw [binomialPValue_succ_eq, binomialPValue_succ_eq]
      have hp1_le1 : p₁ ≤ 1 := le_trans hp hp2
      have hp2_ge0 : 0 ≤ p₂ := le_trans hp1 hp
      have h1 : binomialPValue n p₁ h ≤ binomialPValue n p₂ h := ih h
      have h2 : binomialPValue n p₁ (h + 1) ≤ binomialPValue n p₂ (h + 1) := ih (h + 1)
      have hanti : binomialPValue n p₂ (h + 1) ≤ binomialPValue n p₂ h :=
        binomialPValue_antitone_hits hp2_ge0 hp2 (Nat.le_succ h)
      have hstep1 :
          p₁ * binomialPValue n p₁ h + (1 - p₁) * binomialPValue n p₁ (h + 1) ≤
            p₁ * binomialPValue n p₂ h + (1 - p₁) * binomialPValue n p₂ (h + 1) := by
        nlinarith
      have hstep2 :
          p₁ * binomialPValue n p₂ h + (1 - p₁) * binomialPValue n p₂ (h + 1) ≤
            p₂ * binomialPValue n p₂ h + (1 - p₂) * binomialPValue n p₂ (h + 1) := by
        nlinarith
      linarith

/-- Rejection region `{k ∈ {0, ..., n} | p_val(n, b, k) ≤ α}` of the one-sided binomial test
(Appendix A.4, eqs. `eq:hyp`–`eq:pval`). -/
noncomputable def binomialRejectionRegion (n : ℕ) (b α : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun k => passesBinomialTest n b k α

/-- **Type-I error validity of the one-sided binomial test** (Appendix A.4,
eqs. `eq:hyp`–`eq:pval`): under any null parameter `p ≤ b` (`0 ≤ p ≤ b ≤ 1`) and any significance
level `α ≥ 0`, the probability of declaring PASS (`p_val(n, b, X) ≤ α`) is at most `α`. -/
theorem binomialTest_typeI_error_le (n : ℕ) {p b α : ℝ} (hp0 : 0 ≤ p) (hpb : p ≤ b)
    (hb1 : b ≤ 1) (hα : 0 ≤ α) :
    ∑ k ∈ binomialRejectionRegion n b α, binomialPMF n p k ≤ α := by
  classical
  unfold binomialRejectionRegion
  set S := (Finset.range (n + 1)).filter (fun k => passesBinomialTest n b k α)
  by_cases hne : S.Nonempty
  · set k₀ := S.min' hne
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hne
    have hk₀_pass : binomialPValue n b k₀ ≤ α := (Finset.mem_filter.mp hk₀_mem).2
    have hsub : S ⊆ Finset.Icc k₀ n := by
      intro k hk
      have hk_range : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Nat.lt_succ_iff.mp hk_range⟩
    have hp1 : p ≤ 1 := le_trans hpb hb1
    calc
      ∑ k ∈ S, binomialPMF n p k
          ≤ ∑ k ∈ Finset.Icc k₀ n, binomialPMF n p k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => binomialPMF_nonneg hp0 hp1
      _ = binomialPValue n p k₀ := rfl
      _ ≤ binomialPValue n b k₀ := binomialPValue_mono_prob n k₀ hp0 hpb hb1
      _ ≤ α := hk₀_pass
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact hα

/-! ### Algebraic Chernoff Upper Bound and Log Inequalities -/

/-- Algebraic Chernoff upper bound for the binomial upper tail: for any `b ∈ [0, 1]` and `t ≥ 1`,
`Pr[Bin(n, b) ≥ h] ≤ t⁻¹ ^ h * (t * b + (1 - b)) ^ n`. -/
theorem binomialPValue_le_chernoff (n h : ℕ) {b t : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ht : 1 ≤ t) :
    binomialPValue n b h ≤ t⁻¹ ^ h * (t * b + (1 - b)) ^ n := by
  have ht_pos : 0 < t := by linarith
  have h1b : 0 ≤ 1 - b := by linarith
  have hstep1 :
      binomialPValue n b h ≤
        t⁻¹ ^ h * ∑ k ∈ Finset.Icc h n, (n.choose k : ℝ) * (t * b) ^ k * (1 - b) ^ (n - k) := by
    rw [binomialPValue, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hhk : h ≤ k := (Finset.mem_Icc.mp hk).1
    have htk : 1 ≤ t ^ (k - h) := one_le_pow₀ ht
    have hpow : t⁻¹ ^ h * t ^ k = t ^ (k - h) := by
      rw [inv_pow, mul_comm, ← pow_sub₀ t ht_pos.ne' hhk]
    have hterm : (n.choose k : ℝ) * (t * b) ^ k * (1 - b) ^ (n - k) =
        t ^ k * binomialPMF n b k := by
      unfold binomialPMF; rw [mul_pow]; ring
    rw [hterm, ← mul_assoc, hpow]
    nlinarith [binomialPMF_nonneg (n := n) (k := k) hb0 hb1]
  have hsub : Finset.Icc h n ⊆ Finset.range (n + 1) := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  have hstep2 :
      ∑ k ∈ Finset.Icc h n, (n.choose k : ℝ) * (t * b) ^ k * (1 - b) ^ (n - k) ≤
        (t * b + (1 - b)) ^ n := by
    calc
      ∑ k ∈ Finset.Icc h n, (n.choose k : ℝ) * (t * b) ^ k * (1 - b) ^ (n - k)
          ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (t * b) ^ k * (1 - b) ^ (n - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (t * b + (1 - b)) ^ n := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))

/-- Elementary logarithm upper bound for `x ≥ 1`: `log x ≤ (x ^ 2 - 1) / (2 * x)`. -/
private lemma log_le_sq_sub_one_div_two_mul {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x ^ 2 - 1) / (2 * x) := by
  let f : ℝ → ℝ := fun u => (u ^ 2 - 1) / (2 * u) - Real.log u
  have hderiv : ∀ u : ℝ, 1 < u → HasDerivAt f ((u ^ 2 + 1) / (2 * u ^ 2) - u⁻¹) u := fun u hu1 => by
    have hu0 : u ≠ 0 := by linarith
    have hnum : HasDerivAt (fun v : ℝ => v ^ 2 - 1) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).sub_const 1
    have hden : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have hd1 : HasDerivAt (fun v : ℝ => (v ^ 2 - 1) / (2 * v)) ((u ^ 2 + 1) / (2 * u ^ 2)) u := by
      convert hnum.div hden (by positivity) using 1
      field_simp [hu0]; ring
    exact hd1.sub (Real.hasDerivAt_log hu0)
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · refine ContinuousOn.sub ?_ (Real.continuousOn_log.mono fun u hu => ?_)
      · exact ((continuousOn_pow 2).sub continuousOn_const).div
          (continuousOn_const.mul continuousOn_id) fun u hu => by
            have hu1 : (1 : ℝ) ≤ u := hu; linarith
      · have hu1 : (1 : ℝ) ≤ u := hu
        exact Set.mem_compl_singleton_iff.mpr (by linarith)
    · intro u hu
      have hu1 : (1 : ℝ) < u := by simpa [interior_Ici] using hu
      exact (hderiv u hu1).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu1 : (1 : ℝ) < u := by simpa [interior_Ici] using hu
      have hu0 : u ≠ 0 := by linarith
      rw [(hderiv u hu1).deriv]
      have hsq : (u ^ 2 + 1) / (2 * u ^ 2) - u⁻¹ = (u - 1) ^ 2 / (2 * u ^ 2) := by
        field_simp [hu0]; ring
      rw [hsq]
      positivity
  have h1 : f 1 ≤ f x := hmono (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) hx hx
  simp only [f, one_pow, sub_self, zero_div, Real.log_one] at h1
  linarith

/-- Elementary logarithm Padé inequality: `2 * (x - 1) / (x + 1) ≤ log x` for `x ≥ 1` and
`log x ≤ 2 * (x - 1) / (x + 1)` for `0 < x ≤ 1`. -/
private lemma two_mul_sub_one_div_add_one_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let f : ℝ → ℝ := fun u => Real.log u - 2 * (u - 1) / (u + 1)
  have hderiv : ∀ u : ℝ, 1 < u → HasDerivAt f (u⁻¹ - 4 / (u + 1) ^ 2) u := fun u hu1 => by
    have hu0 : u ≠ 0 := by linarith
    have hu_add : u + 1 ≠ 0 := by linarith
    have hnum : HasDerivAt (fun v : ℝ => 2 * (v - 1)) 2 u := by
      simpa using ((hasDerivAt_id u).sub_const 1).const_mul 2
    have hden : HasDerivAt (fun v : ℝ => v + 1) 1 u := by
      simpa using (hasDerivAt_id u).add_const 1
    have hd2 : HasDerivAt (fun v : ℝ => 2 * (v - 1) / (v + 1)) (4 / (u + 1) ^ 2) u := by
      convert hnum.div hden hu_add using 1
      field_simp [hu_add]; ring
    exact (Real.hasDerivAt_log hu0).sub hd2
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · refine ContinuousOn.sub (Real.continuousOn_log.mono fun u hu => ?_) ?_
      · have hu1 : (1 : ℝ) ≤ u := hu
        exact Set.mem_compl_singleton_iff.mpr (by linarith)
      · exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
          (continuousOn_id.add continuousOn_const) fun u hu => by
            have hu1 : (1 : ℝ) ≤ u := hu; linarith
    · intro u hu
      have hu1 : (1 : ℝ) < u := by simpa [interior_Ici] using hu
      exact (hderiv u hu1).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu1 : (1 : ℝ) < u := by simpa [interior_Ici] using hu
      have hu0 : u ≠ 0 := by linarith
      have hu_add : u + 1 ≠ 0 := by linarith
      rw [(hderiv u hu1).deriv]
      have hsq : u⁻¹ - 4 / (u + 1) ^ 2 = (u - 1) ^ 2 / (u * (u + 1) ^ 2) := by
        field_simp [hu0, hu_add]; ring
      rw [hsq]
      positivity
  have h1 : f 1 ≤ f x := hmono (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) hx hx
  simp only [f, Real.log_one, sub_self, mul_zero, zero_div] at h1
  linarith

private lemma log_le_two_mul_sub_one_div_add_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.log x ≤ 2 * (x - 1) / (x + 1) := by
  have hinv : 1 ≤ x⁻¹ := one_le_inv₀ hx0 |>.mpr hx1
  have h := two_mul_sub_one_div_add_one_le_log hinv
  rw [Real.log_inv] at h
  have heq : 2 * (x⁻¹ - 1) / (x⁻¹ + 1) = -(2 * (x - 1) / (x + 1)) := by
    have hx_add : x + 1 ≠ 0 := by linarith
    have hxinv_add : x⁻¹ + 1 ≠ 0 := by positivity
    field_simp [hx0.ne', hx_add, hxinv_add]
    ring
  linarith

/-- Logarithmic Chernoff bound: for `b ∈ [0, 1]` and `t ≥ 1`, letting `x = t * b + (1 - b)`,
`binomialPValue n b h ≤ exp (n * (x^2 - 1) / (2 * x) - h * (2 * (t - 1) / (t + 1)))`. -/
private lemma binomialPValue_le_exp_rat (n h : ℕ) {b t : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ht : 1 ≤ t) :
    let x := t * b + (1 - b)
    binomialPValue n b h ≤
      Real.exp ((n : ℝ) * ((x ^ 2 - 1) / (2 * x)) - (h : ℝ) * (2 * (t - 1) / (t + 1))) := by
  intro x
  have hx1 : 1 ≤ x := by simp only [x]; nlinarith
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have hch := binomialPValue_le_chernoff n h hb0 hb1 ht
  have hexp_eq :
      t⁻¹ ^ h * x ^ n = Real.exp ((n : ℝ) * Real.log x - (h : ℝ) * Real.log t) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hx0, Real.exp_log ht0,
      inv_pow, div_eq_inv_mul]
  rw [hexp_eq] at hch
  refine le_trans hch (Real.exp_le_exp.mpr ?_)
  have hlogx := log_le_sq_sub_one_div_two_mul hx1
  have hlogt := two_mul_sub_one_div_add_one_le_log ht
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  nlinarith

private lemma exp_neg_five_lt_one_hundredth : Real.exp (-5) < (1 : ℝ) / 100 := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

/-! ### Stirling–KL Lower Bound on Binomial Point Probabilities -/

/-- Upper Stirling bound: for `n ≥ 1`, `n ! ≤ √(2 * π * n) * (n / e)^n * exp(1 / (12 * n))`. -/
private lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      Real.sqrt (2 * π * n) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hst_pos : ∀ m : ℕ, 0 < Stirling.stirlingSeq (m + 1) := Stirling.stirlingSeq'_pos
  -- Telescope `log(s(n)) - log(s(n + m)) ≤ 1 / (12 * n)` for all `m`.
  have htele : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + m)
      have hpos1 : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((n + m + 1 : ℕ) : ℝ) := by positivity
      have hfrac :
          (1 : ℝ) / (12 * ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1)) =
            1 / (12 * ((n + m : ℕ) : ℝ)) - 1 / (12 * ((n + m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hpos1.ne', hpos2.ne']; ring
      have hstep' :
          Real.log (Stirling.stirlingSeq (n + m)) -
            Real.log (Stirling.stirlingSeq (n + (m + 1))) ≤
            1 / (12 * ((n + m : ℕ) : ℝ)) - 1 / (12 * ((n + (m + 1) : ℕ) : ℝ)) := by
        rw [hfrac] at hstep
        simpa [add_assoc] using hstep
      linarith
  have hbound_m : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ)) ≤
        Real.log (Stirling.stirlingSeq (m + n)) := fun m => by
    have h1 := htele m
    have hpos : (0 : ℝ) ≤ 1 / (12 * ((n + m : ℕ) : ℝ)) := by positivity
    rw [add_comm m n]
    linarith
  -- Pass to `m → ∞` using `Stirling.tendsto_stirlingSeq_sqrt_pi`.
  have htend : Filter.Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq (m + n)))
      Filter.atTop (nhds (Real.log (Real.sqrt π))) := by
    have hshift : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (m + n))
        Filter.atTop (nhds (Real.sqrt π)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat n)
    exact (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hshift
  have hlog_le : Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ)) ≤
      Real.log (Real.sqrt π) :=
    ge_of_tendsto' htend hbound_m
  have hst_n_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact hst_pos m
  have hst_le : Stirling.stirlingSeq n ≤ Real.sqrt π * Real.exp (1 / (12 * (n : ℝ))) := by
    have hexp := Real.exp_le_exp.mpr (show Real.log (Stirling.stirlingSeq n) ≤
      Real.log (Real.sqrt π) + 1 / (12 * (n : ℝ)) by linarith)
    rwa [Real.exp_log hst_n_pos, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)] at hexp
  have hdef : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n := by
    unfold Stirling.stirlingSeq
    have hden1 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
    have hden2 : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    field_simp [hden1, hden2]
  rw [hdef]
  have hsqrt : Real.sqrt (2 * π * (n : ℝ)) = Real.sqrt π * Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    congr 1; ring
  rw [hsqrt]
  have h1 : 0 ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ ((n : ℝ) / Real.exp 1) ^ n := by positivity
  calc
    Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n
        ≤ (Real.sqrt π * Real.exp (1 / (12 * (n : ℝ)))) *
            Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by gcongr
    _ = Real.sqrt π * Real.sqrt (2 * (n : ℝ)) *
          ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by ring

/-- **Stirling–KL lower bound for a binomial point probability**: for `0 < k < n` and `0 < b < 1`,
`binomialPMF n b k ≥ (2π k (n - k) / n)^{-1/2} * exp(-n * D_KL(k/n ‖ b) - 1/(12k) - 1/(12(n-k)))`.
-/
theorem binomialPMF_ge_stirling_kl {n k : ℕ} {b : ℝ} (hk0 : 0 < k) (hkn : k < n)
    (hb0 : 0 < b) (hb1 : b < 1) :
    let p := (k : ℝ) / (n : ℝ)
    let kl := p * Real.log (p / b) + (1 - p) * Real.log ((1 - p) / (1 - b))
    (Real.sqrt (2 * π * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)))⁻¹ *
        Real.exp (-(n : ℝ) * kl - 1 / (12 * (k : ℝ)) - 1 / (12 * ((n - k : ℕ) : ℝ))) ≤
      binomialPMF n b k := by
  intro p kl
  have hn_pos : 0 < n := lt_trans hk0 hkn
  have hnk_pos : 0 < n - k := by omega
  have h1b_pos : 0 < 1 - b := by linarith
  have hp_pos : 0 < p := by positivity
  have h1p_eq : 1 - p = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    simp only [p]
    rw [Nat.cast_sub hkn.le]
    field_simp [Nat.cast_ne_zero.mpr hn_pos.ne']
  have h1p_pos : 0 < 1 - p := by rw [h1p_eq]; positivity
  -- Express `n.choose k` via factorials
  have hchoose : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have hnat : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hkn.le
      linarith
    have hreal : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast hnat
    exact eq_div_of_mul_eq (by positivity) hreal
  -- Apply Stirling lower bound to `n!` and upper bounds to `k!` and `(n - k)!`
  have hst_n := Stirling.le_factorial_stirling n
  have hst_k := factorial_le_stirling_upper hk0
  have hst_nk := factorial_le_stirling_upper hnk_pos
  have hden_le :
      (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≤
        (Real.sqrt (2 * π * k) * ((k : ℝ) / Real.exp 1) ^ k * Real.exp (1 / (12 * (k : ℝ)))) *
        (Real.sqrt (2 * π * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
          Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) :=
    mul_le_mul hst_k hst_nk (by positivity) (by positivity)
  have hchoose_ge :
      (Real.sqrt (2 * π * n) * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Real.sqrt (2 * π * k) * ((k : ℝ) / Real.exp 1) ^ k * Real.exp (1 / (12 * (k : ℝ)))) *
        (Real.sqrt (2 * π * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
          Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) ≤
        (n.choose k : ℝ) := by
    rw [hchoose]
    exact div_le_div₀ (by positivity) hst_n (by positivity) hden_le
  -- Simplify the ratio of powers and square roots
  have hsqrt_ratio :
      Real.sqrt (2 * π * n) / (Real.sqrt (2 * π * k) * Real.sqrt (2 * π * ((n - k : ℕ) : ℝ))) =
        (Real.sqrt (2 * π * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)))⁻¹ := by
    have h1 : Real.sqrt (2 * π * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) =
        Real.sqrt (2 * π * k) * Real.sqrt (2 * π * ((n - k : ℕ) : ℝ)) / Real.sqrt (2 * π * n) := by
      have hpos_rhs : 0 ≤ Real.sqrt (2 * π * k) * Real.sqrt (2 * π * ((n - k : ℕ) : ℝ)) /
          Real.sqrt (2 * π * n) := by positivity
      rw [← Real.sqrt_sq hpos_rhs]
      congr 1
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr hn_pos.ne']
    rw [h1, inv_div]
  have hpow_ratio :
      ((n : ℝ) / Real.exp 1) ^ n /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) *
          b ^ k * (1 - b) ^ (n - k) =
        Real.exp (-(n : ℝ) * kl) := by
    have hexp_kl :
        Real.exp (-(n : ℝ) * kl) = (b / p) ^ k * ((1 - b) / (1 - p)) ^ (n - k) := by
      have harg : -(n : ℝ) * kl =
          (k : ℝ) * Real.log (b / p) + ((n - k : ℕ) : ℝ) * Real.log ((1 - b) / (1 - p)) := by
        simp only [kl]
        rw [show Real.log (b / p) = -Real.log (p / b) by rw [← Real.log_inv, inv_div],
          show Real.log ((1 - b) / (1 - p)) = -Real.log ((1 - p) / (1 - b)) by
            rw [← Real.log_inv, inv_div]]
        have hnk_p : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by
          rw [h1p_eq]; field_simp [Nat.cast_ne_zero.mpr hn_pos.ne']
        have hk_p : (k : ℝ) = (n : ℝ) * p := by
          simp only [p]; field_simp [Nat.cast_ne_zero.mpr hn_pos.ne']
        rw [hk_p, hnk_p]; ring
      rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (div_pos hb0 hp_pos), Real.exp_log (div_pos h1b_pos h1p_pos)]
    rw [hexp_kl]
    have hnsplit : ((n : ℝ) / Real.exp 1) ^ n =
        ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn.le]
    rw [hnsplit, h1p_eq]
    have hdiv1 : ((n : ℝ) / Real.exp 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k * b ^ k = (b / p) ^ k := by
      rw [← div_pow, ← mul_pow]
      congr 1
      simp only [p]
      field_simp [Real.exp_ne_zero, Nat.cast_ne_zero.mpr hn_pos.ne',
        Nat.cast_ne_zero.mpr hk0.ne']
    have hdiv2 : ((n : ℝ) / Real.exp 1) ^ (n - k) /
        (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) * (1 - b) ^ (n - k) =
        ((1 - b) / (((n - k : ℕ) : ℝ) / (n : ℝ))) ^ (n - k) := by
      rw [← div_pow, ← mul_pow]
      congr 1
      field_simp [Real.exp_ne_zero, Nat.cast_ne_zero.mpr hn_pos.ne',
        Nat.cast_ne_zero.mpr hnk_pos.ne']
    calc
      ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) *
          b ^ k * (1 - b) ^ (n - k)
          = (((n : ℝ) / Real.exp 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k * b ^ k) *
              (((n : ℝ) / Real.exp 1) ^ (n - k) /
                (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) * (1 - b) ^ (n - k)) := by ring
      _ = (b / p) ^ k * ((1 - b) / (((n - k : ℕ) : ℝ) / (n : ℝ))) ^ (n - k) := by
            rw [hdiv1, hdiv2]
  have hcombine :
      (Real.sqrt (2 * π * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)))⁻¹ *
          Real.exp (-(n : ℝ) * kl - 1 / (12 * (k : ℝ)) - 1 / (12 * ((n - k : ℕ) : ℝ))) =
        (Real.sqrt (2 * π * n) * ((n : ℝ) / Real.exp 1) ^ n) /
          ((Real.sqrt (2 * π * k) * ((k : ℝ) / Real.exp 1) ^ k * Real.exp (1 / (12 * (k : ℝ)))) *
          (Real.sqrt (2 * π * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) *
            Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) *
          b ^ k * (1 - b) ^ (n - k) := by
    rw [← hsqrt_ratio, Real.exp_sub, Real.exp_sub, ← hpow_ratio]
    have h1 : Real.exp (1 / (12 * (k : ℝ))) ≠ 0 := Real.exp_ne_zero _
    have h2 : Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))) ≠ 0 := Real.exp_ne_zero _
    ring
  rw [hcombine, binomialPMF]
  have hbp : 0 ≤ b ^ k * (1 - b) ^ (n - k) := by positivity
  calc
    _ = _ * (b ^ k * (1 - b) ^ (n - k)) := by ring
    _ ≤ (n.choose k : ℝ) * (b ^ k * (1 - b) ^ (n - k)) := mul_le_mul_of_nonneg_right hchoose_ge hbp
    _ = (n.choose k : ℝ) * b ^ k * (1 - b) ^ (n - k) := by ring

/-- Exact adjacent ratio between consecutive binomial probabilities. -/
private lemma binomialPMF_succ_eq {n k : ℕ} {b : ℝ} (hkn : k < n) (hb1 : b < 1) :
    binomialPMF n b (k + 1) =
      (((n - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (b / (1 - b)) * binomialPMF n b k := by
  unfold binomialPMF
  have hch : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
    have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
      have := Nat.choose_succ_right_eq n k
      linarith
    exact_mod_cast (by linarith : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
  have h1b : 1 - b ≠ 0 := by linarith
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hpow1b : (1 - b) ^ (n - k) = (1 - b) ^ (n - (k + 1)) * (1 - b) := by
    rw [hsub, pow_succ]
  rw [pow_succ, hpow1b]
  have hch' : (n.choose (k + 1) : ℝ) =
      (((n - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (n.choose k : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hk1, mul_comm, hch]
  rw [hch']
  field_simp [h1b, hk1]

/-- Geometric lower bound over `m` consecutive binomial terms when consecutive ratios are at least
`q ∈ [0, 1)`. -/
private lemma sum_binomialPMF_ge_geom {n h m : ℕ} {b q : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hbound : h + m ≤ n)
    (hratio : ∀ j < m, q ≤ (((n - (h + j) : ℕ) : ℝ) / ((h + j + 1 : ℕ) : ℝ)) * (b / (1 - b))) :
    binomialPMF n b h * ((1 - q ^ m) / (1 - q)) ≤
        ∑ j ∈ Finset.range m, binomialPMF n b (h + j) ∧
      q ^ m * binomialPMF n b h ≤ binomialPMF n b (h + m) := by
  have hpoint : ∀ j ≤ m, q ^ j * binomialPMF n b h ≤ binomialPMF n b (h + j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_lt : j < m := by omega
      have hkn : h + j < n := by omega
      rw [show h + (j + 1) = (h + j) + 1 by omega, binomialPMF_succ_eq hkn hb1, pow_succ']
      have hr := hratio j hj_lt
      have hpmf0 : 0 ≤ binomialPMF n b (h + j) := binomialPMF_nonneg hb0 hb1.le
      calc
        q * q ^ j * binomialPMF n b h = q * (q ^ j * binomialPMF n b h) := by ring
        _ ≤ q * binomialPMF n b (h + j) := mul_le_mul_of_nonneg_left (ih (by omega)) hq0
        _ ≤ (((n - (h + j) : ℕ) : ℝ) / ((h + j + 1 : ℕ) : ℝ)) * (b / (1 - b)) *
              binomialPMF n b (h + j) := mul_le_mul_of_nonneg_right hr hpmf0
  refine ⟨?_, hpoint m le_rfl⟩
  have hgeom : ∑ j ∈ Finset.range m, q ^ j = (1 - q ^ m) / (1 - q) := by
    have := geom_sum_eq hq1.ne m
    rw [this]
    have hqne : 1 - q ≠ 0 := by linarith
    have hqne' : q - 1 ≠ 0 := by linarith
    field_simp [hqne, hqne']
    ring
  calc
    binomialPMF n b h * ((1 - q ^ m) / (1 - q))
        = ∑ j ∈ Finset.range m, q ^ j * binomialPMF n b h := by
          rw [← Finset.sum_mul, hgeom, mul_comm]
    _ ≤ ∑ j ∈ Finset.range m, binomialPMF n b (h + j) :=
          Finset.sum_le_sum fun j hj => hpoint j (le_of_lt (Finset.mem_range.mp hj))

/-! ### Formal Certification of the Four `ibm_torino` Experiments (§4.3) -/

/-- Experiment 1 (`N = 15, t = 9, a = 7, r = 4`, §4.3 `main.tex:322`): with `n = 2048`,
`b = 132 / 512`, `h = 741`, the excess mass is `213 / 2048` (`≈ 0.104`) and the one-sided
binomial test passes at significance level `α = 0.01`. -/
theorem experiment_N15_passes :
    empiricalExcessMass 2048 (132 / 512) 741 = 213 / 2048 ∧
      passesBinomialTest 2048 (132 / 512) 741 (1 / 100) := by
  refine ⟨by unfold empiricalExcessMass empiricalHitRate; norm_num, ?_⟩
  unfold passesBinomialTest
  have h := binomialPValue_le_exp_rat 2048 741 (b := 132 / 512) (t := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hexp :
      Real.exp ((2048 : ℝ) * (((3 / 2 * (132 / 512) + (1 - 132 / 512)) ^ 2 - 1) /
          (2 * (3 / 2 * (132 / 512) + (1 - 132 / 512)))) -
        (741 : ℝ) * (2 * (3 / 2 - 1) / (3 / 2 + 1))) ≤ Real.exp (-5) := by
    apply Real.exp_le_exp.mpr
    norm_num
  exact le_trans h (le_trans hexp exp_neg_five_lt_one_hundredth.le)

/-- Experiment 2 (`N = 21, t = 11, a = 2, r = 6`, §4.3 `main.tex:332`): with `n = 4096`,
`b = 342 / 2048`, `h = 988`, the excess mass is `304 / 4096` (`≈ 0.074`) and the one-sided
binomial test passes at significance level `α = 0.01`. -/
theorem experiment_N21_passes :
    empiricalExcessMass 4096 (342 / 2048) 988 = 304 / 4096 ∧
      passesBinomialTest 4096 (342 / 2048) 988 (1 / 100) := by
  refine ⟨by unfold empiricalExcessMass empiricalHitRate; norm_num, ?_⟩
  unfold passesBinomialTest
  have h := binomialPValue_le_exp_rat 4096 988 (b := 342 / 2048) (t := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hexp :
      Real.exp ((4096 : ℝ) * (((3 / 2 * (342 / 2048) + (1 - 342 / 2048)) ^ 2 - 1) /
          (2 * (3 / 2 * (342 / 2048) + (1 - 342 / 2048)))) -
        (988 : ℝ) * (2 * (3 / 2 - 1) / (3 / 2 + 1))) ≤ Real.exp (-5) := by
    apply Real.exp_le_exp.mpr
    norm_num
  exact le_trans h (le_trans hexp exp_neg_five_lt_one_hundredth.le)

/-- Experiment 4 (`N = 35, t = 10, a = 8, r = 4`, §4.3 `main.tex:354`): with `n = 4096`,
`b = 260 / 1024`, `h = 1144`, the excess mass is `104 / 4096` (`≈ 0.0254`) and the one-sided
binomial test passes at significance level `α = 0.01`. -/
theorem experiment_N35_a8_passes :
    empiricalExcessMass 4096 (260 / 1024) 1144 = 104 / 4096 ∧
      passesBinomialTest 4096 (260 / 1024) 1144 (1 / 100) := by
  refine ⟨by unfold empiricalExcessMass empiricalHitRate; norm_num, ?_⟩
  unfold passesBinomialTest
  have h := binomialPValue_le_exp_rat 4096 1144 (b := 260 / 1024) (t := 9 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  have hexp :
      Real.exp ((4096 : ℝ) * (((9 / 8 * (260 / 1024) + (1 - 260 / 1024)) ^ 2 - 1) /
          (2 * (9 / 8 * (260 / 1024) + (1 - 260 / 1024)))) -
        (1144 : ℝ) * (2 * (9 / 8 - 1) / (9 / 8 + 1))) ≤ Real.exp (-5) := by
    apply Real.exp_le_exp.mpr
    norm_num
  exact le_trans h (le_trans hexp exp_neg_five_lt_one_hundredth.le)

/-- Experiment 3 (`N = 35, t = 10, a = 4, r = 6`, §4.3 `main.tex:344`): with `n = 4096`,
`b = 174 / 1024`, `h = 751`, the excess mass is `55 / 4096` (`≈ 0.0134`) and the one-sided
binomial test FAILS at significance level `α = 0.01` (`p_val > 0.01`). -/
theorem experiment_N35_a4_fails :
    empiricalExcessMass 4096 (174 / 1024) 751 = 55 / 4096 ∧
      ¬ passesBinomialTest 4096 (174 / 1024) 751 (1 / 100) := by
  refine ⟨by unfold empiricalExcessMass empiricalHitRate; norm_num, ?_⟩
  unfold passesBinomialTest
  push Not
  -- Step 1: Stirling–KL lower bound on the leading term `binomialPMF 4096 (174/1024) 751`
  have hst := binomialPMF_ge_stirling_kl (n := 4096) (k := 751) (b := 174 / 1024)
    (by omega) (by omega) (by norm_num) (by norm_num)
  -- Bound the KL exponent from above using our two elementary log bounds
  have hlog1 : Real.log (((751 : ℝ) / 4096) / (174 / 1024)) ≤
      ((((751 : ℝ) / 4096) / (174 / 1024)) ^ 2 - 1) /
        (2 * (((751 : ℝ) / 4096) / (174 / 1024))) :=
    log_le_sq_sub_one_div_two_mul (by norm_num)
  have hlog2 : Real.log ((1 - (751 : ℝ) / 4096) / (1 - 174 / 1024)) ≤
      2 * ((1 - (751 : ℝ) / 4096) / (1 - 174 / 1024) - 1) /
        ((1 - (751 : ℝ) / 4096) / (1 - 174 / 1024) + 1) :=
    log_le_two_mul_sub_one_div_add_one (by norm_num) (by norm_num)
  have hexp_arg :
      -(2.64 : ℝ) ≤
        -(4096 : ℝ) * (((751 : ℝ) / 4096) * Real.log (((751 : ℝ) / 4096) / (174 / 1024)) +
          (1 - (751 : ℝ) / 4096) * Real.log ((1 - (751 : ℝ) / 4096) / (1 - 174 / 1024))) -
        1 / (12 * (751 : ℝ)) - 1 / (12 * ((4096 - 751 : ℕ) : ℝ)) := by
    have hnorm : ((4096 - 751 : ℕ) : ℝ) = 3345 := by norm_num
    rw [hnorm]
    nlinarith
  -- Upper bound `exp (2.64) = (exp (0.66))^4 < 14.05` via `Real.exp_bound`
  have hexp_066 : Real.exp (66 / 100 : ℝ) < 1936 / 1000 := by
    have hb := Real.exp_bound (x := (66 / 100 : ℝ)) (by norm_num) (n := 5) (by omega)
    have hle := (abs_le.mp hb).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at hle
    linarith
  have hexp_264 : Real.exp (2.64 : ℝ) < 14.05 := by
    have h4 : (2.64 : ℝ) = (4 : ℕ) * (66 / 100 : ℝ) := by norm_num
    rw [h4, Real.exp_nat_mul]
    have hpow : Real.exp (66 / 100 : ℝ) ^ 4 < (1936 / 1000 : ℝ) ^ 4 := by gcongr
    norm_num at hpow
    linarith
  have hexp_lb : (14.05 : ℝ)⁻¹ ≤
      Real.exp (-(4096 : ℝ) * (((751 : ℝ) / 4096) * Real.log (((751 : ℝ) / 4096) / (174 / 1024)) +
        (1 - (751 : ℝ) / 4096) * Real.log ((1 - (751 : ℝ) / 4096) / (1 - 174 / 1024))) -
        1 / (12 * (751 : ℝ)) - 1 / (12 * ((4096 - 751 : ℕ) : ℝ))) := by
    calc
      (14.05 : ℝ)⁻¹ ≤ (Real.exp (2.64 : ℝ))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) hexp_264.le
      _ = Real.exp (-(2.64 : ℝ)) := (Real.exp_neg _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hexp_arg
  -- Upper bound `sqrt(2 * π * 751 * 3345 / 4096) < 62.1`
  have hsqrt_lt : Real.sqrt (2 * π * (751 : ℝ) * ((4096 - 751 : ℕ) : ℝ) / (4096 : ℝ)) < 62.1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hpi : π < 3.1416 := Real.pi_lt_d4
    have hnorm : ((4096 - 751 : ℕ) : ℝ) = 3345 := by norm_num
    rw [hnorm]
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (2 * π * (751 : ℝ) * ((4096 - 751 : ℕ) : ℝ) / (4096 : ℝ)) :=
    Real.sqrt_pos.mpr (by have := Real.pi_pos; norm_num; positivity)
  have hpmf751_lb : (62.1 * 14.05 : ℝ)⁻¹ < binomialPMF 4096 (174 / 1024) 751 := by
    have hinv_sqrt : (62.1 : ℝ)⁻¹ <
        (Real.sqrt (2 * π * (751 : ℝ) * ((4096 - 751 : ℕ) : ℝ) / (4096 : ℝ)))⁻¹ :=
      inv_strictAnti₀ hsqrt_pos hsqrt_lt
    calc
      (62.1 * 14.05 : ℝ)⁻¹ = (62.1 : ℝ)⁻¹ * (14.05 : ℝ)⁻¹ := mul_inv _ _
      _ < (Real.sqrt (2 * π * (751 : ℝ) * ((4096 - 751 : ℕ) : ℝ) / (4096 : ℝ)))⁻¹ *
            (14.05 : ℝ)⁻¹ := mul_lt_mul_of_pos_right hinv_sqrt (by norm_num)
      _ ≤ (Real.sqrt (2 * π * (751 : ℝ) * ((4096 - 751 : ℕ) : ℝ) / (4096 : ℝ)))⁻¹ *
            Real.exp (-(4096 : ℝ) * (((751 : ℝ) / 4096) *
                Real.log (((751 : ℝ) / 4096) / (174 / 1024)) +
              (1 - (751 : ℝ) / 4096) * Real.log ((1 - (751 : ℝ) / 4096) / (1 - 174 / 1024))) -
              1 / (12 * (751 : ℝ)) - 1 / (12 * ((4096 - 751 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_lb (by positivity)
      _ ≤ binomialPMF 4096 (174 / 1024) 751 := hst
  -- Step 2: Four-block geometric lower bound on terms `751..782` (32 terms, exponents = 8)
  have hratio_step : ∀ (a c : ℕ) (q : ℝ), a + 8 ≤ 4096 →
      q ≤ ((4096 - (a + 7) : ℕ) : ℝ) / ((a + 8 : ℕ) : ℝ) * ((174 / 1024) / (1 - 174 / 1024)) →
      ∀ j < 8, q ≤ ((4096 - (a + j) : ℕ) : ℝ) / ((a + j + 1 : ℕ) : ℝ) *
        ((174 / 1024) / (1 - 174 / 1024)) := fun a _ q _ hq j hj => by
    have hnum : ((4096 - (a + 7) : ℕ) : ℝ) ≤ ((4096 - (a + j) : ℕ) : ℝ) := by
      exact_mod_cast (show 4096 - (a + 7) ≤ 4096 - (a + j) by omega)
    have hden : ((a + j + 1 : ℕ) : ℝ) ≤ ((a + 8 : ℕ) : ℝ) := by
      exact_mod_cast (show a + j + 1 ≤ a + 8 by omega)
    have hdiv : ((4096 - (a + 7) : ℕ) : ℝ) / ((a + 8 : ℕ) : ℝ) ≤
        ((4096 - (a + j) : ℕ) : ℝ) / ((a + j + 1 : ℕ) : ℝ) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    linarith [mul_le_mul_of_nonneg_right hdiv
      (by norm_num : (0 : ℝ) ≤ (174 / 1024) / (1 - 174 / 1024))]
  have hblk1 := sum_binomialPMF_ge_geom (n := 4096) (h := 751) (m := 8) (b := 174 / 1024)
    (q := 90 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (hratio_step 751 0 (90 / 100) (by omega) (by norm_num))
  have hblk2 := sum_binomialPMF_ge_geom (n := 4096) (h := 759) (m := 8) (b := 174 / 1024)
    (q := 88 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (hratio_step 759 0 (88 / 100) (by omega) (by norm_num))
  have hblk3 := sum_binomialPMF_ge_geom (n := 4096) (h := 767) (m := 8) (b := 174 / 1024)
    (q := 87 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (hratio_step 767 0 (87 / 100) (by omega) (by norm_num))
  have hblk4 := sum_binomialPMF_ge_geom (n := 4096) (h := 775) (m := 8) (b := 174 / 1024)
    (q := 86 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (hratio_step 775 0 (86 / 100) (by omega) (by norm_num))
  have hrange_Ico : ∀ a : ℕ,
      ∑ j ∈ Finset.range 8, binomialPMF 4096 (174 / 1024) (a + j) =
        ∑ k ∈ Finset.Ico a (a + 8), binomialPMF 4096 (174 / 1024) k := fun a => by
    refine Finset.sum_bij (fun j _ => a + j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
    · intro _ _ _ _ h; omega
    · intro k hk
      have := Finset.mem_Ico.mp hk
      exact ⟨k - a, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum_le :
      (∑ j ∈ Finset.range 8, binomialPMF 4096 (174 / 1024) (751 + j)) +
        (∑ j ∈ Finset.range 8, binomialPMF 4096 (174 / 1024) (759 + j)) +
        (∑ j ∈ Finset.range 8, binomialPMF 4096 (174 / 1024) (767 + j)) +
        (∑ j ∈ Finset.range 8, binomialPMF 4096 (174 / 1024) (775 + j)) ≤
        binomialPValue 4096 (174 / 1024) 751 := by
    rw [hrange_Ico 751, hrange_Ico 759, hrange_Ico 767, hrange_Ico 775]
    rw [Finset.sum_Ico_consecutive _ (by omega : 751 ≤ 759) (by omega : 759 ≤ 767),
      Finset.sum_Ico_consecutive _ (by omega : 751 ≤ 767) (by omega : 767 ≤ 775),
      Finset.sum_Ico_consecutive _ (by omega : 751 ≤ 775) (by omega : 775 ≤ 783)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp hk).1, by have := (Finset.mem_Ico.mp hk).2; omega⟩)
      fun _ _ _ => binomialPMF_nonneg (by norm_num) (by norm_num)
  set p0 := binomialPMF 4096 (174 / 1024) 751
  have hp0 : 0 ≤ p0 := binomialPMF_nonneg (by norm_num) (by norm_num)
  have hp759 : (90 / 100 : ℝ) ^ 8 * p0 ≤ binomialPMF 4096 (174 / 1024) 759 := by
    simpa [p0] using hblk1.2
  have hp767 : (88 / 100 : ℝ) ^ 8 * ((90 / 100 : ℝ) ^ 8 * p0) ≤
      binomialPMF 4096 (174 / 1024) 767 :=
    le_trans (mul_le_mul_of_nonneg_left hp759 (by positivity)) (by simpa using hblk2.2)
  have hp775 : (87 / 100 : ℝ) ^ 8 * ((88 / 100 : ℝ) ^ 8 * ((90 / 100 : ℝ) ^ 8 * p0)) ≤
      binomialPMF 4096 (174 / 1024) 775 :=
    le_trans (mul_le_mul_of_nonneg_left hp767 (by positivity)) (by simpa using hblk3.2)
  set c1 : ℝ := (1 - (90 / 100 : ℝ) ^ 8) / (1 - 90 / 100)
  set c2 : ℝ := (90 / 100 : ℝ) ^ 8 * ((1 - (88 / 100 : ℝ) ^ 8) / (1 - 88 / 100))
  set c3 : ℝ := (90 / 100 : ℝ) ^ 8 * (88 / 100 : ℝ) ^ 8 *
    ((1 - (87 / 100 : ℝ) ^ 8) / (1 - 87 / 100))
  set c4 : ℝ := (90 / 100 : ℝ) ^ 8 * (88 / 100 : ℝ) ^ 8 * (87 / 100 : ℝ) ^ 8 *
    ((1 - (86 / 100 : ℝ) ^ 8) / (1 - 86 / 100))
  have ht1 : p0 * c1 ≤ ∑ j ∈ Finset.range 8, binomialPMF 4096 (174 / 1024) (751 + j) := hblk1.1
  have ht2 : p0 * c2 ≤ ∑ j ∈ Finset.range 8, binomialPMF 4096 (174 / 1024) (759 + j) := by
    calc p0 * c2 = ((90 / 100 : ℝ) ^ 8 * p0) * ((1 - (88 / 100 : ℝ) ^ 8) / (1 - 88 / 100)) := by
          simp only [c2]; ring
      _ ≤ binomialPMF 4096 (174 / 1024) 759 * ((1 - (88 / 100 : ℝ) ^ 8) / (1 - 88 / 100)) :=
          mul_le_mul_of_nonneg_right hp759 (by norm_num)
      _ ≤ _ := hblk2.1
  have ht3 : p0 * c3 ≤ ∑ j ∈ Finset.range 8, binomialPMF 4096 (174 / 1024) (767 + j) := by
    calc p0 * c3 = ((88 / 100 : ℝ) ^ 8 * ((90 / 100 : ℝ) ^ 8 * p0)) *
            ((1 - (87 / 100 : ℝ) ^ 8) / (1 - 87 / 100)) := by simp only [c3]; ring
      _ ≤ binomialPMF 4096 (174 / 1024) 767 * ((1 - (87 / 100 : ℝ) ^ 8) / (1 - 87 / 100)) :=
          mul_le_mul_of_nonneg_right hp767 (by norm_num)
      _ ≤ _ := hblk3.1
  have ht4 : p0 * c4 ≤ ∑ j ∈ Finset.range 8, binomialPMF 4096 (174 / 1024) (775 + j) := by
    calc p0 * c4 = ((87 / 100 : ℝ) ^ 8 * ((88 / 100 : ℝ) ^ 8 * ((90 / 100 : ℝ) ^ 8 * p0))) *
            ((1 - (86 / 100 : ℝ) ^ 8) / (1 - 86 / 100)) := by simp only [c4]; ring
      _ ≤ binomialPMF 4096 (174 / 1024) 775 * ((1 - (86 / 100 : ℝ) ^ 8) / (1 - 86 / 100)) :=
          mul_le_mul_of_nonneg_right hp775 (by norm_num)
      _ ≤ _ := hblk4.1
  have hcoef : (9 : ℝ) ≤ c1 + c2 + c3 + c4 := by
    simp only [c1, c2, c3, c4]
    norm_num
  have hfinal : (1 : ℝ) / 100 < p0 * 9 := by
    have h9 : (1 : ℝ) / 100 < (62.1 * 14.05 : ℝ)⁻¹ * 9 := by norm_num
    linarith [mul_lt_mul_of_pos_right hpmf751_lb (by norm_num : (0 : ℝ) < 9)]
  have hmono : p0 * 9 ≤ p0 * (c1 + c2 + c3 + c4) := mul_le_mul_of_nonneg_left hcoef hp0
  linarith

end Papers.arxiv_2512_15330
