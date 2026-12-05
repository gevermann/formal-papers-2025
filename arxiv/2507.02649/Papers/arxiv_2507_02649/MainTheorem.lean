module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan, "Restricted
   Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices",
   arXiv:2507.02649v1, https://arxiv.org/abs/2507.02649v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02649.Concentration
public import Papers.arxiv_2507_02649.Covering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic

/-!
# Sample Complexity Bound for the Restricted Quasiconvexity Isometry Property (Theorem 3.1)

Formalization of Theorem 3.1 (`RQIP Theorem`, lines 433–592) from Sunder Ram Krishnan,
*Restricted Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices*
(`arXiv:2507.02649`):

1. **Binomial coefficient bound**: $\binom{N}{k} \le \left(\frac{e N}{k}\right)^k$ for
   $1 \le k \le N$ (`choose_le_exp_mul_div_pow`, line 590).
2. **Deterministic $\varepsilon$-net and coordinate-axis perturbation bound**:
   `isRQIPFor_of_net_and_axes` shows that if empirical fractional $p$-moments concentrate within
   relative tolerance $\delta/6$ on an internal $\varepsilon$-net of $\mathbb{B}_{\alpha,k}^N$
   ($\varepsilon = (\delta/3)^{1/p}$) and on the $N$ standard basis vectors $e_1, \dots, e_N$,
   then $\Omega$ satisfies $(\delta, k)$-RQIP (`IsRQIPFor`).
3. **Sample complexity threshold and Theorem 3.1**: `rqipSampleThreshold` defines the threshold
   $\left(\frac{2 C_{\mathrm{con}}}{\eta} C_{\mathrm{net}}^k (3/\delta)^{k/p}
   (eN/k)^k\right)^{1/c_{\mathrm{con}}}$,
   and `rqip_theorem_explicit` / `rqip_theorem` prove that when $M$ exceeds this threshold
   together with the concentration threshold $M_0$ of Lemma 2.2, an $M \times N$ matrix $\Omega$
   with i.i.d. $S\alpha S(\gamma)$ entries satisfies $(\delta, k)$-RQIP with probability at least
   $1 - \eta$.
4. **Threshold necessity witness**: `rqip_threshold_omitted_counterexample` constructs an
   explicit counterexample showing that without the $M > M_0$ condition of Lemma 2.2, valid
   Lemma 2.2 constants $(C_{\mathrm{con}}, c_{\mathrm{con}})$ admit $M = 1$ with failure
   probability strictly exceeding $\eta$.

## Main declarations

- `Papers.«arxiv-2507.02649».choose_le_exp_mul_div_pow`
- `Papers.«arxiv-2507.02649».isRQIPFor_of_net_and_axes`
- `Papers.«arxiv-2507.02649».rqipSampleThreshold`
- `Papers.«arxiv-2507.02649».rqip_theorem_explicit`
- `Papers.«arxiv-2507.02649».rqip_theorem`
- `Papers.«arxiv-2507.02649».rqip_threshold_omitted_counterexample`

## Source correspondence

- `sample.tex`: Theorem 3.1 (`RQIP Theorem`, lines 433–439) and
  its proof (lines 440–592).

## Formalization notes

See `README.md#formalization-notes` for two discrepancies in Theorem 3.1 (`sample.tex`
lines 433–496): (i) omission of the Lemma 2.2 threshold $M > M_0$ from the displayed theorem
statement despite explicit invocation in lines 444, 462, and 481 (witnessed by
`rqip_threshold_omitted_counterexample`), and (ii) a quantifier-swap step in Step 3 (lines 481–496)
repaired here via a uniform coordinate-axis union bound (`isRQIPFor_of_net_and_axes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2507_02649

/-! ### 1. Binomial bound and finite subadditivity helpers -/

section Helpers

/-- Elementary binomial coefficient upper bound
$\binom{N}{k} \le \left(\frac{e N}{k}\right)^k$ for $1 \le k \le N$ (`sample.tex`, line 590). -/
theorem choose_le_exp_mul_div_pow {k N : ℕ} (hk1 : 1 ≤ k) :
    (Nat.choose N k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : Nat.choose N k * k.factorial ≤ N ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N k
  have hdesc_real : (Nat.choose N k : ℝ) * (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast hdesc
  have hexp_term : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    exact hsingle.trans (hsum.trans_eq hexp_k)
  calc (Nat.choose N k : ℝ)
      ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := (le_div_iff₀ hfact_pos).mpr hdesc_real
    _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * ((N : ℝ) / (k : ℝ)) ^ k := by
        rw [div_pow]
        field_simp [hk_pos.ne', hfact_pos.ne']
    _ ≤ (Real.exp 1) ^ k * ((N : ℝ) / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right hexp_term (by positivity)
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow, mul_div_assoc]

private lemma rpow_add_le_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [Real.zero_rpow hr0.ne']
  rcases hb.eq_or_lt with rfl | hb'
  · simp [Real.zero_rpow hr0.ne']
  have hab : 0 < a + b := add_pos ha' hb'
  have ha1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hb1 : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ r := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos ha' hab) ha1 hr1
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ r := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hb' hab) hb1 hr1
  have hsum : 1 ≤ (a / (a + b)) ^ r + (b / (a + b)) ^ r := by
    have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
    linarith
  rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
    one_le_div (Real.rpow_pos_of_pos hab r)] at hsum
  exact hsum

private lemma rpow_sum_le_sum_rpow {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {ι : Type*}
    (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih : (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, (f i) ^ r :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hstep : (f a + ∑ i ∈ s, f i) ^ r ≤ (f a) ^ r + (∑ i ∈ s, f i) ^ r :=
      rpow_add_le_add_rpow hfa hfs hr0 hr1
    linarith

private lemma abs_sum_rpow_le_sum_abs_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) :
    |∑ i ∈ s, a i| ^ p ≤ ∑ i ∈ s, |a i| ^ p := by
  have h1 : |∑ i ∈ s, a i| ^ p ≤ (∑ i ∈ s, |a i|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs a s) hp0.le
  have h2 : (∑ i ∈ s, |a i|) ^ p ≤ ∑ i ∈ s, |a i| ^ p :=
    rpow_sum_le_sum_rpow hp0 hp1 s fun i _ ↦ abs_nonneg (a i)
  linarith

private lemma abs_rpow_sub_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (a b : ℝ) :
    |(|a| ^ p - |b| ^ p)| ≤ |a - b| ^ p := by
  rw [abs_le]
  have h1 : |a| ^ p ≤ |a - b| ^ p + |b| ^ p := by
    calc |a| ^ p = |(a - b) + b| ^ p := by ring_nf
      _ ≤ (|a - b| + |b|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (a - b) b) hp0.le
      _ ≤ |a - b| ^ p + |b| ^ p :=
          rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0 hp1
  have h2 : |b| ^ p ≤ |a - b| ^ p + |a| ^ p := by
    calc |b| ^ p = |(b - a) + a| ^ p := by ring_nf
      _ ≤ (|b - a| + |a|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (b - a) a) hp0.le
      _ ≤ |b - a| ^ p + |a| ^ p :=
          rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0 hp1
      _ = |a - b| ^ p + |a| ^ p := by rw [abs_sub_comm]
  constructor <;> linarith

private lemma sum_abs_rpow_le_card_rpow_mul_lpQuasiNorm_rpow {α p : ℝ} (hp0 : 0 < p) (hpα : p < α)
    {J : Type*} [Fintype J] (S : Finset J) (z : J → ℝ) :
    ∑ j ∈ S, |z j| ^ p ≤ (S.card : ℝ) ^ (1 - p / α) * (lpQuasiNorm α z) ^ p := by
  have hα0 : 0 < α := hp0.trans hpα
  have hq₁ : 1 < α / p := (one_lt_div hp0).mpr hpα
  have hαp_pos : 0 < α - p := sub_pos.mpr hpα
  have hconj : Real.HolderConjugate (α / p) (α / (α - p)) := by
    refine ⟨?_, by positivity, by positivity⟩
    simp only [inv_one, inv_div]
    field_simp [hα0.ne']
    ring
  have hholder := Real.inner_le_Lp_mul_Lq S (fun j ↦ |z j| ^ p) (fun _ ↦ (1 : ℝ)) hconj
  have hlhs : ∑ j ∈ S, |z j| ^ p * 1 = ∑ j ∈ S, |z j| ^ p := by
    refine Finset.sum_congr rfl fun j _ ↦ mul_one _
  rw [hlhs] at hholder
  have hterm1 :
      (∑ j ∈ S, |(|z j| ^ p)| ^ (α / p)) ^ (1 / (α / p)) ≤ (lpQuasiNorm α z) ^ p := by
    have hsum1 : ∑ j ∈ S, |(|z j| ^ p)| ^ (α / p) ≤ (lpQuasiNorm α z) ^ α := by
      calc ∑ j ∈ S, |(|z j| ^ p)| ^ (α / p)
          = ∑ j ∈ S, |z j| ^ α := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
              ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne']
        _ ≤ ∑ j : J, |z j| ^ α :=
            Finset.sum_le_univ_sum_of_nonneg fun j ↦ Real.rpow_nonneg (abs_nonneg _) α
        _ = (lpQuasiNorm α z) ^ α := (lpQuasiNorm_rpow hα0.ne' z).symm
    calc (∑ j ∈ S, |(|z j| ^ p)| ^ (α / p)) ^ (1 / (α / p))
        ≤ ((lpQuasiNorm α z) ^ α) ^ (1 / (α / p)) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hsum1 (by positivity)
      _ = (lpQuasiNorm α z) ^ p := by
          rw [← Real.rpow_mul (lpQuasiNorm_nonneg α z), one_div, inv_div,
            mul_div_cancel₀ _ hα0.ne']
  have hterm2 :
      (∑ _ ∈ S, |(1 : ℝ)| ^ (α / (α - p))) ^ (1 / (α / (α - p))) =
        (S.card : ℝ) ^ (1 - p / α) := by
    have hsum2 : ∑ _ ∈ S, |(1 : ℝ)| ^ (α / (α - p)) = (S.card : ℝ) := by
      simp [abs_one, Real.one_rpow]
    rw [hsum2, one_div, inv_div]
    congr 1
    field_simp [hα0.ne']
  calc ∑ j ∈ S, |z j| ^ p
      ≤ (∑ j ∈ S, |(|z j| ^ p)| ^ (α / p)) ^ (1 / (α / p)) *
          (∑ _ ∈ S, |(1 : ℝ)| ^ (α / (α - p))) ^ (1 / (α / (α - p))) := hholder
    _ ≤ (lpQuasiNorm α z) ^ p * (S.card : ℝ) ^ (1 - p / α) :=
        mul_le_mul hterm1 hterm2.le
          (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
          (Real.rpow_nonneg (lpQuasiNorm_nonneg α z) p)
    _ = (S.card : ℝ) ^ (1 - p / α) * (lpQuasiNorm α z) ^ p := mul_comm _ _

private lemma sum_abs_rpow_sub_sparse_le {α p : ℝ} (hp0 : 0 < p) (hpα : p < α)
    {N k : ℕ} {x x₀ : Fin N → ℝ} (hx : Matrix.IsSparseVec k x) (hx₀ : Matrix.IsSparseVec k x₀) :
    ∑ j : Fin N, |(x - x₀) j| ^ p ≤
      ((2 * k : ℕ) : ℝ) ^ (1 - p / α) * (lpQuasiNorm α (x - x₀)) ^ p := by
  let S : Finset (Fin N) := Matrix.sparseSupport x ∪ Matrix.sparseSupport x₀
  have hsum_eq : ∑ j : Fin N, |(x - x₀) j| ^ p = ∑ j ∈ S, |(x - x₀) j| ^ p := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_).symm
    have hjx : x j = 0 := by
      by_contra hne
      exact hjS (Finset.mem_union_left _ (Matrix.mem_sparseSupport_iff.mpr hne))
    have hjx₀ : x₀ j = 0 := by
      by_contra hne
      exact hjS (Finset.mem_union_right _ (Matrix.mem_sparseSupport_iff.mpr hne))
    simp [hjx, hjx₀, Real.zero_rpow hp0.ne']
  have hcard : S.card ≤ 2 * k := by
    calc S.card ≤ (Matrix.sparseSupport x).card + (Matrix.sparseSupport x₀).card :=
          Finset.card_union_le _ _
      _ ≤ k + k := add_le_add (Matrix.isSparseVec_iff_card_sparseSupport_le.mp hx)
          (Matrix.isSparseVec_iff_card_sparseSupport_le.mp hx₀)
      _ = 2 * k := by omega
  have hα0 : 0 < α := hp0.trans hpα
  have hexp_nonneg : 0 ≤ 1 - p / α := sub_nonneg.mpr ((div_le_one hα0).mpr hpα.le)
  calc ∑ j : Fin N, |(x - x₀) j| ^ p
      = ∑ j ∈ S, |(x - x₀) j| ^ p := hsum_eq
    _ ≤ (S.card : ℝ) ^ (1 - p / α) * (lpQuasiNorm α (x - x₀)) ^ p :=
        sum_abs_rpow_le_card_rpow_mul_lpQuasiNorm_rpow hp0 hpα S (x - x₀)
    _ ≤ ((2 * k : ℕ) : ℝ) ^ (1 - p / α) * (lpQuasiNorm α (x - x₀)) ^ p :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) hexp_nonneg)
          (Real.rpow_nonneg (lpQuasiNorm_nonneg α _) p)

private lemma one_sub_rpow_le_of_sphere_close {α p ε : ℝ} (hp0 : 0 < p) (hpα : p < α)
    (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1) {N : ℕ} {x x₀ : Fin N → ℝ}
    (hx : lpQuasiNorm α x = 1) (hx₀ : lpQuasiNorm α x₀ ≤ 1)
    (hdiff : lpQuasiNorm α (x - x₀) ≤ ε) :
    1 - ε ^ p ≤ (lpQuasiNorm α x₀) ^ p ∧ (lpQuasiNorm α x₀) ^ p ≤ 1 := by
  have hα0 : 0 < α := hp0.trans hpα
  have hr_nonneg : 0 ≤ lpQuasiNorm α x₀ := lpQuasiNorm_nonneg α x₀
  refine ⟨?_, Real.rpow_le_one hr_nonneg hx₀ hp0.le⟩
  have hsum_x : ∑ j : Fin N, |x j| ^ α = 1 := by
    rw [← lpQuasiNorm_rpow hα0.ne' x, hx, Real.one_rpow]
  have hsum_x₀ : ∑ j : Fin N, |x₀ j| ^ α = (lpQuasiNorm α x₀) ^ α :=
    (lpQuasiNorm_rpow hα0.ne' x₀).symm
  have hsum_diff : ∑ j : Fin N, |(x - x₀) j| ^ α ≤ ε ^ α := by
    rw [← lpQuasiNorm_rpow hα0.ne' (x - x₀)]
    exact Real.rpow_le_rpow (lpQuasiNorm_nonneg α _) hdiff hα0.le
  have h1_le : 1 ≤ (lpQuasiNorm α x₀) ^ α + ε ^ α := by
    calc (1 : ℝ) = ∑ j : Fin N, |x j| ^ α := hsum_x.symm
      _ ≤ ∑ j : Fin N, (|x₀ j| ^ α + |(x - x₀) j| ^ α) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have heq : x j = x₀ j + (x - x₀) j := by simp
          calc |x j| ^ α = |x₀ j + (x - x₀) j| ^ α := by rw [heq]
            _ ≤ (|x₀ j| + |(x - x₀) j|) ^ α :=
                Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hα0.le
            _ ≤ |x₀ j| ^ α + |(x - x₀) j| ^ α :=
                rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hα0 hα1.le
      _ = (lpQuasiNorm α x₀) ^ α + ∑ j : Fin N, |(x - x₀) j| ^ α := by
          rw [Finset.sum_add_distrib, hsum_x₀]
      _ ≤ (lpQuasiNorm α x₀) ^ α + ε ^ α := add_le_add le_rfl hsum_diff
  have hεα_lt1 : ε ^ α < 1 := Real.rpow_lt_one hε0.le hε1 hα0
  have hq0 : 0 < p / α := div_pos hp0 hα0
  have hq1 : p / α ≤ 1 := (div_le_one hα0).mpr hpα.le
  have hsub_le : 1 - ε ^ p ≤ (1 - ε ^ α) ^ (p / α) := by
    have hconv : (1 : ℝ) ≤ (1 - ε ^ α) ^ (p / α) + (ε ^ α) ^ (p / α) := by
      calc (1 : ℝ) = ((1 - ε ^ α) + ε ^ α) ^ (p / α) := by ring_nf; rw [Real.one_rpow]
        _ ≤ (1 - ε ^ α) ^ (p / α) + (ε ^ α) ^ (p / α) :=
            rpow_add_le_add_rpow (by linarith) (Real.rpow_nonneg hε0.le _) hq0 hq1
    have hpow_eq : (ε ^ α) ^ (p / α) = ε ^ p := by
      rw [← Real.rpow_mul hε0.le, mul_div_cancel₀ _ hα0.ne']
    rw [hpow_eq] at hconv
    linarith
  calc 1 - ε ^ p
      ≤ (1 - ε ^ α) ^ (p / α) := hsub_le
    _ ≤ ((lpQuasiNorm α x₀) ^ α) ^ (p / α) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hq0.le
    _ = (lpQuasiNorm α x₀) ^ p := by
        rw [← Real.rpow_mul hr_nonneg, mul_div_cancel₀ _ hα0.ne']

end Helpers

/-! ### 2. Deterministic $\varepsilon$-net and coordinate-axis perturbation argument -/

section DeterministicNet

/-- Deterministic net-to-sphere perturbation lemma (`sample.tex`, Step 3, lines 464–496):
if `N_net` is an internal $(\delta / (3 (2k)^{1 - p/\alpha}))^{1/p}$-net of
$\mathbb{B}_{\alpha,k}^N$ and $\Omega$ has empirical fractional $p$-moment deviation at most
$(\delta/6) C_{\alpha,p} \gamma^p$ on every $x_0 \in \mathcal{N}$ and on every standard basis
vector $e_j$, then $\Omega$ satisfies `IsRQIPFor Ω α γ p δ k`. -/
theorem isRQIPFor_of_net_and_axes {M N k : ℕ} {α γ p δ : ℝ}
    (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1) (hγ : 0 < γ) (hk1 : 1 ≤ k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N_net : Finset (Fin N → ℝ)}
    (hnet : IsLpQuasiNet α
      ((δ / (3 * ((2 * k : ℕ) : ℝ) ^ (1 - p / α))) ^ (1 / p)) (sparseLpBall α k N) N_net)
    {Ω : Matrix (Fin M) (Fin N) ℝ}
    (hΩ_net : ∀ x₀ ∈ N_net,
      |empiricalFracMoment Ω p x₀ - sasMomentConst α p * (γ * lpQuasiNorm α x₀) ^ p| ≤
        (δ / 6) * sasMomentConst α p * γ ^ p)
    (hΩ_axes : ∀ j : Fin N,
      |empiricalFracMoment Ω p (Pi.single j 1) - sasMomentConst α p * γ ^ p| ≤
        (δ / 6) * sasMomentConst α p * γ ^ p) :
    IsRQIPFor Ω α γ p δ k := by
  have hα0 : 0 < α := hp0.trans hpα
  have hα2 : α ≤ 2 := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hC_pos : 0 < sasMomentConst α p := sasMomentConst_pos hp0 hpα hα2
  have hγp_pos : 0 < γ ^ p := Real.rpow_pos_of_pos hγ p
  let C_supp : ℝ := ((2 * k : ℕ) : ℝ) ^ (1 - p / α)
  have h2k_gt1 : (1 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < 2 * k)
  have hexp_pos : 0 < 1 - p / α := sub_pos.mpr ((div_lt_one hα0).mpr hpα)
  have hCsupp_gt1 : 1 < C_supp := Real.one_lt_rpow h2k_gt1 hexp_pos
  have hCsupp_pos : 0 < C_supp := zero_lt_one.trans hCsupp_gt1
  let ε : ℝ := (δ / (3 * C_supp)) ^ (1 / p)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hε_base_lt1 : δ / (3 * C_supp) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hε1 : ε < 1 := Real.rpow_lt_one (by positivity) hε_base_lt1 (one_div_pos.mpr hp0)
  have hεp : ε ^ p = δ / (3 * C_supp) := by
    dsimp [ε]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hεp_le : ε ^ p ≤ δ / 3 := by
    rw [hεp]
    exact div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
  have hCsupp_εp : C_supp * ε ^ p = δ / 3 := by
    rw [hεp]
    field_simp [hCsupp_pos.ne']
  rw [isRQIPFor_iff_sphere Ω hα0 hγ.le hp0 k]
  intro x hx
  obtain ⟨x₀, hx₀_net, hx₀_dist⟩ := hnet.2 x (sparseLpSphere_subset_sparseLpBall hx)
  have hx₀_mem := mem_sparseLpBall_iff.mp (hnet.1 x₀ hx₀_net)
  have hx₀_ball : lpQuasiNorm α x₀ ≤ 1 := hx₀_mem.1
  set r : ℝ := lpQuasiNorm α x₀
  obtain ⟨hrp_lo, hrp_hi⟩ :=
    one_sub_rpow_le_of_sphere_close hp0 hpα hα1 hε0 hε1 hx.1 hx₀_ball hx₀_dist
  have hnet_center :
      |empiricalFracMoment Ω p x₀ - sasMomentConst α p * γ ^ p| ≤
        (δ / 6 + ε ^ p) * sasMomentConst α p * γ ^ p := by
    have hscale : sasMomentConst α p * (γ * r) ^ p = r ^ p * (sasMomentConst α p * γ ^ p) := by
      rw [mul_comm γ r, Real.mul_rpow (lpQuasiNorm_nonneg α x₀) hγ.le]
      ring
    have htri :
        |empiricalFracMoment Ω p x₀ - sasMomentConst α p * γ ^ p| ≤
          |empiricalFracMoment Ω p x₀ - sasMomentConst α p * (γ * r) ^ p| +
            |sasMomentConst α p * (γ * r) ^ p - sasMomentConst α p * γ ^ p| := by
      calc |empiricalFracMoment Ω p x₀ - sasMomentConst α p * γ ^ p|
          = |(empiricalFracMoment Ω p x₀ - sasMomentConst α p * (γ * r) ^ p) +
              (sasMomentConst α p * (γ * r) ^ p - sasMomentConst α p * γ ^ p)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hdiff_exp :
        |sasMomentConst α p * (γ * r) ^ p - sasMomentConst α p * γ ^ p| ≤
          ε ^ p * sasMomentConst α p * γ ^ p := by
      rw [hscale,
        show r ^ p * (sasMomentConst α p * γ ^ p) - sasMomentConst α p * γ ^ p =
            (r ^ p - 1) * (sasMomentConst α p * γ ^ p) by ring,
        abs_mul, abs_of_pos (mul_pos hC_pos hγp_pos), abs_of_nonpos (by linarith)]
      nlinarith [mul_pos hC_pos hγp_pos]
    calc |empiricalFracMoment Ω p x₀ - sasMomentConst α p * γ ^ p|
        ≤ (δ / 6) * sasMomentConst α p * γ ^ p + ε ^ p * sasMomentConst α p * γ ^ p :=
          htri.trans (add_le_add (hΩ_net x₀ hx₀_net) hdiff_exp)
      _ = (δ / 6 + ε ^ p) * sasMomentConst α p * γ ^ p := by ring
  set z : Fin N → ℝ := x - x₀
  have hdiff_emp :
      |empiricalFracMoment Ω p x - empiricalFracMoment Ω p x₀| ≤ empiricalFracMoment Ω p z := by
    rw [empiricalFracMoment_def, empiricalFracMoment_def, empiricalFracMoment_def,
      ← mul_sub, abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M)),
      ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg M))
    calc |∑ i : Fin M, (|(Ω.mulVec x) i| ^ p - |(Ω.mulVec x₀) i| ^ p)|
        ≤ ∑ i : Fin M, |(|(Ω.mulVec x) i| ^ p - |(Ω.mulVec x₀) i| ^ p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin M, |(Ω.mulVec x) i - (Ω.mulVec x₀) i| ^ p :=
          Finset.sum_le_sum fun i _ ↦ abs_rpow_sub_rpow_le hp0 hp1 _ _
      _ = ∑ i : Fin M, |(Ω.mulVec z) i| ^ p := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub : (Ω.mulVec x) i - (Ω.mulVec x₀) i = (Ω.mulVec z) i := by
            simp [z, Matrix.mulVec_sub]
          rw [hsub]
  have hz_row : ∀ i : Fin M, |(Ω.mulVec z) i| ^ p ≤ ∑ j : Fin N, |z j| ^ p * |Ω i j| ^ p := by
    intro i
    have hmul : (Ω.mulVec z) i = ∑ j : Fin N, Ω i j * z j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul]
    calc |∑ j : Fin N, Ω i j * z j| ^ p
        ≤ ∑ j : Fin N, |Ω i j * z j| ^ p := abs_sum_rpow_le_sum_abs_rpow hp0 hp1 Finset.univ _
      _ = ∑ j : Fin N, |z j| ^ p * |Ω i j| ^ p := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]
  have h_axis_eq : ∀ j : Fin N,
      empiricalFracMoment Ω p (Pi.single j 1) = (1 / (M : ℝ)) * ∑ i : Fin M, |Ω i j| ^ p := by
    intro j
    rw [empiricalFracMoment_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hz_sum_le : ∑ j : Fin N, |z j| ^ p ≤ δ / 3 := by
    calc ∑ j : Fin N, |z j| ^ p
        ≤ C_supp * (lpQuasiNorm α z) ^ p :=
          sum_abs_rpow_sub_sparse_le hp0 hpα hx.2 hx₀_mem.2
      _ ≤ C_supp * ε ^ p :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (lpQuasiNorm_nonneg α z) hx₀_dist hp0.le) hCsupp_pos.le
      _ = δ / 3 := hCsupp_εp
  have hz_emp :
      empiricalFracMoment Ω p z ≤ (δ / 3) * ((1 + δ / 6) * sasMomentConst α p * γ ^ p) := by
    calc empiricalFracMoment Ω p z
        = (1 / (M : ℝ)) * ∑ i : Fin M, |(Ω.mulVec z) i| ^ p := empiricalFracMoment_def Ω p z
      _ ≤ (1 / (M : ℝ)) * ∑ i : Fin M, ∑ j : Fin N, |z j| ^ p * |Ω i j| ^ p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hz_row i)
            (one_div_nonneg.mpr (Nat.cast_nonneg M))
      _ = ∑ j : Fin N, |z j| ^ p * empiricalFracMoment Ω p (Pi.single j 1) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [h_axis_eq j, ← Finset.mul_sum]
          ring
      _ ≤ ∑ j : Fin N, |z j| ^ p * ((1 + δ / 6) * sasMomentConst α p * γ ^ p) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hax := (abs_le.mp (hΩ_axes j)).2
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) p)
          linarith
      _ = (∑ j : Fin N, |z j| ^ p) * ((1 + δ / 6) * sasMomentConst α p * γ ^ p) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (δ / 3) * ((1 + δ / 6) * sasMomentConst α p * γ ^ p) :=
          mul_le_mul_of_nonneg_right hz_sum_le (by positivity)
  have htot :
      |empiricalFracMoment Ω p x - sasMomentConst α p * γ ^ p| ≤
        (δ / 6 + ε ^ p + (δ / 3) * (1 + δ / 6)) * sasMomentConst α p * γ ^ p := by
    have htri :
        |empiricalFracMoment Ω p x - sasMomentConst α p * γ ^ p| ≤
          |empiricalFracMoment Ω p x - empiricalFracMoment Ω p x₀| +
            |empiricalFracMoment Ω p x₀ - sasMomentConst α p * γ ^ p| := by
      calc |empiricalFracMoment Ω p x - sasMomentConst α p * γ ^ p|
          = |(empiricalFracMoment Ω p x - empiricalFracMoment Ω p x₀) +
              (empiricalFracMoment Ω p x₀ - sasMomentConst α p * γ ^ p)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    calc |empiricalFracMoment Ω p x - sasMomentConst α p * γ ^ p|
        ≤ empiricalFracMoment Ω p z + (δ / 6 + ε ^ p) * sasMomentConst α p * γ ^ p :=
          htri.trans (add_le_add hdiff_emp hnet_center)
      _ ≤ (δ / 3) * ((1 + δ / 6) * sasMomentConst α p * γ ^ p) +
            (δ / 6 + ε ^ p) * sasMomentConst α p * γ ^ p :=
          add_le_add hz_emp le_rfl
      _ = (δ / 6 + ε ^ p + (δ / 3) * (1 + δ / 6)) * sasMomentConst α p * γ ^ p := by ring
  have hcoeff : δ / 6 + ε ^ p + (δ / 3) * (1 + δ / 6) ≤ δ := by
    nlinarith
  exact htot.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff hC_pos.le) hγp_pos.le)

end DeterministicNet

/-! ### 3. Sample complexity threshold and Theorem 3.1 (`RQIP Theorem`) -/

section RQIPTheorem

/-- Sample complexity lower bound
$\left(\frac{2 C_{\mathrm{con}}}{\eta} C_{\mathrm{net}}^k
\left(\frac{3 (2k)^{1 - p/\alpha}}{\delta}\right)^{k/p}
\left(\frac{e N}{k}\right)^k\right)^{1/c_{\mathrm{con}}}$
from Theorem 3.1 (`sample.tex`, line 436) of `arXiv:2507.02649` with the sharp $2k$-sparse
$\ell_p$-to-$\ell_\alpha$ support factor $(2k)^{1 - p/\alpha}$ in the net radius. -/
def rqipSampleThreshold (C_con c_con C_net δ η α p : ℝ) (k N : ℕ) : ℝ :=
  ((2 * C_con / η) * C_net ^ k *
    (3 * ((2 * k : ℕ) : ℝ) ^ (1 - p / α) / δ) ^ ((k : ℝ) / p) *
    (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k) ^ (1 / c_con)

private lemma aemeasurable_empiricalFracMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {Ω_rand : Ω → Matrix (Fin M) (Fin N) ℝ}
    (h_meas : ∀ (i : Fin M) (j : Fin N), AEMeasurable (fun ω ↦ Ω_rand ω i j) P)
    (p : ℝ) (v : Fin N → ℝ) :
    AEMeasurable (fun ω ↦ empiricalFracMoment (Ω_rand ω) p v) P := by
  simp_rw [empiricalFracMoment_def]
  refine AEMeasurable.const_mul ?_ _
  refine Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin M)) fun i _ ↦ ?_
  have hrow : AEMeasurable (fun ω ↦ ((Ω_rand ω).mulVec v) i) P := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin N)) fun j _ ↦
      (h_meas i j).mul_const _
  exact (continuous_abs.measurable.comp_aemeasurable hrow).pow_const p

private lemma prob_bad_vec_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N : ℕ} {α γ p ε' : ℝ}
    (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1) (hγ : 0 < γ) (hε' : 0 < ε')
    {Ω_rand : Ω → Matrix (Fin M) (Fin N) ℝ}
    (h_indep : iIndepFun (fun (ij : Fin M × Fin N) ω ↦ Ω_rand ω ij.1 ij.2) P)
    (h_law : ∀ (i : Fin M) (j : Fin N),
      HasLaw (fun ω ↦ Ω_rand ω i j) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P)
    (hM_large : conThreshold ε' α p γ < (M : ℝ))
    {v : Fin N → ℝ} (hv : lpQuasiNorm α v ≤ 1) :
    P.real {ω | ε' < |empiricalFracMoment (Ω_rand ω) p v -
        sasMomentConst α p * (γ * lpQuasiNorm α v) ^ p|} ≤
      conConst α p γ * (M : ℝ) ^ (-conExponent α p) := by
  have hα0 : 0 < α := hp0.trans hpα
  have hα2 : α < 2 := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := (conThreshold_pos ε' α p γ).trans hM_large
  have hM : 0 < M := Nat.cast_pos.mp hMpos
  by_cases hv0 : v = 0
  · subst hv0
    have hempty :
        {ω | ε' < |empiricalFracMoment (Ω_rand ω) p 0 -
          sasMomentConst α p * (γ * lpQuasiNorm α (0 : Fin N → ℝ)) ^ p|} = ∅ := by
      ext ω
      simp [empiricalFracMoment_zero _ hp0.ne', lpQuasiNorm_zero hα0.ne',
        Real.zero_rpow hp0.ne', hε'.not_gt]
    rw [hempty, measureReal_empty]
    have hC := conConst_pos hp0 hpα hγ
    positivity
  · set r : ℝ := lpQuasiNorm α v
    have hr_pos : 0 < r := lt_of_le_of_ne (lpQuasiNorm_nonneg α v)
      (Ne.symm (mt (lpQuasiNorm_eq_zero_iff hα0).mp hv0))
    have hrp_le1 : r ^ p ≤ 1 := Real.rpow_le_one hr_pos.le hv hp0.le
    set u : Fin N → ℝ := r⁻¹ • v
    have hu_norm : lpQuasiNorm α u = 1 := by
      rw [lpQuasiNorm_smul hα0, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    have hvu : v = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    let Y : Fin M → Ω → ℝ := fun i ω ↦ ((Ω_rand ω).mulVec u) i
    have hY_indep : iIndepFun Y P :=
      iIndepFun_row_dotProduct (fun i j ↦ (h_law i j).aemeasurable) h_indep u
    have hY_law : ∀ i : Fin M,
        HasLaw (Y i) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P := by
      intro i
      have hl := hasLaw_row_dotProduct_stableMeasure hα0 hα2.le hγ.le h_indep h_law u i
      have hsc : (⟨γ * lpQuasiNorm α u, mul_nonneg hγ.le (lpQuasiNorm_nonneg α u)⟩ : ℝ≥0) =
          ⟨γ, hγ.le⟩ := by
        ext; simp [hu_norm]
      rwa [hsc] at hl
    have hY_mean : ∫ ω', |Y ⟨0, hM⟩ ω'| ^ p ∂P = sasMomentConst α p * γ ^ p := by
      have hm := (hY_law ⟨0, hM⟩).integral_abs_sub_rpow_stableMeasure ⟨hα0, hα2.le⟩ hp0 hpα
      simp only [sub_zero] at hm
      rw [hm, sasMomentConst_def]
      change γ ^ p * 2 ^ p * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 - p / α) /
          (√Real.pi * Real.Gamma (1 - p / 2)) =
        2 ^ p * Real.Gamma ((p + 1) / 2) * Real.Gamma (1 - p / α) /
          (√Real.pi * Real.Gamma (1 - p / 2)) * γ ^ p
      ring
    have hcon := concentration_empirical_frac_moment_explicit hp0 hpα hα1 hγ hε' hY_indep hY_law
      hM_large
    rw [hY_mean] at hcon
    have hsub :
        {ω | ε' < |empiricalFracMoment (Ω_rand ω) p v -
            sasMomentConst α p * (γ * r) ^ p|} ⊆
          {ω | ε' < |(1 / (M : ℝ)) * ∑ i : Fin M, |Y i ω| ^ p -
              sasMomentConst α p * γ ^ p|} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have hscale_emp : empiricalFracMoment (Ω_rand ω) p v =
          r ^ p * ((1 / (M : ℝ)) * ∑ i : Fin M, |Y i ω| ^ p) := by
        rw [hvu, empiricalFracMoment_smul, abs_of_pos hr_pos, empiricalFracMoment_def]
      have hscale_exp : sasMomentConst α p * (γ * r) ^ p =
          r ^ p * (sasMomentConst α p * γ ^ p) := by
        rw [mul_comm γ r, Real.mul_rpow hr_pos.le hγ.le]
        ring
      rw [hscale_emp, hscale_exp, ← mul_sub, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hr_pos p)] at hω
      exact lt_of_lt_of_le hω (mul_le_of_le_one_left (abs_nonneg _) hrp_le1)
    exact (measureReal_mono hsub).trans hcon

/-- Explicit-constant form of Theorem 3.1 (`RQIP Theorem`, lines 433–439 of
`arXiv:2507.02649`): for an $M \times N$ random matrix $\Omega$ with i.i.d.
$S\alpha S(\gamma)$ entries ($0 < p < \alpha < 1$, $\gamma > 0$), $1 \le k \le N$, and
$\delta, \eta \in (0, 1)$, if $M$ satisfies both `rqipSampleThreshold` and the Lemma 2.2
threshold `conThreshold`, then $\Omega$ satisfies $(\delta, k)$-RQIP (`IsRQIPFor` and
`IsRQIP`) with probability at least $1 - \eta$. -/
theorem rqip_theorem_explicit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N k : ℕ} {α γ p δ η : ℝ}
    (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (_hη1 : η < 1)
    {Ω_rand : Ω → Matrix (Fin M) (Fin N) ℝ}
    (h_indep : iIndepFun (fun (ij : Fin M × Fin N) ω ↦ Ω_rand ω ij.1 ij.2) P)
    (h_law : ∀ (i : Fin M) (j : Fin N),
      HasLaw (fun ω ↦ Ω_rand ω i j) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P)
    (hM_sample :
      rqipSampleThreshold (conConst α p γ) (conExponent α p) (netConst α) δ η α p k N ≤ (M : ℝ))
    (hM_con : conThreshold ((δ / 6) * sasMomentConst α p * γ ^ p) α p γ < (M : ℝ)) :
    1 - η ≤ P.real {ω | IsRQIPFor (Ω_rand ω) α γ p δ k} ∧
      1 - η ≤ P.real {ω | IsRQIP (Ω_rand ω) α γ δ k} := by
  have hα0 : 0 < α := hp0.trans hpα
  have hα2 : α ≤ 2 := by linarith
  have hC_pos : 0 < sasMomentConst α p := sasMomentConst_pos hp0 hpα hα2
  have hγp_pos : 0 < γ ^ p := Real.rpow_pos_of_pos hγ p
  let ε' : ℝ := (δ / 6) * sasMomentConst α p * γ ^ p
  have hε' : 0 < ε' := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := (conThreshold_pos ε' α p γ).trans hM_con
  let C_supp : ℝ := ((2 * k : ℕ) : ℝ) ^ (1 - p / α)
  have h2k_gt1 : (1 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < 2 * k)
  have hexp_pos : 0 < 1 - p / α := sub_pos.mpr ((div_lt_one hα0).mpr hpα)
  have hCsupp_gt1 : 1 < C_supp := Real.one_lt_rpow h2k_gt1 hexp_pos
  have hCsupp_pos : 0 < C_supp := zero_lt_one.trans hCsupp_gt1
  let ε : ℝ := (δ / (3 * C_supp)) ^ (1 / p)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hε_base_lt1 : δ / (3 * C_supp) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hε1 : ε < 1 := Real.rpow_lt_one (by positivity) hε_base_lt1 (one_div_pos.mpr hp0)
  obtain ⟨N_net, hnet, hnet_card⟩ := exists_sparseLpBall_net hα0 hα1 hε0 hε1 hkN
  let axes : Finset (Fin N → ℝ) := Finset.univ.image fun j : Fin N ↦ Pi.single j (1 : ℝ)
  let V : Finset (Fin N → ℝ) := N_net ∪ axes
  have hV_ball : ∀ v ∈ V, lpQuasiNorm α v ≤ 1 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvN | hvA
    · exact (mem_sparseLpBall_iff.mp (hnet.1 v hvN)).1
    · rcases Finset.mem_image.mp hvA with ⟨j, _, rfl⟩
      rw [lpQuasiNorm_def]
      have hsum : ∑ i : Fin N, |(Pi.single j (1 : ℝ) : Fin N → ℝ) i| ^ α = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij, Real.zero_rpow hα0.ne']
        · intro hj_not
          exact (hj_not (Finset.mem_univ j)).elim
      rw [hsum, Real.one_rpow]
  let BadUnion : Set Ω :=
    ⋃ v ∈ V, {ω | ε' < |empiricalFracMoment (Ω_rand ω) p v -
      sasMomentConst α p * (γ * lpQuasiNorm α v) ^ p|}
  have hbad_compl_sub : BadUnionᶜ ⊆ {ω | IsRQIPFor (Ω_rand ω) α γ p δ k} := by
    intro ω hω
    simp only [BadUnion, mem_compl_iff, mem_iUnion₂, mem_ofPred_eq, not_exists, not_lt] at hω
    refine isRQIPFor_of_net_and_axes hp0 hpα hα1 hγ hk1 hδ0 hδ1 hnet
      (fun x₀ hx₀ ↦ hω x₀ (Finset.mem_union_left _ hx₀))
      (fun j ↦ ?_)
    have hj_mem : (Pi.single j 1 : Fin N → ℝ) ∈ V :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hnorm1 : lpQuasiNorm α (Pi.single j (1 : ℝ) : Fin N → ℝ) = 1 := by
      rw [lpQuasiNorm_def]
      have hsum : ∑ i : Fin N, |(Pi.single j (1 : ℝ) : Fin N → ℝ) i| ^ α = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij, Real.zero_rpow hα0.ne']
        · intro hj_not
          exact (hj_not (Finset.mem_univ j)).elim
      rw [hsum, Real.one_rpow]
    simpa only [hnorm1, mul_one] using hω _ hj_mem
  have hunion_bound :
      P.real BadUnion ≤ (V.card : ℝ) * (conConst α p γ * (M : ℝ) ^ (-conExponent α p)) := by
    calc P.real BadUnion
        ≤ ∑ v ∈ V, P.real {ω | ε' < |empiricalFracMoment (Ω_rand ω) p v -
            sasMomentConst α p * (γ * lpQuasiNorm α v) ^ p|} :=
          measureReal_biUnion_finset_le V _
      _ ≤ ∑ _ ∈ V, conConst α p γ * (M : ℝ) ^ (-conExponent α p) :=
          Finset.sum_le_sum fun v hv ↦
            prob_bad_vec_le hp0 hpα hα1 hγ hε' h_indep h_law hM_con (hV_ball v hv)
      _ = (V.card : ℝ) * (conConst α p γ * (M : ℝ) ^ (-conExponent α p)) := by
          simp
  have hnet_div : netConst α / ε = netConst α * (3 * C_supp / δ) ^ (1 / p) := by
    dsimp [ε]
    rw [div_eq_mul_inv, ← Real.inv_rpow (by positivity), inv_div]
  have hnet_pow :
      (netConst α / ε) ^ k = (netConst α) ^ k * (3 * C_supp / δ) ^ ((k : ℝ) / p) := by
    rw [hnet_div, mul_pow, ← Real.rpow_natCast ((3 * C_supp / δ) ^ (1 / p)) k,
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  have hnet_card2 :
      (N_net.card : ℝ) ≤ (netConst α) ^ k * (3 * C_supp / δ) ^ ((k : ℝ) / p) *
        (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
    calc (N_net.card : ℝ)
        ≤ (netConst α / ε) ^ k * (Nat.choose N k : ℝ) := hnet_card
      _ ≤ (netConst α / ε) ^ k * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow hk1)
            (pow_nonneg (div_nonneg (netConst_pos α).le hε0.le) k)
      _ = (netConst α) ^ k * (3 * C_supp / δ) ^ ((k : ℝ) / p) *
            (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by rw [hnet_pow]
  have hN_le :
      (N : ℝ) ≤ (netConst α) ^ k * (3 * C_supp / δ) ^ ((k : ℝ) / p) *
        (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
    have hk_pos' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hk_le_exp : (k : ℝ) ≤ (Real.exp 1) ^ k := by
      have h1 : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
      have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
      exact h1.trans_eq h2
    have hNk_ge1 : (1 : ℝ) ≤ (N : ℝ) / (k : ℝ) :=
      (one_le_div hk_pos').mpr (Nat.cast_le.mpr hkN)
    have hNk_pow : (N : ℝ) / (k : ℝ) ≤ ((N : ℝ) / (k : ℝ)) ^ k :=
      le_self_pow₀ hNk_ge1 (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1))
    have hpow_ge : (N : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
      calc (N : ℝ) = (k : ℝ) * ((N : ℝ) / (k : ℝ)) := (mul_div_cancel₀ _ hk_pos'.ne').symm
        _ ≤ (Real.exp 1) ^ k * ((N : ℝ) / (k : ℝ)) ^ k :=
            mul_le_mul hk_le_exp hNk_pow (by positivity) (by positivity)
        _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow, mul_div_assoc]
    have hCnet_ge1 : 1 ≤ (netConst α) ^ k := by
      have hC1 : 1 ≤ netConst α := by
        rw [netConst_def]
        have hqt := one_le_quasiTriangleConst hα0 hα1.le
        nlinarith
      exact one_le_pow₀ hC1
    have hδ_ge1 : 1 ≤ (3 * C_supp / δ) ^ ((k : ℝ) / p) :=
      Real.one_le_rpow (by rw [le_div_iff₀ hδ0]; nlinarith) (by positivity)
    calc (N : ℝ)
        ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := hpow_ge
      _ = 1 * 1 * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by ring
      _ ≤ (netConst α) ^ k * (3 * C_supp / δ) ^ ((k : ℝ) / p) *
            (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hCnet_ge1 hδ_ge1 zero_le_one (by positivity)) (by positivity)
  have hV_card :
      (V.card : ℝ) ≤ 2 * (netConst α) ^ k * (3 * C_supp / δ) ^ ((k : ℝ) / p) *
        (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
    have hcard_nat : V.card ≤ N_net.card + axes.card := Finset.card_union_le N_net axes
    have haxes_nat : axes.card ≤ N := by
      calc axes.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
        _ = N := Finset.card_fin N
    have hcard_r : (V.card : ℝ) ≤ (N_net.card : ℝ) + (N : ℝ) := by
      exact_mod_cast hcard_nat.trans (Nat.add_le_add_left haxes_nat _)
    linarith
  have hc_pos : 0 < conExponent α p := conExponent_pos hp0 hpα
  have hCcon_pos : 0 < conConst α p γ := conConst_pos hp0 hpα hγ
  have hCnet_pos : 0 < netConst α := netConst_pos α
  have hNpos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkN))
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  set B : ℝ := (2 * conConst α p γ / η) * (netConst α) ^ k *
    (3 * C_supp / δ) ^ ((k : ℝ) / p) * (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k
  have hB_pos : 0 < B := by positivity
  have hB_le_Mc : B ≤ (M : ℝ) ^ conExponent α p := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hM_sample hc_pos.le
    rwa [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hc_pos.ne', Real.rpow_one] at hpow
  have hbad_le : P.real BadUnion ≤ η := by
    calc P.real BadUnion
        ≤ (V.card : ℝ) * (conConst α p γ * (M : ℝ) ^ (-conExponent α p)) := hunion_bound
      _ ≤ (2 * (netConst α) ^ k * (3 * C_supp / δ) ^ ((k : ℝ) / p) *
            (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k) *
            (conConst α p γ * (M : ℝ) ^ (-conExponent α p)) :=
          mul_le_mul_of_nonneg_right hV_card (by positivity)
      _ = η * B * (M : ℝ) ^ (-conExponent α p) := by
          dsimp [B]
          field_simp [hη0.ne']
      _ ≤ η * (M : ℝ) ^ conExponent α p * (M : ℝ) ^ (-conExponent α p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB_le_Mc hη0.le) (Real.rpow_nonneg hMpos.le _)
      _ = η := by
          rw [mul_assoc, ← Real.rpow_add hMpos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hnull_bad : NullMeasurableSet BadUnion P := by
    refine NullMeasurableSet.biUnion (Finset.countable_toSet V) fun v _ ↦ ?_
    have hm : AEMeasurable (fun ω ↦ |empiricalFracMoment (Ω_rand ω) p v -
        sasMomentConst α p * (γ * lpQuasiNorm α v) ^ p|) P :=
      continuous_abs.measurable.comp_aemeasurable
        ((aemeasurable_empiricalFracMoment (fun i j ↦ (h_law i j).aemeasurable) p v).sub
          aemeasurable_const)
    exact hm.nullMeasurable measurableSet_Ioi
  have hcompl : P.real BadUnion + P.real BadUnionᶜ = 1 :=
    (measureReal_add_measureReal_compl₀ hnull_bad).trans probReal_univ
  have hgood_ge : 1 - η ≤ P.real {ω | IsRQIPFor (Ω_rand ω) α γ p δ k} :=
    (by linarith : 1 - η ≤ P.real BadUnionᶜ).trans (measureReal_mono hbad_compl_sub)
  refine ⟨hgood_ge, ?_⟩
  have hsub_exist :
      {ω | IsRQIPFor (Ω_rand ω) α γ p δ k} ⊆ {ω | IsRQIP (Ω_rand ω) α γ δ k} :=
    fun ω hω ↦ hω.isRQIP hα2 ⟨hp0, hpα⟩
  exact hgood_ge.trans (measureReal_mono hsub_exist)

/-- Existential-constant form of Theorem 3.1 (`RQIP Theorem`, lines 433–439 of
`arXiv:2507.02649`), paired with the concentration sample-size threshold $M > M_0$ from
Lemma 2.2 (invoked in lines 444, 462, and 481 of `sample.tex`):
for $0 < p < \alpha < 1$ and $\gamma > 0$, there exist $C_{\mathrm{con}}, c_{\mathrm{con}},
C_{\mathrm{net}} > 0$ such that for all $1 \le k \le N$ and $\delta, \eta \in (0, 1)$, there
exists $M_0 > 0$ so that any $M \times N$ random matrix $\Omega$ with i.i.d. $S\alpha S(\gamma)$
entries satisfying $M > M_0$ and `rqipSampleThreshold C_con c_con C_net δ η α p k N ≤ M`
satisfies $(\delta, k)$-RQIP with probability at least $1 - \eta$. -/
theorem rqip_theorem {α γ p : ℝ} (hp0 : 0 < p) (hpα : p < α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∃ C_con > 0, ∃ c_con > 0, ∃ C_net > 0,
      ∀ (k N : ℕ) (δ η : ℝ), 1 ≤ k → k ≤ N → 0 < δ → δ < 1 → 0 < η → η < 1 →
        ∃ M₀ > 0,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {M : ℕ} {Ω_rand : Ω → Matrix (Fin M) (Fin N) ℝ},
            iIndepFun (fun (ij : Fin M × Fin N) ω ↦ Ω_rand ω ij.1 ij.2) P →
            (∀ (i : Fin M) (j : Fin N),
              HasLaw (fun ω ↦ Ω_rand ω i j)
                (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P) →
            rqipSampleThreshold C_con c_con C_net δ η α p k N ≤ (M : ℝ) →
            M₀ < (M : ℝ) →
            1 - η ≤ P.real {ω | IsRQIPFor (Ω_rand ω) α γ p δ k} ∧
              1 - η ≤ P.real {ω | IsRQIP (Ω_rand ω) α γ δ k} := by
  refine ⟨conConst α p γ, conConst_pos hp0 hpα hγ,
    conExponent α p, conExponent_pos hp0 hpα,
    netConst α, netConst_pos α, ?_⟩
  intro k N δ η hk1 hkN hδ0 hδ1 hη0 hη1
  refine ⟨conThreshold ((δ / 6) * sasMomentConst α p * γ ^ p) α p γ,
    conThreshold_pos _ _ _ _, ?_⟩
  intro Ω _ P _ M Ω_rand hindep hlaw hM_sample hM_con
  exact rqip_theorem_explicit hp0 hpα hα1 hγ hk1 hkN hδ0 hδ1 hη0 hη1 hindep hlaw hM_sample hM_con

/-- Counterexample witnessing that omitting the Lemma 2.2 sample-size threshold $M > M_0$ from
Theorem 3.1 (`sample.tex`, lines 433–439) invalidates the bound for valid Lemma 2.2 constants
$(C_{\mathrm{con}}, c_{\mathrm{con}})$: for $(\alpha, \gamma, p, \delta, k, N) =
(1/2, 1, 1/4, 1/2, 1, 1)$, there exist valid Lemma 2.2 constants
$(C_{\mathrm{con}}, c_{\mathrm{con}})$ and $\eta \in (0, 1)$ such that $M = 1$ satisfies
`rqipSampleThreshold C_con c_con (netConst α) δ η α p k N ≤ 1`, yet a $1 \times 1$ $S(1/2, 1)$
random matrix satisfies $(\delta, 1)$-RQIP with probability strictly less than $1 - \eta$. -/
theorem rqip_threshold_omitted_counterexample :
    ∃ (α γ p δ η : ℝ) (k N : ℕ),
      0 < p ∧ p < α ∧ α < 1 ∧ ∃ (hγ : 0 < γ), 1 ≤ k ∧ k ≤ N ∧
      0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧
      ∃ C_con > 0, ∃ c₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        (∀ ε : ℝ, 0 < ε → ∃ (M₀ : ℝ) (hM₀ : 0 < M₀),
          ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {M : ℕ} {X : Fin M → Ω → ℝ},
            iIndepFun X P →
            (∀ i : Fin M, HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P) →
            (hM_large : M₀ < (M : ℝ)) →
            P.real {ω | ε < |(1 / (M : ℝ)) * ∑ i : Fin M, |X i ω| ^ p -
                ∫ ω', |X ⟨0, Nat.cast_pos.mp (hM₀.trans hM_large)⟩ ω'| ^ p ∂P|} ≤
              C_con * (M : ℝ) ^ (-(c₀ * (α / p - 1)))) ∧
        ∃ (M : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Ω_rand : Ω → Matrix (Fin M) (Fin N) ℝ),
          iIndepFun (fun (ij : Fin M × Fin N) ω ↦ Ω_rand ω ij.1 ij.2) P ∧
          (∀ (i : Fin M) (j : Fin N),
            HasLaw (fun ω ↦ Ω_rand ω i j)
              (TauCeti.Probability.stableMeasure α 0 ⟨γ, hγ.le⟩ 0) P) ∧
          rqipSampleThreshold C_con (c₀ * (α / p - 1)) (netConst α) δ η α p k N ≤ (M : ℝ) ∧
          P.real {ω | IsRQIPFor (Ω_rand ω) α γ p δ k} < 1 - η := by
  let α : ℝ := 1 / 2
  let γ : ℝ := 1
  let p : ℝ := 1 / 4
  let δ : ℝ := 1 / 2
  let P₀ : Measure ℝ := TauCeti.Probability.stableMeasure α 0 ⟨γ, by norm_num⟩ 0
  have : IsProbabilityMeasure P₀ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨by norm_num, by norm_num⟩ (by simp) _ 0
  let C_mom : ℝ := sasMomentConst α p
  have hC_mom : 0 < C_mom := sasMomentConst_pos (by norm_num) (by norm_num) (by norm_num)
  let B : ℝ := (2 * C_mom) ^ (4 : ℝ)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have htail_pos : 0 < P₀.real {x : ℝ | B < |x|} := by
    by_contra hnot
    have hzero : P₀.real {x : ℝ | B < |x|} = 0 := le_antisymm (le_of_not_gt hnot) measureReal_nonneg
    have hae : ∀ᵐ x ∂P₀, |x| ≤ B := by
      rw [ae_iff]
      have hcompl : {x : ℝ | ¬ |x| ≤ B} = {x : ℝ | B < |x|} := by
        ext x; simp [not_le]
      rw [hcompl]
      exact (measureReal_eq_zero_iff (measure_ne_top P₀ _)).mp hzero
    have hint_half : Integrable (fun x : ℝ ↦ |x| ^ (1 / 2 : ℝ)) P₀ := by
      refine Integrable.of_bound
        (continuous_abs.measurable.pow_const (1 / 2 : ℝ)).aestronglyMeasurable
        (B ^ (1 / 2 : ℝ)) (hae.mono fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
      exact Real.rpow_le_rpow (abs_nonneg x) hx (by norm_num)
    have hnot_int :=
      (TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff (α := α) (β := 0) (s := 1) (m := 0)
        (q := 1 / 2) ⟨by norm_num, by norm_num⟩ (by simp) (by norm_num)).mp
    have h1 : (⟨γ, by norm_num⟩ : ℝ≥0) = (1 : ℝ≥0) := by ext; norm_num [γ]
    rw [show P₀ = TauCeti.Probability.stableMeasure α 0 1 0 by dsimp [P₀]; rw [h1]] at hint_half
    rcases hnot_int hint_half with h | h | h <;> norm_num [α] at h
  let q_fail : ℝ := P₀.real {x : ℝ | B < |x|}
  let η : ℝ := min (1 / 2) (q_fail / 2)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let c₀ : ℝ := conBaseExp / 2
  have hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    have hmem := conBaseExp_mem_Ioo
    refine ⟨half_pos hmem.1, ?_⟩
    dsimp [c₀]
    linarith [hmem.2]
  let c_con : ℝ := c₀ * (α / p - 1)
  have hc_con_eq : c_con = conBaseExp / 2 := by
    dsimp [c_con, c₀, α, p]
    norm_num
  have hc_con_pos : 0 < c_con := by
    rw [hc_con_eq]
    exact half_pos conBaseExp_mem_Ioo.1
  let factor : ℝ := (netConst α) ^ (1 : ℕ) *
    (3 * ((2 * (1 : ℕ) : ℕ) : ℝ) ^ (1 - p / α) / δ) ^ ((1 : ℝ) / p) *
    (Real.exp 1 * (1 : ℝ) / (1 : ℝ)) ^ (1 : ℕ)
  have hCnet_pos : 0 < netConst α := netConst_pos α
  have hfactor_pos : 0 < factor := by dsimp [factor, δ, p]; positivity
  let C_con : ℝ := (η / 2) / factor
  have hC_con_pos : 0 < C_con := by positivity
  refine ⟨α, γ, p, δ, η, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, le_rfl,
    by norm_num, by norm_num, hη0, hη1,
    C_con, hC_con_pos, c₀, hc₀, ?_, ?_⟩
  · intro ε hε
    let K_ratio : ℝ := conConst α p γ / C_con
    have hK_pos : 0 < K_ratio :=
      div_pos (conConst_pos (by norm_num) (by norm_num) (by norm_num)) hC_con_pos
    let M₀ : ℝ := max (conThreshold ε α p γ) (max 1 (K_ratio ^ (1 / c_con)))
    refine ⟨M₀, lt_of_lt_of_le (conThreshold_pos ε α p γ) (le_max_left _ _), ?_⟩
    intro Ω _ P _ M X hindep hlaw hM_large
    have hM_con : conThreshold ε α p γ < (M : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hM_large
    have hM_gt1 : 1 < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_left 1 _).trans (le_max_right _ _)) hM_large
    have hM_pos : 0 < (M : ℝ) := zero_lt_one.trans hM_gt1
    have hM_gtK : K_ratio ^ (1 / c_con) < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_right 1 _).trans (le_max_right _ _)) hM_large
    have hbase := concentration_empirical_frac_moment_explicit (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hε hindep hlaw hM_con
    have hexp_eq : conExponent α p = 2 * c_con := by
      rw [conExponent_def, hc_con_eq]
      have hratio : α / p - 1 = 1 := by dsimp [α, p]; norm_num
      rw [hratio]
      ring
    rw [hexp_eq] at hbase
    have hK_le : K_ratio ≤ (M : ℝ) ^ c_con := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hK_pos.le _) hM_gtK.le hc_con_pos.le
      rwa [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hc_con_pos.ne', Real.rpow_one] at hpow
    have hC_bound :
        conConst α p γ * (M : ℝ) ^ (-(2 * c_con)) ≤
          C_con * (M : ℝ) ^ (-(c₀ * (α / p - 1))) := by
      change conConst α p γ * (M : ℝ) ^ (-(2 * c_con)) ≤ C_con * (M : ℝ) ^ (-c_con)
      have hmul : conConst α p γ ≤ C_con * (M : ℝ) ^ c_con := by
        have := (div_le_iff₀ hC_con_pos).mp hK_le
        linarith [mul_comm C_con ((M : ℝ) ^ c_con)]
      calc conConst α p γ * (M : ℝ) ^ (-(2 * c_con))
          ≤ (C_con * (M : ℝ) ^ c_con) * (M : ℝ) ^ (-(2 * c_con)) :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hM_pos.le _)
        _ = C_con * ((M : ℝ) ^ c_con * (M : ℝ) ^ (-(2 * c_con))) := by ring
        _ = C_con * (M : ℝ) ^ (-c_con) := by
            rw [← Real.rpow_add hM_pos]
            congr 2
            ring
    exact hbase.trans hC_bound
  · let Ω_rand : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ Matrix.of fun _ _ ↦ x
    refine ⟨1, ℝ, inferInstance, P₀, inferInstance, Ω_rand, ?_, ?_, ?_, ?_⟩
    · exact iIndepFun.of_subsingleton
    · intro i j
      fin_cases i; fin_cases j
      exact ⟨aemeasurable_id, Measure.map_id⟩
    · dsimp [rqipSampleThreshold, C_con, factor]
      rw [Nat.cast_one]
      have hpow_ne : ((3 * (2 : ℝ) ^ (1 - p / α) / δ) ^ ((1 : ℝ) / p)) ≠ 0 :=
        (Real.rpow_pos_of_pos (by dsimp [δ]; positivity) _).ne'
      have h1 : (2 * (η / 2 / ((netConst α) ^ (1 : ℕ) *
            (3 * (2 : ℝ) ^ (1 - p / α) / δ) ^ ((1 : ℝ) / p) *
            (Real.exp 1 * (1 : ℝ) / (1 : ℝ)) ^ (1 : ℕ))) / η) *
          (netConst α) ^ (1 : ℕ) * (3 * (2 : ℝ) ^ (1 - p / α) / δ) ^ ((1 : ℝ) / p) *
          (Real.exp 1 * (1 : ℝ) / (1 : ℝ)) ^ (1 : ℕ) = 1 := by
        field_simp [hη0.ne', hCnet_pos.ne', hpow_ne]
      rw [h1, Real.one_rpow]
    · have hsub : {x : ℝ | IsRQIPFor (Ω_rand x) α γ p δ 1} ⊆ {x : ℝ | |x| ≤ B} := by
        intro x hx
        by_contra hnot
        simp only [mem_ofPred_eq, not_le] at hnot
        obtain ⟨_, hhi⟩ :=
          hx (fun _ : Fin 1 ↦ (1 : ℝ))
            ⟨Finset.univ, by simp, fun j hj ↦ (hj (Finset.mem_univ j)).elim⟩
        have hnorm : lpQuasiNorm α (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
          simp [lpQuasiNorm_def]
        have hemp : empiricalFracMoment (Ω_rand x) p (fun _ : Fin 1 ↦ (1 : ℝ)) = |x| ^ p := by
          simp [empiricalFracMoment_def, Ω_rand, Matrix.mulVec, dotProduct]
        rw [hnorm, hemp] at hhi
        have hgt : 2 * C_mom < |x| ^ p := by
          have hpow := Real.rpow_lt_rpow hB_pos.le hnot (by norm_num : (0 : ℝ) < p)
          dsimp [B, p] at hpow ⊢
          rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
            Real.rpow_one] at hpow
        dsimp [C_mom, γ, δ] at hhi hgt
        linarith
      have hmeasB : MeasurableSet {x : ℝ | |x| ≤ B} :=
        (isClosed_le continuous_abs continuous_const).measurableSet
      have hcomplB : P₀.real {x : ℝ | |x| ≤ B} + P₀.real {x : ℝ | B < |x|} = 1 := by
        have h := probReal_add_probReal_compl (μ := P₀) hmeasB
        have hce : {x : ℝ | |x| ≤ B}ᶜ = {x : ℝ | B < |x|} := by ext x; simp [not_le]
        rwa [hce] at h
      have hle1 : P₀.real {x : ℝ | IsRQIPFor (Ω_rand x) α γ p δ 1} ≤ 1 - q_fail := by
        calc P₀.real {x : ℝ | IsRQIPFor (Ω_rand x) α γ p δ 1}
            ≤ P₀.real {x : ℝ | |x| ≤ B} := measureReal_mono hsub (measure_ne_top P₀ _)
          _ = 1 - q_fail := by dsimp [q_fail]; linarith
      have hη_lt : η < q_fail :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self htail_pos)
      linarith

end RQIPTheorem

end Papers.arxiv_2507_02649
