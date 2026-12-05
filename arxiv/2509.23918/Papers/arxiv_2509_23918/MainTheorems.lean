module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, Lei Ying, "Zero-Waiting Load
   Balancing with Heterogeneous Servers in Heavy Traffic", arXiv:2509.23918,
   https://arxiv.org/abs/2509.23918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_23918.Model
public import «Papers».arxiv_2509_23918.Metrics
public import «Papers».arxiv_2509_23918.SteinMethod
public import «Papers».arxiv_2509_23918.FastestServers
public import «Papers».arxiv_2509_23918.StateSpaceCollapse

/-!
# Main Heavy-Traffic Moment Theorems (`arXiv:2509.23918v1`, Section 2)

This module proves the main higher-order stationary moment bounds of Xin Liu and Lei Ying
(`arXiv:2509.23918v1`, Section 2, `Theorem \ref{thm:main}`, parts 1 and 2) and their `r = 1`
first-moment corollaries:
- `thm_main_sub` and `thm_main_sub_first_moment`: Sub-Halfin–Whitt moment bounds under any valid
  JFSQ routing rule (`IsJFSQRouting`) prioritizing idle servers in the fastest `N₁` and `N₂`
  prefixes (with `jfsqPriorityProb` and strict-gap `jfsqUniformProb` corollaries);
- `thm_main_super` and `thm_main_super_first_moment`: Super-Halfin–Whitt moment bounds under any
  valid JFSQ routing rule (`IsJFSQRouting`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23918

open MeasureTheory ProbabilityTheory

section Helpers

private lemma sum_measureReal_singleton_eq_one {N b : ℕ}
    (π : Measure (QueueState N b)) [IsProbabilityMeasure π] :
    ∑ q : QueueState N b, π.real {q} = 1 := by
  simp only [Measure.real_def, ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _),
    ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  simp [Set.iUnion_of_singleton]

private lemma steinTestFun_add_inv_eq_sub_inv {N : ℝ} (η : ℝ) (j s : ℕ) (x : ℝ) :
    steinTestFun (η - (s : ℝ) / N) j (x + 1 / N) =
      steinTestFun (η - ((s + 1 : ℕ) : ℝ) / N) j x := by
  simp only [steinTestFun_def]
  congr 2
  push_cast
  ring

private lemma steinTestFun_le_b_pow {N b : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 ≤ η) (j : ℕ)
    (q : QueueState N b) :
    steinTestFun η j (totalQueueLen q / (N : ℝ)) ≤ (b : ℝ) ^ j := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq_nonneg : 0 ≤ totalQueueLen q / (N : ℝ) :=
    div_nonneg (totalQueueLen_nonneg q) hN_pos.le
  have hq_le : totalQueueLen q / (N : ℝ) ≤ (b : ℝ) := by
    rw [div_le_iff₀ hN_pos]
    simpa [mul_comm] using totalQueueLen_le q
  have hsub_le : max (totalQueueLen q / (N : ℝ) - η) 0 ≤ (b : ℝ) :=
    max_le (by linarith) (Nat.cast_nonneg b)
  simp only [steinTestFun_def]
  exact pow_le_pow_left₀ (le_max_right _ _) hsub_le j

private lemma shifted_moment_bound_geom {N r : ℕ} (hN : 0 < N) {α L C : ℝ}
    (hα : 0 ≤ α) (hL : 0 ≤ L) (hC : 0 < C)
    {M : ℕ → ℕ → ℝ} (hM0 : ∀ s : ℕ, s ≤ r → M 0 s ≤ 1)
    (hrec : ∀ j s : ℕ, 1 ≤ j → j + s ≤ r →
      M j s ≤ L * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
        (C * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1)) :
    ∀ j s : ℕ, j + s ≤ r →
      M j s ≤ (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ j +
        L * ∑ i ∈ Finset.range j,
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (j - i) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  intro j
  induction j with
  | zero =>
    intro s hs
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    exact hM0 s (by omega)
  | succ k ih =>
    intro s hks
    have hks' : k + (s + 1) ≤ r := by omega
    have hk1 : k + 1 ≤ r := by omega
    have hstep := hrec (k + 1) s (Nat.succ_le_succ (Nat.zero_le k)) hks
    simp only [Nat.add_sub_cancel] at hstep
    have hM_k := ih (s + 1) hks'
    have hM_k_nonneg : 0 ≤ (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
        L * ∑ i ∈ Finset.range k,
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i) := by
      positivity
    have hcoeff : C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α) ≤
        C * (r : ℝ) / (N : ℝ) ^ (1 - α) := by
      apply div_le_div_of_nonneg_right _ hN1a_pos.le
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk1) hC.le
    have hprod_le : (C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α)) * M k (s + 1) ≤
        (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
          ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
            L * ∑ i ∈ Finset.range k,
              (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) := by
      calc (C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α)) * M k (s + 1)
          ≤ (C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α)) *
              ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
                L * ∑ i ∈ Finset.range k,
                  (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                    ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) :=
            mul_le_mul_of_nonneg_left hM_k (by positivity)
        _ ≤ (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
              ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
                L * ∑ i ∈ Finset.range k,
                  (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                    ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) :=
            mul_le_mul_of_nonneg_right hcoeff hM_k_nonneg
    have hrpow_le : ((N : ℝ) ^ (1 - α)) ^ (k + 1) ≤ (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - α) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - α)) (k + 1),
        ← Real.rpow_mul hN_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      push_cast
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hterm1 : L * (2 : ℝ) ^ (k + 1) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - α) ≤
        L * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) := by
      calc L * (2 : ℝ) ^ (k + 1) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - α)
          ≤ (L * (2 : ℝ) ^ (k + 1)) / ((N : ℝ) ^ (1 - α)) ^ (k + 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hN1a_pos _) hrpow_le
        _ = L * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) := by
            rw [div_pow]; ring
    have hsum_split : ∑ i ∈ Finset.range (k + 1),
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1 - i) =
        ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
            ∑ i ∈ Finset.range k,
              (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc M (k + 1) s
        ≤ L * (2 : ℝ) ^ (k + 1) / (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - α) +
            (C * ((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ (1 - α)) * M k (s + 1) := hstep
      _ ≤ L * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
            (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
              ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ k +
                L * ∑ i ∈ Finset.range k,
                  (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                    ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) := add_le_add hterm1 hprod_le
      _ = (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
            L * (((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
              (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) *
                ∑ i ∈ Finset.range k,
                  (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                    ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k - i)) := by
            rw [pow_succ']; ring
      _ = (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1) +
            L * ∑ i ∈ Finset.range (k + 1),
              (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
                ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (k + 1 - i) := by
            rw [hsum_split]

private lemma two_mul_le_two_pow : ∀ r : ℕ, 1 ≤ r → 2 * r ≤ 2 ^ r
  | 0, hr => by omega
  | 1, _ => by norm_num
  | r + 2, _ => by
    have ih := two_mul_le_two_pow (r + 1) (Nat.succ_pos r)
    have h2 : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) 2
    rw [pow_succ']
    omega

private lemma shifted_moment_bound_sub {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r) {α C : ℝ}
    (hα : 0 ≤ α) (hC : 2 ≤ C)
    {M : ℕ → ℕ → ℝ} (hM0 : ∀ s : ℕ, s ≤ r → M 0 s ≤ 1)
    (hrec : ∀ j s : ℕ, 1 ≤ j → j + s ≤ r →
      M j s ≤ 12 * C * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
        (C * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1)) :
    M r 0 ≤ 17 * (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hC_pos : 0 < C := by linarith
  have hrec' : ∀ j s : ℕ, 1 ≤ j → j + s ≤ r →
      M j s ≤ (12 * C) * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
        (C * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := by
    intro j s hj1 hjs
    simpa only [mul_assoc] using hrec j s hj1 hjs
  have hgeom := shifted_moment_bound_geom hN hα (by positivity : 0 ≤ 12 * C) hC_pos hM0 hrec'
    r 0 (Nat.add_zero r).le
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2_le_Cr : (2 : ℝ) / (N : ℝ) ^ (1 - α) ≤ C * (r : ℝ) / (N : ℝ) ^ (1 - α) := by
    apply div_le_div_of_nonneg_right _ hN1a_pos.le
    nlinarith
  have hC_le_Cr : C / (N : ℝ) ^ (1 - α) ≤ C * (r : ℝ) / (N : ℝ) ^ (1 - α) := by
    apply div_le_div_of_nonneg_right _ hN1a_pos.le
    exact le_mul_of_one_le_right hC_pos.le hr_ge
  have hterm : ∀ i ∈ Finset.range r,
      C * ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)) ≤
        2 * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
    intro i hi
    have hir_lt : i < r := Finset.mem_range.mp hi
    have hsub_ge : 1 ≤ r - i := Nat.sub_pos_of_lt hir_lt
    have hsplit_pow : ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) =
        ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) := by
      have heq : r - i = (r - i - 1) + 1 := (Nat.sub_add_cancel hsub_ge).symm
      conv_lhs => rw [heq, pow_succ]
    rw [hsplit_pow]
    calc C * ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
          (((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α))))
        = 2 * ((C / (N : ℝ) ^ (1 - α)) * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
            ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i - 1)) := by ring
      _ ≤ 2 * ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
            (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul (mul_le_mul_of_nonneg_right hC_le_Cr (by positivity))
            (pow_le_pow_left₀ (by positivity) h2_le_Cr _) (by positivity) (by positivity)
      _ = 2 * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ (1 + i + (r - i - 1)) := by
          rw [pow_add, pow_add, pow_one]
      _ = 2 * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
          rw [show 1 + i + (r - i - 1) = r by omega]
  have hr_le_two : 2 * (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast two_mul_le_two_pow r hr
  have hbase : C * (r : ℝ) / (N : ℝ) ^ (1 - α) ≤ 2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α) := by
    apply div_le_div_of_nonneg_right _ hN1a_pos.le
    nlinarith
  have hsum_le : C * ∑ i ∈ Finset.range r,
      (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) ≤
      (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
    calc C * ∑ i ∈ Finset.range r,
          (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)
        = ∑ i ∈ Finset.range r, C * ((C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
            ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)) := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Finset.range r, (2 * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r) :=
          Finset.sum_le_sum hterm
      _ = 2 * (r : ℝ) * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by simp; ring
      _ ≤ (2 : ℝ) ^ r * (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r :=
          mul_le_mul_of_nonneg_right hr_le_two (by positivity)
      _ = (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
          rw [← mul_pow]; congr 1; ring
  calc M r 0
      ≤ (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r +
          12 * (C * ∑ i ∈ Finset.range r,
            (C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)) := by
          linarith
    _ ≤ (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r +
          12 * (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
        linarith [pow_le_pow_left₀ (by positivity) hbase r]
    _ = 13 * (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by ring
    _ ≤ 17 * (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
        nlinarith [show (0 : ℝ) ≤ (2 * C * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r by positivity]

private lemma subHW_bad_drift_bound {N b r j : ℕ} (hN : 0 < N) (hb : 5 ≤ b) (hjr : j ≤ r)
    {lam α η s : ℝ} (hlam : lam = 1 - (N : ℝ) ^ (-α)) (hηs : 0 ≤ η - s / (N : ℝ))
    {μ : Fin N → ℝ} (hμ_pos : ∀ n, 0 < μ n) (q : QueueState N b) :
    (if η - s / (N : ℝ) + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ) then
      (N : ℝ) ^ α * steinTestFun (η - s / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) *
        (lam + (N : ℝ) ^ (-α) - (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
    else 0) ≤ 2 * (N : ℝ) ^ α * (b : ℝ) ^ r := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  split_ifs with hgt
  · have hdef_le : lam + (N : ℝ) ^ (-α) -
        (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ) ≤ 2 := by
      have h1 : lam + (N : ℝ) ^ (-α) = 1 := by linarith only [hlam]
      have h2 : 0 ≤ (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun n _ ↦ by
          split_ifs <;> [exact (hμ_pos n).le; exact le_rfl]) hN_pos.le
      linarith only [h1, h2]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by
      have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith only [this]
    have hst_le : steinTestFun (η - s / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) ≤ (b : ℝ) ^ r :=
      (steinTestFun_le_b_pow hN hηs j q).trans (pow_le_pow_right₀ hb1 hjr)
    have hnonneg : 0 ≤ (N : ℝ) ^ α *
        steinTestFun (η - s / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) :=
      mul_nonneg hNa_pos.le (steinTestFun_nonneg _ _ _)
    calc (N : ℝ) ^ α * steinTestFun (η - s / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) *
          (lam + (N : ℝ) ^ (-α) -
            (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
        ≤ (N : ℝ) ^ α * steinTestFun (η - s / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hdef_le hnonneg
      _ ≤ (N : ℝ) ^ α * (b : ℝ) ^ r * 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hst_le hNa_pos.le) (by norm_num)
      _ = 2 * (N : ℝ) ^ α * (b : ℝ) ^ r := by ring
  · positivity

private lemma shifted_moment_bound_super {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r) {α : ℝ}
    (hα : 0 ≤ α)
    {M : ℕ → ℕ → ℝ} (hM0 : ∀ s : ℕ, s ≤ r → M 0 s ≤ 1)
    (hrec : ∀ j s : ℕ, 1 ≤ j → j + s ≤ r →
      M j s ≤ (32 / 5 : ℝ) * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
        (2 * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1)) :
    M r 0 ≤ 10 * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hgeom := shifted_moment_bound_geom hN hα (by norm_num : (0 : ℝ) ≤ 32 / 5)
    (by norm_num : (0 : ℝ) < 2) hM0 hrec r 0 (Nat.add_zero r).le
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hterm : ∀ i ∈ Finset.range r,
      (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) ≤
        (r : ℝ) ^ (r - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
    intro i hi
    have hir_lt : i < r := Finset.mem_range.mp hi
    have hir : i ≤ r := Nat.le_of_lt hir_lt
    have hi_le : i ≤ r - 1 := Nat.le_sub_one_of_lt hir_lt
    have hsplit_pow : (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i =
        (r : ℝ) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ i := by
      rw [← mul_pow]; congr 1; ring
    rw [hsplit_pow]
    calc (r : ℝ) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
            ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)
        = (r : ℝ) ^ i * (((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ i *
            ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)) := by ring
      _ = (r : ℝ) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (i + (r - i)) := by rw [pow_add]
      _ = (r : ℝ) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by rw [Nat.add_sub_of_le hir]
      _ ≤ (r : ℝ) ^ (r - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr_ge hi_le) (by positivity)
  have hsum_le : ∑ i ∈ Finset.range r,
      (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) ≤
      (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
    calc ∑ i ∈ Finset.range r,
          (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i)
        ≤ ∑ _i ∈ Finset.range r, (r : ℝ) ^ (r - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r :=
          Finset.sum_le_sum hterm
      _ = (r : ℝ) * ((r : ℝ) ^ (r - 1) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r) := by simp
      _ = ((r : ℝ) ^ 1 * (r : ℝ) ^ (r - 1)) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by ring
      _ = (r : ℝ) ^ (1 + (r - 1)) * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by rw [pow_add]
      _ = (r : ℝ) ^ r * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by rw [Nat.add_sub_of_le hr]
      _ = (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by rw [← mul_pow]; congr 1; ring
  calc M r 0
      ≤ (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r +
          (32 / 5 : ℝ) * ∑ i ∈ Finset.range r,
            (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ i * ((2 : ℝ) / (N : ℝ) ^ (1 - α)) ^ (r - i) :=
          hgeom
    _ ≤ (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r +
          (32 / 5 : ℝ) * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
        linarith [mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 32 / 5)]
    _ = (37 / 5 : ℝ) * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by ring
    _ ≤ 10 * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
        nlinarith [show (0 : ℝ) ≤ (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r by positivity]

private lemma exp_neg_two_mul_log_eq_inv_pow {N r : ℕ} (hN : 0 < N) :
    Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) = 1 / (N : ℝ) ^ (2 * r) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : -2 * (r : ℝ) * Real.log (N : ℝ) = -(((2 * r : ℕ) : ℝ) * Real.log (N : ℝ)) := by
    push_cast; ring
  rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN_pos, one_div]

private lemma tail_budget_le {N r j : ℕ} {α b c_tail : ℝ}
    (hN : 0 < N) (hjr : j ≤ r) (hj1 : 1 ≤ j) (hc : 0 ≤ c_tail)
    (hα : 0 ≤ α) (hb : 0 ≤ b)
    (hb_pow : b ^ r / (N : ℝ) ^ ((r : ℝ) - α) ≤ 2) :
    2 * (N : ℝ) ^ α * b ^ r * (c_tail * Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ))) +
      (2 : ℝ) ^ (j + 1) / (N : ℝ) ^ ((j : ℝ) - α) ≤
      (2 * c_tail + 2) * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden_pos : 0 < (N : ℝ) ^ ((j : ℝ) - α) := Real.rpow_pos_of_pos hN_pos _
  rw [exp_neg_two_mul_log_eq_inv_pow hN]
  have hsplit_pow : (N : ℝ) ^ (2 * r) = (N : ℝ) ^ r * (N : ℝ) ^ r := by
    rw [← pow_add, two_mul]
  have hrpow_r : (N : ℝ) ^ ((r : ℝ) - α) * (N : ℝ) ^ α = (N : ℝ) ^ r := by
    rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_natCast]
  have hident : 2 * (N : ℝ) ^ α * b ^ r * (c_tail * (1 / (N : ℝ) ^ (2 * r))) *
      (N : ℝ) ^ ((j : ℝ) - α) =
      (2 * c_tail) * (b ^ r / (N : ℝ) ^ ((r : ℝ) - α)) *
        ((N : ℝ) ^ ((j : ℝ) - α) / (N : ℝ) ^ r) := by
    rw [hsplit_pow, ← hrpow_r]
    have h1 : (N : ℝ) ^ ((r : ℝ) - α) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    have h2 : (N : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    have h3 : (N : ℝ) ^ r ≠ 0 := pow_ne_zero r hN_pos.ne'
    field_simp [h1, h2, h3]
  have hden_le : (N : ℝ) ^ ((j : ℝ) - α) ≤ (N : ℝ) ^ r := by
    calc (N : ℝ) ^ ((j : ℝ) - α) ≤ (N : ℝ) ^ (j : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = (N : ℝ) ^ j := Real.rpow_natCast _ _
      _ ≤ (N : ℝ) ^ r := pow_le_pow_right₀ hN1 hjr
  have hratio_le1 : (N : ℝ) ^ ((j : ℝ) - α) / (N : ℝ) ^ r ≤ 1 :=
    (div_le_one (pow_pos hN_pos r)).mpr hden_le
  have htail_le : 2 * (N : ℝ) ^ α * b ^ r * (c_tail * (1 / (N : ℝ) ^ (2 * r))) *
      (N : ℝ) ^ ((j : ℝ) - α) ≤ 4 * c_tail := by
    rw [hident]
    have hnonneg : 0 ≤ b ^ r / (N : ℝ) ^ ((r : ℝ) - α) := by positivity
    have h1 : (2 * c_tail) * (b ^ r / (N : ℝ) ^ ((r : ℝ) - α)) ≤ 4 * c_tail := by nlinarith
    calc (2 * c_tail) * (b ^ r / (N : ℝ) ^ ((r : ℝ) - α)) *
          ((N : ℝ) ^ ((j : ℝ) - α) / (N : ℝ) ^ r)
        ≤ (2 * c_tail) * (b ^ r / (N : ℝ) ^ ((r : ℝ) - α)) * 1 :=
          mul_le_mul_of_nonneg_left hratio_le1 (by positivity)
      _ ≤ 4 * c_tail := by linarith
  have h2j_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
    have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj1
    simpa using h
  have h4c_le : 4 * c_tail ≤ (2 * c_tail) * (2 : ℝ) ^ j := by nlinarith
  have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
  have hnum_le : 2 * (N : ℝ) ^ α * b ^ r * (c_tail * (1 / (N : ℝ) ^ (2 * r))) *
      (N : ℝ) ^ ((j : ℝ) - α) + (2 : ℝ) ^ (j + 1) ≤ (2 * c_tail + 2) * (2 : ℝ) ^ j := by
    linarith
  calc 2 * (N : ℝ) ^ α * b ^ r * (c_tail * (1 / (N : ℝ) ^ (2 * r))) +
        (2 : ℝ) ^ (j + 1) / (N : ℝ) ^ ((j : ℝ) - α)
      = (2 * (N : ℝ) ^ α * b ^ r * (c_tail * (1 / (N : ℝ) ^ (2 * r))) *
          (N : ℝ) ^ ((j : ℝ) - α) + (2 : ℝ) ^ (j + 1)) / (N : ℝ) ^ ((j : ℝ) - α) := by
        field_simp [hden_pos.ne']
    _ ≤ (2 * c_tail + 2) * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le

end Helpers

/-! ### 1. Main Moment Bounds (`Theorem \ref{thm:main}`, parts 1 and 2) -/

section MainMomentBounds

/-- Theorem `\ref{thm:main}` (1) (`arXiv:2509.23918v1`, Section 2):
in the Sub-Halfin–Whitt regime under any valid JFSQ routing rule `prob` prioritizing idle servers
in the fastest `N₁` and `N₂` prefixes (including `jfsqPriorityProb` and strict-gap
`jfsqUniformProb`), for every `r ≥ 1`,
`𝔼[(max{Q̄ - N₂/N - (1 - 4/(k_{sub} ε)) N^{-α}, 0})^r] ≤ 17 (2 k_{sub} r / N^{1 - α})^r`. -/
theorem thm_main_sub {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let η := (N₂ : ℝ) / (N : ℝ) + (1 - 4 / (k * ε)) * (N : ℝ) ^ (-α)
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    ∑ q : QueueState N b, π.real {q} * steinTestFun η r (totalQueueLen q / (N : ℝ)) ≤
      17 * (2 * k * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
  intro μ_N2 k η π
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsub.hN)
  have hlam_pos : 0 < lam := hsub.hlam_pos
  have hlam_le : lam ≤ 1 - (N : ℝ) ^ (-α) := hsub.hlam.le
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hlam_pos hsub.hμ_pos hprob
  have hN₂_lt : N₂ < N := hsub.hN₂_lt
  have hμ_N2_eq : μ_N2 = μ ⟨N₂, hN₂_lt⟩ := rateAt_of_lt _ μ hN₂_lt
  have hε_le_N2 : ε ≤ μ_N2 := by rw [hμ_N2_eq]; exact hsub.hμ_lower _
  have hμ_N2_pos : 0 < μ_N2 := lt_of_lt_of_le hsub.hε_pos hε_le_N2
  have hb_sub : (4 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
    linarith
  let ν : ℝ := ((b : ℝ) - 1) * μ_N2 / ε
  have hν_ge : 4 ≤ ν := by
    dsimp only [ν]
    rw [le_div_iff₀ hsub.hε_pos]
    nlinarith
  have hν_pos : 0 < ν := by linarith
  have hk_eq : k = 16 * ν / ε := by
    dsimp only [k, kSub, ν]; ring
  have hk_ge : 2 ≤ k := by
    rw [hk_eq, le_div_iff₀ hsub.hε_pos]
    nlinarith [hsub.hε_le]
  have hk_pos : 0 < k := by linarith
  have hkε_eq : k * ε = 16 * ν := by
    rw [hk_eq, div_mul_cancel₀ _ hsub.hε_pos.ne']
  have hη_eq : η = (N₂ : ℝ) / (N : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (-α) := by
    dsimp only [η]
    rw [hkε_eq]
    have h4 : 4 / (16 * ν) = 1 / (4 * ν) := by field_simp [hν_pos.ne']; ring
    rw [h4]
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hN_mul_Na : (N : ℝ) * (N : ℝ) ^ (-α) = (N : ℝ) ^ (1 - α) := by
    rw [sub_eq_add_neg (1 : ℝ), Real.rpow_add hN_pos, Real.rpow_one]
  let E_good : Set (QueueState N b) :=
    mostBusyEvent N b N₁ N₂ ∩
      {q : QueueState N b | subHWLyapunov (N₂ := N₂) α ν q < (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α)}
  have hE_compl : π.real E_goodᶜ ≤ 5 * Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
    have hunion : E_goodᶜ ⊆ (mostBusyEvent N b N₁ N₂)ᶜ ∪
        {q : QueueState N b |
          (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) ≤ subHWLyapunov (N₂ := N₂) α ν q} := by
      intro q hq
      simp only [E_good, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or,
        not_lt, Set.mem_union] at hq ⊢
      exact hq
    have hmb := prob_mostBusyEvent_compl_le_of_subHW hsub hprob hroute₁ hroute₂
    have hssc := lem_ssc_sub_of_repaired hsub hprob
    have hδ_exp : Real.exp (-δ * Real.log (N : ℝ) ^ 2) ≤
        Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h1 := (div_le_iff₀ hlog_pos).mp hsub.hδ_log_rep
      have hsq : Real.log (N : ℝ) ^ 2 = Real.log (N : ℝ) * Real.log (N : ℝ) := sq _
      rw [hsq]
      nlinarith
    have hε_exp : Real.exp (-ε * Real.log (N : ℝ) ^ 2) ≤
        Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h1 := (div_le_iff₀ hlog_pos).mp hsub.hε_log
      have hsq : Real.log (N : ℝ) ^ 2 = Real.log (N : ℝ) * Real.log (N : ℝ) := sq _
      rw [hsq]
      nlinarith
    calc π.real E_goodᶜ
        ≤ π.real ((mostBusyEvent N b N₁ N₂)ᶜ ∪
            {q : QueueState N b |
              (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) ≤ subHWLyapunov (N₂ := N₂) α ν q}) :=
          measureReal_mono hunion
      _ ≤ π.real (mostBusyEvent N b N₁ N₂)ᶜ +
          π.real {q : QueueState N b |
            (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) ≤ subHWLyapunov (N₂ := N₂) α ν q} :=
          measureReal_union_le _ _
      _ ≤ (Real.exp (-δ * Real.log (N : ℝ) ^ 2) + Real.exp (-ε * Real.log (N : ℝ) ^ 2)) +
          Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := add_le_add hmb hssc
      _ ≤ 5 * Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
          linarith only [hδ_exp, hε_exp, Real.exp_pos (-2 * (r : ℝ) * Real.log (N : ℝ))]
  let M : ℕ → ℕ → ℝ := fun j s ↦
    ∑ q : QueueState N b, π.real {q} *
      steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ))
  have hM0 : ∀ s : ℕ, s ≤ r → M 0 s ≤ 1 := by
    intro s _
    dsimp only [M]
    simp only [steinTestFun_def, pow_zero, mul_one]
    exact (sum_measureReal_singleton_eq_one π).le
  have hrec : ∀ j s : ℕ, 1 ≤ j → j + s ≤ r →
      M j s ≤ 12 * k * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
        (k * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := by
    intro j s hj1 hjs
    have hs_le : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show s ≤ r by omega)
    have h1_le_k : (1 : ℝ) ≤ k := by linarith only [hk_ge]
    have hs_small : (s : ℝ) ≤ (1 / (128 * ν)) * (N : ℝ) ^ (1 - α) := by
      have h32 : 32 * ν ≤ k := by
        rw [hk_eq, le_div_iff₀ hsub.hε_pos]
        nlinarith [hsub.hε_le]
      have h1 : 32 * ν * (s : ℝ) ≤ k * (r : ℝ) := by nlinarith
      have h2 : k * (r : ℝ) ≤ (1 / 4) * (N : ℝ) ^ (1 - α) := hsub.toSubHWAssumptions.hw_bound
      have h3 : 32 * ν * (s : ℝ) ≤ (1 / 4) * (N : ℝ) ^ (1 - α) := h1.trans h2
      have h4 : (s : ℝ) ≤ ((1 / 4) * (N : ℝ) ^ (1 - α)) / (32 * ν) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith only [h3])
      calc (s : ℝ) ≤ ((1 / 4) * (N : ℝ) ^ (1 - α)) / (32 * ν) := h4
        _ = (1 / (128 * ν)) * (N : ℝ) ^ (1 - α) := by field_simp [hν_pos.ne']; ring
    have hηs_nonneg : 0 ≤ η - (s : ℝ) / (N : ℝ) := by
      rw [hη_eq]
      have h1 : (s : ℝ) / (N : ℝ) ≤ (1 / (128 * ν)) * (N : ℝ) ^ (-α) := by
        rw [div_le_iff₀ hN_pos]
        calc (s : ℝ) ≤ (1 / (128 * ν)) * (N : ℝ) ^ (1 - α) := hs_small
          _ = (1 / (128 * ν)) * ((N : ℝ) * (N : ℝ) ^ (-α)) := by rw [hN_mul_Na]
          _ = (1 / (128 * ν)) * (N : ℝ) ^ (-α) * (N : ℝ) := by ring
      have h2 : 1 / (4 * ν) + 1 / (128 * ν) ≤ 1 := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
        nlinarith only [hν_ge]
      have hNa_neg_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
      have h_coeff : 0 ≤ 1 - 1 / (4 * ν) - 1 / (128 * ν) := by linarith only [h2]
      have h_term : 0 ≤ (1 - 1 / (4 * ν) - 1 / (128 * ν)) * (N : ℝ) ^ (-α) :=
        mul_nonneg h_coeff hNa_neg_pos.le
      have hN₂_nn : 0 ≤ (N₂ : ℝ) / (N : ℝ) := by positivity
      linarith only [h1, h_term, hN₂_nn]
    let f : QueueState N b → ℝ := fun q ↦
      if η - (s : ℝ) / (N : ℝ) + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ) then
        (N : ℝ) ^ α * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) *
          (lam + (N : ℝ) ^ (-α) -
            (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
      else 0
    have hf_good : ∀ q : QueueState N b, q ∈ E_good →
        f q ≤ (1 - 1 / k) * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) := by
      intro q hq
      dsimp only [f]
      split_ifs with hgt
      · have hq_mb := (mem_mostBusyEvent_iff N b N₁ N₂ q).mp hq.1
        have hq_ssc : subHWLyapunov (N₂ := N₂) α ν q <
            (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) := hq.2
        have htot_gt : (N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - (s : ℝ) + 1 <
            totalQueueLen q := by
          have hmul := (lt_div_iff₀ hN_pos).mp hgt
          rw [hη_eq] at hmul
          have hdist : (N : ℝ) * ((N₂ : ℝ) / (N : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (-α) -
              (s : ℝ) / (N : ℝ) + 1 / (N : ℝ)) =
              (N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - (s : ℝ) + 1 := by
            rw [← hN_mul_Na]; field_simp [hN_pos.ne']
          linarith only [hmul, hdist]
        have hbusy_ge : (N₂ : ℝ) + (15 / (128 * ν)) * (N : ℝ) ^ (1 - α) ≤
            totalBusyServers q := by
          have htot_eq : totalQueueLen q = totalBusyServers q + totalWaitingJobs q :=
            totalQueueLen_eq_busy_add_waiting q
          rw [subHWLyapunov_def] at hq_ssc
          rcases lt_or_ge (totalWaitingJobs q) ((1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α)) with
            hw_lt | hw_ge
          · have h1 : (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - (s : ℝ) ≥
                (1 - 33 / (128 * ν)) * (N : ℝ) ^ (1 - α) := by
              have halg : (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) -
                  (1 / (128 * ν)) * (N : ℝ) ^ (1 - α) =
                  (1 - 33 / (128 * ν)) * (N : ℝ) ^ (1 - α) := by
                field_simp [hν_pos.ne']; ring
              linarith only [hs_small, halg]
            have h2 : (1 - 33 / (128 * ν)) * (N : ℝ) ^ (1 - α) -
                (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) =
                (15 / (128 * ν)) * (N : ℝ) ^ (1 - α) := by
              field_simp [hν_pos.ne']; ring
            linarith only [htot_gt, htot_eq, hw_lt, h1, h2]
          · have hb_lt : (N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) -
                totalBusyServers q < (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) :=
              (min_lt_iff.mp hq_ssc).resolve_left (not_lt.mpr hw_ge)
            have hdiff : (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) -
                (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) =
                (1 / (8 * ν)) * (N : ℝ) ^ (1 - α) := by
              field_simp [hν_pos.ne']; ring
            have h15_16 : (15 / (128 * ν)) * (N : ℝ) ^ (1 - α) ≤
                (1 / (8 * ν)) * (N : ℝ) ^ (1 - α) := by
              apply mul_le_mul_of_nonneg_right _ hN1a_pos.le
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith only [hν_pos]
            linarith only [hb_lt, hdiff, h15_16]
        have hrate_ge : lam * (N : ℝ) + (1 / k) * (N : ℝ) ^ (1 - α) ≤
            ∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0 := by
          have hN₁_lt : N₁ < N := lt_of_le_of_lt hsub.hN₁_le hN₂_lt
          let μ₁ := μ ⟨0, hN0⟩
          let μ_N1 := rateAt (Nat.le_of_lt hsub.hN) μ N₁
          have hμ_N1_eq : μ_N1 = μ ⟨N₁, hN₁_lt⟩ := rateAt_of_lt _ μ hN₁_lt
          have hsplit3 : (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) =
              (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁),
                if 1 ≤ (q n : ℕ) then μ n else 0) +
              (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                if 1 ≤ (q n : ℕ) then μ n else 0) +
              (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                if 1 ≤ (q n : ℕ) then μ n else 0) := by
            have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun n : Fin N ↦ n.val < N₂) (fun n ↦ if 1 ≤ (q n : ℕ) then μ n else 0)
            have h2 := Finset.sum_filter_add_sum_filter_not
              (Finset.univ.filter (fun n : Fin N ↦ n.val < N₂))
              (fun n : Fin N ↦ n.val < N₁) (fun n ↦ if 1 ≤ (q n : ℕ) then μ n else 0)
            simp only [Finset.filter_filter] at h2
            have hcong1 : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ n.val < N₁),
                (if 1 ≤ (q n : ℕ) then μ n else 0) =
                ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁),
                  (if 1 ≤ (q n : ℕ) then μ n else 0) := by
              congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hsub.hN₁_le, h⟩⟩
            have hcong2 : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ ¬ n.val < N₁),
                (if 1 ≤ (q n : ℕ) then μ n else 0) =
                ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                  (if 1 ≤ (q n : ℕ) then μ n else 0) := by
              congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hcong3 : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂),
                (if 1 ≤ (q n : ℕ) then μ n else 0) =
                ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                  (if 1 ≤ (q n : ℕ) then μ n else 0) := by
              congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [← h1, ← h2, hcong1, hcong2, hcong3]
          have hg1 : (1 - δ) * (N : ℝ) - μ₁ * (1 + 8 * Real.log (N : ℝ) ^ 2) ≤
              ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁),
                if 1 ≤ (q n : ℕ) then μ n else 0 := by
            have hcompl_eq : (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁),
                if 1 ≤ (q n : ℕ) then μ n else 0) +
                (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁),
                  if (q n : ℕ) = 0 then μ n else 0) = (1 - δ) * (N : ℝ) := by
              rw [← Finset.sum_add_distrib, ← hsub.hN₁_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              by_cases h0 : (q n : ℕ) = 0 <;> simp [h0, Nat.one_le_iff_ne_zero]
            have hidle_le : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁),
                (if (q n : ℕ) = 0 then μ n else 0) ≤ μ₁ * idlePrefixCount N₁ q := by
              rw [idlePrefixCount_def, Finset.mul_sum]
              refine Finset.sum_le_sum fun n _ ↦ ?_
              split_ifs
              · rw [mul_one]; exact hsub.hanti (Fin.mk_le_mk.mpr (Nat.zero_le n.val))
              · simp
            have hmb1 : μ₁ * idlePrefixCount N₁ q ≤ μ₁ * (1 + 8 * Real.log (N : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hq_mb.1 (hsub.hμ_pos _).le
            linarith
          have hg2 : lam * (N : ℝ) - (1 - δ) * (N : ℝ) -
              μ_N1 * (5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
              ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                if 1 ≤ (q n : ℕ) then μ n else 0 := by
            have hmid_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                μ n = lam * (N : ℝ) - (1 - δ) * (N : ℝ) := by
              have h := Finset.sum_filter_add_sum_filter_not
                (Finset.univ.filter (fun n : Fin N ↦ n.val < N₂))
                (fun n : Fin N ↦ n.val < N₁) μ
              simp only [Finset.filter_filter] at h
              have hc1 : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ n.val < N₁), μ n =
                  (1 - δ) * (N : ℝ) := by
                rw [← hsub.hN₁_sum]; congr 1; ext n
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hsub.hN₁_le, h⟩⟩
              have hc2 : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ ¬ n.val < N₁),
                  μ n = ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                    μ n := by
                congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              rw [hsub.hN₂_sum, hc1, hc2] at h
              linarith
            have hcompl_eq :
                (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                  if 1 ≤ (q n : ℕ) then μ n else 0) +
                (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                  if (q n : ℕ) = 0 then μ n else 0) = lam * (N : ℝ) - (1 - δ) * (N : ℝ) := by
              rw [← Finset.sum_add_distrib, ← hmid_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              by_cases h0 : (q n : ℕ) = 0 <;> simp [h0, Nat.one_le_iff_ne_zero]
            have hμ_N1_pos : 0 < μ_N1 := by rw [hμ_N1_eq]; exact hsub.hμ_pos _
            have hidle_le :
                ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                  (if (q n : ℕ) = 0 then μ n else 0) ≤
                μ_N1 * idlePrefixCount N₂ q := by
              rw [idlePrefixCount_def]
              calc ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                      (if (q n : ℕ) = 0 then μ n else 0)
                  ≤ ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₁ ≤ n.val ∧ n.val < N₂),
                      μ_N1 * (if (q n : ℕ) = 0 then (1 : ℝ) else 0) := by
                    refine Finset.sum_le_sum fun n hn ↦ ?_
                    split_ifs
                    · rw [mul_one, hμ_N1_eq]
                      exact hsub.hanti (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hn).2.1)
                    · simp
                _ ≤ ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
                      μ_N1 * (if (q n : ℕ) = 0 then (1 : ℝ) else 0) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg
                      (fun n hn ↦ by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                        exact hn.2)
                      (fun _ _ _ ↦ by positivity)
                _ = μ_N1 * ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
                      if (q n : ℕ) = 0 then (1 : ℝ) else 0 := (Finset.mul_sum _ _ _).symm
            have hmb2 : μ_N1 * idlePrefixCount N₂ q ≤
                μ_N1 * (5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hq_mb.2 hμ_N1_pos.le
            linarith
          have hg3 : (3 / (2 * k)) * (N : ℝ) ^ (1 - α) ≤
              ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                if 1 ≤ (q n : ℕ) then μ n else 0 := by
            have hcnt_ge : (15 / (128 * ν)) * (N : ℝ) ^ (1 - α) ≤
                ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                  if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0 := by
              have hsplit_cnt : totalBusyServers q =
                  (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
                    if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) +
                  (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                    if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) := by
                rw [totalBusyServers_eq]
                have h := Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun n : Fin N ↦ n.val < N₂) (fun n ↦ if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0)
                have hc : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂),
                    (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) =
                    ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                      (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) := by
                  congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                rw [← h, hc]
              have hhead_le : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
                  (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) ≤ (N₂ : ℝ) := by
                calc ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
                        (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0)
                    ≤ ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), (1 : ℝ) :=
                      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
                  _ = (N₂ : ℝ) := by
                      have hbi : (Finset.univ.filter (fun a : Fin N ↦ a.val < N₂)).card =
                          (Finset.range N₂).card := by
                        refine Finset.card_bij (fun a _ ↦ a.val)
                          (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
                          (fun _ _ _ _ h ↦ Fin.ext h)
                          (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hsub.hN₂_le⟩,
                            by simp [Finset.mem_range.mp hm], rfl⟩)
                      simp [hbi]
              linarith
            have hrate_tail : ε * ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) ≤
                ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                  if 1 ≤ (q n : ℕ) then μ n else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun n _ ↦ ?_
              split_ifs
              · rw [mul_one]; exact hsub.hμ_lower n
              · simp
            have h1k : 3 / (2 * k) ≤ ε * (15 / (128 * ν)) := by
              rw [hk_eq]
              have h1 : 3 / (2 * (16 * ν / ε)) = (3 * ε) / (32 * ν) := by
                field_simp [hν_pos.ne', hsub.hε_pos.ne']
                ring
              rw [h1, div_le_iff₀ (by positivity)]
              have h2 : ε * (15 / (128 * ν)) * (32 * ν) = (15 / 4) * ε := by
                field_simp [hν_pos.ne']; ring
              linarith only [h2, hsub.hε_pos]
            calc (3 / (2 * k)) * (N : ℝ) ^ (1 - α)
                ≤ (ε * (15 / (128 * ν))) * (N : ℝ) ^ (1 - α) :=
                  mul_le_mul_of_nonneg_right h1k hN1a_pos.le
              _ = ε * ((15 / (128 * ν)) * (N : ℝ) ^ (1 - α)) := by ring
              _ ≤ ε * ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                    (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) :=
                  mul_le_mul_of_nonneg_left hcnt_ge hsub.hε_pos.le
              _ ≤ ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ N₂ ≤ n.val),
                    if 1 ≤ (q n : ℕ) then μ n else 0 := hrate_tail
          have hdrift_div : μ₁ * (1 + 8 * Real.log (N : ℝ) ^ 2) +
              μ_N1 * (5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ≤
              (1 / (2 * k)) * (N : ℝ) ^ (1 - α) := by
            have h1 := hsub.hdrift_rep
            have h2 : k * (μ₁ * (1 + 8 * Real.log (N : ℝ) ^ 2) +
                μ_N1 * (5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) ≤
                (1 / 2) * (N : ℝ) ^ (1 - α) := by
              have hpos : 0 ≤ k * μ_N2 := mul_nonneg hk_pos.le hμ_N2_pos.le
              have hassoc : k * (μ₁ * (1 + 8 * Real.log (N : ℝ) ^ 2) +
                  μ_N1 * (5 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) + k * μ_N2 =
                  kSub b (rateAt (Nat.le_of_lt hsub.hN) μ N₂) ε *
                    (rateAt (Nat.le_of_lt hsub.hN) μ N₂ +
                      μ ⟨0, Nat.lt_trans zero_lt_one hsub.hN⟩ * (1 + 8 * Real.log (N : ℝ) ^ 2) +
                      rateAt (Nat.le_of_lt hsub.hN) μ N₁ * 5 *
                        Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
                dsimp only [k, μ_N2, μ_N1, μ₁]
                ring
              linarith only [h1, hpos, hassoc]
            rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
            linarith only [h2]
          have hhalf_k : (3 / (2 * k)) * (N : ℝ) ^ (1 - α) - (1 / (2 * k)) * (N : ℝ) ^ (1 - α) =
              (1 / k) * (N : ℝ) ^ (1 - α) := by
            field_simp [hk_pos.ne']; ring
          linarith only [hsplit3, hg1, hg2, hg3, hdrift_div, hhalf_k]
        have hdef_le : lam + (N : ℝ) ^ (-α) -
            (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ) ≤
            (1 - 1 / k) * (N : ℝ) ^ (-α) := by
          have h1 : lam + (N : ℝ) ^ (-α) = 1 := by linarith only [hsub.hlam]
          have hlamN : lam * (N : ℝ) = (N : ℝ) - (N : ℝ) ^ (1 - α) := by
            rw [hsub.hlam, sub_mul, one_mul, mul_comm ((N : ℝ) ^ (-α)) (N : ℝ), hN_mul_Na]
          have hdiv_rate : 1 - (1 - 1 / k) * (N : ℝ) ^ (-α) ≤
              (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ) := by
            rw [le_div_iff₀ hN_pos]
            have hmul : (1 - (1 - 1 / k) * (N : ℝ) ^ (-α)) * (N : ℝ) =
                lam * (N : ℝ) + (1 / k) * (N : ℝ) ^ (1 - α) := by
              calc (1 - (1 - 1 / k) * (N : ℝ) ^ (-α)) * (N : ℝ)
                  = (N : ℝ) - (1 - 1 / k) * ((N : ℝ) * (N : ℝ) ^ (-α)) := by ring
                _ = (N : ℝ) - (1 - 1 / k) * (N : ℝ) ^ (1 - α) := by rw [hN_mul_Na]
                _ = ((N : ℝ) - (N : ℝ) ^ (1 - α)) + (1 / k) * (N : ℝ) ^ (1 - α) := by ring
                _ = lam * (N : ℝ) + (1 / k) * (N : ℝ) ^ (1 - α) := by rw [← hlamN]
            linarith only [hrate_ge, hmul]
          linarith only [h1, hdiv_rate]
        have hNa_inv : (N : ℝ) ^ α * (N : ℝ) ^ (-α) = 1 := by
          rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
        have hnonneg : 0 ≤ (N : ℝ) ^ α *
            steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) :=
          mul_nonneg hNa_pos.le (steinTestFun_nonneg _ _ _)
        calc (N : ℝ) ^ α * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) *
              (lam + (N : ℝ) ^ (-α) -
                (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
            ≤ (N : ℝ) ^ α *
                steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) *
                ((1 - 1 / k) * (N : ℝ) ^ (-α)) :=
              mul_le_mul_of_nonneg_left hdef_le hnonneg
          _ = (1 - 1 / k) * ((N : ℝ) ^ α * (N : ℝ) ^ (-α)) *
                steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) := by ring
          _ = (1 - 1 / k) *
                steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) := by
              rw [hNa_inv, mul_one]
      · have h1k : 0 ≤ 1 - 1 / k := by
          have : 1 / k ≤ 1 := (div_le_one hk_pos).mpr h1_le_k
          linarith only [this]
        exact mul_nonneg h1k (steinTestFun_nonneg _ _ _)
    have hf_bad : ∀ q : QueueState N b, f q ≤ 2 * (N : ℝ) ^ α * (b : ℝ) ^ r := fun q ↦ by
      dsimp only [f]
      exact subHW_bad_drift_bound hN0 hsub.hb (by omega) hsub.hlam hηs_nonneg hsub.hμ_pos q
    have hfirst_le : ∑ q : QueueState N b, π.real {q} * f q ≤
        (1 - 1 / k) * M j s +
          2 * (N : ℝ) ^ α * (b : ℝ) ^ r * (5 * Real.exp (-(2 * (r : ℝ) * Real.log (N : ℝ)))) := by
      classical
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : QueueState N b ↦ q ∈ E_good) (fun q ↦ π.real {q} * f q)
      have h1 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_good),
          π.real {q} * f q ≤ (1 - 1 / k) * M j s := by
        calc ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_good),
              π.real {q} * f q
            ≤ ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_good),
                π.real {q} *
                  ((1 - 1 / k) *
                    steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ))) :=
              Finset.sum_le_sum fun q hq ↦
                mul_le_mul_of_nonneg_left (hf_good q (Finset.mem_filter.mp hq).2) measureReal_nonneg
          _ ≤ ∑ q : QueueState N b,
                π.real {q} *
                  ((1 - 1 / k) *
                    steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ))) :=
              Finset.sum_le_univ_sum_of_nonneg fun q ↦ by
                have hst :=
                  steinTestFun_nonneg (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ))
                have h1k : 0 ≤ 1 - 1 / k := by
                  have : 1 / k ≤ 1 := (div_le_one hk_pos).mpr h1_le_k
                  linarith only [this]
                exact mul_nonneg measureReal_nonneg (mul_nonneg h1k hst)
          _ = (1 - 1 / k) * M j s := by
              dsimp only [M]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ by ring
      have h2 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_good),
          π.real {q} * f q ≤
          2 * (N : ℝ) ^ α * (b : ℝ) ^ r * π.real E_goodᶜ := by
        calc ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_good),
              π.real {q} * f q
            ≤ ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_good),
                π.real {q} * (2 * (N : ℝ) ^ α * (b : ℝ) ^ r) :=
              Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hf_bad q) measureReal_nonneg
          _ = (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_good),
                π.real {q}) * (2 * (N : ℝ) ^ α * (b : ℝ) ^ r) :=
              (Finset.sum_mul _ _ _).symm
          _ = π.real E_goodᶜ * (2 * (N : ℝ) ^ α * (b : ℝ) ^ r) := by
              congr 1
              rw [← measureReal_biUnion_finset
                (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
                (fun x _ ↦ measurableSet_singleton x)]
              congr 1; ext q
              simp
          _ = 2 * (N : ℝ) ^ α * (b : ℝ) ^ r * π.real E_goodᶜ := by ring
      have h2' : 2 * (N : ℝ) ^ α * (b : ℝ) ^ r * π.real E_goodᶜ ≤
          2 * (N : ℝ) ^ α * (b : ℝ) ^ r * (5 * Real.exp (-(2 * (r : ℝ) * Real.log (N : ℝ)))) := by
        rw [show -(2 * (r : ℝ) * Real.log (N : ℝ)) = -2 * (r : ℝ) * Real.log (N : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left hE_compl (by positivity)
      linarith only [hsplit, h1, h2, h2']
    have hbudget := tail_budget_le hN0 (show j ≤ r by omega) hj1 (by norm_num : (0 : ℝ) ≤ 5)
      hsub.hα_pos.le (Nat.cast_nonneg b) hsub.toSubHWAssumptions.hb_pow
    norm_num at hbudget
    have hcomb : (∑ q : QueueState N b, π.real {q} * f q) +
        (2 : ℝ) ^ (j + 1) / (N : ℝ) ^ ((j : ℝ) - α) ≤
        (1 - 1 / k) * M j s + 12 * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) := by
      linarith only [hfirst_le, hbudget]
    have hstep := stein_stationary_moment_step hN0 hlam_pos hlam_le hsub.hμ_pos hsub.hμ_sum
      hprob (η := η - (s : ℝ) / (N : ℝ)) hj1
    have hshift : (∑ q : QueueState N b, π.real {q} *
        steinTestFun (η - (s : ℝ) / (N : ℝ)) (j - 1)
          (totalQueueLen q / (N : ℝ) + 1 / (N : ℝ))) = M (j - 1) (s + 1) := by
      dsimp only [M]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [steinTestFun_add_inv_eq_sub_inv]
    have hstep' : M j s ≤ (∑ q : QueueState N b, π.real {q} * f q) +
        (2 : ℝ) ^ (j + 1) / (N : ℝ) ^ ((j : ℝ) - α) +
        ((j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := by
      dsimp only [π] at hstep
      rw [hshift] at hstep
      exact hstep
    have h_inv_k : (1 / k) * M j s ≤
        12 * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
          ((j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := by
      linarith only [hstep', hcomb]
    calc M j s
        = k * ((1 / k) * M j s) := by rw [← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul]
      _ ≤ k * (12 * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
            ((j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1)) :=
          mul_le_mul_of_nonneg_left h_inv_k hk_pos.le
      _ = 12 * k * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
            (k * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := by ring
  simpa [M] using shifted_moment_bound_sub hN0 hsub.hr hsub.hα_pos.le hk_ge hM0 hrec

/-- First-moment (`r = 1`) corollary of Theorem `\ref{thm:main}` (1) (`arXiv:2509.23918v1`,
Section 2): under any valid JFSQ routing rule `prob` prioritizing idle servers in the fastest
`N₁` and `N₂` prefixes,
`𝔼[Q̄] ≤ N₂ / N + (1 - 4 / (k_{sub} ε)) N^{-α} + 34 k_{sub} / N^{1 - α}`. -/
theorem thm_main_sub_first_moment {N b N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b 1 N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hroute₁ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₁ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₁ ∧ (q n : ℕ) = 0), prob q n = 1)
    (hroute₂ : ∀ q : QueueState N b, (∃ m : Fin N, m.val < N₂ ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂ ∧ (q n : ℕ) = 0), prob q n = 1) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    avgQueueLen π ≤
      (N₂ : ℝ) / (N : ℝ) + (1 - 4 / (k * ε)) * (N : ℝ) ^ (-α) +
        34 * k / (N : ℝ) ^ (1 - α) := by
  intro μ_N2 k π
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
  let η : ℝ := (N₂ : ℝ) / (N : ℝ) + (1 - 4 / (k * ε)) * (N : ℝ) ^ (-α)
  have hm := thm_main_sub hsub hprob hroute₁ hroute₂
  simp only [pow_one, Nat.cast_one, mul_one] at hm
  have hpt : ∀ q : QueueState N b,
      totalQueueLen q / (N : ℝ) ≤ η + steinTestFun η 1 (totalQueueLen q / (N : ℝ)) := by
    intro q
    simp only [steinTestFun_def, pow_one]
    linarith [le_max_left (totalQueueLen q / (N : ℝ) - η) 0]
  have huniv : ∑ q : QueueState N b, π.real {q} = 1 := sum_measureReal_singleton_eq_one π
  calc avgQueueLen π
      = ∑ q : QueueState N b, π.real {q} * (totalQueueLen q / (N : ℝ)) := avgQueueLen_eq π
    _ ≤ ∑ q : QueueState N b,
          π.real {q} * (η + steinTestFun η 1 (totalQueueLen q / (N : ℝ))) :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hpt q) measureReal_nonneg
    _ = η * (∑ q : QueueState N b, π.real {q}) +
          ∑ q : QueueState N b, π.real {q} * steinTestFun η 1 (totalQueueLen q / (N : ℝ)) := by
        simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ η]
    _ ≤ η + 17 * (2 * k / (N : ℝ) ^ (1 - α)) := by rw [huniv, mul_one]; linarith
    _ = (N₂ : ℝ) / (N : ℝ) + (1 - 4 / (k * ε)) * (N : ℝ) ^ (-α) +
          34 * k / (N : ℝ) ^ (1 - α) := by
        dsimp only [η]; ring

/-- Priority tie-breaking (`jfsqPriorityProb`) corollary of `thm_main_sub` (no strict rate gap
required). -/
theorem thm_main_sub_priority {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let η := (N₂ : ℝ) / (N : ℝ) + (1 - 4 / (k * ε)) * (N : ℝ) ^ (-α)
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos
      (isJFSQRouting_jfsqPriorityProb (b := b) (Nat.zero_lt_of_lt hsub.hN) hsub.hμ_pos)
    ∑ q : QueueState N b, π.real {q} * steinTestFun η r (totalQueueLen q / (N : ℝ)) ≤
      17 * (2 * k * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  exact thm_main_sub hsub (isJFSQRouting_jfsqPriorityProb (b := b) hN0 hsub.hμ_pos)
    (fun _ hidle ↦ jfsqPriorityProb_prefix_idle_eq_one hN0 hsub.hμ_pos hsub.hanti hidle)
    (fun _ hidle ↦ jfsqPriorityProb_prefix_idle_eq_one hN0 hsub.hμ_pos hsub.hanti hidle)

/-- Strict-gap JFSQ routing corollary of `thm_main_sub` (covers `jfsqUniformProb` whenever
`μ m > μ n` across the `N₁` and `N₂` cutoffs). -/
theorem thm_main_sub_of_strict_gap {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hgap₁ : ∀ n : Fin N, N₁ ≤ n.val → ∀ m : Fin N, m.val < N₁ → μ n < μ m)
    (hgap₂ : ∀ n : Fin N, N₂ ≤ n.val → ∀ m : Fin N, m.val < N₂ → μ n < μ m) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let k := kSub b μ_N2 ε
    let η := (N₂ : ℝ) / (N : ℝ) + (1 - 4 / (k * ε)) * (N : ℝ) ^ (-α)
    let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
    ∑ q : QueueState N b, π.real {q} * steinTestFun η r (totalQueueLen q / (N : ℝ)) ≤
      17 * (2 * k * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r :=
  thm_main_sub hsub hprob
    (fun _ hidle ↦ hprob.prefix_idle_eq_one_of_strict_gap hidle hgap₁)
    (fun _ hidle ↦ hprob.prefix_idle_eq_one_of_strict_gap hidle hgap₂)

/-- Theorem `\ref{thm:main}` (2) (`arXiv:2509.23918v1`, Section 2):
in the Super-Halfin–Whitt regime under any valid JFSQ routing rule `prob`, for every `r ≥ 1`,
`𝔼[(max{Q̄ - 1 - k_{super} log N / N^{1 - α}, 0})^r] ≤ 10 (2 r / N^{1 - α})^r`. -/
theorem thm_main_super {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ)
    (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k := kSuper r b μ₁ ε
    let η := 1 + k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)
    let π := jfsqStationary (lam := lam) (by
        have hlt : (N : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast hsup.hN) (neg_lt_zero.mpr (by linarith [hsup.hα_ge]))
        linarith [hsup.hlam])
      hsup.hμ_pos hprob
    ∑ q : QueueState N b, π.real {q} * steinTestFun η r (totalQueueLen q / (N : ℝ)) ≤
      10 * (2 * (r : ℝ) / (N : ℝ) ^ (1 - α)) ^ r := by
  intro μ₁ k η π
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsup.hN)
  have hα_pos : 0 < α := by linarith [hsup.hα_ge]
  have hlam_pos : 0 < lam := hsup.hlam_pos
  have hlam_le : lam ≤ 1 - (N : ℝ) ^ (-α) := hsup.hlam.le
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hlam_pos hsup.hμ_pos hprob
  have hμ₁_pos : 0 < μ₁ := by linarith [hsup.hμ_one]
  let c₁ : ℝ := 1 / (6 * μ₁)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hN_div_N1a : (N : ℝ) / (N : ℝ) ^ (1 - α) = (N : ℝ) ^ α := by
    have hrpow : (N : ℝ) ^ (1 - α) = (N : ℝ) / (N : ℝ) ^ α := by
      rw [sub_eq_add_neg (1 : ℝ), Real.rpow_add hN_pos, Real.rpow_one,
        Real.rpow_neg hN_pos.le, div_eq_mul_inv]
    rw [hrpow]; field_simp [hN_pos.ne', hNa_pos.ne']
  have hN_mul_Na : (N : ℝ) * (N : ℝ) ^ (-α) = (N : ℝ) ^ (1 - α) := by
    rw [sub_eq_add_neg (1 : ℝ), Real.rpow_add hN_pos, Real.rpow_one]
  have hN1a_dom : 24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 / ε ≤
      (N : ℝ) ^ (1 - α) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := hsup.hr; omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by have := hsup.hb; omega)
    have hden_pos : 0 < 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
    calc 24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 / ε
        = (μ₁ / ε) * (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2) := by ring
      _ ≤ ((N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2)) *
            (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsup.hμ₁_bound hden_pos.le
      _ = (N : ℝ) ^ (1 - α) := div_mul_cancel₀ _ hden_pos.ne'
  have hN1a_ge12 : 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 - α) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
    have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    have h5ε : 5 * ε ≤ (b : ℝ) := by linarith [hsup.hε_le_one]
    have hlog2 := hsup.hlog_ge_two
    have hlog_sq : 2 * Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by rw [sq]; nlinarith
    have h1 : 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) * ε ≤
        24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 := by
      calc 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) * ε
          = (24 * (r : ℝ) * μ₁) * (5 * ε) * (2 * Real.log (N : ℝ)) := by ring
        _ ≤ (24 * (r : ℝ) * μ₁) * (b : ℝ) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h5ε (by positivity)) (by positivity)
        _ = (24 * (r : ℝ) * (b : ℝ) * μ₁) * (2 * Real.log (N : ℝ)) := by ring
        _ ≤ (24 * (r : ℝ) * (b : ℝ) * μ₁) * Real.log (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 := by ring
    have h2 : 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) ≤
        24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hsup.hε_pos]; exact h1
    linarith
  let E_super : Set (QueueState N b) :=
    {q : QueueState N b | superHWLyapunov α k q < (11 / 5) * c₁ * (N : ℝ) ^ (1 - α)}
  have hE_compl : π.real E_superᶜ ≤ Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
    have heq : E_superᶜ =
        {q : QueueState N b | (11 / 5) * c₁ * (N : ℝ) ^ (1 - α) ≤ superHWLyapunov α k q} := by
      ext q; simp [E_super]
    rw [heq]
    dsimp only [μ₁, k, c₁, π]
    exact lem_ssc_super hsup hprob
  let M : ℕ → ℕ → ℝ := fun j s ↦
    ∑ q : QueueState N b, π.real {q} *
      steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ))
  have hM0 : ∀ s : ℕ, s ≤ r → M 0 s ≤ 1 := by
    intro s _
    dsimp only [M]
    simp only [steinTestFun_def, pow_zero, mul_one]
    rw [sum_measureReal_singleton_eq_one π]
  have hrec : ∀ j s : ℕ, 1 ≤ j → j + s ≤ r →
      M j s ≤ (32 / 5 : ℝ) * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
        (2 * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := by
    intro j s hj1 hjs
    have hs_le : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show s ≤ r by omega)
    have hstep := stein_stationary_moment_step hN0 hlam_pos hlam_le hsup.hμ_pos hsup.hμ_sum hprob
      (η := η - (s : ℝ) / (N : ℝ)) hj1
    dsimp only [π] at hstep
    have hshift : (∑ q : QueueState N b, π.real {q} *
        steinTestFun (η - (s : ℝ) / (N : ℝ)) (j - 1)
          (totalQueueLen q / (N : ℝ) + 1 / (N : ℝ))) = M (j - 1) (s + 1) := by
      dsimp only [M]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [steinTestFun_add_inv_eq_sub_inv]
    rw [hshift] at hstep
    have hlog_ge_half : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) := by
      linarith [hsup.hlog_ge_two]
    have hμ₁_s_le : μ₁ * (s : ℝ) ≤ (1 / 120) * (N : ℝ) ^ (1 - α) := by
      have h1 : 120 * μ₁ * (s : ℝ) ≤ 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) := by
        calc 120 * μ₁ * (s : ℝ)
            ≤ 120 * μ₁ * (r : ℝ) :=
              mul_le_mul_of_nonneg_left hs_le (by positivity)
          _ = 240 * (r : ℝ) * μ₁ * (1 / 2) := by ring
          _ ≤ 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) := by
              have hnonneg : 0 ≤ 240 * (r : ℝ) * μ₁ := by positivity
              exact mul_le_mul_of_nonneg_left hlog_ge_half hnonneg
      linarith
    have hηs_nonneg : 0 ≤ η - (s : ℝ) / (N : ℝ) := by
      have hs_le_N : (s : ℝ) ≤ (N : ℝ) := by
        have h1 : (s : ℝ) ≤ (N : ℝ) ^ (1 - α) := by nlinarith [hsup.hμ_one]
        have h2 : (N : ℝ) ^ (1 - α) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ (1 - α) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hsup.hN.le) (by linarith)
            _ = (N : ℝ) := Real.rpow_one _
        linarith
      have hdiv_le1 : (s : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hs_le_N
      have hb_sub : 0 ≤ (b : ℝ) - 1 := by
        have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
        linarith
      have hk_nonneg : 0 ≤ k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) := by
        dsimp only [k, kSuper]
        have hεp : 0 < ε := hsup.hε_pos
        positivity
      dsimp only [η]
      linarith
    let f : QueueState N b → ℝ := fun q ↦
      if η - (s : ℝ) / (N : ℝ) + 1 / (N : ℝ) < totalQueueLen q / (N : ℝ) then
        (N : ℝ) ^ α * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) *
          (lam + (N : ℝ) ^ (-α) -
            (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
      else 0
    have hf_good : ∀ q : QueueState N b, q ∈ E_super →
        f q ≤ (3 / 8) * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) := by
      intro q hq
      dsimp only [f]
      split_ifs with hgt
      · have htot_gt : (N : ℝ) + k * (N : ℝ) ^ α * Real.log (N : ℝ) - (s : ℝ) + 1 <
            totalQueueLen q := by
          have hmul := (lt_div_iff₀ hN_pos).mp hgt
          dsimp only [η] at hmul
          have hdist : (N : ℝ) * (1 + k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) -
              (s : ℝ) / (N : ℝ) + 1 / (N : ℝ)) =
              (N : ℝ) + k * (N : ℝ) ^ α * Real.log (N : ℝ) - (s : ℝ) + 1 := by
            calc (N : ℝ) * (1 + k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) -
                  (s : ℝ) / (N : ℝ) + 1 / (N : ℝ))
                = (N : ℝ) + k * ((N : ℝ) / (N : ℝ) ^ (1 - α)) * Real.log (N : ℝ) -
                    (N : ℝ) * ((s : ℝ) / (N : ℝ)) + (N : ℝ) * (1 / (N : ℝ)) := by ring
              _ = (N : ℝ) + k * (N : ℝ) ^ α * Real.log (N : ℝ) - (s : ℝ) + 1 := by
                  rw [hN_div_N1a]; field_simp [hN_pos.ne']
          linarith
        have h11c₁ : (11 / 5) * c₁ = 11 / (30 * μ₁) := by
          dsimp only [c₁]; field_simp [hμ₁_pos.ne']; ring
        have hidle_bound : (N : ℝ) - totalBusyServers q ≤
            (11 / (30 * μ₁)) * (N : ℝ) ^ (1 - α) + (s : ℝ) := by
          have htot_eq : totalQueueLen q = totalBusyServers q + totalWaitingJobs q :=
            totalQueueLen_eq_busy_add_waiting q
          dsimp only [E_super, Set.mem_ofPred_eq] at hq
          rw [superHWLyapunov_def, h11c₁] at hq
          rcases min_cases (totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ))
            ((N : ℝ) - totalBusyServers q) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin] at hq; linarith
          · rw [hmin] at hq; linarith
        have hidle_rate : (N : ℝ) - (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) ≤
            μ₁ * ((N : ℝ) - totalBusyServers q) := by
          have hcompl : (N : ℝ) - (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) =
              ∑ n : Fin N, if (q n : ℕ) = 0 then μ n else 0 := by
            have hsum : (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) +
                (∑ n : Fin N, if (q n : ℕ) = 0 then μ n else 0) = (N : ℝ) := by
              rw [← Finset.sum_add_distrib, ← hsup.hμ_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              by_cases h0 : (q n : ℕ) = 0 <;> simp [h0, Nat.one_le_iff_ne_zero]
            linarith
          have hcnt : (N : ℝ) - totalBusyServers q =
              ∑ n : Fin N, if (q n : ℕ) = 0 then (1 : ℝ) else 0 := by
            have hsum : totalBusyServers q +
                (∑ n : Fin N, if (q n : ℕ) = 0 then (1 : ℝ) else 0) = (N : ℝ) := by
              rw [totalBusyServers_eq, ← Finset.sum_add_distrib]
              have hNcard : ∑ _n : Fin N, (1 : ℝ) = (N : ℝ) := by simp
              rw [← hNcard]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              by_cases h0 : (q n : ℕ) = 0 <;> simp [h0, Nat.one_le_iff_ne_zero]
            linarith
          rw [hcompl, hcnt, Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          split_ifs
          · rw [mul_one]; exact hsup.hanti (Fin.mk_le_mk.mpr (Nat.zero_le n.val))
          · simp
        have hmul_idle : μ₁ * ((N : ℝ) - totalBusyServers q) ≤ (3 / 8) * (N : ℝ) ^ (1 - α) := by
          calc μ₁ * ((N : ℝ) - totalBusyServers q)
              ≤ μ₁ * ((11 / (30 * μ₁)) * (N : ℝ) ^ (1 - α) + (s : ℝ)) :=
                mul_le_mul_of_nonneg_left hidle_bound hμ₁_pos.le
            _ = (11 / 30) * (N : ℝ) ^ (1 - α) + μ₁ * (s : ℝ) := by
                field_simp [hμ₁_pos.ne']
            _ ≤ (11 / 30) * (N : ℝ) ^ (1 - α) + (1 / 120) * (N : ℝ) ^ (1 - α) := by linarith
            _ = (3 / 8) * (N : ℝ) ^ (1 - α) := by ring
        have hdef_le : lam + (N : ℝ) ^ (-α) -
            (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ) ≤
            (3 / 8) * (N : ℝ) ^ (-α) := by
          have h1 : lam + (N : ℝ) ^ (-α) = 1 := by linarith [hsup.hlam]
          rw [h1, sub_le_iff_le_add, ← sub_le_iff_le_add']
          have hmul_eq : (3 / 8) * (N : ℝ) ^ (-α) * (N : ℝ) = (3 / 8) * (N : ℝ) ^ (1 - α) := by
            calc (3 / 8) * (N : ℝ) ^ (-α) * (N : ℝ)
                = (3 / 8) * ((N : ℝ) * (N : ℝ) ^ (-α)) := by ring
              _ = (3 / 8) * (N : ℝ) ^ (1 - α) := by rw [hN_mul_Na]
          have hnum : (1 - (3 / 8) * (N : ℝ) ^ (-α)) * (N : ℝ) ≤
              ∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0 := by
            rw [sub_mul, one_mul, hmul_eq]
            linarith
          exact (le_div_iff₀ hN_pos).mpr hnum
        have hNa_inv : (N : ℝ) ^ α * (N : ℝ) ^ (-α) = 1 := by
          rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
        have hnonneg : 0 ≤ (N : ℝ) ^ α *
            steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) :=
          mul_nonneg hNa_pos.le (steinTestFun_nonneg _ _ _)
        calc (N : ℝ) ^ α * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) *
              (lam + (N : ℝ) ^ (-α) -
                (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
            ≤ (N : ℝ) ^ α *
                steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) *
                ((3 / 8) * (N : ℝ) ^ (-α)) :=
              mul_le_mul_of_nonneg_left hdef_le hnonneg
          _ = (3 / 8) * ((N : ℝ) ^ α * (N : ℝ) ^ (-α)) *
                steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) := by ring
          _ = (3 / 8) * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) := by
              rw [hNa_inv, mul_one]
      · exact mul_nonneg (by norm_num) (steinTestFun_nonneg _ _ _)
    have hf_bad : ∀ q : QueueState N b, f q ≤ 2 * (N : ℝ) ^ α * (b : ℝ) ^ r := by
      intro q
      dsimp only [f]
      split_ifs with hgt
      · have hdef_le : lam + (N : ℝ) ^ (-α) -
            (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ) ≤ 2 := by
          have h1 : lam + (N : ℝ) ^ (-α) = 1 := by linarith [hsup.hlam]
          have h2 : 0 ≤ (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ) :=
            div_nonneg (Finset.sum_nonneg fun n _ ↦ by
              split_ifs <;> [exact (hsup.hμ_pos n).le; exact le_rfl]) hN_pos.le
          linarith
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by
          have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
          linarith
        have hst_le : steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) ≤
            (b : ℝ) ^ r :=
          (steinTestFun_le_b_pow hN0 hηs_nonneg j q).trans
            (pow_le_pow_right₀ hb1 (show j ≤ r by omega))
        have hnonneg : 0 ≤ (N : ℝ) ^ α *
            steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) :=
          mul_nonneg hNa_pos.le (steinTestFun_nonneg _ _ _)
        calc (N : ℝ) ^ α * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) *
              (lam + (N : ℝ) ^ (-α) -
                (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) / (N : ℝ))
            ≤ (N : ℝ) ^ α *
                steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left hdef_le hnonneg
          _ ≤ (N : ℝ) ^ α * (b : ℝ) ^ r * 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hst_le hNa_pos.le) (by norm_num)
          _ = 2 * (N : ℝ) ^ α * (b : ℝ) ^ r := by ring
      · positivity
    have hfirst_le : ∑ q : QueueState N b, π.real {q} * f q ≤
        (3 / 8) * M j s + 2 * (N : ℝ) ^ α * (b : ℝ) ^ r *
          Real.exp (-(2 * (r : ℝ) * Real.log (N : ℝ))) := by
      classical
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : QueueState N b ↦ q ∈ E_super) (fun q ↦ π.real {q} * f q)
      have h1 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super),
          π.real {q} * f q ≤ (3 / 8) * M j s := by
        calc ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super),
              π.real {q} * f q
            ≤ ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ q ∈ E_super),
                π.real {q} *
                  ((3 / 8) * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ))) :=
              Finset.sum_le_sum fun q hq ↦
                mul_le_mul_of_nonneg_left (hf_good q (Finset.mem_filter.mp hq).2) measureReal_nonneg
          _ ≤ ∑ q : QueueState N b,
                π.real {q} *
                  ((3 / 8) * steinTestFun (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ))) :=
              Finset.sum_le_univ_sum_of_nonneg fun q ↦ by
                have := steinTestFun_nonneg (η - (s : ℝ) / (N : ℝ)) j (totalQueueLen q / (N : ℝ))
                positivity
          _ = (3 / 8) * M j s := by
              dsimp only [M]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ by ring
      have h2 : ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_super),
          π.real {q} * f q ≤
          2 * (N : ℝ) ^ α * (b : ℝ) ^ r * π.real E_superᶜ := by
        calc ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_super),
              π.real {q} * f q
            ≤ ∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_super),
                π.real {q} * (2 * (N : ℝ) ^ α * (b : ℝ) ^ r) :=
              Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hf_bad q) measureReal_nonneg
          _ = (∑ q ∈ Finset.univ.filter (fun q : QueueState N b ↦ ¬ q ∈ E_super),
                π.real {q}) * (2 * (N : ℝ) ^ α * (b : ℝ) ^ r) :=
              (Finset.sum_mul _ _ _).symm
          _ = π.real E_superᶜ * (2 * (N : ℝ) ^ α * (b : ℝ) ^ r) := by
              congr 1
              rw [← measureReal_biUnion_finset
                (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
                (fun x _ ↦ measurableSet_singleton x)]
              congr 1; ext q
              simp
          _ = 2 * (N : ℝ) ^ α * (b : ℝ) ^ r * π.real E_superᶜ := by ring
      have h2' : 2 * (N : ℝ) ^ α * (b : ℝ) ^ r * π.real E_superᶜ ≤
          2 * (N : ℝ) ^ α * (b : ℝ) ^ r * Real.exp (-(2 * (r : ℝ) * Real.log (N : ℝ))) := by
        rw [show -(2 * (r : ℝ) * Real.log (N : ℝ)) = -2 * (r : ℝ) * Real.log (N : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left hE_compl (by positivity)
      linarith
    have hbudget := tail_budget_le hN0 (show j ≤ r by omega) hj1 zero_le_one
      hα_pos.le (Nat.cast_nonneg b) hsup.hb_pow
    norm_num at hbudget
    have hfive_eighths : (5 / 8 : ℝ) * M j s ≤
        4 * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
          ((j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := by
      have hstep' : M j s ≤ (∑ q : QueueState N b, π.real {q} * f q) +
          (2 : ℝ) ^ (j + 1) / (N : ℝ) ^ ((j : ℝ) - α) +
          ((j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := hstep
      linarith
    calc M j s
        = (8 / 5 : ℝ) * ((5 / 8 : ℝ) * M j s) := by ring
      _ ≤ (8 / 5 : ℝ) * (4 * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
            ((j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1)) :=
          mul_le_mul_of_nonneg_left hfive_eighths (by norm_num)
      _ = (32 / 5 : ℝ) * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
            ((8 / 5 : ℝ) * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := by ring
      _ ≤ (32 / 5 : ℝ) * (2 : ℝ) ^ j / (N : ℝ) ^ ((j : ℝ) - α) +
            (2 * (j : ℝ) / (N : ℝ) ^ (1 - α)) * M (j - 1) (s + 1) := by
          have hM_nonneg : 0 ≤ M (j - 1) (s + 1) := Finset.sum_nonneg fun q _ ↦
            mul_nonneg measureReal_nonneg (steinTestFun_nonneg _ _ _)
          have hcoeff_le : (8 / 5 : ℝ) * (j : ℝ) / (N : ℝ) ^ (1 - α) ≤
              2 * (j : ℝ) / (N : ℝ) ^ (1 - α) := by
            apply div_le_div_of_nonneg_right _ hN1a_pos.le
            nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
          linarith [mul_le_mul_of_nonneg_right hcoeff_le hM_nonneg]
  simpa [M] using shifted_moment_bound_super hN0 hsup.hr hα_pos.le hM0 hrec

/-- First-moment (`r = 1`) corollary of Theorem `\ref{thm:main}` (2) (`arXiv:2509.23918v1`,
Section 2): `𝔼[Q̄] ≤ 1 + k_{super} log N / N^{1 - α} + 20 / N^{1 - α}`. -/
theorem thm_main_super_first_moment {N b N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b 1 N₂ lam α ε μ)
    (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k := kSuper 1 b μ₁ ε
    let π := jfsqStationary (lam := lam) (by
        have hlt : (N : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast hsup.hN) (neg_lt_zero.mpr (by linarith [hsup.hα_ge]))
        linarith [hsup.hlam])
      hsup.hμ_pos hprob
    avgQueueLen π ≤
      1 + k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) + 20 / (N : ℝ) ^ (1 - α) := by
  intro μ₁ k π
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hα_pos : 0 < α := by linarith [hsup.hα_ge]
  have hlam_pos : 0 < lam := hsup.hlam_pos
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hlam_pos hsup.hμ_pos hprob
  let η : ℝ := 1 + k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α)
  have hm := thm_main_super hsup hprob
  simp only [pow_one, Nat.cast_one, mul_one] at hm
  have hpt : ∀ q : QueueState N b,
      totalQueueLen q / (N : ℝ) ≤ η + steinTestFun η 1 (totalQueueLen q / (N : ℝ)) := by
    intro q
    simp only [steinTestFun_def, pow_one]
    linarith [le_max_left (totalQueueLen q / (N : ℝ) - η) 0]
  have huniv : ∑ q : QueueState N b, π.real {q} = 1 := sum_measureReal_singleton_eq_one π
  calc avgQueueLen π
      = ∑ q : QueueState N b, π.real {q} * (totalQueueLen q / (N : ℝ)) := avgQueueLen_eq π
    _ ≤ ∑ q : QueueState N b,
          π.real {q} * (η + steinTestFun η 1 (totalQueueLen q / (N : ℝ))) :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hpt q) measureReal_nonneg
    _ = η * (∑ q : QueueState N b, π.real {q}) +
          ∑ q : QueueState N b, π.real {q} * steinTestFun η 1 (totalQueueLen q / (N : ℝ)) := by
        simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ η]
    _ ≤ η + 10 * (2 / (N : ℝ) ^ (1 - α)) := by rw [huniv, mul_one]; linarith
    _ = 1 + k * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) + 20 / (N : ℝ) ^ (1 - α) := by
        dsimp only [η]; ring

end MainMomentBounds

end Papers.arxiv_2509_23918

end
