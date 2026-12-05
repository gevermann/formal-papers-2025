module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "The Asymptotic
   Equivalence of Level-Based and Share-Based Loss Functions", arXiv:2511.14812,
   https://arxiv.org/abs/2511.14812. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_14812/README.md.
-/


public import Papers.arxiv_2511_14812.WeightedCesaro
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Standing-Assumption Counterexamples for Weighted Cesàro Equivalence

This module formalizes standing-assumption counterexamples for Charles D. Coleman, *The Asymptotic
Equivalence of Level-Based and Share-Based Loss Functions* (`arXiv:2511.14812v1`). Each
counterexample satisfies every explicit assumption of the source statement while demonstrating
sharpness of the missing scale factor $n^{p+q}$, the equal-means condition $\mu_x = \mu_y$, and
the Cobb-Douglas scale constant $K = \mu_y^{p+q}$.

## Main declarations

* `exists_cesaroRegularityAssumptions_eq_means_not_unscaled`: deterministic sequences with
  $X_i, Y_i \ge 1$ and $\mu_x = \mu_y = 3/2$ satisfying `CesaroRegularityAssumptions` for $p = 1$,
  $w \equiv 1$, where unscaled asymptotic equivalence fails while $n^1$-scaled equivalence holds
  with $K = 3/2$.
* `exists_cesaroRegularityAssumptions_ne_means_not_scaled`: deterministic sequences with
  $X_i, Y_i \ge 1$, $\mu_x = 4 \ne \mu_y = 2$ satisfying `CesaroRegularityAssumptions` for $p = 1$,
  $w \equiv 1$, where the key difference average converges to $-2 \ne 0$ and neither unscaled nor
  $n^1$-scaled equivalence holds at $K = 4$ or $K = 2$.
* `not_isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_benchmark_mu`: on `benchmarkMeasure`
  ($\mu_y = 2$), `cobbDouglasYLoss 3 (-1)` satisfies $n^2$-scaled asymptotic equivalence with
  $K = \mu_y^{3-1} = 4$ and fails with $K = \mu_y = 2$.

## Source correspondence

* Section `wedlf`, Subsection 3.1 (`thm:cesaro_mean_ratio_full`, `cor:asymptotic_equivalence`,
  `rem:explicit_contants`, `arXiv:2511.14812v1`, lines 219–415):
  `exists_cesaroRegularityAssumptions_eq_means_not_unscaled`,
  `exists_cesaroRegularityAssumptions_ne_means_not_scaled`,
  `not_isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_benchmark_mu`.

## Formalization Notes

In Section 3.1 (`Asymptotic_Equivalence.tex:219–415`, `arXiv:2511.14812v1`),
`thm:cesaro_mean_ratio_full` and `cor:asymptotic_equivalence` omit the total-loss scaling factor
$n^{p+q}$ and the equal-means condition $\mu_x = \mu_y$, and `rem:explicit_contants`(6) states the
Cobb-Douglas scale constant as $K = \mu_y$ rather than $K = \mu_y^{p+q}$. The three main theorems
in this module verify that each omitted hypothesis or exponent is necessary under the paper's
standing assumptions; see `Papers/arxiv_2511_14812/WeightedCesaro.lean` for the repaired theorems
and `Papers/arxiv_2511_14812/README.md` (`## Formalization Notes`, Items 2–3).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_14812

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

/-! ### Standing-Assumption Counterexamples -/

section CesaroCounterexamples

private lemma sum_range_eq_sum_Icc_of_spikes {idx : ℕ → ℕ} {g : ℕ → ℝ} {n L : ℕ}
    (h_inj : Set.InjOn idx (Finset.Icc 1 L : Set ℕ))
    (h_iff : ∀ m : ℕ, 1 ≤ m → (idx m < n ↔ m ≤ L))
    (h_zero : ∀ i < n, (∀ m : ℕ, 1 ≤ m → i ≠ idx m) → g i = 0) :
    ∑ i ∈ Finset.range n, g i = ∑ m ∈ Finset.Icc 1 L, g (idx m) := by
  have h_sub : (Finset.Icc 1 L).image idx ⊆ Finset.range n := fun i hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
    exact Finset.mem_range.mpr ((h_iff m (Finset.mem_Icc.mp hm).1).mpr (Finset.mem_Icc.mp hm).2)
  have h_van : ∀ i ∈ Finset.range n, i ∉ (Finset.Icc 1 L).image idx → g i = 0 :=
    fun i hi hnot ↦ h_zero i (Finset.mem_range.mp hi) fun m hm1 h_eq ↦ hnot
      (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr
        ⟨hm1, (h_iff m hm1).mp (h_eq ▸ Finset.mem_range.mp hi)⟩, h_eq.symm⟩)
  exact (Finset.sum_subset h_sub h_van).symm.trans (Finset.sum_image h_inj)

private lemma sum_Icc_mul_nat (c : ℝ) (L : ℕ) :
    ∑ m ∈ Finset.Icc 1 L, c * (m : ℝ) = (c / 2) * (L : ℝ) * ((L : ℝ) + 1) := by
  induction L with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Nat.cast_add, Nat.cast_one]; ring

private lemma nat_sqrt_le_real_sqrt (k : ℕ) : (Nat.sqrt k : ℝ) ≤ Real.sqrt (k : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]; exact_mod_cast Nat.sqrt_le k

private lemma abs_nat_sqrt_mul_succ_sub_le (k : ℕ) :
    |(Nat.sqrt k : ℝ) * ((Nat.sqrt k : ℝ) + 1) - (k : ℝ)| ≤ Real.sqrt (k : ℝ) + 1 := by
  let s := Nat.sqrt k
  have h1 : (s : ℝ) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sqrt_le k
  have h2 : (k : ℝ) ≤ ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast (Nat.lt_succ_sqrt k).le
  have hs : (s : ℝ) ≤ Real.sqrt (k : ℝ) := nat_sqrt_le_real_sqrt k
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma sqrt_div_self_eq_inv {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact eq_inv_of_mul_eq_one_left
    (by rw [div_mul_eq_mul_div, Real.mul_self_sqrt hn_pos.le, div_self hn_pos.ne'])

private lemma tendsto_sqrt_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [sqrt_div_self_eq_inv hn, Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le]

private lemma inv_sqrt_lt_rpow_neg_quarter {n : ℕ} (hn : 2 ≤ n) :
    (Real.sqrt (n : ℝ))⁻¹ < ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_neg hu_pos.le]
  refine inv_strictAnti₀ (Real.rpow_pos_of_pos hu_pos _) ?_
  have h4 : (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) < (Real.sqrt (n : ℝ)) ^ (4 : ℝ) := by
    rw [← Real.rpow_mul hu_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    norm_num; nlinarith
  by_contra hle; push Not at hle
  linarith [Real.rpow_le_rpow (Real.sqrt_nonneg (n : ℝ)) hle (by norm_num : (0 : ℝ) ≤ 4)]

private lemma spike_sum_diff_and_tendsto {S : ℕ → ℝ} {k : ℕ → ℕ} {a α b : ℝ} (ha : 0 ≤ a)
    (hS : ∀ n : ℕ, 2 ≤ n → S n = (n : ℝ) + a * (Nat.sqrt (k n) : ℝ) * ((Nat.sqrt (k n) : ℝ) + 1))
    (hk_le : ∀ n : ℕ, 2 ≤ n → k n ≤ n)
    (hk_diff : ∀ n : ℕ, 2 ≤ n → |(k n : ℝ) - α * (n : ℝ)| ≤ b) :
    (∀ n : ℕ, 2 ≤ n → |S n - (1 + a * α) * (n : ℝ)| ≤ a * Real.sqrt (n : ℝ) + a * (b + 1)) ∧
    Tendsto (fun n : ℕ ↦ S n / (n : ℝ)) atTop (𝓝 (1 + a * α)) := by
  have hdiff : ∀ n : ℕ, 2 ≤ n →
      |S n - (1 + a * α) * (n : ℝ)| ≤ a * Real.sqrt (n : ℝ) + a * (b + 1) := fun n hn ↦ by
    rw [hS n hn, show (n : ℝ) + a * (Nat.sqrt (k n) : ℝ) * ((Nat.sqrt (k n) : ℝ) + 1) -
        (1 + a * α) * (n : ℝ) =
      a * ((Nat.sqrt (k n) : ℝ) * ((Nat.sqrt (k n) : ℝ) + 1) - (k n : ℝ)) +
        a * ((k n : ℝ) - α * (n : ℝ)) by ring]
    have hsq_le : Real.sqrt (k n : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hk_le n hn)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha]
    nlinarith [abs_nat_sqrt_mul_succ_sub_le (k n), hk_diff n hn]
  refine ⟨hdiff, ?_⟩
  have hzero : Tendsto (fun n : ℕ ↦ S n / (n : ℝ) - (1 + a * α)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [add_zero] using
      (tendsto_sqrt_div_atTop.const_mul a).add (tendsto_const_div_nat_add (a * (b + 1)) 0))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.norm_eq_abs, show S n / (n : ℝ) - (1 + a * α) =
        (S n - (1 + a * α) * (n : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne'],
      abs_div, abs_of_pos hn_pos]
    exact (div_le_div_of_nonneg_right (hdiff n hn) hn_pos.le).trans_eq
      (by rw [add_div, mul_div_assoc])
  simpa using hzero.add_const (1 + a * α)

private lemma cesaroRegularityAssumptions_of_det_const_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {fX fY : ℕ → ℝ} {μx μy c : ℝ}
    (hge1 : ∀ i, 1 ≤ fX i ∧ 1 ≤ fY i) (hμx : 0 < μx) (hμy : 0 < μy) (hc : 0 < c)
    (hlimX : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, fX i) / (n : ℝ)) atTop (𝓝 μx))
    (hlimY : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, fY i) / (n : ℝ)) atTop (𝓝 μy))
    (hsparse : ∀ ω : Ω, Tendsto (fun n : ℕ ↦
      ((sparseDevSet (fun i _ ↦ fX i) (fun i _ ↦ fY i)
        (fun k ↦ c * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))) n ω).card : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    CesaroRegularityAssumptions μ (fun i _ ↦ fX i) (fun i _ ↦ fY i) 1 (fun _ ↦ 1) μx μy 1 1
      (fun n ↦ c * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) := by
  let M : ℝ := μx + μy + 1
  have hM_pos : 0 < M := by positivity
  have hsum_lim : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, fX i) / (n : ℝ) + (∑ i ∈ Finset.range n, fY i) / (n : ℝ))
      atTop (𝓝 (μx + μy)) := hlimX.add hlimY
  have hsum_ev : ∀ᶠ n : ℕ in atTop, ∑ i ∈ Finset.range n, (fX i + fY i) ≤ (n : ℝ) * M := by
    filter_upwards [eventually_gt_atTop 0,
        ((tendsto_order.mp hsum_lim).2 M (lt_add_one (μx + μy))).mono fun _ h ↦ h.le] with n hn hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Finset.sum_add_distrib, mul_comm]
    exact (div_le_iff₀ hn_pos).mp (by rwa [add_div])
  have hw_const : ∀ ω : Ω,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (1 : ℝ)) atTop (𝓝 1) := fun _ ↦
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn; simp [Nat.cast_ne_zero.mpr hn.ne'])
  have hterm_eq : ∀ n, ∑ i ∈ Finset.range n, (1 : ℝ) * (|fX i| ^ (1 : ℝ) + |fY i| ^ (1 : ℝ)) =
      ∑ i ∈ Finset.range n, (fX i + fY i) := fun n ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [one_mul, Real.rpow_one, Real.rpow_one,
        abs_of_nonneg (by linarith [(hge1 i).1]), abs_of_nonneg (by linarith [(hge1 i).2])]
  refine
    { nonneg := fun i ↦ Eventually.of_forall fun _ ↦
        ⟨by linarith [(hge1 i).1], by linarith [(hge1 i).2]⟩
      pos_p := zero_lt_one
      finite_moments := fun i ↦ ⟨integrable_const (|fX i| ^ (1 : ℝ)),
        integrable_const (|fY i| ^ (1 : ℝ))⟩
      weight_pos_Ioc := fun _ _ ↦ zero_lt_one
      cesaro_bdd := ⟨M, hM_pos, Eventually.of_forall fun _ ↦ ⟨
        by filter_upwards [eventually_gt_atTop 0] with n hn
           rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
             inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]; linarith,
        by filter_upwards [eventually_gt_atTop 0, hsum_ev] with n hn hsn
           rw [hterm_eq n]; exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hsn,
        fun δ hδ ↦ ⟨M / δ, by positivity, by
          filter_upwards [eventually_gt_atTop 0, hsum_ev] with n hn hsn A hA_sub hA_card
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hA_pos : 0 < (A.card : ℝ) := lt_of_lt_of_le (mul_pos hδ hn_pos) hA_card
          have hsub_le : ∑ i ∈ A, (1 : ℝ) * (|fX i| ^ (1 : ℝ) + |fY i| ^ (1 : ℝ)) ≤
              (n : ℝ) * M :=
            (Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ ↦ by positivity).trans
              ((hterm_eq n).le.trans hsn)
          calc
            (A.card : ℝ)⁻¹ * ∑ i ∈ A, 1 * (|fX i| ^ (1 : ℝ) + |fY i| ^ (1 : ℝ))
              ≤ (δ * (n : ℝ))⁻¹ * ((n : ℝ) * M) :=
                (mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hA_pos.le)).trans
                  (mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hδ hn_pos) hA_card)
                    (by positivity))
            _ = M / δ := by field_simp [hδ.ne', hn_pos.ne']⟩⟩⟩
      pos_means := ⟨hμx, hμy⟩
      stable_means := Eventually.of_forall fun _ ↦ ⟨hlimX, hlimY⟩
      weight_measurable := measurable_const
      weight_bdd_Ioc := ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩
      pos_weight_limits := ⟨zero_lt_one, zero_lt_one⟩
      weight_cesaro := Eventually.of_forall fun ω ↦ ⟨hw_const ω, hw_const ω⟩
      eps_antitone := fun m n hmn ↦ by
        dsimp only; have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [Real.rpow_neg hm.le, Real.rpow_neg (by positivity)]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hm _)
          (Real.rpow_le_rpow hm.le (by exact_mod_cast Nat.add_le_add_right hmn 1) (by positivity)))
          hc.le
      eps_pos := fun _ ↦ mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
      eps_tendsto_zero := by simpa using
        (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul c)
      sparse_deviations := Eventually.of_forall hsparse }

private def pairedSpikeX (i : ℕ) : ℝ :=
  let m := Nat.sqrt (i / 2)
  if 1 ≤ m ∧ i = 2 * m ^ 2 + 1 then 1 + 2 * (m : ℝ) else 1

private def pairedSpikeY (i : ℕ) : ℝ :=
  let m := Nat.sqrt (i / 2)
  if 1 ≤ m ∧ i = 2 * m ^ 2 then 1 + 2 * (m : ℝ) else 1

private lemma pairedSpike_at_even {m : ℕ} (hm : 1 ≤ m) :
    pairedSpikeX (2 * m ^ 2) = 1 ∧ pairedSpikeY (2 * m ^ 2) = 1 + 2 * (m : ℝ) := by
  have hdiv : (2 * m ^ 2) / 2 = m * m := by rw [Nat.mul_div_right _ two_pos, sq]
  have hsq : Nat.sqrt ((2 * m ^ 2) / 2) = m := by rw [hdiv, Nat.sqrt_eq]
  simp [pairedSpikeX, pairedSpikeY, hm]

private lemma pairedSpike_at_odd {m : ℕ} (hm : 1 ≤ m) :
    pairedSpikeX (2 * m ^ 2 + 1) = 1 + 2 * (m : ℝ) ∧ pairedSpikeY (2 * m ^ 2 + 1) = 1 := by
  have hdiv : (2 * m ^ 2 + 1) / 2 = m * m := by rw [sq]; omega
  have hsq : Nat.sqrt ((2 * m ^ 2 + 1) / 2) = m := by rw [hdiv, Nat.sqrt_eq]
  simp [pairedSpikeX, pairedSpikeY, hsq, hm]

private lemma pairedSpike_sums {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range n, pairedSpikeX i =
      (n : ℝ) + (Nat.sqrt ((n - 2) / 2) : ℝ) * ((Nat.sqrt ((n - 2) / 2) : ℝ) + 1) ∧
    ∑ i ∈ Finset.range n, pairedSpikeY i =
      (n : ℝ) + (Nat.sqrt ((n - 1) / 2) : ℝ) * ((Nat.sqrt ((n - 1) / 2) : ℝ) + 1) := by
  have hinj_ev : ∀ a b : ℕ, 2 * a ^ 2 = 2 * b ^ 2 → a = b := fun a b h ↦ by
    simpa [Nat.sqrt_eq] using congrArg Nat.sqrt (show a * a = b * b by nlinarith [sq a, sq b])
  have hinj_od : ∀ a b : ℕ, 2 * a ^ 2 + 1 = 2 * b ^ 2 + 1 → a = b :=
    fun a b h ↦ hinj_ev a b (by omega)
  have hiff_od : ∀ m : ℕ, 1 ≤ m → (2 * m ^ 2 + 1 < n ↔ m ≤ Nat.sqrt ((n - 2) / 2)) :=
    fun m _ ↦ by rw [sq, show 2 * (m * m) + 1 < n ↔ m * m ≤ (n - 2) / 2 by omega, ← Nat.le_sqrt]
  have hiff_ev : ∀ m : ℕ, 1 ≤ m → (2 * m ^ 2 < n ↔ m ≤ Nat.sqrt ((n - 1) / 2)) :=
    fun m _ ↦ by rw [sq, show 2 * (m * m) < n ↔ m * m ≤ (n - 1) / 2 by omega, ← Nat.le_sqrt]
  have hsumX : ∑ i ∈ Finset.range n, (pairedSpikeX i - 1) =
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt ((n - 2) / 2)), 2 * (m : ℝ) := by
    rw [sum_range_eq_sum_Icc_of_spikes (fun a _ b _ h ↦ hinj_od a b h) hiff_od]
    · exact Finset.sum_congr rfl fun m hm ↦ by
        rw [(pairedSpike_at_odd (Finset.mem_Icc.mp hm).1).1]; ring
    · intro i _ hno; simp only [pairedSpikeX]; split_ifs with h
      · exact absurd h.2 (hno _ h.1)
      · ring
  have hsumY : ∑ i ∈ Finset.range n, (pairedSpikeY i - 1) =
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt ((n - 1) / 2)), 2 * (m : ℝ) := by
    rw [sum_range_eq_sum_Icc_of_spikes (fun a _ b _ h ↦ hinj_ev a b h) hiff_ev]
    · exact Finset.sum_congr rfl fun m hm ↦ by
        rw [(pairedSpike_at_even (Finset.mem_Icc.mp hm).1).2]; ring
    · intro i _ hno; simp only [pairedSpikeY]; split_ifs with h
      · exact absurd h.2 (hno _ h.1)
      · ring
  rw [sum_Icc_mul_nat] at hsumX hsumY
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    at hsumX hsumY
  exact ⟨by linarith, by linarith⟩

/-- **Standing-Assumption Counterexample to Unscaled Theorem 1 (`μx = μy = 3/2`)**: on any
probability space, there exist sequences $X_i, Y_i \ge 1$ satisfying all conditions of
`CesaroRegularityAssumptions` with $p = 1$, $w \equiv 1$, and equal positive means
$\mu_x = \mu_y = 3 / 2$, such that unscaled `IsLossAsymptoticallyEquivalent` fails
($\bar{L}_n \to 1$ while $\bar{\ell}_n \to 0$), whereas repaired $n^1$-scaled asymptotic
equivalence holds with $K = 3 / 2$. -/
theorem exists_cesaroRegularityAssumptions_eq_means_not_unscaled
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ X Y : ℕ → Ω → ℝ,
      (∀ i ω, 1 ≤ X i ω ∧ 1 ≤ Y i ω) ∧
      CesaroRegularityAssumptions μ X Y 1 (fun _ ↦ 1) (3 / 2) (3 / 2) 1 1
        (fun n ↦ 4 * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ∧
      ¬ IsLossAsymptoticallyEquivalent μ (xWeightedLoss 1 (fun _ ↦ 1)) X Y ∧
      IsScaledLossAsymptoticallyEquivalentWith μ 1 (xWeightedLoss 1 (fun _ ↦ 1)) X Y (3 / 2) := by
  let X : ℕ → Ω → ℝ := fun i _ ↦ pairedSpikeX i
  let Y : ℕ → Ω → ℝ := fun i _ ↦ pairedSpikeY i
  have hge1 : ∀ i, 1 ≤ pairedSpikeX i ∧ 1 ≤ pairedSpikeY i := fun i ↦ by
    have hm0 : (0 : ℝ) ≤ (Nat.sqrt (i / 2) : ℝ) := Nat.cast_nonneg _
    simp only [pairedSpikeX, pairedSpikeY]; constructor <;> (split_ifs <;> linarith)
  have hlimX : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, pairedSpikeX i) / (n : ℝ))
      atTop (𝓝 (3 / 2)) := by
    have h := (spike_sum_diff_and_tendsto (k := fun n ↦ (n - 2) / 2) (a := 1) (α := 1 / 2) (b := 2)
      zero_le_one (fun n hn ↦ by simpa using (pairedSpike_sums hn).1)
      (fun n _ ↦ by omega) (fun n _ ↦ by
        have h1 : (n : ℝ) ≤ 2 * (((n - 2) / 2 : ℕ) : ℝ) + 3 := by
          exact_mod_cast (show n ≤ 2 * ((n - 2) / 2) + 3 by omega)
        have h2 : 2 * (((n - 2) / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 2 * ((n - 2) / 2) ≤ n by omega)
        exact abs_le.mpr ⟨by linarith, by linarith⟩)).2
    norm_num at h; exact h
  have hlimY : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, pairedSpikeY i) / (n : ℝ))
      atTop (𝓝 (3 / 2)) := by
    have h := (spike_sum_diff_and_tendsto (k := fun n ↦ (n - 1) / 2) (a := 1) (α := 1 / 2) (b := 2)
      zero_le_one (fun n hn ↦ by simpa using (pairedSpike_sums hn).2)
      (fun n _ ↦ by omega) (fun n _ ↦ by
        have h1 : (n : ℝ) ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) + 2 := by
          exact_mod_cast (show n ≤ 2 * ((n - 1) / 2) + 2 by omega)
        have h2 : 2 * (((n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 2 * ((n - 1) / 2) ≤ n by omega)
        exact abs_le.mpr ⟨by linarith, by linarith⟩)).2
    norm_num at h; exact h
  have hreg : CesaroRegularityAssumptions μ X Y 1 (fun _ ↦ 1) (3 / 2) (3 / 2) 1 1
      (fun n ↦ 4 * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) := by
    refine cesaroRegularityAssumptions_of_det_const_one μ hge1
      (by norm_num) (by norm_num) (by norm_num) hlimX hlimY fun ω ↦ ?_
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_sqrt_div_atTop.const_mul 2)
    filter_upwards [eventually_ge_atTop 2] with n hn
    set L := Nat.sqrt ((n - 1) / 2)
    let S : Finset ℕ := (Finset.Icc 1 L).image (fun m ↦ 2 * m ^ 2) ∪
      (Finset.Icc 1 L).image (fun m ↦ 2 * m ^ 2 + 1)
    have hL_sq : (L : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (nat_sqrt_le_real_sqrt _).trans
        (Real.sqrt_le_sqrt (by exact_mod_cast (show (n - 1) / 2 ≤ n by omega)))
    have hsub : sparseDevSet X Y (fun k ↦ 4 * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))) n ω ⊆ S := by
      intro i hi; rw [mem_sparseDevSet] at hi; by_contra hnot
      have hX1 : pairedSpikeX i = 1 := by
        simp only [pairedSpikeX]; split_ifs with h
        · exfalso; apply hnot
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ?_, h.2.symm⟩)
          rw [Finset.mem_Icc]; refine ⟨h.1, Nat.le_sqrt.mpr ?_⟩
          have hi_lt : 2 * (Nat.sqrt (i / 2) * Nat.sqrt (i / 2)) + 1 < n := by
            rw [← sq, ← h.2]; exact hi.1
          omega
        · rfl
      have hY1 : pairedSpikeY i = 1 := by
        simp only [pairedSpikeY]; split_ifs with h
        · exfalso; apply hnot
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, ?_, h.2.symm⟩)
          rw [Finset.mem_Icc]; refine ⟨h.1, Nat.le_sqrt.mpr ?_⟩
          have hi_lt : 2 * (Nat.sqrt (i / 2) * Nat.sqrt (i / 2)) < n := by
            rw [← sq, ← h.2]; exact hi.1
          omega
        · rfl
      set K := Nat.sqrt ((n - 2) / 2)
      have hKL : K ≤ L := Nat.sqrt_le_sqrt (by omega)
      have hLK1 : L ≤ K + 1 := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by
        have := Nat.lt_succ_sqrt ((n - 2) / 2)
        nlinarith [show (n - 1) / 2 ≤ (n - 2) / 2 + 1 by omega]))
      have hdiff_SY_SX : 0 ≤ partialSum Y n ω - partialSum X n ω ∧
          partialSum Y n ω - partialSum X n ω ≤ 2 * Real.sqrt (n : ℝ) := by
        rw [partialSum_def, partialSum_def]
        change 0 ≤ ∑ j ∈ Finset.range n, pairedSpikeY j - ∑ j ∈ Finset.range n, pairedSpikeX j ∧
          ∑ j ∈ Finset.range n, pairedSpikeY j - ∑ j ∈ Finset.range n, pairedSpikeX j ≤
            2 * Real.sqrt (n : ℝ)
        rw [(pairedSpike_sums hn).1, (pairedSpike_sums hn).2]
        rcases (show L = K ∨ L = K + 1 by omega) with h_eq | h_eq
        · rw [show (L : ℝ) = (K : ℝ) by exact_mod_cast h_eq]
          exact ⟨by linarith, by linarith [Real.sqrt_nonneg (n : ℝ)]⟩
        · have hLK_r : (L : ℝ) = (K : ℝ) + 1 := by exact_mod_cast h_eq
          have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          rw [hLK_r]; exact ⟨by nlinarith, by nlinarith⟩
      have hSY_ge : (n : ℝ) ≤ partialSum Y n ω := by
        calc (n : ℝ) = ∑ _ ∈ Finset.range n, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ Finset.range n, pairedSpikeY j := Finset.sum_le_sum fun j _ ↦ (hge1 j).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hSY_pos : 0 < partialSum Y n ω := lt_of_lt_of_le hn_pos hSY_ge
      have hdev_le : |Y i ω - sumRatio X Y n ω * X i ω| ≤ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
        change |pairedSpikeY i - sumRatio X Y n ω * pairedSpikeX i| ≤ _
        rw [hX1, hY1, mul_one, sumRatio_def,
          show 1 - partialSum X n ω / partialSum Y n ω =
            (partialSum Y n ω - partialSum X n ω) / partialSum Y n ω by field_simp [hSY_pos.ne'],
          abs_of_nonneg (div_nonneg hdiff_SY_SX.1 hSY_pos.le)]
        calc
          (partialSum Y n ω - partialSum X n ω) / partialSum Y n ω
            ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) :=
              (div_le_div_of_nonneg_right hdiff_SY_SX.2 hSY_pos.le).trans
                (div_le_div_of_nonneg_left (by positivity) hn_pos hSY_ge)
          _ = 2 * (Real.sqrt (n : ℝ))⁻¹ := by
              rw [mul_div_assoc, sqrt_div_self_eq_inv (by omega)]
      linarith [hi.2, inv_sqrt_lt_rpow_neg_quarter hn,
        Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) (-(1 / 4 : ℝ))]
    have hcard_S : (S.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hc : S.card ≤ 2 * L := (Finset.card_union_le _ _).trans
        ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq
          (by simp [Nat.card_Icc]; omega))
      exact (show (S.card : ℝ) ≤ 2 * (L : ℝ) by exact_mod_cast hc).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((show (_ : ℝ) ≤ (S.card : ℝ) by exact_mod_cast Finset.card_le_card hsub).trans hcard_S)
      (Nat.cast_nonneg n)
  have hLoss_eq : xWeightedLoss 1 (fun _ ↦ 1) = absDiffLoss := by
    ext u v; exact (absDiffLoss_eq_xWeightedLoss u v).symm
  refine ⟨X, Y, fun i _ ↦ hge1 i, hreg, ?_, ?_⟩
  · rintro ⟨K, _, hae⟩
    have hpt : ∀ i : ℕ, |pairedSpikeX i - pairedSpikeY i| =
        (pairedSpikeX i - 1) + (pairedSpikeY i - 1) := fun i ↦ by
      simp only [pairedSpikeX, pairedSpikeY]
      split_ifs with h1 h2
      · omega
      · rw [show 1 + 2 * (Nat.sqrt (i / 2) : ℝ) - 1 = 2 * (Nat.sqrt (i / 2) : ℝ) by ring,
          abs_of_nonneg (by positivity)]; ring
      · rw [show 1 - (1 + 2 * (Nat.sqrt (i / 2) : ℝ)) = -(2 * (Nat.sqrt (i / 2) : ℝ)) by ring,
          abs_neg, abs_of_nonneg (by positivity)]; ring
      · simp
    have hL_lim : ∀ ω, Tendsto (fun n ↦ meanLevelLoss absDiffLoss X Y n ω) atTop (𝓝 1) := by
      intro ω
      have hcomb : Tendsto (fun n : ℕ ↦
          ((∑ i ∈ Finset.range n, pairedSpikeX i) / (n : ℝ) - 1) +
            ((∑ i ∈ Finset.range n, pairedSpikeY i) / (n : ℝ) - 1)) atTop (𝓝 1) := by
        simpa [show (3 / 2 : ℝ) - 1 + (3 / 2 - 1) = 1 by norm_num] using
          (hlimX.sub_const 1).add (hlimY.sub_const 1)
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [meanLevelLoss_eq_div, totalLevelLoss_def, absDiffLoss_def, X, Y]
      rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      field_simp [hn0]
    have hS_lim : ∀ ω, Tendsto (fun n ↦ meanShareLoss absDiffLoss X Y n ω) atTop (𝓝 0) := by
      intro ω
      refine squeeze_zero_norm' ?_ (tendsto_const_div_nat_add 2 0)
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (meanShareLoss_nonneg fun _ _ ↦ absDiffLoss_nonneg _ _),
        meanShareLoss_eq_div, add_zero]
      exact div_le_div_of_nonneg_right
        (sum_abs_share_sub_share_le_two
          (fun j _ ↦ by linarith [(hge1 j).1]) (fun j _ ↦ by linarith [(hge1 j).2])
          (partialSum_pos_of_pos hn fun j _ ↦ by linarith [(hge1 j).1])
          (partialSum_pos_of_pos hn fun j _ ↦ by linarith [(hge1 j).2]))
        (Nat.cast_nonneg n)
    rw [hLoss_eq] at hae
    obtain ⟨ω₀, hω₀⟩ := hae.exists
    have h1 : Tendsto (fun n ↦ meanLevelLoss absDiffLoss X Y n ω₀ -
        K * meanShareLoss absDiffLoss X Y n ω₀) atTop (𝓝 1) := by
      simpa using (hL_lim ω₀).sub ((hS_lim ω₀).const_mul K)
    linarith [tendsto_nhds_unique hω₀ h1]
  · rw [hLoss_eq]
    exact isScaledLossAsymptoticallyEquivalentWith_absDiff (by norm_num)
      (fun i ↦ Eventually.of_forall fun _ ↦
        ⟨by linarith [(hge1 i).1], by linarith [(hge1 i).2]⟩)
      (Eventually.of_forall fun _ ↦ ⟨hlimX, hlimY⟩)

private def singleSpikeX (i : ℕ) : ℝ :=
  let m := Nat.sqrt i
  if 1 ≤ m ∧ i = m ^ 2 then 1 + 6 * (m : ℝ) else 1

private lemma singleSpikeX_at_sq {m : ℕ} (hm : 1 ≤ m) :
    singleSpikeX (m ^ 2) = 1 + 6 * (m : ℝ) := by
  have hsq : Nat.sqrt (m ^ 2) = m := by rw [sq, Nat.sqrt_eq]
  simp [singleSpikeX, hsq, hm]

private lemma singleSpike_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, singleSpikeX i =
      (n : ℝ) + 3 * (Nat.sqrt (n - 1) : ℝ) * ((Nat.sqrt (n - 1) : ℝ) + 1) := by
  have hinj : ∀ a b : ℕ, a ^ 2 = b ^ 2 → a = b := fun a b h ↦ by
    simpa [sq, Nat.sqrt_eq] using congrArg Nat.sqrt h
  have hiff : ∀ m : ℕ, 1 ≤ m → (m ^ 2 < n ↔ m ≤ Nat.sqrt (n - 1)) :=
    fun m _ ↦ by rw [sq, show m * m < n ↔ m * m ≤ n - 1 by omega, ← Nat.le_sqrt]
  have hsum : ∑ i ∈ Finset.range n, (singleSpikeX i - 1) =
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n - 1)), 6 * (m : ℝ) := by
    rw [sum_range_eq_sum_Icc_of_spikes (fun a _ b _ h ↦ hinj a b h) hiff]
    · exact Finset.sum_congr rfl fun m hm ↦ by
        rw [singleSpikeX_at_sq (Finset.mem_Icc.mp hm).1]; ring
    · intro i _ hno; simp only [singleSpikeX]; split_ifs with h
      · exact absurd h.2 (hno _ h.1)
      · ring
  rw [sum_Icc_mul_nat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hsum
  linarith

/-- **Standing-Assumption Counterexample with Unequal Means (`μx = 4 ≠ μy = 2`)**: on any
probability space, there exist sequences $X_i, Y_i \ge 1$ satisfying all conditions of
`CesaroRegularityAssumptions` with $p = 1$, $w \equiv 1$, $\mu_x = 4$, and $\mu_y = 2$, such that
the key difference average $\frac{1}{n} \sum_{i=0}^{n-1} (|X_i - Y_i| - |X_i - c_n Y_i|)$ converges
to $-2 \ne 0$, unscaled `IsLossAsymptoticallyEquivalent` fails, and $n^1$-scaled asymptotic
equivalence fails at both $K = \mu_x = 4$ and $K = \mu_y = 2$. -/
theorem exists_cesaroRegularityAssumptions_ne_means_not_scaled
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ X Y : ℕ → Ω → ℝ,
      (∀ i ω, 1 ≤ X i ω ∧ 1 ≤ Y i ω) ∧
      CesaroRegularityAssumptions μ X Y 1 (fun _ ↦ 1) 4 2 1 1
        (fun n ↦ 8 * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (|X i ω - Y i ω| - |X i ω - sumRatio X Y n ω * Y i ω|)) atTop (𝓝 (-2))) ∧
      ¬ IsLossAsymptoticallyEquivalent μ (xWeightedLoss 1 (fun _ ↦ 1)) X Y ∧
      ¬ IsScaledLossAsymptoticallyEquivalentWith μ 1 (xWeightedLoss 1 (fun _ ↦ 1)) X Y 4 ∧
      ¬ IsScaledLossAsymptoticallyEquivalentWith μ 1 (xWeightedLoss 1 (fun _ ↦ 1)) X Y 2 := by
  let X : ℕ → Ω → ℝ := fun i _ ↦ singleSpikeX i
  let Y : ℕ → Ω → ℝ := fun _ _ ↦ 2
  have hge1 : ∀ i, 1 ≤ singleSpikeX i ∧ 1 ≤ (2 : ℝ) := fun i ↦ by
    have hm0 : (0 : ℝ) ≤ (Nat.sqrt i : ℝ) := Nat.cast_nonneg _
    simp only [singleSpikeX]; constructor
    · split_ifs <;> linarith
    · norm_num
  have hSY : ∀ n ω, partialSum Y n ω = 2 * (n : ℝ) := fun n _ ↦ by
    simp [partialSum_def, Y, mul_comm]
  have hspike := spike_sum_diff_and_tendsto (S := fun n ↦ ∑ i ∈ Finset.range n, singleSpikeX i)
    (k := fun n ↦ n - 1) (a := 3) (α := 1) (b := 1) (by norm_num)
    (fun n hn ↦ singleSpike_sum (by omega)) (fun n _ ↦ Nat.sub_le n 1)
    (fun n hn ↦ by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num)
  have hSX_diff : ∀ {n : ℕ}, 2 ≤ n → ∀ ω,
      |partialSum X n ω - 4 * (n : ℝ)| ≤ 3 * Real.sqrt (n : ℝ) + 6 := fun {n} hn _ ↦ by
    have h := hspike.1 n hn
    norm_num at h; simpa only [partialSum_def] using h
  have hlimX : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, singleSpikeX i) / (n : ℝ))
      atTop (𝓝 4) := by have h := hspike.2; norm_num at h; exact h
  have hlimY : Tendsto (fun n : ℕ ↦ (∑ _ ∈ Finset.range n, (2 : ℝ)) / (n : ℝ)) atTop (𝓝 2) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')])
  have hreg : CesaroRegularityAssumptions μ X Y 1 (fun _ ↦ 1) 4 2 1 1
      (fun n ↦ 8 * ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ))) := by
    refine cesaroRegularityAssumptions_of_det_const_one μ hge1
      (by norm_num) (by norm_num) (by norm_num) hlimX hlimY fun ω ↦ ?_
    refine squeeze_zero_norm' ?_ tendsto_sqrt_div_atTop
    filter_upwards [eventually_ge_atTop 4] with n hn
    set M := Nat.sqrt (n - 1)
    let S : Finset ℕ := (Finset.Icc 1 M).image (fun m ↦ m ^ 2)
    have hsub : sparseDevSet X Y (fun k ↦ 8 * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))) n ω ⊆ S := by
      intro i hi; rw [mem_sparseDevSet] at hi; by_contra hnot
      have hX1 : singleSpikeX i = 1 := by
        simp only [singleSpikeX]; split_ifs with h
        · exfalso; apply hnot; refine Finset.mem_image.mpr ⟨_, ?_, h.2.symm⟩
          rw [Finset.mem_Icc]; refine ⟨h.1, Nat.le_sqrt.mpr ?_⟩
          have hi_lt : Nat.sqrt i * Nat.sqrt i < n := by rw [← sq, ← h.2]; exact hi.1
          omega
        · rfl
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ n))
      have hdev_le : |Y i ω - sumRatio X Y n ω * X i ω| ≤ 6 * (Real.sqrt (n : ℝ))⁻¹ := by
        change |(2 : ℝ) - sumRatio X Y n ω * singleSpikeX i| ≤ _
        rw [hX1, mul_one, sumRatio_def, hSY,
          show (2 : ℝ) - partialSum X n ω / (2 * (n : ℝ)) =
            -(partialSum X n ω - 4 * (n : ℝ)) / (2 * (n : ℝ)) by field_simp [hn_pos.ne']; ring,
          abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 2 * (n : ℝ) by positivity)]
        calc
          |partialSum X n ω - 4 * (n : ℝ)| / (2 * (n : ℝ))
            ≤ (6 * Real.sqrt (n : ℝ)) / (2 * (n : ℝ)) :=
              div_le_div_of_nonneg_right
                ((hSX_diff (by omega) ω).trans (by linarith)) (by positivity)
          _ = 3 * (Real.sqrt (n : ℝ) / (n : ℝ)) := by ring
          _ ≤ 6 * (Real.sqrt (n : ℝ))⁻¹ := by
              rw [sqrt_div_self_eq_inv (by omega)]
              linarith [inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)]
      linarith [hi.2, inv_sqrt_lt_rpow_neg_quarter (by omega : 2 ≤ n),
        Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) (-(1 / 4 : ℝ))]
    have hcard_S : (S.card : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hc : S.card ≤ M := Finset.card_image_le.trans (by simp [Nat.card_Icc])
      exact (show (S.card : ℝ) ≤ (M : ℝ) by exact_mod_cast hc).trans
        ((nat_sqrt_le_real_sqrt _).trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right
      ((show (_ : ℝ) ≤ (S.card : ℝ) by exact_mod_cast Finset.card_le_card hsub).trans hcard_S)
      (Nat.cast_nonneg n)
  have hM_div : Tendsto (fun n : ℕ ↦ (Nat.sqrt (n - 1) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_sqrt_div_atTop
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right
      ((nat_sqrt_le_real_sqrt _).trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)))
      (Nat.cast_nonneg n)
  have hinj_sq : ∀ a b : ℕ, a ^ 2 = b ^ 2 → a = b := fun a b h ↦ by
    simpa [sq, Nat.sqrt_eq] using congrArg Nat.sqrt h
  have hL_lim : ∀ ω, Tendsto (fun n : ℕ ↦ meanLevelLoss absDiffLoss X Y n ω) atTop (𝓝 4) := by
    intro ω
    have hcomb : Tendsto (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, singleSpikeX i) / (n : ℝ) -
          2 * ((Nat.sqrt (n - 1) : ℝ) / (n : ℝ))) atTop (𝓝 4) := by
      simpa using hlimX.sub (hM_div.const_mul 2)
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hiff : ∀ m : ℕ, 1 ≤ m → (m ^ 2 < n ↔ m ≤ Nat.sqrt (n - 1)) :=
      fun m _ ↦ by rw [sq, show m * m < n ↔ m * m ≤ n - 1 by omega, ← Nat.le_sqrt]
    have hsum_L : ∑ i ∈ Finset.range n, (|singleSpikeX i - 2| - singleSpikeX i) =
        -(2 * (Nat.sqrt (n - 1) : ℝ)) := by
      rw [sum_range_eq_sum_Icc_of_spikes (idx := fun m ↦ m ^ 2)
        (g := fun i ↦ |singleSpikeX i - 2| - singleSpikeX i)
        (fun a _ b _ h ↦ hinj_sq a b h) hiff]
      · have hcongr : ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n - 1)),
            (|singleSpikeX (m ^ 2) - 2| - singleSpikeX (m ^ 2)) =
            ∑ _ ∈ Finset.Icc 1 (Nat.sqrt (n - 1)), (-(2 : ℝ)) :=
          Finset.sum_congr rfl fun m hm ↦ by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
            rw [singleSpikeX_at_sq (Finset.mem_Icc.mp hm).1,
              abs_of_nonneg (by linarith : 0 ≤ 1 + 6 * (m : ℝ) - 2)]; ring
        rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      · intro i _ hno; simp only [singleSpikeX]; split_ifs with h
        · exact absurd h.2 (hno _ h.1)
        · norm_num
    rw [Finset.sum_sub_distrib] at hsum_L
    simp only [meanLevelLoss_eq_div, totalLevelLoss_def, absDiffLoss_def, X, Y]
    rw [show ∑ i ∈ Finset.range n, |singleSpikeX i - 2| =
        ∑ i ∈ Finset.range n, singleSpikeX i - 2 * (Nat.sqrt (n - 1) : ℝ) by linarith,
      sub_div, mul_div_assoc]
  have hc_lim : ∀ ω, Tendsto (fun n : ℕ ↦ sumRatio X Y n ω) atTop (𝓝 2) := fun ω ↦ by
    have hX' : Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 4) := by
      simpa only [partialSum_def] using hlimX
    have hY' : Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 2) := by
      simpa only [partialSum_def] using hlimY
    have h := tendsto_sumRatio_of_tendsto_means hX' hY' (by norm_num)
    norm_num at h; exact h
  have hscaled_lim : ∀ ω, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |X i ω - sumRatio X Y n ω * Y i ω|) atTop (𝓝 6) := by
    intro ω
    have hcomb : Tendsto (fun n : ℕ ↦
        (∑ i ∈ Finset.range n, singleSpikeX i) / (n : ℝ) + (2 * sumRatio X Y n ω - 2) +
          (2 - 4 * sumRatio X Y n ω) * ((Nat.sqrt (n - 1) : ℝ) / (n : ℝ))) atTop (𝓝 6) := by
      have h1 : Tendsto (fun n : ℕ ↦ 2 * sumRatio X Y n ω - 2) atTop (𝓝 2) := by
        have h := ((hc_lim ω).const_mul 2).sub_const 2; norm_num at h; exact h
      have h2 : Tendsto (fun n : ℕ ↦
          (2 - 4 * sumRatio X Y n ω) * ((Nat.sqrt (n - 1) : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.sub ((hc_lim ω).const_mul 4)).mul hM_div)
      have h := (hlimX.add h1).add h2; norm_num at h; exact h
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
        ((tendsto_order.mp (hc_lim ω)).1 1 one_lt_two).mono fun _ h ↦ h.le,
        ((tendsto_order.mp (hc_lim ω)).2 3 (by norm_num)).mono fun _ h ↦ h.le]
      with n _ hc1 hc3
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hiff : ∀ m : ℕ, 1 ≤ m → (m ^ 2 < n ↔ m ≤ Nat.sqrt (n - 1)) :=
      fun m _ ↦ by rw [sq, show m * m < n ↔ m * m ≤ n - 1 by omega, ← Nat.le_sqrt]
    let c := sumRatio X Y n ω
    have hsum_c : ∑ i ∈ Finset.range n,
        (|singleSpikeX i - 2 * c| - (singleSpikeX i + (2 * c - 2))) =
        (2 - 4 * c) * (Nat.sqrt (n - 1) : ℝ) := by
      rw [sum_range_eq_sum_Icc_of_spikes (idx := fun m ↦ m ^ 2)
        (g := fun i ↦ |singleSpikeX i - 2 * c| - (singleSpikeX i + (2 * c - 2)))
        (fun a _ b _ h ↦ hinj_sq a b h) hiff]
      · have hcongr : ∑ m ∈ Finset.Icc 1 (Nat.sqrt (n - 1)),
            (|singleSpikeX (m ^ 2) - 2 * c| - (singleSpikeX (m ^ 2) + (2 * c - 2))) =
            ∑ _ ∈ Finset.Icc 1 (Nat.sqrt (n - 1)), (2 - 4 * c) :=
          Finset.sum_congr rfl fun m hm ↦ by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
            rw [singleSpikeX_at_sq (Finset.mem_Icc.mp hm).1,
              abs_of_nonneg (by linarith : 0 ≤ 1 + 6 * (m : ℝ) - 2 * c)]; ring
        rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
      · intro i _ hno; simp only [singleSpikeX]; split_ifs with h
        · exact absurd h.2 (hno _ h.1)
        · rw [show 1 - 2 * c = -(2 * c - 1) by ring, abs_neg,
            abs_of_nonneg (by linarith : 0 ≤ 2 * c - 1)]; ring
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum_c
    have htot : ∑ i ∈ Finset.range n, |singleSpikeX i - c * 2| =
        ∑ i ∈ Finset.range n, singleSpikeX i + (n : ℝ) * (2 * c - 2) +
          (2 - 4 * c) * (Nat.sqrt (n - 1) : ℝ) := by
      rw [Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm c 2]]; linarith
    simp only [X, Y, c] at htot ⊢
    rw [htot]; field_simp [hn0]
  have htotS_lim : ∀ ω, Tendsto (fun n : ℕ ↦ totalShareLoss absDiffLoss X Y n ω)
      atTop (𝓝 (3 / 2)) := fun ω ↦ by
    have hq : Tendsto (fun n : ℕ ↦
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |X i ω - sumRatio X Y n ω * Y i ω|) /
          ((∑ i ∈ Finset.range n, singleSpikeX i) / (n : ℝ))) atTop (𝓝 (3 / 2)) := by
      have h := (hscaled_lim ω).div hlimX (by norm_num); norm_num at h; exact h
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hSX_pos : 0 < partialSum X n ω :=
      partialSum_pos_of_pos hn fun j _ ↦ by linarith [(hge1 j).1]
    have hSY_pos : 0 < partialSum Y n ω := by rw [hSY]; positivity
    simp only [totalShareLoss_def, absDiffLoss_def]
    have hsh : ∀ i ∈ Finset.range n, |share X n i ω - share Y n i ω| =
        (partialSum X n ω)⁻¹ * |X i ω - sumRatio X Y n ω * Y i ω| := fun i _ ↦ by
      simpa [Real.rpow_one, one_div] using share_sub_rpow_eq zero_lt_one hSX_pos hSY_pos (i := i)
    rw [Finset.sum_congr rfl hsh, ← Finset.mul_sum, ← partialSum_def X n ω]
    field_simp [hn_pos.ne', hSX_pos.ne']
  have hLoss_eq : xWeightedLoss 1 (fun _ ↦ 1) = absDiffLoss := by
    ext u v; exact (absDiffLoss_eq_xWeightedLoss u v).symm
  refine ⟨X, Y, fun i _ ↦ hge1 i, hreg, Eventually.of_forall fun ω ↦ ?_, ?_, ?_, ?_⟩
  · have hsub : Tendsto (fun n : ℕ ↦
        meanLevelLoss absDiffLoss X Y n ω -
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |X i ω - sumRatio X Y n ω * Y i ω|)
        atTop (𝓝 (-2)) := by
      simpa [show (4 : ℝ) - 6 = -2 by norm_num] using (hL_lim ω).sub (hscaled_lim ω)
    refine hsub.congr fun n ↦ ?_
    simp only [meanLevelLoss_def, totalLevelLoss_def, absDiffLoss_def, Finset.sum_sub_distrib,
      mul_sub]
  · rintro ⟨K, _, hae⟩
    rw [hLoss_eq] at hae
    obtain ⟨ω₀, hω₀⟩ := hae.exists
    have hS0 : Tendsto (fun n ↦ meanShareLoss absDiffLoss X Y n ω₀) atTop (𝓝 0) := by
      simpa [meanShareLoss_def] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul (htotS_lim ω₀)
    linarith [tendsto_nhds_unique hω₀ (by simpa using (hL_lim ω₀).sub (hS0.const_mul K))]
  · intro h4
    rw [hLoss_eq, isScaledLossAsymptoticallyEquivalentWith_one_iff] at h4
    obtain ⟨ω₀, hω₀⟩ := h4.2.exists
    have hm2 := (hL_lim ω₀).sub ((htotS_lim ω₀).const_mul 4)
    norm_num at hm2; linarith [tendsto_nhds_unique hω₀ hm2]
  · intro h2
    rw [hLoss_eq, isScaledLossAsymptoticallyEquivalentWith_one_iff] at h2
    obtain ⟨ω₀, hω₀⟩ := h2.2.exists
    have h1 := (hL_lim ω₀).sub ((htotS_lim ω₀).const_mul 2)
    norm_num at h1; linarith [tendsto_nhds_unique hω₀ h1]

/-- **Standing-Assumption Counterexample to Cobb-Douglas Scale Constant $K = \mu_y$**: on the
stochastic benchmark `(benchmarkMeasure, benchmarkX, benchmarkY)` with $p = 3$ and $q = -1$
($p + q = 2$, $\mu_y = 2$), `cobbDouglasYLoss 3 (-1)` satisfies scaled asymptotic equivalence with
exponent $2$ and sharp constant $K = \mu_y^{p + q} = 4$, whereas scaled asymptotic equivalence with
$K = \mu_y = 2$ fails. -/
theorem not_isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_benchmark_mu :
    IsScaledLossAsymptoticallyEquivalentWith benchmarkMeasure 2 (cobbDouglasYLoss 3 (-1))
      benchmarkX benchmarkY 4 ∧
    ¬ IsScaledLossAsymptoticallyEquivalentWith benchmarkMeasure 2 (cobbDouglasYLoss 3 (-1))
      benchmarkX benchmarkY 2 := by
  have h4 : IsScaledLossAsymptoticallyEquivalentWith benchmarkMeasure 2 (cobbDouglasYLoss 3 (-1))
      benchmarkX benchmarkY 4 := by
    have h := isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_benchmark
      (q := -1) (by norm_num : (0 : ℝ) < 3)
    norm_num at h; exact h
  refine ⟨h4, fun h2 ↦ ?_⟩
  have hL_lim : ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ meanLevelLoss (cobbDouglasYLoss 3 (-1)) benchmarkX benchmarkY n ω)
        atTop (𝓝 (8 / 3)) := by
    filter_upwards [ae_tendsto_benchmark_coord_avg
      (fun p ↦ |(if p.1 then (3 : ℝ) else 1) - (if p.2 then 3 else 1)| ^ (3 : ℝ) *
        (if p.2 then (3 : ℝ) else 1) ^ (-1 : ℝ)) (8 / 3) (by norm_num)] with ω hω
    exact hω.congr fun _ ↦ by
      simp only [meanLevelLoss_def, totalLevelLoss_def, cobbDouglasYLoss_def,
        benchmarkX_def, benchmarkY_def]
  rw [isScaledLossAsymptoticallyEquivalentWith_def] at h4 h2
  obtain ⟨ω₀, hLω, h4ω, h2ω⟩ := (hL_lim.and (h4.2.and h2.2)).exists
  have hlin := (h2ω.const_mul 2).sub h4ω
  norm_num at hlin
  have hL0 : Tendsto
      (fun n : ℕ ↦ meanLevelLoss (cobbDouglasYLoss 3 (-1)) benchmarkX benchmarkY n ω₀)
      atTop (𝓝 0) := hlin.congr fun n ↦ by ring
  linarith [tendsto_nhds_unique hLω hL0]

end CesaroCounterexamples

end Papers.arxiv_2511_14812

