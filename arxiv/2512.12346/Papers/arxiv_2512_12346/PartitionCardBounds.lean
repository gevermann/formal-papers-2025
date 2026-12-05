module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12346.FormalQPochhammer

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Partition Generating-Function Summability and Coefficient Bounds

This module proves summability of the partition generating function $\sum_{d \ge 0} p(d) r^d$ on
$0 \le r < 1$ and establishes partition-number coefficient norm bounds for `qPochhammerInfPS` and
its formal inverse `PowerSeries.invOfUnit`, supporting George E. Andrews and Aritram Dhar,
*On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`, 2026).

## Main declarations

* `summable_partition_card_mul_pow`: summability of $\sum_{d \ge 0} p(d) r^d$ for $0 \le r < 1$.
* `coeff_qPochhammerInfPS_eq_prod_range`: finite-product degree cutoff for `qPochhammerInfPS`.
* `norm_coeff_qPochhammerInfPS_prod_range_le`, `norm_coeff_qPochhammerInfPS_le`,
  `norm_coeff_invOfUnit_qPochhammerInfPS_le`: partition-number coefficient bounds for finite
  truncations of `(a X^s; X^{step})_∞`, the infinite product, and its formal inverse when
  `‖a‖ ≤ 1`.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset Filter
open scoped PowerSeries PowerSeries.WithPiTopology Topology

/-! ### 1. Partition generating function and coefficient bounds -/

private theorem dvd_sub_prod {R ι : Type*} [CommRing R] (s : Finset ι) {f g : ι → R} {d : R}
    (h : ∀ i ∈ s, d ∣ f i - g i) :
    d ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hmul : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [hmul]
    exact dvd_add (dvd_mul_of_dvd_left ha' _) (dvd_mul_of_dvd_right hs' _)

private noncomputable def partGenFactor (k : ℕ) : ℝ⟦X⟧ :=
  1 + ∑' j : ℕ, (1 : ℝ) • (PowerSeries.X : ℝ⟦X⟧) ^ ((k + 1) * (j + 1))

private noncomputable def partFinFactor (C k : ℕ) : ℝ⟦X⟧ :=
  ∑ c ∈ Finset.range C, (PowerSeries.X : ℝ⟦X⟧) ^ ((k + 1) * c)

private theorem partGenFactor_eq_tsum (k : ℕ) :
    partGenFactor k = ∑' c : ℕ, ((PowerSeries.X : ℝ⟦X⟧) ^ (k + 1)) ^ c := by
  have hsm : Summable fun c : ℕ ↦ ((PowerSeries.X : ℝ⟦X⟧) ^ (k + 1)) ^ c :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
  rw [partGenFactor, hsm.tsum_eq_zero_add]
  simp only [pow_zero, one_smul, pow_mul]

private theorem coeff_tsum_X_pow_eq_zero_of_lt {ι : Type*} (e : ι → ℕ) {n : ℕ}
    (hsm : Summable fun j : ι ↦ (PowerSeries.X : ℝ⟦X⟧) ^ (e j)) (hle : ∀ j : ι, n < e j) :
    PowerSeries.coeff n (∑' j : ι, (PowerSeries.X : ℝ⟦X⟧) ^ (e j)) = 0 := by
  rw [hsm.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℝ n)]
  have h0 : ∀ j : ι, PowerSeries.coeff n ((PowerSeries.X : ℝ⟦X⟧) ^ (e j)) = 0 := fun j ↦ by
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff]
    intro h
    have hj := hle j
    omega
  simp [h0]

private theorem X_pow_dvd_partGenFactor_sub_one {d k : ℕ} (hdk : d ≤ k) :
    (PowerSeries.X : ℝ⟦X⟧) ^ (d + 1) ∣ partGenFactor k - 1 := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  have hsub : partGenFactor k - 1 = ∑' j : ℕ, (PowerSeries.X : ℝ⟦X⟧) ^ ((k + 1) * (j + 1)) := by
    simp only [partGenFactor, one_smul, add_sub_cancel_left]
  rw [hsub]
  have hsm : Summable fun j : ℕ ↦ (PowerSeries.X : ℝ⟦X⟧) ^ ((k + 1) * (j + 1)) := by
    simpa only [one_smul] using Nat.Partition.summable_genFun_term (R := ℝ) (fun _ _ ↦ 1) k
  refine coeff_tsum_X_pow_eq_zero_of_lt (fun j ↦ (k + 1) * (j + 1)) hsm fun j ↦ ?_
  have hle : k + 1 ≤ (k + 1) * (j + 1) := Nat.le_mul_of_pos_right (k + 1) (Nat.succ_pos j)
  omega

private theorem X_pow_dvd_partGenFactor_sub_partFinFactor {d C k : ℕ} (hC : d + 1 ≤ C) :
    (PowerSeries.X : ℝ⟦X⟧) ^ (d + 1) ∣ partGenFactor k - partFinFactor C k := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  have hsm : Summable fun c : ℕ ↦ ((PowerSeries.X : ℝ⟦X⟧) ^ (k + 1)) ^ c :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
  have hsub : partGenFactor k - partFinFactor C k =
      ∑' j : ℕ, (PowerSeries.X : ℝ⟦X⟧) ^ ((k + 1) * (j + C)) := by
    rw [partGenFactor_eq_tsum, partFinFactor]
    have hhs := (hasSum_nat_add_iff' C).mpr hsm.hasSum
    have hfin : ∑ c ∈ Finset.range C, ((PowerSeries.X : ℝ⟦X⟧) ^ (k + 1)) ^ c =
        ∑ c ∈ Finset.range C, (PowerSeries.X : ℝ⟦X⟧) ^ ((k + 1) * c) :=
      Finset.sum_congr rfl fun c _ ↦ by rw [pow_mul]
    rw [hfin] at hhs
    rw [← hhs.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rw [pow_mul]
  rw [hsub]
  have hsm2 : Summable fun j : ℕ ↦ (PowerSeries.X : ℝ⟦X⟧) ^ ((k + 1) * (j + C)) := by
    simpa only [pow_mul] using (summable_nat_add_iff C).mpr hsm
  refine coeff_tsum_X_pow_eq_zero_of_lt (fun j ↦ (k + 1) * (j + C)) hsm2 fun j ↦ ?_
  have hle : C ≤ (k + 1) * (j + C) := by
    calc C ≤ j + C := Nat.le_add_left C j
      _ = 1 * (j + C) := (one_mul _).symm
      _ ≤ (k + 1) * (j + C) := Nat.mul_le_mul_right _ (Nat.succ_pos k)
  omega

private theorem coeff_prod_partFinFactor_eq_partition_card (d D C : ℕ)
    (hD : d ≤ D) (hC : d + 1 ≤ C) :
    PowerSeries.coeff d (∏ k ∈ Finset.range D, partFinFactor C k) =
      (Fintype.card (Nat.Partition d) : ℝ) := by
  have hp1 : HasProd partGenFactor (Nat.Partition.genFun (R := ℝ) fun _ _ ↦ 1) :=
    Nat.Partition.hasProd_genFun (R := ℝ) fun _ _ ↦ 1
  have hp2 : HasProd partGenFactor (PowerSeries.mk fun n : ℕ ↦
      PowerSeries.coeff n (∏ k ∈ Finset.range n, partGenFactor k)) :=
    PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun n k hk ↦
      X_pow_dvd_partGenFactor_sub_one (not_lt.mp (Finset.mem_range.not.mp hk))
  have hgen : PowerSeries.coeff d (Nat.Partition.genFun (R := ℝ) fun _ _ ↦ 1) =
      (Fintype.card (Nat.Partition d) : ℝ) := by
    rw [Nat.Partition.coeff_genFun]
    simp only [Finsupp.prod, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [← hgen, congrArg (PowerSeries.coeff d) (hp1.unique hp2), PowerSeries.coeff_mk]
  have hcut : PowerSeries.coeff d (∏ k ∈ Finset.range D, partGenFactor k) =
      PowerSeries.coeff d (∏ k ∈ Finset.range d, partGenFactor k) := by
    refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono hD) fun k hk ↦ ?_
    exact X_pow_dvd_partGenFactor_sub_one
      (not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hk).2))
  have hdvd : (PowerSeries.X : ℝ⟦X⟧) ^ (d + 1) ∣
      (∏ k ∈ Finset.range D, partGenFactor k) - ∏ k ∈ Finset.range D, partFinFactor C k :=
    dvd_sub_prod (Finset.range D) fun k _ ↦ X_pow_dvd_partGenFactor_sub_partFinFactor hC
  have hdiff := (PowerSeries.X_pow_dvd_iff.mp hdvd) d (Nat.lt_succ_self d)
  rw [map_sub, sub_eq_zero] at hdiff
  rw [← hcut, hdiff]

private theorem coeff_partFinFactor_nonneg (C k d : ℕ) :
    0 ≤ PowerSeries.coeff d (partFinFactor C k) := by
  rw [partFinFactor, map_sum]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  split_ifs <;> norm_num

private theorem coeff_zero_partFinFactor {C : ℕ} (hC : 1 ≤ C) (k : ℕ) :
    PowerSeries.coeff 0 (partFinFactor C k) = 1 := by
  rw [partFinFactor, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro c _ hc
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff]
    intro h
    exact absurd h.symm (Nat.mul_ne_zero (Nat.succ_ne_zero k) hc)
  · intro h0
    exact absurd (Finset.mem_range.mpr (by omega)) h0

private theorem coeff_nonneg_mul {f g : ℝ⟦X⟧} (hf : ∀ d, 0 ≤ PowerSeries.coeff d f)
    (hg : ∀ d, 0 ≤ PowerSeries.coeff d g) (d : ℕ) :
    0 ≤ PowerSeries.coeff d (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hf _) (hg _)

private theorem coeff_nonneg_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ⟦X⟧}
    (hf : ∀ i ∈ s, ∀ d, 0 ≤ PowerSeries.coeff d (f i)) (d : ℕ) :
    0 ≤ PowerSeries.coeff d (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_nonneg_mul (hf a (Finset.mem_insert_self a s))
      (fun k ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) k) d

private theorem coeff_zero_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ⟦X⟧) :
    PowerSeries.coeff 0 (∏ i ∈ s, f i) = ∏ i ∈ s, PowerSeries.coeff 0 (f i) := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]

private theorem coeff_le_coeff_mul_of_coeff_zero_ge_one {f g : ℝ⟦X⟧}
    (hf : ∀ d, 0 ≤ PowerSeries.coeff d f) (hg : ∀ d, 0 ≤ PowerSeries.coeff d g)
    (hg0 : 1 ≤ PowerSeries.coeff 0 g) (d : ℕ) :
    PowerSeries.coeff d f ≤ PowerSeries.coeff d (f * g) := by
  rw [PowerSeries.coeff_mul]
  calc PowerSeries.coeff d f
      = PowerSeries.coeff d f * 1 := (mul_one _).symm
    _ ≤ PowerSeries.coeff d f * PowerSeries.coeff 0 g := mul_le_mul_of_nonneg_left hg0 (hf d)
    _ ≤ ∑ p ∈ Finset.antidiagonal d, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g :=
        Finset.single_le_sum (a := (d, 0))
          (f := fun p : ℕ × ℕ ↦ PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)
          (fun _ _ ↦ mul_nonneg (hf _) (hg _)) (Finset.mem_antidiagonal.mpr (add_zero d))

private theorem norm_coeff_mul_le {f₁ f₂ : ℂ⟦X⟧} {g₁ g₂ : ℝ⟦X⟧}
    (h1 : ∀ d, ‖PowerSeries.coeff d f₁‖ ≤ PowerSeries.coeff d g₁)
    (h2 : ∀ d, ‖PowerSeries.coeff d f₂‖ ≤ PowerSeries.coeff d g₂) (d : ℕ) :
    ‖PowerSeries.coeff d (f₁ * f₂)‖ ≤ PowerSeries.coeff d (g₁ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (h1 p.1) (h2 p.2) (norm_nonneg _) ((norm_nonneg _).trans (h1 p.1))

private theorem norm_coeff_prod_le {ι : Type*} (s : Finset ι) {f : ι → ℂ⟦X⟧} {g : ι → ℝ⟦X⟧}
    (h : ∀ i ∈ s, ∀ d, ‖PowerSeries.coeff d (f i)‖ ≤ PowerSeries.coeff d (g i)) (d : ℕ) :
    ‖PowerSeries.coeff d (∏ i ∈ s, f i)‖ ≤ PowerSeries.coeff d (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact norm_coeff_mul_le (h a (Finset.mem_insert_self a s))
      (fun k ↦ ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) k) d

private theorem sum_range_coeff_mul_pow_mul_le {r : ℝ} (hr : 0 ≤ r) (N : ℕ) {f g : ℝ⟦X⟧}
    (hf : ∀ d, 0 ≤ PowerSeries.coeff d f) (hg : ∀ d, 0 ≤ PowerSeries.coeff d g) :
    ∑ d ∈ Finset.range N, PowerSeries.coeff d (f * g) * r ^ d ≤
      (∑ a ∈ Finset.range N, PowerSeries.coeff a f * r ^ a) *
        (∑ b ∈ Finset.range N, PowerSeries.coeff b g * r ^ b) := by
  simp_rw [PowerSeries.coeff_mul, Finset.sum_mul]
  have hrew : ∀ d : ℕ, (∑ p ∈ Finset.antidiagonal d,
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g * r ^ d) =
      ∑ p ∈ Finset.antidiagonal d,
        (PowerSeries.coeff p.1 f * r ^ p.1) * (PowerSeries.coeff p.2 g * r ^ p.2) := by
    intro d
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  simp_rw [hrew, Finset.mul_sum, ← Finset.sum_product']
  have hsub : ((Finset.range N).biUnion Finset.antidiagonal) ⊆
      Finset.range N ×ˢ Finset.range N := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨d, hd, hpd⟩ := hp
    rw [Finset.mem_range] at hd
    rw [Finset.mem_antidiagonal] at hpd
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_antidiagonal] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
    mul_nonneg (mul_nonneg (hf p.1) (pow_nonneg hr p.1))
      (mul_nonneg (hg p.2) (pow_nonneg hr p.2))

private theorem sum_range_coeff_prod_mul_pow_le {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 0 ≤ r)
    (N : ℕ) {f : ι → ℝ⟦X⟧} (hf : ∀ i ∈ s, ∀ d, 0 ≤ PowerSeries.coeff d (f i)) :
    ∑ d ∈ Finset.range N, PowerSeries.coeff d (∏ i ∈ s, f i) * r ^ d ≤
      ∏ i ∈ s, ∑ d ∈ Finset.range N, PowerSeries.coeff d (f i) * r ^ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    rcases N with _ | N
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro d _ hd
        simp [PowerSeries.coeff_one, hd]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : ∀ d, 0 ≤ PowerSeries.coeff d (f a) := hf a (Finset.mem_insert_self a s)
    have hs_nn : ∀ i ∈ s, ∀ d, 0 ≤ PowerSeries.coeff d (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := sum_range_coeff_mul_pow_mul_le hr N ha_nn (coeff_nonneg_prod s hs_nn)
    refine hmul.trans (mul_le_mul_of_nonneg_left (ih hs_nn) ?_)
    exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (ha_nn d) (pow_nonneg hr d)

private theorem sum_range_coeff_partFinFactor_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (D k : ℕ) :
    ∑ d ∈ Finset.range D, PowerSeries.coeff d (partFinFactor (D + 1) k) * r ^ d ≤
      (1 - r ^ (k + 1))⁻¹ := by
  rw [partFinFactor]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ c ∈ Finset.range (D + 1),
      ∑ d ∈ Finset.range D,
        PowerSeries.coeff d ((PowerSeries.X : ℝ⟦X⟧) ^ ((k + 1) * c)) * r ^ d ≤
      (r ^ (k + 1)) ^ c := fun c _ ↦ by
    simp_rw [PowerSeries.coeff_X_pow, ite_mul, one_mul, zero_mul]
    rw [← pow_mul]
    by_cases hc : (k + 1) * c ∈ Finset.range D
    · rw [Finset.sum_eq_single ((k + 1) * c)]
      · simp
      · intro d _ hd
        rw [ite_eq_right_iff]
        intro h
        exact absurd h hd
      · intro h
        exact absurd hc h
    · have hzero : ∑ d ∈ Finset.range D, (if d = (k + 1) * c then r ^ d else 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [ite_eq_right_iff]
        intro h
        subst h
        exact absurd hd hc
      rw [hzero]
      exact pow_nonneg hr0 _
  refine (Finset.sum_le_sum hterm).trans ?_
  have hrk0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 (k + 1)
  have hpos : 0 < 1 - r ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k))
  have hmul : (∑ c ∈ Finset.range (D + 1), (r ^ (k + 1)) ^ c) * (1 - r ^ (k + 1)) ≤ 1 := by
    rw [geom_sum_mul_neg]
    exact sub_le_self 1 (pow_nonneg hrk0 _)
  rw [← one_div]
  exact (le_div_iff₀ hpos).mpr hmul

private theorem exists_bound_inv_qPochhammer_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, ∀ D : ℕ, (TauCeti.qPochhammer r r D)⁻¹ ≤ M := by
  have hrC : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have htend : Tendsto (fun D : ℕ ↦ ‖(TauCeti.qPochhammer (r : ℂ) (r : ℂ) D)⁻¹‖)
      atTop (𝓝 ‖(TauCeti.qPochhammerInf (r : ℂ) (r : ℂ))⁻¹‖) :=
    ((TauCeti.tendsto_qPochhammer hrC (r : ℂ)).inv₀
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hrC hrC)).norm
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend 1 zero_lt_one
  let L : ℝ := ‖(TauCeti.qPochhammerInf (r : ℂ) (r : ℂ))⁻¹‖
  refine ⟨(L + 1) + ∑ k ∈ Finset.range N₀, ‖(TauCeti.qPochhammer (r : ℂ) (r : ℂ) k)⁻¹‖,
    fun D ↦ ?_⟩
  have hpos : 0 < TauCeti.qPochhammer r r D := TauCeti.qPochhammer_pos hr1 hr0 hr1.le D
  have hcast : TauCeti.qPochhammer (r : ℂ) (r : ℂ) D = ((TauCeti.qPochhammer r r D : ℝ) : ℂ) := by
    simp only [TauCeti.qPochhammer_def]
    push_cast
    rfl
  have hnorm : ‖(TauCeti.qPochhammer (r : ℂ) (r : ℂ) D)⁻¹‖ = (TauCeti.qPochhammer r r D)⁻¹ := by
    rw [hcast, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le]
  rw [← hnorm]
  by_cases hD : N₀ ≤ D
  · have hd := hN₀ D hD
    rw [Real.dist_eq] at hd
    exact (sub_lt_iff_lt_add'.mp (abs_lt.mp hd).2).le.trans
      (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  · have hmem : D ∈ Finset.range N₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hD)
    have hle := Finset.single_le_sum
      (f := fun k : ℕ ↦ ‖(TauCeti.qPochhammer (r : ℂ) (r : ℂ) k)⁻¹‖)
      (fun _ _ ↦ norm_nonneg _) hmem
    exact le_add_of_nonneg_of_le (add_nonneg (norm_nonneg _) zero_le_one) hle

/-- Summability of the partition generating function $\sum_{d=0}^{\infty} p(d) r^d$ for
$0 \le r < 1$. -/
theorem summable_partition_card_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun d : ℕ ↦ (Fintype.card (Nat.Partition d) : ℝ) * r ^ d := by
  obtain ⟨M, hM⟩ := exists_bound_inv_qPochhammer_real hr0 hr1
  refine summable_of_sum_range_le (c := M)
    (fun d ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 d)) fun D ↦ ?_
  have hsum_eq : ∑ d ∈ Finset.range D, (Fintype.card (Nat.Partition d) : ℝ) * r ^ d =
      ∑ d ∈ Finset.range D,
        PowerSeries.coeff d (∏ k ∈ Finset.range D, partFinFactor (D + 1) k) * r ^ d := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdD : d ≤ D := (Finset.mem_range.mp hd).le
    rw [coeff_prod_partFinFactor_eq_partition_card d D (D + 1) hdD (by omega)]
  have hprod_le :
      (∏ k ∈ Finset.range D,
        ∑ d ∈ Finset.range D, PowerSeries.coeff d (partFinFactor (D + 1) k) * r ^ d) ≤
      (TauCeti.qPochhammer r r D)⁻¹ := by
    calc (∏ k ∈ Finset.range D,
          ∑ d ∈ Finset.range D, PowerSeries.coeff d (partFinFactor (D + 1) k) * r ^ d)
        ≤ ∏ k ∈ Finset.range D, (1 - r ^ (k + 1))⁻¹ := by
          refine Finset.prod_le_prod₀ (fun k _ ↦ Finset.sum_nonneg fun d _ ↦
            mul_nonneg (coeff_partFinFactor_nonneg _ _ _) (pow_nonneg hr0 _))
            fun k _ ↦ sum_range_coeff_partFinFactor_mul_pow_le hr0 hr1 D k
      _ = (TauCeti.qPochhammer r r D)⁻¹ := by
          rw [Finset.prod_inv_distrib, TauCeti.qPochhammer_def]
          congr 1
          exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_succ']
  rw [hsum_eq]
  exact (sum_range_coeff_prod_mul_pow_le (Finset.range D) hr0 D
    (fun k _ ↦ coeff_partFinFactor_nonneg (D + 1) k)).trans (hprod_le.trans (hM D))

private theorem norm_coeff_prod_range_le_partition_card {f : ℕ → ℂ⟦X⟧}
    {s step d N : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) (hN : N ≤ d + 1)
    (hf : ∀ i ∈ Finset.range N, ∀ n : ℕ,
      ‖PowerSeries.coeff n (f i)‖ ≤
        PowerSeries.coeff n (partFinFactor (d + 2) (s + step * i - 1))) :
    ‖PowerSeries.coeff d (∏ i ∈ Finset.range N, f i)‖ ≤
      (Fintype.card (Nat.Partition d) : ℝ) := by
  let D : ℕ := s + step * d + 1
  let idx : ℕ → ℕ := fun i ↦ s + step * i - 1
  have hinj : Function.Injective idx := fun i₁ i₂ h ↦ by
    dsimp only [idx] at h
    have h1 : 1 ≤ s + step * i₁ := by omega
    have h2 : 1 ≤ s + step * i₂ := by omega
    have hmul : step * i₁ = step * i₂ := by omega
    exact mul_left_cancel₀ (by omega : step ≠ 0) hmul
  let T : Finset ℕ := (Finset.range N).image idx
  have hT_sub : T ⊆ Finset.range D := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    rw [Finset.mem_range] at hi ⊢
    have hmul : step * i ≤ step * d := Nat.mul_le_mul_left step (by omega)
    dsimp only [idx, D]
    omega
  have hstep1 := norm_coeff_prod_le (Finset.range N) hf d
  have hprod_eq : (∏ i ∈ Finset.range N, partFinFactor (d + 2) (idx i)) =
      ∏ k ∈ T, partFinFactor (d + 2) k :=
    (Finset.prod_image hinj.injOn).symm
  have hsplit : ∏ k ∈ Finset.range D, partFinFactor (d + 2) k =
      (∏ k ∈ T, partFinFactor (d + 2) k) *
        ∏ k ∈ Finset.range D \ T, partFinFactor (d + 2) k := by
    rw [← Finset.prod_sdiff hT_sub, mul_comm]
  have hstep2 : PowerSeries.coeff d (∏ k ∈ T, partFinFactor (d + 2) k) ≤
      PowerSeries.coeff d (∏ k ∈ Finset.range D, partFinFactor (d + 2) k) := by
    rw [hsplit]
    refine coeff_le_coeff_mul_of_coeff_zero_ge_one
      (coeff_nonneg_prod T fun _ _ ↦ coeff_partFinFactor_nonneg _ _)
      (coeff_nonneg_prod (Finset.range D \ T) fun _ _ ↦ coeff_partFinFactor_nonneg _ _) ?_ d
    rw [coeff_zero_prod]
    exact le_of_eq (Finset.prod_eq_one fun k _ ↦ coeff_zero_partFinFactor (by omega) k).symm
  have hdD : d ≤ D := by
    have : d ≤ step * d := Nat.le_mul_of_pos_left d hstep
    dsimp only [D]
    omega
  rw [← coeff_prod_partFinFactor_eq_partition_card d D (d + 2) hdD (by omega)]
  exact hstep1.trans (by rw [hprod_eq]; exact hstep2)

private theorem norm_coeff_one_sub_C_mul_X_pow_le {a : ℂ} (ha : ‖a‖ ≤ 1)
    {s step d i n : ℕ} (hs : 1 ≤ s) :
    ‖PowerSeries.coeff n ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))‖ ≤
      PowerSeries.coeff n (partFinFactor (d + 2) (s + step * i - 1)) := by
  let e : ℕ := s + step * i
  have he : 1 ≤ e := by omega
  have he_add : (e - 1) + 1 = e := Nat.sub_add_cancel he
  change ‖PowerSeries.coeff n ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ e)‖ ≤
    PowerSeries.coeff n (partFinFactor (d + 2) (e - 1))
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have hmem : ∀ c : ℕ, c ∈ Finset.range (d + 2) →
      PowerSeries.coeff n ((PowerSeries.X : ℝ⟦X⟧) ^ (e * c)) ≤
        PowerSeries.coeff n (partFinFactor (d + 2) (e - 1)) := fun c hc ↦ by
    rw [partFinFactor, map_sum, ← he_add]
    refine Finset.single_le_sum (a := c) (f := fun c' : ℕ ↦
      PowerSeries.coeff n ((PowerSeries.X : ℝ⟦X⟧) ^ (((e - 1) + 1) * c')))
      (fun c' _ ↦ by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num) hc
  by_cases hn0 : n = 0
  · subst hn0
    have hne0 : ¬ (0 : ℕ) = e := by omega
    simp only [↓reduceIte, hne0, mul_zero, sub_zero, norm_one]
    have h0 := hmem 0 (Finset.mem_range.mpr (by omega))
    simpa using h0
  · by_cases hne : n = e
    · subst hne
      simp only [hn0, ↓reduceIte, mul_one, zero_sub, norm_neg]
      have h1 := hmem 1 (Finset.mem_range.mpr (by omega))
      simp only [mul_one, PowerSeries.coeff_X_pow, ↓reduceIte] at h1
      exact ha.trans h1
    · simp only [hn0, hne, ↓reduceIte, mul_zero, sub_self, norm_zero]
      exact coeff_partFinFactor_nonneg (d + 2) (e - 1) n

/-- Finite-product degree cutoff for `qPochhammerInfPS a s step` when `d + 1 ≤ N`. -/
theorem coeff_qPochhammerInfPS_eq_prod_range (a : ℂ) {s step : ℕ}
    (hs : 1 ≤ s) (hstep : 1 ≤ step) {d N : ℕ} (hdN : d + 1 ≤ N) :
    PowerSeries.coeff d (qPochhammerInfPS a s step) = PowerSeries.coeff d
      (∏ i ∈ Finset.range N,
        ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i))) := by
  rw [coeff_qPochhammerInfPS a hs hstep d]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono hdN) fun i hi ↦ ?_).symm
  have hge : d + 1 ≤ i := not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
  have hmul : i ≤ step * i := Nat.le_mul_of_pos_left i hstep
  rw [sub_sub_cancel_left, dvd_neg]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

/-- Partition-number coefficient bound for finite truncations of `qPochhammerInfPS a s step` when
`‖a‖ ≤ 1`. -/
theorem norm_coeff_qPochhammerInfPS_prod_range_le {a : ℂ} (ha : ‖a‖ ≤ 1)
    {s step : ℕ} (hs : 1 ≤ s) (hstep : 1 ≤ step) (N d : ℕ) :
    ‖PowerSeries.coeff d (∏ i ∈ Finset.range N,
        ((1 : ℂ⟦X⟧) - PowerSeries.C a * PowerSeries.X ^ (s + step * i)))‖ ≤
      (Fintype.card (Nat.Partition d) : ℝ) := by
  by_cases hN : N ≤ d + 1
  · exact norm_coeff_prod_range_le_partition_card hs hstep hN fun i _ n ↦
      norm_coeff_one_sub_C_mul_X_pow_le ha hs
  · have hcut := (coeff_qPochhammerInfPS_eq_prod_range a hs hstep (Nat.le_of_not_ge hN)).symm.trans
      (coeff_qPochhammerInfPS a hs hstep d)
    rw [hcut]
    exact norm_coeff_prod_range_le_partition_card hs hstep le_rfl fun i _ n ↦
      norm_coeff_one_sub_C_mul_X_pow_le ha hs

/-- Partition-number coefficient bound for `qPochhammerInfPS a s step` when `‖a‖ ≤ 1`. -/
theorem norm_coeff_qPochhammerInfPS_le {a : ℂ} (ha : ‖a‖ ≤ 1) {s step : ℕ}
    (hs : 1 ≤ s) (hstep : 1 ≤ step) (d : ℕ) :
    ‖PowerSeries.coeff d (qPochhammerInfPS a s step)‖ ≤
      (Fintype.card (Nat.Partition d) : ℝ) := by
  rw [coeff_qPochhammerInfPS a hs hstep d]
  exact norm_coeff_qPochhammerInfPS_prod_range_le ha hs hstep (d + 1) d

private theorem coeff_invOfUnit_qPochhammerInfPS_eq_prod_geom (a : ℂ) {s step : ℕ}
    (hs : 1 ≤ s) (hstep : 1 ≤ step) (d : ℕ) :
    PowerSeries.coeff d (PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1) =
      PowerSeries.coeff d (∏ i ∈ Finset.range (d + 1), ∑ c ∈ Finset.range (d + 1),
        (PowerSeries.C a * PowerSeries.X ^ (s + step * i)) ^ c) := by
  let u : ℕ → ℂ⟦X⟧ := fun i ↦ 1 - PowerSeries.C a * PowerSeries.X ^ (s + step * i)
  let v : ℕ → ℂ⟦X⟧ := fun i ↦
    ∑ c ∈ Finset.range (d + 1), (PowerSeries.C a * PowerSeries.X ^ (s + step * i)) ^ c
  let P : ℂ⟦X⟧ := ∏ i ∈ Finset.range (d + 1), u i
  let Q : ℂ⟦X⟧ := ∏ i ∈ Finset.range (d + 1), v i
  let R : ℂ⟦X⟧ := PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1
  have hFP : (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣ qPochhammerInfPS a s step - P := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, coeff_qPochhammerInfPS_eq_prod_range a hs hstep hk, sub_self]
  have huv : ∀ i ∈ Finset.range (d + 1), (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣ u i * v i - 1 := by
    intro i _
    have hmul : u i * v i = 1 - (PowerSeries.C a * PowerSeries.X ^ (s + step * i)) ^ (d + 1) := by
      dsimp only [u, v]
      rw [mul_comm, geom_sum_mul_neg]
    rw [hmul, sub_sub_cancel_left, dvd_neg, mul_pow, ← pow_mul]
    have hle : d + 1 ≤ (s + step * i) * (d + 1) := Nat.le_mul_of_pos_left (d + 1) (by omega)
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hle) _
  have hPQ : (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣ P * Q - 1 := by
    change (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣
      (∏ i ∈ Finset.range (d + 1), u i) * (∏ i ∈ Finset.range (d + 1), v i) - 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_induction (fun i ↦ u i * v i)
      (fun x ↦ (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣ x - 1) (fun x y hx hy ↦ ?_) (by simp) huv
    have hrew := dvd_add (dvd_mul_of_dvd_right hy x) hx
    rwa [mul_sub_one, sub_add_sub_cancel] at hrew
  have hRF : R * qPochhammerInfPS a s step = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp [constantCoeff_qPochhammerInfPS a hs hstep])
  have hQR_eq : Q - R = R * ((qPochhammerInfPS a s step - P) * Q + (P * Q - 1)) := by
    calc Q - R = (R * qPochhammerInfPS a s step) * Q - R := by rw [hRF, one_mul]
      _ = R * ((qPochhammerInfPS a s step - P) * Q + (P * Q - 1)) := by ring
  have hQR : (PowerSeries.X : ℂ⟦X⟧) ^ (d + 1) ∣ Q - R := by
    rw [hQR_eq]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hFP Q) hPQ) R
  have hcoeff := (PowerSeries.X_pow_dvd_iff.mp hQR) d (Nat.lt_succ_self d)
  rw [map_sub, sub_eq_zero] at hcoeff
  exact hcoeff.symm

/-- Partition-number coefficient bound for `PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1`
when `‖a‖ ≤ 1`. -/
theorem norm_coeff_invOfUnit_qPochhammerInfPS_le {a : ℂ} (ha : ‖a‖ ≤ 1) {s step : ℕ}
    (hs : 1 ≤ s) (hstep : 1 ≤ step) (d : ℕ) :
    ‖PowerSeries.coeff d (PowerSeries.invOfUnit (qPochhammerInfPS a s step) 1)‖ ≤
      (Fintype.card (Nat.Partition d) : ℝ) := by
  rw [coeff_invOfUnit_qPochhammerInfPS_eq_prod_geom a hs hstep d]
  refine norm_coeff_prod_range_le_partition_card hs hstep le_rfl fun i _ n ↦ ?_
  rw [map_sum, partFinFactor, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hsub : Finset.range (d + 1) ⊆ Finset.range (d + 2) := Finset.range_mono (by omega)
  refine (Finset.sum_le_sum fun c _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have he : (s + step * i - 1) + 1 = s + step * i := Nat.sub_add_cancel (by omega)
    split_ifs with h
    · rw [mul_one, norm_pow, PowerSeries.coeff_X_pow, he, ite_eq_left_iff.mpr fun hh ↦ absurd h hh]
      exact pow_le_one₀ (norm_nonneg a) ha
    · rw [mul_zero, norm_zero, PowerSeries.coeff_X_pow]
      split_ifs <;> norm_num
  · intro c _ _
    rw [PowerSeries.coeff_X_pow]
    split_ifs <;> norm_num

end Papers.arxiv_2512_12346
