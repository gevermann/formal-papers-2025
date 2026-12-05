module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Log-Concavity and Log-Convexity of Restricted Infinite Products",
   arXiv:2509.11246, https://arxiv.org/abs/2509.11246v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11246.Basic
public import Papers.arxiv_2509_11246.Lemmata
public import Papers.arxiv_2509_11246.Subleading

import Mathlib.Tactic.IntervalCases

/-!
# Concrete Weight-Family Examples and $S = \{1, 3\}$ Generating Series

Concrete weight families, exact generating-series identities for $S = \{1, 3\}$, and the Section 5
boundary witness under standard Lean axioms.

## Main declarations

- Example 1 (`exampleOneWeightRaw`, `exampleOneWeight`,
  `isNormalizedWeightFamily_exampleOneWeight`, `exampleOneAsymp`,
  `restrictedPartitionCount_empty_exampleOneWeightRaw_isEquivalent`,
  `restrictedDiscr_empty_exampleOneWeightRaw_isEquivalent_mod_two`,
  `eventually_restrictedDiscr_pos_empty_exampleOneWeightRaw_mod_two`,
  `eventually_isStrictLogConcaveAt_empty_exampleOneWeight_mod_two`).
- Example 2 (`exampleTwoWeightRaw`, `exampleTwoWeight`,
  `isNormalizedWeightFamily_exampleTwoWeight`, `exampleTwoBeta`,
  `restrictedPartitionCount_empty_exampleTwoWeightRaw_isEquivalent`, `exampleTwoBeta_discr_eq`,
  `restrictedDiscr_empty_exampleTwoWeightRaw_isEquivalent_mod_two`,
  `eventually_even_restrictedDiscr_pos_empty_exampleTwoWeightRaw`,
  `eventually_odd_restrictedDiscr_neg_empty_exampleTwoWeightRaw`,
  `frequently_isStrictLogConcaveAt_and_isStrictLogConvexAt_empty_exampleTwoWeight`).
- Example 3 (1) and Section 5 remark (`oneThreeCompl`, `restrictedGeneratingSeries_*`,
  `restrictedPartitionCount_eq_choose_of_partSupport_eq_one_three`,
  `restrictedDiscr_eq_zero_of_partSupport_eq_one_three_mod_one`,
  `exampleThreePartOne_sectionFive_remark`).

## Source correspondence (`GHN14092025.tex`)

- Section 2.1, Examples 1 & 2 (lines 340--432): `exampleOneWeight*`, `exampleTwoWeight*`.
- Section 2.3, Example 3 (1) (lines 489--515) and Section 5 remarks (lines 1094--1101,
  1296--1300): `oneThreeCompl`, `exampleThreePartOne_sectionFive_remark`.

## Formalization Notes

See `README.md#formalization-notes` for the raw-weight $f_1$ evaluation at $\ell = 1$ in
Examples 1--2.
-/

@[expose] public section

open Filter
open scoped Asymptotics BigOperators Finset Nat PowerSeries Topology

namespace Papers.arxiv_2509_11246

/-! ### 1. Elementary asymptotic, power, and comparison helpers -/

private lemma isEquivalent_pow {u v : ℕ → ℝ} (h : u ~[atTop] v) :
    ∀ k : ℕ, (fun ℓ ↦ u ℓ ^ k) ~[atTop] (fun ℓ ↦ v ℓ ^ k)
  | 0 => by simp only [pow_zero]; exact Asymptotics.IsEquivalent.refl
  | k + 1 => ((isEquivalent_pow h k).mul h).congr_left
      (Eventually.of_forall fun _ ↦ (pow_succ _ _).symm) |>.congr_right
      (Eventually.of_forall fun _ ↦ (pow_succ _ _).symm)

private lemma isEquivalent_of_div_sub_tendsto_zero {u v F : ℕ → ℝ}
    (hv : ∀ᶠ ℓ in atTop, v ℓ ≠ 0) (hF : ∀ᶠ ℓ in atTop, F ℓ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hbd : ∀ᶠ ℓ in atTop, δ ≤ |v ℓ / F ℓ|)
    (htend : Tendsto (fun ℓ ↦ u ℓ / F ℓ - v ℓ / F ℓ) atTop (𝓝 0)) : u ~[atTop] v := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one hv).mpr (tendsto_sub_nhds_zero_iff.mp
    (tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [zero_div] using
        (tendsto_zero_iff_norm_tendsto_zero.mp htend).div_const δ)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)))
  filter_upwards [hv, hF, hbd] with ℓ hv0 hF0 hδℓ
  rw [Pi.div_apply, show u ℓ / v ℓ - 1 = (u ℓ / F ℓ - v ℓ / F ℓ) / (v ℓ / F ℓ) by field_simp,
    norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hδ hδℓ

private lemma tendsto_div_sub_of_isEquivalent_mul {u v F a : ℕ → ℝ}
    (hequiv : u ~[atTop] v) (hF : ∀ᶠ ℓ in atTop, F ℓ ≠ 0)
    (hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ℓ in atTop, |a ℓ| ≤ M)
    (hv : ∀ᶠ ℓ in atTop, v ℓ = a ℓ * F ℓ) : Tendsto (fun ℓ ↦ u ℓ / F ℓ - a ℓ) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := hbd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hequiv.isLittleO.bound (c := ε / (M + 1)) (div_pos hε (by linarith))).and
      (hF.and (hM.and hv)))
  refine ⟨N, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨hbound, hF0, hMa, hva⟩ := hN ℓ hℓ
  rw [Real.dist_eq, sub_zero, show u ℓ / F ℓ - a ℓ = (u ℓ - v ℓ) / F ℓ by rw [hva]; field_simp,
    abs_div]
  have hnorm : |u ℓ - v ℓ| ≤ (ε / (M + 1)) * (|a ℓ| * |F ℓ|) := by
    simpa [Real.norm_eq_abs, hva, abs_mul] using hbound
  have hdiv : |u ℓ - v ℓ| / |F ℓ| ≤ (ε / (M + 1)) * |a ℓ| := by
    rw [div_le_iff₀ (abs_pos.mpr hF0)]; linarith
  have hlt : (ε / (M + 1)) * M < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  exact (hdiv.trans (mul_le_mul_of_nonneg_left hMa (div_pos hε (by linarith)).le)).trans_lt hlt

private lemma isEquivalent_discr_of_beta {E : Set ℕ} {f : ℕ → ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    {β βp βx F a b : ℕ → ℝ}
    (hp_n : (fun ℓ ↦ (restrictedPartitionCount E f ℓ n : ℝ)) ~[atTop] β)
    (hp_prev : (fun ℓ ↦ (restrictedPartitionCount E f ℓ (n - 1) : ℝ)) ~[atTop] βp)
    (hp_next : (fun ℓ ↦ (restrictedPartitionCount E f ℓ (n + 1) : ℝ)) ~[atTop] βx)
    (hF : ∀ᶠ ℓ in atTop, 0 < F ℓ)
    (ha_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ℓ in atTop, |a ℓ| ≤ M)
    (hb_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ℓ in atTop, |b ℓ| ≤ M)
    (haF : ∀ᶠ ℓ in atTop, β ℓ ^ 2 = a ℓ * F ℓ)
    (hbF : ∀ᶠ ℓ in atTop, βp ℓ * βx ℓ = b ℓ * F ℓ)
    {δ : ℝ} (hδ : 0 < δ) (hbd : ∀ᶠ ℓ in atTop, δ ≤ |a ℓ - b ℓ|) :
    (fun ℓ ↦ (restrictedDiscr E f ℓ n : ℝ)) ~[atTop] (fun ℓ ↦ (a ℓ - b ℓ) * F ℓ) := by
  have hFne : ∀ᶠ ℓ in atTop, F ℓ ≠ 0 := hF.mono fun _ h ↦ h.ne'
  have hu := tendsto_div_sub_of_isEquivalent_mul (isEquivalent_pow hp_n 2) hFne ha_bd haF
  have hw := tendsto_div_sub_of_isEquivalent_mul (hp_prev.mul hp_next) hFne hb_bd hbF
  have hsub : Tendsto (fun ℓ ↦
      ((restrictedPartitionCount E f ℓ n : ℝ) ^ 2 / F ℓ - a ℓ) -
        ((restrictedPartitionCount E f ℓ (n - 1) : ℝ) *
          (restrictedPartitionCount E f ℓ (n + 1) : ℝ) / F ℓ - b ℓ)) atTop (𝓝 0) := by
    simpa only [sub_self, Pi.mul_apply] using hu.sub hw
  refine isEquivalent_of_div_sub_tendsto_zero
    (u := fun ℓ ↦ (restrictedDiscr E f ℓ n : ℝ)) (v := fun ℓ ↦ (a ℓ - b ℓ) * F ℓ) (F := F)
    (by filter_upwards [hF, hbd] with ℓ hF0 hδℓ
        exact mul_ne_zero (fun h ↦ by simp [h] at hδℓ; linarith) hF0.ne')
    hFne hδ (by filter_upwards [hF, hbd] with ℓ hF0 hδℓ
                simpa [mul_div_cancel_right₀ _ hF0.ne'] using hδℓ)
    (hsub.congr' (by
      filter_upwards [hF] with ℓ hF0
      rw [restrictedDiscr_of_one_le _ _ _ hn, mul_div_cancel_right₀ _ hF0.ne']
      push_cast; ring))

private lemma eventually_sign_of_isEquivalent_int {u : ℕ → ℤ} {v : ℕ → ℝ}
    (heq : (fun ℓ ↦ (u ℓ : ℝ)) ~[atTop] v) :
    (∀ᶠ ℓ in atTop, 0 < v ℓ → 0 < u ℓ) ∧ (∀ᶠ ℓ in atTop, v ℓ < 0 → u ℓ < 0) := by
  have hlo := heq.isLittleO.bound (c := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨hlo.mono fun ℓ h hv ↦ (Int.cast_pos (R := ℝ)).mp ?_,
    hlo.mono fun ℓ h hv ↦ (Int.cast_lt_zero (R := ℝ)).mp ?_⟩
  · have ha : |(u ℓ : ℝ) - v ℓ| ≤ (1 / 2 : ℝ) * v ℓ := by
      simpa [Real.norm_eq_abs, abs_of_pos hv] using h
    linarith [(abs_le.mp ha).1]
  · have ha : |(u ℓ : ℝ) - v ℓ| ≤ (1 / 2 : ℝ) * (-v ℓ) := by
      simpa [Real.norm_eq_abs, abs_of_neg hv] using h
    linarith [(abs_le.mp ha).2]

private lemma isEquivalent_add_const_div {u : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto (fun ℓ ↦ |u ℓ|) atTop atTop) : (fun ℓ ↦ u ℓ + c) ~[atTop] u := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hinv : Tendsto (fun ℓ ↦ c / u ℓ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [norm_div, Real.norm_eq_abs] using (tendsto_const_nhds (x := |c|)).div_atTop hu)
  refine (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv :
    Tendsto (fun ℓ ↦ 1 + c / u ℓ) atTop (𝓝 1)).congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with ℓ hℓ
  rw [Pi.div_apply, add_div, div_self (fun h ↦ by simp [h] at hℓ)]

private lemma isEquivalent_rpow_add_const {b c d r : ℝ} (hb : 1 < b) (hc : c ≠ 0)
    {u : ℕ → ℝ} (hu : ∀ᶠ ℓ in atTop, u ℓ = c * b ^ ((ℓ : ℝ) + d) + r) :
    u ~[atTop] (fun ℓ : ℕ ↦ c * b ^ ((ℓ : ℝ) + d)) := by
  have hb0 : 0 < b := by linarith
  have hten : Tendsto (fun ℓ : ℕ ↦ |c * b ^ ((ℓ : ℝ) + d)|) atTop atTop :=
    (Tendsto.const_mul_atTop (abs_pos.mpr hc)
      ((tendsto_rpow_atTop_of_base_gt_one b hb).comp
        (tendsto_atTop_add_const_right atTop d tendsto_natCast_atTop_atTop))).congr
      fun ℓ ↦ by
        dsimp only [Function.comp_def]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb0 _)]
  exact (isEquivalent_add_const_div hten).congr_left (hu.mono fun _ h ↦ h.symm)

private lemma tendsto_rpow_neg_linear {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (c : ℝ) :
    Tendsto (fun ℓ : ℕ ↦ b ^ ((ℓ : ℝ) + c)) atTop (𝓝 0) :=
  (tendsto_rpow_atTop_of_base_lt_one b (by linarith) hb1).comp
    (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop)

private lemma stats_eq_of_eq (f₁ f₂ : ℕ → ℕ → ℕ) (E : Set ℕ) {ℓ : ℕ}
    (hf : ∀ m, f₁ ℓ m = f₂ ℓ m) (n : ℕ) :
    restrictedDivisorSum E f₁ ℓ n = restrictedDivisorSum E f₂ ℓ n ∧
      restrictedPartitionCount E f₁ ℓ n = restrictedPartitionCount E f₂ ℓ n ∧
      restrictedDiscr E f₁ ℓ n = restrictedDiscr E f₂ ℓ n := by
  have hdiv : restrictedDivisorSum E f₁ ℓ n = restrictedDivisorSum E f₂ ℓ n := by
    classical simp only [restrictedDivisorSum_def, hf]
  have hcnt : ∀ k, restrictedPartitionCount E f₁ ℓ k = restrictedPartitionCount E f₂ ℓ k :=
    fun k ↦ Combinatorics.weightedPartitionCountOn_congr (fun _ _ _ ↦ Iff.rfl) fun m _ _ _ ↦ hf m
  refine ⟨hdiv, hcnt n, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [restrictedDiscr_of_one_le _ _ _ hn, restrictedDiscr_of_one_le _ _ _ hn,
      hcnt n, hcnt (n - 1), hcnt (n + 1)]

private lemma factorial_mul_sub_one_add_one {q : ℕ} (hq : 1 ≤ q) :
    (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) ∧
      ((q + 1).factorial : ℝ) = ((q : ℝ) + 1) * (q.factorial : ℝ) :=
  ⟨by exact_mod_cast (by rw [show q = (q - 1) + 1 by omega, Nat.factorial_succ,
      Nat.add_sub_cancel] : q ! = q * (q - 1)!),
    by exact_mod_cast Nat.factorial_succ q⟩

private lemma maxSupportProduct_empty_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    maxSupportProduct ∅ n < maxSupportProduct ∅ (n + 1) := by
  rw [maxSupportProduct_eq_maxPartProduct_of_one_two_three (by simp) (by simp) (by simp),
    maxSupportProduct_eq_maxPartProduct_of_one_two_three (by simp) (by simp) (by simp)]
  exact Combinatorics.maxPartProduct_lt_succ hn

private lemma uniqueMax_empty_mod_zero {n : ℕ} (hmod : n % 3 = 0) :
    IsUniqueMaximizingPartition ∅ n (List.replicate (n / 3) 3) :=
  ⟨mem_supportCompositions_iff.mpr ⟨by simp; omega, fun m hm ↦ by
      rw [List.eq_of_mem_replicate hm]; simp⟩,
    by rw [maxSupportProduct_of_one_two_three_mod_zero (by simp) (by simp) (by simp) hmod]; simp,
    fun K hK hp ↦ List.Perm.of_eq ((prod_eq_maxSupportProduct_iff_of_one_two_three_mod_zero
      (by simp) (by simp) (by simp) hmod hK).mp hp)⟩

private lemma uniqueMax_empty_mod_two {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2) :
    IsUniqueMaximizingPartition ∅ n (List.replicate 1 2 ++ List.replicate ((n - 2) / 3) 3) :=
  ⟨mem_supportCompositions_iff.mpr ⟨by simp; omega, fun m hm ↦ by
      rcases List.mem_append.mp hm with h | h <;> rw [List.eq_of_mem_replicate h] <;> simp⟩,
    by rw [maxSupportProduct_of_one_two_three_mod_two (by simp) (by simp) (by simp) hn hmod]; simp,
    fun K hK hp ↦ by simpa using (prod_eq_maxSupportProduct_iff_of_one_two_three_mod_two
      (by simp) (by simp) (by simp) hn hmod hK).mp hp⟩

private lemma twoMax_empty_mod_one {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    IsTwoMaximizingPartitions ∅ n
      (List.replicate 1 4 ++ List.replicate ((n - 4) / 3) 3)
      (List.replicate 2 2 ++ List.replicate ((n - 4) / 3) 3) :=
  ⟨mem_supportCompositions_iff.mpr ⟨by simp; omega, fun m hm ↦ by
      rcases List.mem_append.mp hm with h | h <;> rw [List.eq_of_mem_replicate h] <;> simp⟩,
    by rw [maxSupportProduct_of_one_two_three_mod_one (by simp) (by simp) (by simp) hn hmod]; simp,
    mem_supportCompositions_iff.mpr ⟨by simp; omega, fun m hm ↦ by
      rcases List.mem_append.mp hm with h | h <;> rw [List.eq_of_mem_replicate h] <;> simp⟩,
    by rw [maxSupportProduct_of_one_two_three_mod_one (by simp) (by simp) (by simp) hn hmod]
       simp; ring,
    fun hp ↦ by have hc := hp.count_eq 4; simp [List.count_replicate] at hc,
    fun K hK hp ↦ by simpa using (prod_eq_maxSupportProduct_iff_of_one_two_three_four_notMem
      (by simp) (by simp) (by simp) hn hmod hK).mp hp⟩

private lemma restrictedPartitionCount_empty_mod_zero_of_div3 {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {n : ℕ} (hn : 1 < n) (hmod : n % 3 = 0)
    {v3 w3 : ℕ → ℝ} (hg3 : (fun ℓ ↦ (restrictedDivisorSum ∅ f ℓ 3 : ℝ) / 3) ~[atTop] v3)
    (hw3 : ∀ ℓ, v3 ℓ ^ (n / 3) = w3 ℓ) :
    (fun ℓ ↦ (restrictedPartitionCount ∅ f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ (1 / ((n / 3).factorial : ℝ)) * w3 ℓ) := by
  have hun := uniqueMax_empty_mod_zero hmod
  have hmono : maxSupportProduct ∅ (n - 1) < maxSupportProduct ∅ n := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      maxSupportProduct_empty_lt_succ (n := n - 1) (by omega)
  have heq := restrictedPartitionCount_isEquivalent_maxSupportCoeff_mul_prod
    hf (by simp) (by omega) hmono hun
  have hprod : (fun ℓ : ℕ ↦ ((List.replicate (n / 3) 3).map fun m ↦
      (restrictedDivisorSum ∅ f ℓ m : ℝ) / (m : ℝ)).prod) ~[atTop] w3 :=
    ((isEquivalent_pow hg3 (n / 3)).congr_right (Eventually.of_forall hw3)).congr_left
      (Eventually.of_forall fun _ ↦ by simp)
  exact (heq.trans (Asymptotics.IsEquivalent.refl.mul hprod)).congr_right
    (Eventually.of_forall fun _ ↦ by simp [maxSupportCoeff_replicate hun, Pi.mul_apply])

private lemma restrictedPartitionCount_empty_mod_two_of_divs {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2)
    {v2 v3 w : ℕ → ℝ}
    (hg2 : (fun ℓ ↦ (restrictedDivisorSum ∅ f ℓ 2 : ℝ) / 2) ~[atTop] v2)
    (hg3 : (fun ℓ ↦ (restrictedDivisorSum ∅ f ℓ 3 : ℝ) / 3) ~[atTop] v3)
    (hw : ∀ ℓ, v2 ℓ * v3 ℓ ^ ((n - 2) / 3) = w ℓ) :
    (fun ℓ ↦ (restrictedPartitionCount ∅ f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ (1 / (((n - 2) / 3).factorial : ℝ)) * w ℓ) := by
  have hun := uniqueMax_empty_mod_two hn hmod
  have hmono : maxSupportProduct ∅ (n - 1) < maxSupportProduct ∅ n := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      maxSupportProduct_empty_lt_succ (n := n - 1) (by omega)
  have heq := restrictedPartitionCount_isEquivalent_maxSupportCoeff_mul_prod
    hf (by simp) (by omega) hmono hun
  have hcoeff : maxSupportCoeff ∅ n = 1 / (((n - 2) / 3).factorial : ℝ) := by
    simpa using maxSupportCoeff_replicate_append_replicate (by decide) hun
  have hprod : (fun ℓ : ℕ ↦ ((List.replicate 1 2 ++ List.replicate ((n - 2) / 3) 3).map fun m ↦
      (restrictedDivisorSum ∅ f ℓ m : ℝ) / (m : ℝ)).prod) ~[atTop] w := by
    refine ((hg2.mul (isEquivalent_pow hg3 ((n - 2) / 3))).congr_right
      (Eventually.of_forall hw)).congr_left (Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply])
  exact (heq.trans (Asymptotics.IsEquivalent.refl.mul hprod)).congr_right
    (Eventually.of_forall fun _ ↦ by simp [hcoeff, Pi.mul_apply])

private lemma restrictedPartitionCount_empty_mod_one_of_divs {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1)
    {v2 v3 v4 : ℕ → ℝ} (F c1 c2 : ℕ → ℝ)
    (hg2 : (fun ℓ ↦ (restrictedDivisorSum ∅ f ℓ 2 : ℝ) / 2) ~[atTop] v2)
    (hg3 : (fun ℓ ↦ (restrictedDivisorSum ∅ f ℓ 3 : ℝ) / 3) ~[atTop] v3)
    (hg4 : (fun ℓ ↦ (restrictedDivisorSum ∅ f ℓ 4 : ℝ) / 4) ~[atTop] v4)
    (hF : ∀ᶠ ℓ in atTop, F ℓ ≠ 0) (hc_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ ℓ, |c1 ℓ| ≤ M ∧ |c2 ℓ| ≤ M)
    (hv4 : ∀ ℓ, v4 ℓ * v3 ℓ ^ ((n - 4) / 3) = c1 ℓ * F ℓ)
    (hv2 : ∀ ℓ, v2 ℓ ^ 2 * v3 ℓ ^ ((n - 4) / 3) = c2 ℓ * F ℓ)
    {δ : ℝ} (hδ : 0 < δ) (hc_pos : ∀ ℓ, δ ≤ |(1 / 2 : ℝ) * c2 ℓ + c1 ℓ|) :
    (fun ℓ ↦ (restrictedPartitionCount ∅ f ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ (1 / (((n - 4) / 3).factorial : ℝ)) * ((1 / 2 : ℝ) * c2 ℓ + c1 ℓ) * F ℓ) := by
  have hmono : maxSupportProduct ∅ (n - 1) < maxSupportProduct ∅ n := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      maxSupportProduct_empty_lt_succ (n := n - 1) (by omega)
  have htwo := twoMax_empty_mod_one hn hmod
  have heq :=
    restrictedPartitionCount_isEquivalent_maxSupportKostantSum hf (by simp) (by omega) hmono
  set q := (n - 4) / 3
  have hc1 : permPartitionCoeff ∅ n (List.replicate 1 4 ++ List.replicate q 3) =
      1 / (q.factorial : ℝ) := by
    rw [permPartitionCoeff_replicate_append_replicate (by decide) htwo.1]; simp
  have hc2 : permPartitionCoeff ∅ n (List.replicate 2 2 ++ List.replicate q 3) =
      1 / (2 * (q.factorial : ℝ)) := by
    rw [permPartitionCoeff_replicate_append_replicate (by decide) htwo.2.2.1]; norm_num
  have hks : ∀ ℓ, maxSupportKostantSum ∅ f ℓ n =
      (1 / (q.factorial : ℝ)) * (((restrictedDivisorSum ∅ f ℓ 4 : ℝ) / 4) *
        ((restrictedDivisorSum ∅ f ℓ 3 : ℝ) / 3) ^ q) +
      (1 / (2 * (q.factorial : ℝ))) * (((restrictedDivisorSum ∅ f ℓ 2 : ℝ) / 2) ^ 2 *
        ((restrictedDivisorSum ∅ f ℓ 3 : ℝ) / 3) ^ q) := fun ℓ ↦ by
    rw [maxSupportKostantSum_of_two f ℓ n htwo, hc1, hc2]
    simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      pow_one, sq]
    ring
  obtain ⟨M, hM0, hM⟩ := hc_bd
  have ht1 := tendsto_div_sub_of_isEquivalent_mul
    ((hg4.mul (isEquivalent_pow hg3 q)).congr_right (Eventually.of_forall hv4))
    hF ⟨M, hM0, Eventually.of_forall fun ℓ ↦ (hM ℓ).1⟩ (Eventually.of_forall fun _ ↦ rfl)
  have ht2 := tendsto_div_sub_of_isEquivalent_mul
    (((isEquivalent_pow hg2 2).mul (isEquivalent_pow hg3 q)).congr_right
      (Eventually.of_forall hv2))
    hF ⟨M, hM0, Eventually.of_forall fun ℓ ↦ (hM ℓ).2⟩ (Eventually.of_forall fun _ ↦ rfl)
  let a : ℕ → ℝ := fun ℓ ↦ (1 / (q.factorial : ℝ)) * ((1 / 2 : ℝ) * c2 ℓ + c1 ℓ)
  have hsum := (ht1.const_mul (1 / (q.factorial : ℝ))).add
    (ht2.const_mul (1 / (2 * (q.factorial : ℝ))))
  rw [mul_zero, mul_zero, add_zero] at hsum
  have ht : Tendsto (fun ℓ ↦ maxSupportKostantSum ∅ f ℓ n / F ℓ - a ℓ) atTop (𝓝 0) :=
    hsum.congr' (hF.mono fun ℓ hF0 ↦ by
      dsimp only [a]; simp only [Pi.mul_apply]; rw [hks ℓ]; field_simp; ring)
  have hqpos : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  have ha0 : ∀ ℓ, a ℓ ≠ 0 := fun ℓ h ↦ by
    have hpos : 0 < (1 / (q.factorial : ℝ)) * δ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hc_pos ℓ) (one_div_pos.mpr hqpos).le
    have heq0 : |a ℓ| = 0 := by rw [h, abs_zero]
    dsimp only [a] at heq0; rw [abs_mul, abs_of_pos (one_div_pos.mpr hqpos)] at heq0; linarith
  refine heq.trans (isEquivalent_of_div_sub_tendsto_zero (F := F)
    (hF.mono fun ℓ hF0 ↦ mul_ne_zero (ha0 ℓ) hF0) hF (δ := (1 / (q.factorial : ℝ)) * δ)
    (by positivity) (hF.mono fun ℓ hF0 ↦ by
      rw [mul_div_cancel_right₀ _ hF0, abs_mul, abs_of_pos (one_div_pos.mpr hqpos)]
      exact mul_le_mul_of_nonneg_left (hc_pos ℓ) (one_div_pos.mpr hqpos).le)
    (ht.congr' (hF.mono fun ℓ hF0 ↦ by dsimp only [a]; rw [mul_div_cancel_right₀ _ hF0])))

/-! ### 2. First concrete weight family (`f_ℓ(n) = n^(ℓ - 1)` for `n ≠ 2`, `f_ℓ(2) = 2^ℓ`) -/

/-- The raw weight family $f_\ell(2) = 2^\ell$ and $f_\ell(n) = n^{\ell - 1}$ for $n \neq 2$. -/
def exampleOneWeightRaw (ℓ n : ℕ) : ℕ := if n = 2 then 2 ^ ℓ else n ^ (ℓ - 1)

theorem exampleOneWeightRaw_def (ℓ n : ℕ) :
    exampleOneWeightRaw ℓ n = if n = 2 then 2 ^ ℓ else n ^ (ℓ - 1) := rfl

@[simp, grind =]
theorem exampleOneWeightRaw_apply (ℓ n : ℕ) :
    exampleOneWeightRaw ℓ n = if n = 2 then 2 ^ ℓ else n ^ (ℓ - 1) := rfl

/-- Normalized modification of `exampleOneWeightRaw` with $f_1 \equiv 1$ and agreeing with
`exampleOneWeightRaw` for all $\ell \ge 2$. -/
def exampleOneWeight (ℓ n : ℕ) : ℕ := if ℓ ≤ 1 then 1 else exampleOneWeightRaw ℓ n

theorem exampleOneWeight_def (ℓ n : ℕ) :
    exampleOneWeight ℓ n = if ℓ ≤ 1 then 1 else exampleOneWeightRaw ℓ n := rfl

@[simp, grind =]
theorem exampleOneWeight_apply (ℓ n : ℕ) :
    exampleOneWeight ℓ n = if ℓ ≤ 1 then 1 else exampleOneWeightRaw ℓ n := rfl

theorem exampleOneWeight_eq_raw {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    exampleOneWeight ℓ n = exampleOneWeightRaw ℓ n := ite_eq_right (by omega)

theorem exampleOneWeight_stats_eq_raw (E : Set ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    restrictedDivisorSum E exampleOneWeight ℓ n = restrictedDivisorSum E exampleOneWeightRaw ℓ n ∧
      restrictedPartitionCount E exampleOneWeight ℓ n =
        restrictedPartitionCount E exampleOneWeightRaw ℓ n ∧
      restrictedDiscr E exampleOneWeight ℓ n = restrictedDiscr E exampleOneWeightRaw ℓ n :=
  stats_eq_of_eq exampleOneWeight exampleOneWeightRaw E (exampleOneWeight_eq_raw hℓ) n

/-- `exampleOneWeight` is a normalized weight family with $\Phi(\ell) = \ell - 1$ and
$\Psi(\ell) = \ell$. -/
theorem isNormalizedWeightFamily_exampleOneWeight :
    IsNormalizedWeightFamily exampleOneWeight (fun ℓ : ℕ ↦ (ℓ : ℝ) - 1) (fun ℓ : ℕ ↦ (ℓ : ℝ)) := by
  refine ⟨fun ℓ _ n hn ↦ ?_, fun _ _ ↦ rfl, fun ℓ hℓ n hn ↦ ?_,
    ⟨1, one_pos, fun _ _ ↦ by constructor <;> linarith⟩,
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop⟩
  · by_cases h1 : ℓ ≤ 1
    · simp [h1]
    · rw [exampleOneWeight_eq_raw (by omega), exampleOneWeightRaw_apply]
      split_ifs <;> exact Nat.one_le_pow _ _ (by omega)
  · dsimp only; have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases h1 : ℓ ≤ 1
    · obtain rfl : ℓ = 1 := by omega
      simp only [exampleOneWeight_apply, le_refl, ↓reduceIte, Nat.cast_one, sub_self,
        Real.rpow_zero, Real.rpow_one]
      exact ⟨trivial, hn1⟩
    · rw [exampleOneWeight_eq_raw (by omega), exampleOneWeightRaw_apply]
      have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
      split_ifs with h2
      · rw [h2, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith), le_rfl⟩
      · rw [Nat.cast_pow, ← Real.rpow_natCast, hcast]
        exact ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)⟩

/-- Exact evaluations of $g_{\emptyset, \ell}(2)$, $g_{\emptyset, \ell}(3)$, and
$g_{\emptyset, \ell}(4)$ under `exampleOneWeightRaw` for $\ell \ge 1$. -/
theorem restrictedDivisorSum_empty_exampleOneWeightRaw_eval {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    restrictedDivisorSum ∅ exampleOneWeightRaw ℓ 2 = 1 + 2 ^ (ℓ + 1) ∧
      restrictedDivisorSum ∅ exampleOneWeightRaw ℓ 3 = 1 + 3 ^ ℓ ∧
      restrictedDivisorSum ∅ exampleOneWeightRaw ℓ 4 = 1 + 2 ^ (ℓ + 1) + 4 ^ ℓ := by
  classical
  have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [restrictedDivisorSum_def, Nat.prime_two.divisors]
    simp [Finset.filter_true_of_mem, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_succ']
  · rw [restrictedDivisorSum_def, Nat.prime_three.divisors]
    simp [Finset.filter_true_of_mem, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3),
      ← pow_succ', Nat.sub_add_cancel hℓ]
  · rw [restrictedDivisorSum_def, hdiv4]
    simp only [Set.mem_empty_iff_false, not_false_eq_true, Finset.filter_true]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [exampleOneWeightRaw_apply, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, one_pow, one_mul,
      show (4 : ℕ) ≠ 2 by decide, ← pow_succ', Nat.sub_add_cancel hℓ]; ring

private lemma isEquivalent_exampleOne_divs :
    ((fun ℓ ↦ (restrictedDivisorSum ∅ exampleOneWeight ℓ 3 : ℝ) / 3) ~[atTop]
        (fun ℓ ↦ (3 : ℝ) ^ ((ℓ : ℝ) - 1))) ∧
      ((fun ℓ ↦ (restrictedDivisorSum ∅ exampleOneWeight ℓ 2 : ℝ) / 2) ~[atTop]
        (fun ℓ ↦ 2 * (2 : ℝ) ^ ((ℓ : ℝ) - 1))) ∧
      ((fun ℓ ↦ (restrictedDivisorSum ∅ exampleOneWeight ℓ 4 : ℝ) / 4) ~[atTop]
        (fun ℓ ↦ (4 : ℝ) ^ ((ℓ : ℝ) - 1))) := by
  have h3 : (fun ℓ ↦ (restrictedDivisorSum ∅ exampleOneWeight ℓ 3 : ℝ) / 3) ~[atTop]
      (fun ℓ ↦ 1 * (3 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ))) :=
    isEquivalent_rpow_add_const (b := (3 : ℝ)) (c := 1) (d := -1) (r := 1 / 3)
      (by norm_num) one_ne_zero (by
        filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
        rw [(exampleOneWeight_stats_eq_raw ∅ hℓ 3).1,
          (restrictedDivisorSum_empty_exampleOneWeightRaw_eval (by omega)).2.1,
          show (ℓ : ℝ) + (-1 : ℝ) = ((ℓ - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
          Real.rpow_natCast]
        push_cast; rw [show (3 : ℝ) ^ ℓ = 3 * (3 : ℝ) ^ (ℓ - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; ring)
  have h2 : (fun ℓ ↦ (restrictedDivisorSum ∅ exampleOneWeight ℓ 2 : ℝ) / 2) ~[atTop]
      (fun ℓ ↦ 2 * (2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ))) :=
    isEquivalent_rpow_add_const (b := (2 : ℝ)) (c := 2) (d := -1) (r := 1 / 2)
      (by norm_num) two_ne_zero (by
        filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
        rw [(exampleOneWeight_stats_eq_raw ∅ hℓ 2).1,
          (restrictedDivisorSum_empty_exampleOneWeightRaw_eval (by omega)).1,
          show (ℓ : ℝ) + (-1 : ℝ) = ((ℓ - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
          Real.rpow_natCast]
        push_cast; rw [show ℓ + 1 = 2 + (ℓ - 1) by omega, pow_add]; norm_num; ring)
  refine ⟨h3.congr_right (Eventually.of_forall fun _ ↦ by dsimp only; rw [one_mul]; rfl),
    h2.congr_right (Eventually.of_forall fun _ ↦ rfl), Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have ht0 : Tendsto (fun ℓ : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ)) +
      (1 / 2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ)) + 1) atTop (𝓝 1) := by
    simpa only [mul_zero, zero_add] using
      ((((tendsto_rpow_neg_linear (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1) (-1)).const_mul
        (1 / 4 : ℝ)).add (tendsto_rpow_neg_linear (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
          (-1))).add (tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) atTop (𝓝 1)))
  refine ht0.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  rw [Pi.div_apply, (exampleOneWeight_stats_eq_raw ∅ hℓ 4).1,
    (restrictedDivisorSum_empty_exampleOneWeightRaw_eval (by omega)).2.2,
    show (ℓ : ℝ) + (-1 : ℝ) = ((ℓ - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
    show (ℓ : ℝ) - 1 = ((ℓ - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  push_cast
  have h4sq : (4 : ℝ) ^ (ℓ - 1) = (2 : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ (ℓ - 1) := by
    rw [← mul_pow]; norm_num
  rw [show (4 : ℝ) ^ ℓ = 4 * (4 : ℝ) ^ (ℓ - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
    show (2 : ℝ) ^ (ℓ + 1) = 4 * (2 : ℝ) ^ (ℓ - 1) by
      rw [show ℓ + 1 = 2 + (ℓ - 1) by omega, pow_add]; norm_num]
  simp only [one_div, inv_pow]; field_simp; rw [h4sq]; ring

/-- Leading asymptotic expansion for `restrictedPartitionCount ∅ exampleOneWeightRaw ℓ n`
($n > 1$) as $\ell \to \infty$, split by residue $n \bmod 3$. -/
noncomputable def exampleOneAsymp (n ℓ : ℕ) : ℝ :=
  match n % 3 with
  | 0 => (1 / ((n / 3).factorial : ℝ)) * (3 : ℝ) ^ (((n / 3 : ℕ) : ℝ) * ((ℓ : ℝ) - 1))
  | 1 => (3 / (((n - 4) / 3).factorial : ℝ)) * (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ ((ℓ : ℝ) - 1)
  | _ => (2 / (((n - 2) / 3).factorial : ℝ)) * (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ ((ℓ : ℝ) - 1)

theorem exampleOneAsymp_def (n ℓ : ℕ) :
    exampleOneAsymp n ℓ =
      match n % 3 with
      | 0 => (1 / ((n / 3).factorial : ℝ)) * (3 : ℝ) ^ (((n / 3 : ℕ) : ℝ) * ((ℓ : ℝ) - 1))
      | 1 => (3 / (((n - 4) / 3).factorial : ℝ)) * (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ ((ℓ : ℝ) - 1)
      | _ => (2 / (((n - 2) / 3).factorial : ℝ)) * (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ ((ℓ : ℝ) - 1) :=
  rfl

@[simp, grind =]
theorem exampleOneAsymp_apply (n ℓ : ℕ) :
    exampleOneAsymp n ℓ =
      match n % 3 with
      | 0 => (1 / ((n / 3).factorial : ℝ)) * (3 : ℝ) ^ (((n / 3 : ℕ) : ℝ) * ((ℓ : ℝ) - 1))
      | 1 => (3 / (((n - 4) / 3).factorial : ℝ)) * (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ ((ℓ : ℝ) - 1)
      | _ => (2 / (((n - 2) / 3).factorial : ℝ)) * (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ ((ℓ : ℝ) - 1) :=
  rfl

private lemma rpow_base_mul_three_pow (b : ℝ) (hb : 0 < b) (q ℓ : ℕ) :
    (b ^ ((ℓ : ℝ) - 1)) * ((3 : ℝ) ^ ((ℓ : ℝ) - 1)) ^ q = (b * (3 : ℝ) ^ q) ^ ((ℓ : ℝ) - 1) := by
  rw [Real.mul_rpow hb.le (by positivity), ← Real.rpow_natCast ((3 : ℝ) ^ _),
    ← Real.rpow_natCast (3 : ℝ) q, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm (q : ℝ)]

private lemma restrictedPartitionCount_empty_exampleOneWeight_isEquivalent {n : ℕ} (hn : 1 < n) :
    (fun ℓ ↦ (restrictedPartitionCount ∅ exampleOneWeight ℓ n : ℝ)) ~[atTop]
      (exampleOneAsymp n) := by
  obtain ⟨hg3, hg2, hg4⟩ := isEquivalent_exampleOne_divs
  have hmod3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hmod : n % 3
  · exact (restrictedPartitionCount_empty_mod_zero_of_div3
      isNormalizedWeightFamily_exampleOneWeight hn hmod hg3 fun _ ↦ by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ _) (n / 3), ← Real.rpow_mul (by norm_num),
          mul_comm]).congr_right (Eventually.of_forall fun _ ↦ by simp [hmod])
  · set q := (n - 4) / 3
    let F : ℕ → ℝ := fun ℓ ↦ (4 * (3 : ℝ) ^ q) ^ ((ℓ : ℝ) - 1)
    have hmain := restrictedPartitionCount_empty_mod_one_of_divs
      isNormalizedWeightFamily_exampleOneWeight (by omega) hmod F (fun _ ↦ 1) (fun _ ↦ 4)
      hg2 hg3 hg4 (Eventually.of_forall fun _ ↦ by positivity) ⟨4, by norm_num, fun _ ↦ by norm_num⟩
      (fun ℓ ↦ by dsimp only [F]; rw [one_mul]; exact rpow_base_mul_three_pow 4 (by norm_num) q ℓ)
      (fun ℓ ↦ by
        dsimp only [F]
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc,
          ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le,
          show (2 : ℝ) ^ (((ℓ : ℝ) - 1) * (2 : ℕ)) = (4 : ℝ) ^ ((ℓ : ℝ) - 1) by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
            congr 1; simp; ring,
          rpow_base_mul_three_pow 4 (by norm_num) q ℓ])
      (δ := 3) (by norm_num) (fun _ ↦ by norm_num)
    exact hmain.congr_right (Eventually.of_forall fun _ ↦ by
      simp only [exampleOneAsymp_apply, hmod]; dsimp only [F, q]; ring)
  · refine (restrictedPartitionCount_empty_mod_two_of_divs
      isNormalizedWeightFamily_exampleOneWeight (by omega) hmod hg2 hg3 fun ℓ ↦ by
        rw [mul_assoc, rpow_base_mul_three_pow 2 two_pos ((n - 2) / 3) ℓ]).congr_right
      (Eventually.of_forall fun _ ↦ by simp only [exampleOneAsymp_apply, hmod]; ring)

/-- Asymptotic expansion of `restrictedPartitionCount ∅ exampleOneWeightRaw ℓ n` ($n > 1$) as
$\ell \to \infty$. -/
theorem restrictedPartitionCount_empty_exampleOneWeightRaw_isEquivalent {n : ℕ} (hn : 1 < n) :
    (fun ℓ ↦ (restrictedPartitionCount ∅ exampleOneWeightRaw ℓ n : ℝ)) ~[atTop]
      (exampleOneAsymp n) := by
  refine (restrictedPartitionCount_empty_exampleOneWeight_isEquivalent hn).congr_left ?_
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  rw [(exampleOneWeight_stats_eq_raw ∅ hℓ n).2.1]

/-- Asymptotic formula for $\Delta_{\emptyset, \ell}(n)$ under `exampleOneWeightRaw` when $n > 2$
and $n \equiv 2 \pmod 3$. -/
theorem restrictedDiscr_empty_exampleOneWeightRaw_isEquivalent_mod_two {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 = 2) :
    (fun ℓ ↦ (restrictedDiscr ∅ exampleOneWeightRaw ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ (((n : ℝ) + 10) /
          (3 * (((n - 2) / 3).factorial : ℝ) * (((n + 1) / 3).factorial : ℝ))) *
        (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (2 * (ℓ : ℝ) - 2)) := by
  set q := (n - 2) / 3; have hq : 1 ≤ q := by omega
  have hmp : (n - 1) % 3 = 1 := by omega
  have hmn : (n + 1) % 3 = 0 := by omega
  have hqp : (n - 1 - 4) / 3 = q - 1 := by omega
  have hqn : (n + 1) / 3 = q + 1 := by omega
  let F : ℕ → ℝ := fun ℓ ↦ (2 * (3 : ℝ) ^ q) ^ (2 * (ℓ : ℝ) - 2)
  let a : ℝ := (2 / (q.factorial : ℝ)) ^ 2
  let b : ℝ := (3 / ((q - 1).factorial : ℝ)) * (1 / ((q + 1).factorial : ℝ))
  have hdiff : a - b = ((n : ℝ) + 10) / (3 * ((q.factorial : ℝ) * ((q + 1).factorial : ℝ))) := by
    obtain ⟨hfac1, hfac2⟩ := factorial_mul_sub_one_add_one hq
    have hq0 : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hq1 : ((q + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hqm : ((q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn_eq : (n : ℝ) = 3 * (q : ℝ) + 2 := by exact_mod_cast (by omega : n = 3 * q + 2)
    dsimp only [a, b]; rw [hn_eq, hfac2, hfac1]; field_simp; ring
  have hpos : 0 < a - b := by rw [hdiff]; positivity
  refine (isEquivalent_discr_of_beta (by omega)
    (restrictedPartitionCount_empty_exampleOneWeightRaw_isEquivalent (by omega : 1 < n))
    (restrictedPartitionCount_empty_exampleOneWeightRaw_isEquivalent (by omega : 1 < n - 1))
    (restrictedPartitionCount_empty_exampleOneWeightRaw_isEquivalent (by omega : 1 < n + 1))
    (F := F) (a := fun _ ↦ a) (b := fun _ ↦ b) (Eventually.of_forall fun _ ↦ by positivity)
    ⟨|a|, abs_nonneg _, Eventually.of_forall fun _ ↦ le_rfl⟩
    ⟨|b|, abs_nonneg _, Eventually.of_forall fun _ ↦ le_rfl⟩
    (Eventually.of_forall fun ℓ ↦ by
      simp only [exampleOneAsymp_apply, hmod, mul_pow]; dsimp only [F]
      rw [← Real.rpow_natCast ((2 * (3 : ℝ) ^ q) ^ _) 2, ← Real.rpow_mul (by positivity),
        show ((ℓ : ℝ) - 1) * ((2 : ℕ) : ℝ) = 2 * (ℓ : ℝ) - 2 by simp; ring])
    (Eventually.of_forall fun ℓ ↦ by
      simp only [exampleOneAsymp_apply, hmp, hmn, hqp, hqn]
      have h3 : (3 : ℝ) ^ q = 3 * (3 : ℝ) ^ (q - 1) := by rw [← pow_succ', Nat.sub_add_cancel hq]
      have hpe : (4 * (3 : ℝ) ^ (q - 1)) * (3 : ℝ) ^ (q + 1) = (2 * (3 : ℝ) ^ q) ^ 2 := by
        rw [pow_succ (3 : ℝ) q, h3]; ring
      have h3p : (3 : ℝ) ^ (((q + 1 : ℕ) : ℝ) * ((ℓ : ℝ) - 1)) =
          ((3 : ℝ) ^ (q + 1)) ^ ((ℓ : ℝ) - 1) := by
        rw [← Real.rpow_natCast (3 : ℝ) (q + 1), ← Real.rpow_mul (by norm_num)]
      dsimp only [b, F]
      calc _ = b * ((4 * (3 : ℝ) ^ (q - 1)) ^ ((ℓ : ℝ) - 1) *
            (3 : ℝ) ^ (((q + 1 : ℕ) : ℝ) * ((ℓ : ℝ) - 1))) := by dsimp only [b]; ring
        _ = b * (((4 * (3 : ℝ) ^ (q - 1)) * (3 : ℝ) ^ (q + 1)) ^ ((ℓ : ℝ) - 1)) := by
            rw [h3p, ← Real.mul_rpow (by positivity) (by positivity)]
        _ = b * F ℓ := by
            rw [hpe, ← Real.rpow_natCast (2 * (3 : ℝ) ^ q) 2, ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * ((ℓ : ℝ) - 1) = 2 * (ℓ : ℝ) - 2 by norm_num; ring])
    hpos (Eventually.of_forall fun _ ↦ by rw [abs_of_pos hpos])).congr_right
    (Eventually.of_forall fun _ ↦ by rw [hdiff, hqn]; dsimp only [F, q]; ring)

/-- Eventual strict log-concavity for `exampleOneWeightRaw` when $n > 2$ and
$n \equiv 2 \pmod 3$. -/
theorem eventually_restrictedDiscr_pos_empty_exampleOneWeightRaw_mod_two {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 = 2) : ∀ᶠ ℓ in atTop, 0 < restrictedDiscr ∅ exampleOneWeightRaw ℓ n :=
  (eventually_sign_of_isEquivalent_int
    (restrictedDiscr_empty_exampleOneWeightRaw_isEquivalent_mod_two hn hmod)).1.mono
    fun _ h ↦ h (by positivity)

/-- Eventual strict log-concavity (`IsStrictLogConcaveAt`) for `exampleOneWeight` when $n > 2$
and $n \equiv 2 \pmod 3$. -/
theorem eventually_isStrictLogConcaveAt_empty_exampleOneWeight_mod_two {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 = 2) :
    ∀ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount ∅ exampleOneWeight ℓ) n := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_restrictedDiscr_pos_empty_exampleOneWeightRaw_mod_two hn hmod] with ℓ hℓ hpos
  rw [← restrictedDiscr_pos_iff, (exampleOneWeight_stats_eq_raw ∅ hℓ n).2.2]
  exact hpos

/-! ### 3. Parity-oscillating weight family (`exampleTwoWeightRaw` / `exampleTwoWeight`) -/

/-- The raw parity-oscillating weight family: $f_\ell(n) = n^\ell$ for $n \notin \{2, 4\}$,
$f_\ell(2) = 2^{\ell + (-1)^\ell}$, and $f_\ell(4) = 4^{\ell - (-1)^\ell}$. -/
def exampleTwoWeightRaw (ℓ n : ℕ) : ℕ :=
  if n = 2 then 2 ^ (if Even ℓ then ℓ + 1 else ℓ - 1)
  else if n = 4 then 4 ^ (if Even ℓ then ℓ - 1 else ℓ + 1) else n ^ ℓ

theorem exampleTwoWeightRaw_def (ℓ n : ℕ) : exampleTwoWeightRaw ℓ n =
    if n = 2 then 2 ^ (if Even ℓ then ℓ + 1 else ℓ - 1)
    else if n = 4 then 4 ^ (if Even ℓ then ℓ - 1 else ℓ + 1) else n ^ ℓ := rfl

@[simp, grind =]
theorem exampleTwoWeightRaw_apply (ℓ n : ℕ) : exampleTwoWeightRaw ℓ n =
    if n = 2 then 2 ^ (if Even ℓ then ℓ + 1 else ℓ - 1)
    else if n = 4 then 4 ^ (if Even ℓ then ℓ - 1 else ℓ + 1) else n ^ ℓ := rfl

/-- Normalized modification of `exampleTwoWeightRaw` with $f_1 \equiv 1$ and agreeing with
`exampleTwoWeightRaw` for all $\ell \ge 2$. -/
def exampleTwoWeight (ℓ n : ℕ) : ℕ := if ℓ ≤ 1 then 1 else exampleTwoWeightRaw ℓ n

theorem exampleTwoWeight_def (ℓ n : ℕ) :
    exampleTwoWeight ℓ n = if ℓ ≤ 1 then 1 else exampleTwoWeightRaw ℓ n := rfl

@[simp, grind =]
theorem exampleTwoWeight_apply (ℓ n : ℕ) :
    exampleTwoWeight ℓ n = if ℓ ≤ 1 then 1 else exampleTwoWeightRaw ℓ n := rfl

theorem exampleTwoWeight_eq_raw {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    exampleTwoWeight ℓ n = exampleTwoWeightRaw ℓ n := ite_eq_right (by omega)

theorem exampleTwoWeight_stats_eq_raw (E : Set ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    restrictedDivisorSum E exampleTwoWeight ℓ n = restrictedDivisorSum E exampleTwoWeightRaw ℓ n ∧
      restrictedPartitionCount E exampleTwoWeight ℓ n =
        restrictedPartitionCount E exampleTwoWeightRaw ℓ n ∧
      restrictedDiscr E exampleTwoWeight ℓ n = restrictedDiscr E exampleTwoWeightRaw ℓ n :=
  stats_eq_of_eq exampleTwoWeight exampleTwoWeightRaw E (exampleTwoWeight_eq_raw hℓ) n

/-- `exampleTwoWeight` is a normalized weight family with $\Phi(\ell) = \ell - 1$ and
$\Psi(\ell) = \ell + 1$ ($B = 2$). -/
theorem isNormalizedWeightFamily_exampleTwoWeight :
    IsNormalizedWeightFamily exampleTwoWeight
      (fun ℓ : ℕ ↦ (ℓ : ℝ) - 1) (fun ℓ : ℕ ↦ (ℓ : ℝ) + 1) := by
  refine ⟨fun ℓ _ n hn ↦ ?_, fun _ _ ↦ rfl, fun ℓ hℓ n hn ↦ ?_,
    ⟨2, by norm_num, fun _ _ ↦ by constructor <;> linarith⟩,
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop⟩
  · by_cases h1 : ℓ ≤ 1; · simp [h1]
    · rw [exampleTwoWeight_eq_raw (by omega), exampleTwoWeightRaw_apply]
      split_ifs <;> exact Nat.one_le_pow _ _ (by omega)
  · dsimp only; have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases h1 : ℓ ≤ 1
    · obtain rfl : ℓ = 1 := by omega
      simp only [exampleTwoWeight_apply, le_refl, ↓reduceIte, Nat.cast_one, sub_self,
        Real.rpow_zero]
      exact ⟨trivial, Real.one_le_rpow hn1 (by norm_num)⟩
    · rw [exampleTwoWeight_eq_raw (by omega), exampleTwoWeightRaw_apply]
      split_ifs with h2 hE h4 hE'
      · rw [h2, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith), le_rfl⟩
      · rw [h2, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hℓ, Nat.cast_one]
        exact ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩
      · rw [h4, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_sub hℓ, Nat.cast_one]
        exact ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩
      · rw [h4, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith), le_rfl⟩
      · rw [Nat.cast_pow, ← Real.rpow_natCast]
        exact ⟨Real.rpow_le_rpow_of_exponent_le hn1 (by linarith),
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)⟩

private lemma neg_one_pow_real_eq_ite (ℓ : ℕ) : (-1 : ℝ) ^ ℓ = if Even ℓ then 1 else -1 := by
  by_cases hE : Even ℓ
  · rw [ite_eq_left hE, hE.neg_one_pow]
  · rw [ite_eq_right hE, (Nat.not_even_iff_odd.mp hE).neg_one_pow]

private lemma rpow_four_parity_add (ℓ : ℕ) :
    (4 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ) = (4 : ℝ) ^ ((-1 : ℝ) ^ ℓ) * (4 : ℝ) ^ (ℓ : ℝ) := by
  rw [add_comm (ℓ : ℝ), Real.rpow_add (by norm_num : (0 : ℝ) < 4)]

private lemma rpow_four_parity_sub (ℓ : ℕ) :
    (4 : ℝ) ^ ((ℓ : ℝ) - (-1 : ℝ) ^ ℓ) = (4 : ℝ) ^ (-((-1 : ℝ) ^ ℓ)) * (4 : ℝ) ^ (ℓ : ℝ) := by
  rw [show (ℓ : ℝ) - (-1 : ℝ) ^ ℓ = -((-1 : ℝ) ^ ℓ) + (ℓ : ℝ) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 4)]

private lemma rpow_two_parity_sq (ℓ : ℕ) :
    ((2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ)) ^ 2 = (4 : ℝ) ^ ((-1 : ℝ) ^ ℓ) * (4 : ℝ) ^ (ℓ : ℝ) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul two_pos.le,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
  congr 1; simp; ring

/-- Exact evaluations of $g_{\emptyset, \ell}(2)$, $g_{\emptyset, \ell}(3)$, and
$g_{\emptyset, \ell}(4)$ under `exampleTwoWeightRaw`. -/
theorem restrictedDivisorSum_empty_exampleTwoWeightRaw_eval (ℓ : ℕ) :
    restrictedDivisorSum ∅ exampleTwoWeightRaw ℓ 2 =
        1 + 2 ^ (1 + if Even ℓ then ℓ + 1 else ℓ - 1) ∧
      restrictedDivisorSum ∅ exampleTwoWeightRaw ℓ 3 = 1 + 3 ^ (1 + ℓ) ∧
      restrictedDivisorSum ∅ exampleTwoWeightRaw ℓ 4 =
        1 + 2 ^ (1 + if Even ℓ then ℓ + 1 else ℓ - 1) +
          4 ^ (1 + if Even ℓ then ℓ - 1 else ℓ + 1) := by
  classical
  have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [restrictedDivisorSum_def, Nat.prime_two.divisors]
    simp [Finset.filter_true_of_mem, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_add]
  · rw [restrictedDivisorSum_def, Nat.prime_three.divisors]
    simp [Finset.filter_true_of_mem, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), pow_add]
  · rw [restrictedDivisorSum_def, hdiv4]
    simp only [Set.mem_empty_iff_false, not_false_eq_true, Finset.filter_true]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [exampleTwoWeightRaw_apply]; norm_num [pow_add, add_assoc]

private lemma isEquivalent_exampleTwo_divs :
    ((fun ℓ ↦ (restrictedDivisorSum ∅ exampleTwoWeight ℓ 2 : ℝ) / 2) ~[atTop]
        (fun ℓ ↦ (2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ))) ∧
      ((fun ℓ ↦ (restrictedDivisorSum ∅ exampleTwoWeight ℓ 3 : ℝ) / 3) ~[atTop]
        (fun ℓ ↦ (3 : ℝ) ^ (ℓ : ℝ))) ∧
      ((fun ℓ ↦ (restrictedDivisorSum ∅ exampleTwoWeight ℓ 4 : ℝ) / 4) ~[atTop]
        (fun ℓ ↦ (4 : ℝ) ^ ((ℓ : ℝ) - (-1 : ℝ) ^ ℓ))) := by
  have rpow_add_p : ∀ {ℓ : ℕ}, 1 ≤ ℓ →
      (2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ) = ((2 : ℝ) ^ (if Even ℓ then ℓ + 1 else ℓ - 1)) := by
    intro ℓ hℓ; rw [neg_one_pow_real_eq_ite, ← Real.rpow_natCast]; congr 1
    split_ifs <;> [rw [Nat.cast_add, Nat.cast_one]; (rw [Nat.cast_sub hℓ, Nat.cast_one]; ring)]
  have rpow_sub_p : ∀ {ℓ : ℕ}, 1 ≤ ℓ →
      (4 : ℝ) ^ ((ℓ : ℝ) - (-1 : ℝ) ^ ℓ) = ((4 : ℝ) ^ (if Even ℓ then ℓ - 1 else ℓ + 1)) := by
    intro ℓ hℓ; rw [neg_one_pow_real_eq_ite, ← Real.rpow_natCast]; congr 1
    split_ifs <;> [rw [Nat.cast_sub hℓ, Nat.cast_one]; (rw [Nat.cast_add, Nat.cast_one]; ring)]
  have h2 : (fun ℓ ↦ (restrictedDivisorSum ∅ exampleTwoWeight ℓ 2 : ℝ) / 2) ~[atTop]
      (fun ℓ ↦ (2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ)) := by
    have heq : (fun ℓ ↦ (restrictedDivisorSum ∅ exampleTwoWeight ℓ 2 : ℝ) / 2) =ᶠ[atTop]
        (fun ℓ ↦ (2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ) + (1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
      rw [(exampleTwoWeight_stats_eq_raw ∅ hℓ 2).1,
        (restrictedDivisorSum_empty_exampleTwoWeightRaw_eval ℓ).1, rpow_add_p (by omega)]
      push_cast; rw [pow_add, pow_one]; ring
    have hten : Tendsto (fun ℓ : ℕ ↦ |(2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ)|) atTop atTop :=
      (tendsto_atTop_mono (fun ℓ ↦ Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [neg_one_pow_real_eq_ite]; split_ifs <;> linarith))
        ((tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp
          (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop))).congr
        fun ℓ ↦ (abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ))).symm
    exact (isEquivalent_add_const_div hten).congr_left heq.symm
  have h3 : (fun ℓ ↦ (restrictedDivisorSum ∅ exampleTwoWeight ℓ 3 : ℝ) / 3) ~[atTop]
      (fun ℓ ↦ (3 : ℝ) ^ (ℓ : ℝ)) :=
    (isEquivalent_rpow_add_const (b := (3 : ℝ)) (c := 1) (d := 0) (r := 1 / 3)
      (by norm_num) one_ne_zero (by
        filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
        rw [(exampleTwoWeight_stats_eq_raw ∅ hℓ 3).1,
          (restrictedDivisorSum_empty_exampleTwoWeightRaw_eval ℓ).2.1, add_zero, Real.rpow_natCast]
        push_cast; rw [pow_add, pow_one]; ring)).congr_right
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [one_mul, add_zero])
  refine ⟨h2, h3, Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have ht0' : Tendsto (fun ℓ : ℕ ↦ 1 + (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ ((ℓ : ℝ) + (-2 : ℝ)) +
      (1 / 2 : ℝ) ^ ((ℓ : ℝ) + (-2 : ℝ)) - 1) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, sub_self] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_rpow_neg_linear (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
          (-2)).const_mul (1 / 4 : ℝ))).add
        (tendsto_rpow_neg_linear (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) (-2))).sub
        (tendsto_const_nhds (x := (1 : ℝ))))
  refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_))
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  rw [Pi.div_apply, (exampleTwoWeight_stats_eq_raw ∅ hℓ 4).1,
    (restrictedDivisorSum_empty_exampleTwoWeightRaw_eval ℓ).2.2, rpow_sub_p (by omega)]
  push_cast; rw [pow_add, pow_one, pow_add, pow_one]
  set e2 : ℕ := if Even ℓ then ℓ + 1 else ℓ - 1
  set e4 : ℕ := if Even ℓ then ℓ - 1 else ℓ + 1
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ e4 := by positivity
  rw [show ((1 + 2 * (2 : ℝ) ^ e2 + 4 * (4 : ℝ) ^ e4) / 4) / (4 : ℝ) ^ e4 - 1 =
      (1 / 4 : ℝ) / (4 : ℝ) ^ e4 + (1 / 2 : ℝ) * ((2 : ℝ) ^ e2 / (4 : ℝ) ^ e4) by
    field_simp; ring, Real.norm_of_nonneg (by positivity)]
  have h1t : (1 / 4 : ℝ) / (4 : ℝ) ^ e4 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ ((ℓ : ℝ) + (-2 : ℝ)) := by
    rw [show (ℓ : ℝ) + (-2 : ℝ) = ((ℓ - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hℓ, Nat.cast_ofNat]; ring,
      Real.rpow_natCast, one_div, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num)
      (by dsimp only [e4]; split_ifs <;> omega)) (by norm_num)
  have h2t : (1 / 2 : ℝ) * ((2 : ℝ) ^ e2 / (4 : ℝ) ^ e4) ≤
      (1 / 2 : ℝ) ^ ((ℓ : ℝ) + (-2 : ℝ)) := by
    rw [show (4 : ℝ) ^ e4 = (2 : ℝ) ^ (2 * e4) by rw [pow_mul]; norm_num,
      show (ℓ : ℝ) + (-2 : ℝ) = ((ℓ - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hℓ, Nat.cast_ofNat]; ring,
      Real.rpow_natCast, one_div, inv_pow]
    have hm : (2 : ℝ) ^ e2 * (2 : ℝ) ^ (ℓ - 2) ≤ (2 : ℝ) ^ (2 * e4 + 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp only [e2, e4]; split_ifs <;> omega)
    calc (2 : ℝ)⁻¹ * ((2 : ℝ) ^ e2 / (2 : ℝ) ^ (2 * e4))
        = ((2 : ℝ) ^ e2 * (2 : ℝ) ^ (ℓ - 2)) / ((2 : ℝ) ^ (2 * e4 + 1) * (2 : ℝ) ^ (ℓ - 2)) := by
          rw [pow_succ]; field_simp
      _ ≤ (2 : ℝ) ^ (2 * e4 + 1) / ((2 : ℝ) ^ (2 * e4 + 1) * (2 : ℝ) ^ (ℓ - 2)) :=
          div_le_div_of_nonneg_right hm (by positivity)
      _ = ((2 : ℝ) ^ (ℓ - 2))⁻¹ := by field_simp
  linarith

/-- Parity-oscillating asymptotic reference sequence $\beta_n(\ell)$ for `exampleTwoWeightRaw`. -/
noncomputable def exampleTwoBeta (n ℓ : ℕ) : ℝ :=
  match n % 3 with
  | 0 => (1 / ((n / 3).factorial : ℝ)) * (3 : ℝ) ^ ((ℓ : ℝ) * ((n / 3 : ℕ) : ℝ))
  | 1 => (1 / (((n - 4) / 3).factorial : ℝ)) *
      ((1 / 2 : ℝ) * (4 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ) + (4 : ℝ) ^ ((ℓ : ℝ) - (-1 : ℝ) ^ ℓ)) *
      (3 : ℝ) ^ ((ℓ : ℝ) * (((n - 4) / 3 : ℕ) : ℝ))
  | _ => (1 / (((n - 2) / 3).factorial : ℝ)) *
      (2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ) * (3 : ℝ) ^ ((ℓ : ℝ) * (((n - 2) / 3 : ℕ) : ℝ))

theorem exampleTwoBeta_def (n ℓ : ℕ) : exampleTwoBeta n ℓ = match n % 3 with
    | 0 => (1 / ((n / 3).factorial : ℝ)) * (3 : ℝ) ^ ((ℓ : ℝ) * ((n / 3 : ℕ) : ℝ))
    | 1 => (1 / (((n - 4) / 3).factorial : ℝ)) *
        ((1 / 2 : ℝ) * (4 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ) + (4 : ℝ) ^ ((ℓ : ℝ) - (-1 : ℝ) ^ ℓ)) *
        (3 : ℝ) ^ ((ℓ : ℝ) * (((n - 4) / 3 : ℕ) : ℝ))
    | _ => (1 / (((n - 2) / 3).factorial : ℝ)) *
        (2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ) * (3 : ℝ) ^ ((ℓ : ℝ) * (((n - 2) / 3 : ℕ) : ℝ)) := rfl

@[simp, grind =]
theorem exampleTwoBeta_apply (n ℓ : ℕ) : exampleTwoBeta n ℓ = match n % 3 with
    | 0 => (1 / ((n / 3).factorial : ℝ)) * (3 : ℝ) ^ ((ℓ : ℝ) * ((n / 3 : ℕ) : ℝ))
    | 1 => (1 / (((n - 4) / 3).factorial : ℝ)) *
        ((1 / 2 : ℝ) * (4 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ) + (4 : ℝ) ^ ((ℓ : ℝ) - (-1 : ℝ) ^ ℓ)) *
        (3 : ℝ) ^ ((ℓ : ℝ) * (((n - 4) / 3 : ℕ) : ℝ))
    | _ => (1 / (((n - 2) / 3).factorial : ℝ)) *
        (2 : ℝ) ^ ((ℓ : ℝ) + (-1 : ℝ) ^ ℓ) * (3 : ℝ) ^ ((ℓ : ℝ) * (((n - 2) / 3 : ℕ) : ℝ)) := rfl

private lemma restrictedPartitionCount_empty_exampleTwoWeight_isEquivalent {n : ℕ} (hn : 1 < n) :
    (fun ℓ ↦ (restrictedPartitionCount ∅ exampleTwoWeight ℓ n : ℝ)) ~[atTop]
      (exampleTwoBeta n) := by
  obtain ⟨hg2, hg3, hg4⟩ := isEquivalent_exampleTwo_divs
  have hmod3 : n % 3 < 3 := Nat.mod_lt n (by decide); interval_cases hmod : n % 3
  · exact (restrictedPartitionCount_empty_mod_zero_of_div3
      isNormalizedWeightFamily_exampleTwoWeight hn hmod hg3 fun _ ↦ by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ _) (n / 3), ← Real.rpow_mul (by norm_num)]).congr_right
      (Eventually.of_forall fun _ ↦ by simp [hmod])
  · set q := (n - 4) / 3
    let F : ℕ → ℝ := fun ℓ ↦ (4 : ℝ) ^ (ℓ : ℝ) * (3 : ℝ) ^ ((ℓ : ℝ) * (q : ℝ))
    let c1 : ℕ → ℝ := fun ℓ ↦ (4 : ℝ) ^ (-((-1 : ℝ) ^ ℓ))
    let c2 : ℕ → ℝ := fun ℓ ↦ (4 : ℝ) ^ ((-1 : ℝ) ^ ℓ)
    have hmain := restrictedPartitionCount_empty_mod_one_of_divs
      isNormalizedWeightFamily_exampleTwoWeight (by omega) hmod F c1 c2 hg2 hg3 hg4
      (Eventually.of_forall fun _ ↦ by positivity) ⟨4, by norm_num, fun ℓ ↦ by
        dsimp only [c1, c2]; rw [abs_of_pos (by positivity), abs_of_pos (by positivity),
          neg_one_pow_real_eq_ite]; split_ifs <;> norm_num⟩
      (fun ℓ ↦ by
        dsimp only [c1, F]; rw [rpow_four_parity_sub, ← Real.rpow_natCast ((3 : ℝ) ^ (ℓ : ℝ)) q,
          ← Real.rpow_mul (by norm_num)]; ring)
      (fun ℓ ↦ by
        dsimp only [c2, F]; rw [rpow_two_parity_sq, ← Real.rpow_natCast ((3 : ℝ) ^ (ℓ : ℝ)) q,
          ← Real.rpow_mul (by norm_num)]; ring)
      (δ := 1 / 4) (by norm_num) (fun ℓ ↦ by
        rw [abs_of_nonneg (by positivity)]; dsimp only [c1, c2]
        rw [neg_one_pow_real_eq_ite]; split_ifs <;> norm_num)
    exact hmain.congr_right (Eventually.of_forall fun ℓ ↦ by
      simp only [exampleTwoBeta_apply, hmod]
      dsimp only [c1, c2, F, q]; rw [rpow_four_parity_add, rpow_four_parity_sub]; ring)
  · refine (restrictedPartitionCount_empty_mod_two_of_divs
      isNormalizedWeightFamily_exampleTwoWeight (by omega) hmod hg2 hg3 fun ℓ ↦ by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (ℓ : ℝ)) ((n - 2) / 3),
          ← Real.rpow_mul (by norm_num)]).congr_right
      (Eventually.of_forall fun _ ↦ by simp only [exampleTwoBeta_apply, hmod]; ring)

/-- Asymptotic expansion $p_{\emptyset, \ell}(n) \sim \beta_n(\ell)$ for `exampleTwoWeightRaw`
when $n > 1$. -/
theorem restrictedPartitionCount_empty_exampleTwoWeightRaw_isEquivalent {n : ℕ} (hn : 1 < n) :
    (fun ℓ ↦ (restrictedPartitionCount ∅ exampleTwoWeightRaw ℓ n : ℝ)) ~[atTop]
      (exampleTwoBeta n) := by
  refine (restrictedPartitionCount_empty_exampleTwoWeight_isEquivalent hn).congr_left ?_
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  rw [(exampleTwoWeight_stats_eq_raw ∅ hℓ n).2.1]

private lemma exampleTwoBeta_sq_sub_mul_factor {n : ℕ} (hn : 2 < n) (hmod : n % 3 = 2) (ℓ : ℕ) :
    let q := (n - 2) / 3
    let F := (4 : ℝ) ^ (ℓ : ℝ) * (3 : ℝ) ^ ((ℓ : ℝ) * ((2 * (n : ℝ) - 4) / 3))
    let a := (1 / (q.factorial : ℝ) ^ 2) * (4 : ℝ) ^ ((-1 : ℝ) ^ ℓ)
    let b := (1 / (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ))) *
      ((1 / 2 : ℝ) * (4 : ℝ) ^ ((-1 : ℝ) ^ ℓ) + (4 : ℝ) ^ (-((-1 : ℝ) ^ ℓ)))
    exampleTwoBeta n ℓ ^ 2 = a * F ∧
      exampleTwoBeta (n - 1) ℓ * exampleTwoBeta (n + 1) ℓ = b * F ∧
      a - b = (1 / ((((n + 1) / 3).factorial : ℝ) * (q.factorial : ℝ))) *
        (if Even ℓ then (7 * (n : ℝ) + 34) / 12 else (-31 * (n : ℝ) + 68) / 24) := by
  set q := (n - 2) / 3; have hq : 1 ≤ q := by omega
  have hmp : (n - 1) % 3 = 1 := by omega
  have hmn : (n + 1) % 3 = 0 := by omega
  have hqp : (n - 1 - 4) / 3 = q - 1 := by omega
  have hqn : (n + 1) / 3 = q + 1 := by omega
  have hn_eq : (n : ℝ) = 3 * (q : ℝ) + 2 := by exact_mod_cast (by omega : n = 3 * q + 2)
  have h3sq : ((3 : ℝ) ^ ((ℓ : ℝ) * (q : ℝ))) ^ 2 =
      (3 : ℝ) ^ ((ℓ : ℝ) * ((2 * (n : ℝ) - 4) / 3)) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
    congr 1; rw [hn_eq]; simp; ring
  have h3m : (3 : ℝ) ^ ((ℓ : ℝ) * ((q - 1 : ℕ) : ℝ)) *
      (3 : ℝ) ^ ((ℓ : ℝ) * ((q + 1 : ℕ) : ℝ)) =
      (3 : ℝ) ^ ((ℓ : ℝ) * ((2 * (n : ℝ) - 4) / 3)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1; rw [hn_eq, Nat.cast_sub hq, Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨hfac1, hfac2⟩ := factorial_mul_sub_one_add_one hq
  have hq0 : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hqm : ((q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - 1))
  have hq1 : ((q + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + 1))
  refine ⟨?_, ?_, ?_⟩
  · simp only [exampleTwoBeta_apply, hmod, mul_pow, rpow_two_parity_sq]
    change (1 / (q.factorial : ℝ)) ^ 2 * ((4 : ℝ) ^ ((-1 : ℝ) ^ ℓ) * (4 : ℝ) ^ (ℓ : ℝ)) *
        ((3 : ℝ) ^ ((ℓ : ℝ) * (q : ℝ))) ^ 2 = _
    rw [h3sq]; ring
  · simp only [exampleTwoBeta_apply, hmp, hmn, hqp, hqn, rpow_four_parity_add, rpow_four_parity_sub]
    calc _ = (1 / (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ)) *
          ((1 / 2 : ℝ) * (4 : ℝ) ^ ((-1 : ℝ) ^ ℓ) + (4 : ℝ) ^ (-((-1 : ℝ) ^ ℓ)))) *
          (4 : ℝ) ^ (ℓ : ℝ) * ((3 : ℝ) ^ ((ℓ : ℝ) * ((q - 1 : ℕ) : ℝ)) *
            (3 : ℝ) ^ ((ℓ : ℝ) * ((q + 1 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [h3m]; ring
  · rw [hqn, hfac2, hfac1, hn_eq, neg_one_pow_real_eq_ite]
    split_ifs <;> norm_num <;> field_simp <;> ring

/-- Exact algebraic identity for $\beta_n(\ell)^2 - \beta_{n - 1}(\ell)\, \beta_{n + 1}(\ell)$
when $n > 2$ and $n \equiv 2 \pmod 3$. -/
theorem exampleTwoBeta_discr_eq {n : ℕ} (hn : 2 < n) (hmod : n % 3 = 2) (ℓ : ℕ) :
    exampleTwoBeta n ℓ ^ 2 - exampleTwoBeta (n - 1) ℓ * exampleTwoBeta (n + 1) ℓ =
      (1 / ((((n + 1) / 3).factorial : ℝ) * (((n - 2) / 3).factorial : ℝ))) *
        ((((n : ℝ) + 4) / 6) * (4 : ℝ) ^ ((-1 : ℝ) ^ ℓ) -
          (((n : ℝ) - 2) / 3) * (4 : ℝ) ^ (-((-1 : ℝ) ^ ℓ))) *
        (4 : ℝ) ^ (ℓ : ℝ) * (3 : ℝ) ^ ((ℓ : ℝ) * ((2 * (n : ℝ) - 4) / 3)) := by
  obtain ⟨ha, hb, hdiff⟩ := exampleTwoBeta_sq_sub_mul_factor hn hmod ℓ
  rw [ha, hb, ← sub_mul, hdiff, neg_one_pow_real_eq_ite]; split_ifs <;> norm_num <;> ring

/-- Asymptotic formula for $\Delta_{\emptyset, \ell}(n)$ under `exampleTwoWeightRaw` when $n > 2$
and $n \equiv 2 \pmod 3$, exhibiting opposite signs on even and odd $\ell$. -/
theorem restrictedDiscr_empty_exampleTwoWeightRaw_isEquivalent_mod_two {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 = 2) :
    (fun ℓ ↦ (restrictedDiscr ∅ exampleTwoWeightRaw ℓ n : ℝ)) ~[atTop]
      (fun ℓ ↦ (1 / ((((n + 1) / 3).factorial : ℝ) * (((n - 2) / 3).factorial : ℝ))) *
        (4 : ℝ) ^ (ℓ : ℝ) * (3 : ℝ) ^ ((ℓ : ℝ) * ((2 * (n : ℝ) - 4) / 3)) *
        (if Even ℓ then (7 * (n : ℝ) + 34) / 12 else (-31 * (n : ℝ) + 68) / 24)) := by
  set q := (n - 2) / 3
  let F : ℕ → ℝ := fun ℓ ↦ (4 : ℝ) ^ (ℓ : ℝ) * (3 : ℝ) ^ ((ℓ : ℝ) * ((2 * (n : ℝ) - 4) / 3))
  let a : ℕ → ℝ := fun ℓ ↦ (1 / (q.factorial : ℝ) ^ 2) * (4 : ℝ) ^ ((-1 : ℝ) ^ ℓ)
  let b : ℕ → ℝ := fun ℓ ↦ (1 / (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ))) *
    ((1 / 2 : ℝ) * (4 : ℝ) ^ ((-1 : ℝ) ^ ℓ) + (4 : ℝ) ^ (-((-1 : ℝ) ^ ℓ)))
  have hdiff : ∀ ℓ, a ℓ - b ℓ = (1 / ((((n + 1) / 3).factorial : ℝ) * (q.factorial : ℝ))) *
      (if Even ℓ then (7 * (n : ℝ) + 34) / 12 else (-31 * (n : ℝ) + 68) / 24) :=
    fun ℓ ↦ (exampleTwoBeta_sq_sub_mul_factor hn hmod ℓ).2.2
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
  let δ : ℝ := (1 / ((((n + 1) / 3).factorial : ℝ) * (q.factorial : ℝ))) * (29 / 8 : ℝ)
  have hbd : ∀ᶠ ℓ in atTop, δ ≤ |a ℓ - b ℓ| := Eventually.of_forall fun ℓ ↦ by
    rw [hdiff ℓ, abs_mul, abs_of_pos (by positivity :
      0 < 1 / ((((n + 1) / 3).factorial : ℝ) * (q.factorial : ℝ)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs <;> [rw [abs_of_pos (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
  refine (isEquivalent_discr_of_beta (by omega)
    (restrictedPartitionCount_empty_exampleTwoWeightRaw_isEquivalent (by omega : 1 < n))
    (restrictedPartitionCount_empty_exampleTwoWeightRaw_isEquivalent (by omega : 1 < n - 1))
    (restrictedPartitionCount_empty_exampleTwoWeightRaw_isEquivalent (by omega : 1 < n + 1))
    (F := F) (a := a) (b := b) (Eventually.of_forall fun _ ↦ by positivity)
    ⟨4 / (q.factorial : ℝ) ^ 2, by positivity, Eventually.of_forall fun ℓ ↦ by
      simp only [a]; rw [abs_of_pos (by positivity), neg_one_pow_real_eq_ite,
        show (4 : ℝ) / (q.factorial : ℝ) ^ 2 = (1 / (q.factorial : ℝ) ^ 2) * 4 by ring]
      exact mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (by positivity)⟩
    ⟨6 / (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ)), by positivity,
      Eventually.of_forall fun ℓ ↦ by
        simp only [b]; rw [abs_of_pos (by positivity), neg_one_pow_real_eq_ite,
          show (6 : ℝ) / (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ)) =
            (1 / (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ))) * 6 by ring]
        exact mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (by positivity)⟩
    (Eventually.of_forall fun ℓ ↦ (exampleTwoBeta_sq_sub_mul_factor hn hmod ℓ).1)
    (Eventually.of_forall fun ℓ ↦ (exampleTwoBeta_sq_sub_mul_factor hn hmod ℓ).2.1)
    (by positivity) hbd).congr_right
    (Eventually.of_forall fun ℓ ↦ by dsimp only; rw [hdiff ℓ]; dsimp only [F, q]; ring)

/-- On even $\ell \gg 1$, `exampleTwoWeightRaw` is strictly log-concave at $n > 2$,
$n \equiv 2 \pmod 3$. -/
theorem eventually_even_restrictedDiscr_pos_empty_exampleTwoWeightRaw {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 = 2) : ∀ᶠ ℓ in atTop, Even ℓ → 0 < restrictedDiscr ∅ exampleTwoWeightRaw ℓ n := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
  exact (eventually_sign_of_isEquivalent_int
    (restrictedDiscr_empty_exampleTwoWeightRaw_isEquivalent_mod_two hn hmod)).1.mono
    fun _ h hE ↦ h (by rw [ite_eq_left hE]; positivity)

/-- On odd $\ell \gg 1$, `exampleTwoWeightRaw` is strictly log-convex at $n > 2$,
$n \equiv 2 \pmod 3$. -/
theorem eventually_odd_restrictedDiscr_neg_empty_exampleTwoWeightRaw {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 = 2) : ∀ᶠ ℓ in atTop, Odd ℓ → restrictedDiscr ∅ exampleTwoWeightRaw ℓ n < 0 := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
  exact (eventually_sign_of_isEquivalent_int
    (restrictedDiscr_empty_exampleTwoWeightRaw_isEquivalent_mod_two hn hmod)).2.mono
    fun _ h hO ↦ h (by
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hO)]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith))

/-- Normalized `exampleTwoWeight` oscillates infinitely often between strict log-concavity and
strict log-convexity at every $n > 2$ with $n \equiv 2 \pmod 3$. -/
theorem frequently_isStrictLogConcaveAt_and_isStrictLogConvexAt_empty_exampleTwoWeight {n : ℕ}
    (hn : 2 < n) (hmod : n % 3 = 2) :
    (∃ᶠ ℓ in atTop, IsStrictLogConcaveAt (restrictedPartitionCount ∅ exampleTwoWeight ℓ) n) ∧
      (∃ᶠ ℓ in atTop, IsStrictLogConvexAt (restrictedPartitionCount ∅ exampleTwoWeight ℓ) n) := by
  have hE : ∀ᶠ ℓ in atTop, Even ℓ →
      IsStrictLogConcaveAt (restrictedPartitionCount ∅ exampleTwoWeight ℓ) n := by
    filter_upwards [eventually_ge_atTop 2,
      eventually_even_restrictedDiscr_pos_empty_exampleTwoWeightRaw hn hmod] with ℓ hℓ hpos hEv
    rw [← restrictedDiscr_pos_iff, (exampleTwoWeight_stats_eq_raw ∅ hℓ n).2.2]; exact hpos hEv
  have hO : ∀ᶠ ℓ in atTop, Odd ℓ →
      IsStrictLogConvexAt (restrictedPartitionCount ∅ exampleTwoWeight ℓ) n := by
    filter_upwards [eventually_ge_atTop 2,
      eventually_odd_restrictedDiscr_neg_empty_exampleTwoWeightRaw hn hmod] with ℓ hℓ hneg hOd
    rw [← restrictedDiscr_neg_iff, (exampleTwoWeight_stats_eq_raw ∅ hℓ n).2.2]; exact hneg hOd
  refine ⟨frequently_atTop.mpr fun N ↦ ?_, frequently_atTop.mpr fun N ↦ ?_⟩
  · obtain ⟨M, hM⟩ := eventually_atTop.mp hE
    exact ⟨2 * max N M, by omega, hM (2 * max N M) (by omega) ⟨max N M, by omega⟩⟩
  · obtain ⟨M, hM⟩ := eventually_atTop.mp hO
    exact ⟨2 * max N M + 1, by omega, hM (2 * max N M + 1) (by omega) ⟨max N M, by ring⟩⟩

/-! ### 4. Support $S = \{1, 3\}$ (`oneThreeCompl`), exact generating series, and Remark -/

/-- Canonical exception set $E = \mathbb{N} \setminus \{1, 3\}$ with support $S = \{1, 3\}$. -/
def oneThreeCompl : Set ℕ := ({1, 3} : Set ℕ)ᶜ

theorem oneThreeCompl_def : oneThreeCompl = ({1, 3} : Set ℕ)ᶜ := rfl

@[simp, grind =]
theorem mem_oneThreeCompl_iff {m : ℕ} : m ∈ oneThreeCompl ↔ m ≠ 1 ∧ m ≠ 3 := by simp [oneThreeCompl]

@[simp]
theorem partSupport_oneThreeCompl : partSupport oneThreeCompl = {1, 3} := by
  ext m; simp only [mem_partSupport_iff, mem_oneThreeCompl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; omega

/-- Exact generating series identity over any commutative ring $R$ for $S = \{1, 3\}$ when
$f_\ell(1) = 1$:
$\sum_{n = 0}^\infty p_{E, \ell}(n)\, X^n = (1 - X)^{-1} (1 - X^3)^{-f_\ell(3)}$. -/
theorem restrictedGeneratingSeries_eq_inv_mul_inv_pow_of_partSupport_eq_one_three
    (R : Type*) [CommRing R] {E : Set ℕ} (hS : partSupport E = {1, 3}) (f : ℕ → ℕ → ℕ)
    (ℓ : ℕ) (hf1 : f ℓ 1 = 1) :
    restrictedGeneratingSeries R E f ℓ =
      (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) *
        (((PowerSeries.oneSubXPowUnit R 3 (by decide))⁻¹ ^ f ℓ 3 : R⟦X⟧ˣ) : R⟦X⟧) := by
  have hpart : ∀ m, 1 ≤ m → (partSupport E).indicator (f ℓ) m =
      (if m = 1 then 1 else 0) + (if m = 3 then f ℓ 3 else 0) := fun m hm ↦ by
    have hm_iff : m ∈ partSupport E ↔ m = 1 ∨ m = 3 := by rw [hS]; simp
    by_cases h1 : m = 1
    · subst h1; simp [Set.indicator_of_mem (hm_iff.mpr (Or.inl rfl)), hf1]
    by_cases h3 : m = 3
    · subst h3; simp [Set.indicator_of_mem (hm_iff.mpr (Or.inr rfl)), h1]
    · simp [Set.indicator_of_notMem (fun hmE ↦ (hm_iff.mp hmE).elim h1 h3), h1, h3]
  ext n
  rw [restrictedGeneratingSeries_def,
    PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod _ (Nat.le_max_left n 3)]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr (by omega) : 0 ∈ Finset.range (max n 3)),
    ← Finset.mul_prod_erase _ _
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩ : 2 ∈ _)]
  have hrest : (∏ m ∈ ((Finset.range (max n 3)).erase 0).erase 2,
      (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
        ((partSupport E).indicator (f ℓ) (m + 1)) : R⟦X⟧ˣ) : R⟦X⟧)) = 1 :=
    Finset.prod_eq_one fun m hm ↦ by
      have hm2 : m ≠ 2 := (Finset.mem_erase.mp hm).1
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      rw [hpart (m + 1) (Nat.succ_pos m), ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero, pow_zero, Units.val_one]
  rw [hrest, mul_one, show (partSupport E).indicator (f ℓ) (0 + 1) = 1 by rw [hpart 1 le_rfl]; simp,
    show (partSupport E).indicator (f ℓ) (2 + 1) = f ℓ 3 by rw [hpart 3 (by decide)]; simp, pow_one]

/-- Second form of the $S = \{1, 3\}$ generating series identity:
$\sum_{n = 0}^\infty p_{E, \ell}(n)\, X^n = (1 + X + X^2) \sum_{m = 0}^\infty
  \binom{m + f_\ell(3)}{m} X^{3m}$. -/
theorem restrictedGeneratingSeries_eq_one_add_X_add_X_sq_mul_of_partSupport_eq_one_three
    (R : Type*) [CommRing R] {E : Set ℕ} (hS : partSupport E = {1, 3}) (f : ℕ → ℕ → ℕ)
    (ℓ : ℕ) (hf1 : f ℓ 1 = 1) :
    restrictedGeneratingSeries R E f ℓ =
      (1 + PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.mk fun k ↦
        if 3 ∣ k then ((Nat.choose (k / 3 + f ℓ 3) (k / 3) : ℕ) : R) else 0 := by
  let u1 := PowerSeries.oneSubXPowUnit R 1 one_ne_zero
  let u3 := PowerSeries.oneSubXPowUnit R 3 (by decide)
  have h1 : ((u1 : R⟦X⟧)) = 1 - PowerSeries.X := by
    simp [u1, PowerSeries.val_oneSubXPowUnit]
  have h3 : ((u3 : R⟦X⟧)) = 1 - PowerSeries.X ^ 3 :=
    PowerSeries.val_oneSubXPowUnit 3 (by decide)
  have hinv1 : ((u1⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      (1 + PowerSeries.X + PowerSeries.X ^ 2) * ((u3⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    have hmul : ((u1⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * (1 - PowerSeries.X) = 1 := by
      rw [← h1, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc ((u1⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
        = ((u1⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ((1 - PowerSeries.X ^ 3 : R⟦X⟧) *
            ((u3⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
          rw [← h3, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = (((u1⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * (1 - PowerSeries.X)) *
            (1 + PowerSeries.X + PowerSeries.X ^ 2) * ((u3⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by ring
      _ = _ := by rw [hmul, one_mul]
  have hinv3 : ((u3⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      PowerSeries.expand 3 (by decide) (PowerSeries.mk 1 : R⟦X⟧) :=
    PowerSeries.val_inv_oneSubXPowUnit 3 (by decide)
  have hexp : ((u3⁻¹ ^ (f ℓ 3 + 1) : R⟦X⟧ˣ) : R⟦X⟧) = PowerSeries.mk fun k ↦
      if 3 ∣ k then ((Nat.choose (k / 3 + f ℓ 3) (k / 3) : ℕ) : R) else 0 := by
    rw [Units.val_pow_eq_pow_val, hinv3, ← map_pow, PowerSeries.mk_one_pow_eq_mk_choose_add]
    ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand]
    split_ifs with hd
    · rw [PowerSeries.coeff_mk, add_comm (f ℓ 3), Nat.choose_symm_add]
    · rfl
  rw [restrictedGeneratingSeries_eq_inv_mul_inv_pow_of_partSupport_eq_one_three R hS f ℓ hf1]
  change ((u1⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ((u3⁻¹ ^ f ℓ 3 : R⟦X⟧ˣ) : R⟦X⟧) = _
  rw [hinv1, mul_assoc, ← Units.val_mul, ← pow_succ', hexp]

/-- Exact binomial closed form for $p_{E, \ell}(n)$ when $S = \{1, 3\}$ and $f_\ell(1) = 1$:
$p_{E, \ell}(n) = \binom{\lfloor n / 3 \rfloor + f_\ell(3)}{\lfloor n / 3 \rfloor}$. -/
theorem restrictedPartitionCount_eq_choose_of_partSupport_eq_one_three
    {E : Set ℕ} (hS : partSupport E = {1, 3}) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) (hf1 : f ℓ 1 = 1)
    (n : ℕ) : restrictedPartitionCount E f ℓ n = Nat.choose (n / 3 + f ℓ 3) (n / 3) := by
  refine Nat.cast_injective (R := ℤ) ?_
  have hgen := congrArg (PowerSeries.coeff n)
    (restrictedGeneratingSeries_eq_one_add_X_add_X_sq_mul_of_partSupport_eq_one_three ℤ hS f ℓ hf1)
  rw [coeff_restrictedGeneratingSeries] at hgen
  set P : ℤ⟦X⟧ := PowerSeries.mk fun k ↦
    if 3 ∣ k then ((Nat.choose (k / 3 + f ℓ 3) (k / 3) : ℕ) : ℤ) else 0
  have hP : ∀ k, PowerSeries.coeff k P =
      if 3 ∣ k then ((Nat.choose (k / 3 + f ℓ 3) (k / 3) : ℕ) : ℤ) else 0 := fun k ↦
    PowerSeries.coeff_mk k _
  have hc1 : PowerSeries.coeff n (PowerSeries.X * P) =
      if n = 0 then 0 else PowerSeries.coeff (n - 1) P := by
    cases n with | zero => simp | succ m => rw [PowerSeries.coeff_succ_X_mul]; rfl
  have hc2 : PowerSeries.coeff n (PowerSeries.X ^ 2 * P) =
      if n < 2 then 0 else PowerSeries.coeff (n - 2) P := by
    rcases lt_or_ge n 2 with hn2 | hn2
    · rw [ite_eq_left hn2, PowerSeries.coeff_X_pow_mul']; simp [show ¬ 2 ≤ n by omega]
    · rw [ite_eq_right (by omega : ¬ n < 2), PowerSeries.coeff_X_pow_mul']; simp [hn2]
  rw [show (1 + PowerSeries.X + PowerSeries.X ^ 2) * P =
      P + PowerSeries.X * P + PowerSeries.X ^ 2 * P by ring, map_add, map_add, hc1, hc2,
    hP n, hP (n - 1), hP (n - 2)] at hgen
  rw [hgen]; have hmod3 : n % 3 < 3 := Nat.mod_lt n (by decide); interval_cases hmod : n % 3
  · rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    rw [ite_eq_left (Nat.dvd_of_mod_eq_zero hmod), ite_eq_right (by omega : n ≠ 0),
      ite_eq_right (by omega : ¬ 3 ∣ n - 1), ite_eq_right (by omega : ¬ n < 2),
      ite_eq_right (by omega : ¬ 3 ∣ n - 2), add_zero, add_zero]
  · rcases eq_or_ne n 1 with rfl | hne; · simp
    rw [ite_eq_right (by omega : ¬ 3 ∣ n), ite_eq_right (by omega : n ≠ 0),
      ite_eq_left (by omega : 3 ∣ n - 1), ite_eq_right (by omega : ¬ n < 2),
      ite_eq_right (by omega : ¬ 3 ∣ n - 2), show (n - 1) / 3 = n / 3 by omega, zero_add, add_zero]
  · rcases eq_or_ne n 2 with rfl | hne; · simp
    rw [ite_eq_right (by omega : ¬ 3 ∣ n), ite_eq_right (by omega : n ≠ 0),
      ite_eq_right (by omega : ¬ 3 ∣ n - 1), ite_eq_right (by omega : ¬ n < 2),
      ite_eq_left (by omega : 3 ∣ n - 2), show (n - 2) / 3 = n / 3 by omega, zero_add, zero_add]

/-- Equal-value block property for $S = \{1, 3\}$:
$p_{E, \ell}(3m) = p_{E, \ell}(3m + 1) = p_{E, \ell}(3m + 2) = \binom{m + f_\ell(3)}{m}$. -/
theorem restrictedPartitionCount_mod_three_eq_of_partSupport_eq_one_three
    {E : Set ℕ} (hS : partSupport E = {1, 3}) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) (hf1 : f ℓ 1 = 1) (m : ℕ) :
    restrictedPartitionCount E f ℓ (3 * m) = Nat.choose (m + f ℓ 3) m ∧
      restrictedPartitionCount E f ℓ (3 * m + 1) = Nat.choose (m + f ℓ 3) m ∧
      restrictedPartitionCount E f ℓ (3 * m + 2) = Nat.choose (m + f ℓ 3) m :=
  ⟨by rw [restrictedPartitionCount_eq_choose_of_partSupport_eq_one_three hS f ℓ hf1,
      Nat.mul_div_right _ (by decide)],
    by rw [restrictedPartitionCount_eq_choose_of_partSupport_eq_one_three hS f ℓ hf1,
      show (3 * m + 1) / 3 = m by omega],
    by rw [restrictedPartitionCount_eq_choose_of_partSupport_eq_one_three hS f ℓ hf1,
      show (3 * m + 2) / 3 = m by omega]⟩

/-- For $S = \{1, 3\}$ and $f_\ell(1) = 1$, $\Delta_{E, \ell}(n) = 0$ for $n \equiv 1 \pmod 3$. -/
theorem restrictedDiscr_eq_zero_of_partSupport_eq_one_three_mod_one
    {E : Set ℕ} (hS : partSupport E = {1, 3}) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) (hf1 : f ℓ 1 = 1)
    {n : ℕ} (hmod : n % 3 = 1) : restrictedDiscr E f ℓ n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
  have h3 := restrictedPartitionCount_mod_three_eq_of_partSupport_eq_one_three hS f ℓ hf1 m
  rw [restrictedDiscr_of_one_le _ _ _ (by omega), show 3 * m + 1 - 1 = 3 * m by omega,
    show 3 * m + 1 + 1 = 3 * m + 2 by omega, h3.1, h3.2.1, h3.2.2]; ring

/-- Boundary witness for the Section 5 remarks when $S = \{1, 3\}$ and $n \ge 4$,
$n \equiv 1 \pmod 3$: $Q_E(n) = 1$, $M_E(n) = M_E(n - 1)$,
$A_E(n)^2 / (A_E(n - 1) A_E(n + 1)) = 2 > 1$, yet $\Delta_{E, \ell}(n) = 0$ identically. -/
theorem exampleThreePartOne_sectionFive_remark {E : Set ℕ} (hS : partSupport E = {1, 3})
    {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ} (hf : IsNormalizedWeightFamily f Φ Ψ)
    {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    quotientQ E n = 1 ∧ maxSupportProduct E n = maxSupportProduct E (n - 1) ∧
      maxSupportCoeff E n ^ 2 / (maxSupportCoeff E (n - 1) * maxSupportCoeff E (n + 1)) = 2 ∧
      ∀ ℓ, 1 ≤ ℓ → restrictedDiscr E f ℓ n = 0 := by
  have hm : ∀ k, 1 ≤ k → k ≠ 1 → k ≠ 3 → k ∈ E := fun k hk1 h1 h3 ↦ by
    by_contra hkn; have : k ∈ partSupport E := ⟨hk1, hkn⟩; rw [hS] at this; simp at this
    exact this.elim h1 h3
  have h1 : 1 ∉ E := fun h ↦ ((hS ▸ (by simp : (1 : ℕ) ∈ ({1, 3} : Set ℕ))) : 1 ∈ partSupport E).2 h
  have h3 : 3 ∉ E := fun h ↦ ((hS ▸ (by simp : (3 : ℕ) ∈ ({1, 3} : Set ℕ))) : 3 ∈ partSupport E).2 h
  have hM : ∀ k, maxSupportProduct E k = 3 ^ (k / 3) :=
    maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3
      (hm 2 (by decide) (by decide) (by decide)) (hm 4 (by decide) (by decide) (by decide))
      (hm 5 (by decide) (by decide) (by decide))
  set m := n / 3
  have hQ : quotientQ E n = 1 := by
    rw [quotientQ_def, hM, hM, hM, show (n - 1) / 3 = m by omega, show (n + 1) / 3 = m by omega]
    have hp : ((3 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    rw [sq, div_self (mul_ne_zero hp hp)]
  have hun : ∀ k r, r < 3 → k = 3 * m + r →
      IsUniqueMaximizingPartition E k (List.replicate m 3 ++ List.replicate r 1) := fun k r hr hk ↦
    ⟨mem_supportCompositions_iff.mpr ⟨by simp; omega, fun x hx ↦ by
        rcases List.mem_append.mp hx with h3x | h1x
        · rw [List.eq_of_mem_replicate h3x]; exact ⟨by decide, h3⟩
        · rw [List.eq_of_mem_replicate h1x]; exact ⟨le_rfl, h1⟩⟩,
      by rw [hM, show k / 3 = m by omega]; simp,
      fun K hK hp ↦ by
        have hc := (prod_eq_maxSupportProduct_iff_perm_of_mem_two_four_five h1 h3
          (hm 2 (by decide) (by decide) (by decide)) (hm 4 (by decide) (by decide) (by decide))
          (hm 5 (by decide) (by decide) (by decide)) hK).mp hp
        simpa [show k / 3 = m by omega, show k % 3 = r by omega] using hc⟩
  have hun_p : IsUniqueMaximizingPartition E (n - 1) (List.replicate m 3) := by
    simpa using hun (n - 1) 0 (by decide) (by omega)
  have hAp : maxSupportCoeff E (n - 1) = 1 / (m.factorial : ℝ) := maxSupportCoeff_replicate hun_p
  have hAn : maxSupportCoeff E n = 1 / (m.factorial : ℝ) := by
    simpa using
      maxSupportCoeff_replicate_append_replicate (by decide) (hun n 1 (by decide) (by omega))
  have hAx : maxSupportCoeff E (n + 1) = 1 / (2 * (m.factorial : ℝ)) := by
    rw [maxSupportCoeff_replicate_append_replicate (by decide)
      (hun (n + 1) 2 (by decide) (by omega))]; norm_num [Nat.factorial_two]; ring
  refine ⟨hQ, by rw [hM, hM, show (n - 1) / 3 = m by omega], ?_, fun ℓ hℓ ↦
    restrictedDiscr_eq_zero_of_partSupport_eq_one_three_mod_one hS f ℓ
      (hf.apply_one_eq_one hℓ) hmod⟩
  rw [hAp, hAn, hAx]
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

end Papers.arxiv_2509_11246
