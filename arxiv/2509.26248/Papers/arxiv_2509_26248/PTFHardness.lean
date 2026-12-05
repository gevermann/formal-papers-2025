module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.BiasedFourier
public import Papers.arxiv_2509_26248.InfluencePreservation
public import Papers.arxiv_2509_26248.PTFNoiseSensitivity
public import Papers.arxiv_2509_26248.RandomCondition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Degree Concentration and Conditional NP-Hardness for PTF Minions

This module proves §4.2 and Theorem 1.21 of `arXiv:2509.26248` from the Harsha–Klivans–Meka (2009)
noise sensitivity bound (`PTFNoiseSensitivity.lean`), the 2-to-1 influence preservation theorem
(`InfluencePreservation.lean`), and the random 2-to-1 hardness reduction (`RandomCondition.lean`).

## Main results

* `theorem_ptf_noiseSensitivity_le`: **Theorem 4.12** (HKM09 Theorem 1.3, `s.influence.tex:365`).
* `proposition_ptf_low_degree_concentrated`: **Proposition 4.13** (`s.influence.tex:374`).
* `proposition_ptf_minion_randomTwoToOne`: **Proposition 4.14** (`s.influence.tex:403`).
* `theorem_ptf_largeInfluence_npHard`: **Theorem 1.21** (`s.introduction.tex:283`).
-/

public section

namespace Papers.arxiv_2509_26248

open Cslib.BitString Cslib.Complexity Finset
open scoped BigOperators

/-- **Theorem 4.12** (Theorem 1.3 in Harsha–Klivans–Meka 2009, `s.influence.tex:365-370`):
for every `k ≥ 1`, there exists `C > 0` such that for every `n : ℕ`, every degree-`≤ k` polynomial
threshold function `f : (Fin n → Bool) → Bool`, and every `δ ∈ [0, 1]`,
`NS_{δ, 1/2}[f] ≤ C * ((1 - δ) / 2) ^ (1 / (4 * k + 6))`. -/
theorem theorem_ptf_noiseSensitivity_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      IsPTFDeg k f → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
        biasedNoiseSensitivity δ (1 / 2) f ≤
          C * ((1 / 2 : ℝ) - (1 / 2 : ℝ) * δ) ^ (1 / (4 * (k : ℝ) + 6)) := by
  obtain ⟨C, hC_pos, hns⟩ := ptf_noiseSensitivity_le hk
  refine ⟨C, hC_pos, fun n f hf δ hδ0 hδ1 ↦ ?_⟩
  rw [biasedNoiseSensitivity_one_half, show (1 / 2 : ℝ) - (1 / 2 : ℝ) * δ = (1 - δ) / 2 by ring]
  exact hns f (isPTFDeg_iff_cslib_isPTF.1 hf) (by linarith) (by linarith)

/-- **Proposition 4.13** (`proposition:noise:ptfs_are_low_degree_concentrated`,
`s.influence.tex:374-395`): for every `k ≥ 1` and `γ > 0`, there exists `d : ℕ` such that every
degree-`≤ k` polynomial threshold function `f : (Fin n → Bool) → Bool` satisfies
`‖f^{> d}‖₂² ≤ γ` under the unbiased distribution `p = 1/2`. -/
theorem proposition_ptf_low_degree_concentrated {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    ∃ d : ℕ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      IsPTFDeg k f →
        biasedNormSq (1 / 2) (highDegTrunc (1 / 2) d (fun x ↦ bitVal ℝ (f x))) ≤ γ := by
  obtain ⟨C, hC_pos, hns⟩ := theorem_ptf_noiseSensitivity_le hk
  -- Choose `δ ∈ (0, 1)` close enough to `1` so that `C * ((1 - δ) / 2) ^ (1/(4k+6)) ≤ γ / 2`.
  let e : ℝ := 1 / (4 * (k : ℝ) + 6)
  have he_pos : 0 < e := by dsimp only [e]; positivity
  let t : ℝ := min (1 / 4) ((γ / (2 * C)) ^ (4 * (k : ℝ) + 6))
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have ht_lt_half : t < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let δ : ℝ := 1 - 2 * t
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  have hns_le : C * ((1 / 2 : ℝ) - (1 / 2 : ℝ) * δ) ^ e ≤ γ / 2 := by
    have hval : (1 / 2 : ℝ) - (1 / 2 : ℝ) * δ = t := by dsimp only [δ]; ring
    rw [hval]
    have ht_le : t ≤ (γ / (2 * C)) ^ (4 * (k : ℝ) + 6) := min_le_right _ _
    have hpow : t ^ e ≤ γ / (2 * C) := by
      calc t ^ e ≤ ((γ / (2 * C)) ^ (4 * (k : ℝ) + 6)) ^ e :=
            Real.rpow_le_rpow ht_pos.le ht_le he_pos.le
        _ = (γ / (2 * C)) ^ ((4 * (k : ℝ) + 6) * e) := (Real.rpow_mul (by positivity) _ _).symm
        _ = γ / (2 * C) := by
            have hne : (4 * (k : ℝ) + 6) ≠ 0 := by positivity
            rw [show (4 * (k : ℝ) + 6) * e = 1 by dsimp only [e]; field_simp [hne], Real.rpow_one]
    have := mul_le_mul_of_nonneg_left hpow hC_pos.le
    have hcancel : C * (γ / (2 * C)) = γ / 2 := by field_simp [hC_pos.ne']
    linarith
  -- Choose `d ≥ 1` so that `δ ^ d ≤ 1 / 2`, i.e., `1 - δ ^ d ≥ 1 / 2`.
  have hlim : Filter.Tendsto (fun d : ℕ ↦ δ ^ d) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1
  obtain ⟨d₀, hd₀⟩ := (Metric.tendsto_atTop.1 hlim (1 / 2) (by norm_num))
  let d : ℕ := max d₀ 1
  have hδd_le : δ ^ d ≤ 1 / 2 := by
    have h := hd₀ d (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hδ0.le d)] at h
    linarith
  refine ⟨d, fun n f hf ↦ ?_⟩
  let g : (Fin n → Bool) → ℝ := fun x ↦ bitVal ℝ (f x)
  have hns_f : biasedNoiseSensitivity δ (1 / 2) f ≤ γ / 2 :=
    (hns n f hf hδ0.le hδ1.le).trans hns_le
  -- Show `‖g‖² - ⟨g, T_{δ, 1/2}[g]⟩ ≤ NS_{δ, 1/2}[f]`.
  have hdiff_le : biasedInner (1 / 2) g g - biasedInner (1 / 2) g (biasedNoiseOp δ (1 / 2) g) ≤
      biasedNoiseSensitivity δ (1 / 2) f := by
    rw [biasedInner_eq, biasedInner_eq, biasedNoiseSensitivity_eq]
    simp_rw [biasedNoiseOp_apply]
    unfold bernoulliAverage
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← mul_sub]
    have hbw_nn : 0 ≤ bernoulliWeight (1 / 2) x :=
      Finset.prod_nonneg fun i _ ↦ by cases x i <;> norm_num
    refine mul_le_mul_of_nonneg_left ?_ hbw_nn
    have hsum_wt : ∑ y : Fin n → Bool, biasedNoiseWeight δ (1 / 2) x y = 1 :=
      sum_biasedNoiseWeight δ (1 / 2) x
    have hwt_nn : ∀ y, 0 ≤ biasedNoiseWeight δ (1 / 2) x y := fun y ↦
      biasedNoiseWeight_nonneg hδ0.le hδ1.le (by norm_num) (by norm_num) x y
    have hlhs : g x * g x - g x * ∑ y, biasedNoiseWeight δ (1 / 2) x y * g y =
        ∑ y, biasedNoiseWeight δ (1 / 2) x y * (g x * (g x - g y)) := by
      have h1 : g x * g x = ∑ y, biasedNoiseWeight δ (1 / 2) x y * (g x * g x) := by
        rw [← Finset.sum_mul, hsum_wt, one_mul]
      rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hlhs]
    refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hwt_nn y)
    dsimp only [g]
    cases hfx : f x <;> cases hfy : f y <;> simp [bitVal]
  -- Expand `‖g‖² - ⟨g, T_{δ, 1/2}[g]⟩ = ∑_S (1 - δ^|S|) ĝ(S)²` via Parseval + Prop 4.10.
  have hparseval : biasedInner (1 / 2) g g - biasedInner (1 / 2) g (biasedNoiseOp δ (1 / 2) g) =
      ∑ S : Finset (Fin n), (1 - δ ^ S.card) * biasedFourierCoeff (1 / 2) g S ^ 2 := by
    rw [biasedInner_eq_sum_biasedFourierCoeff (by norm_num) (by norm_num) g g,
      biasedInner_eq_sum_biasedFourierCoeff (by norm_num) (by norm_num) g
        (biasedNoiseOp δ (1 / 2) g),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [biasedFourierCoeff_biasedNoiseOp (by norm_num) (by norm_num) δ g S]; ring
  have htail_mul : (1 / 2 : ℝ) * biasedNormSq (1 / 2) (highDegTrunc (1 / 2) d g) ≤
      ∑ S : Finset (Fin n), (1 - δ ^ S.card) * biasedFourierCoeff (1 / 2) g S ^ 2 := by
    rw [biasedNormSq_highDegTrunc (by norm_num) (by norm_num), Finset.mul_sum]
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ d < S.card),
            (1 / 2 : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ d < S.card),
            (1 - δ ^ S.card) * biasedFourierCoeff (1 / 2) g S ^ 2 := by
          refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hSd : d ≤ S.card := (Finset.mem_filter.1 hS).2.le
          have hpow : δ ^ S.card ≤ δ ^ d := pow_le_pow_of_le_one hδ0.le hδ1.le hSd
          linarith
      _ ≤ ∑ S : Finset (Fin n), (1 - δ ^ S.card) * biasedFourierCoeff (1 / 2) g S ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ ↦ ?_
          have hpow : δ ^ S.card ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
          exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- **Proposition 4.14** (`s.influence.tex:403-441`): if `k ≥ 1` and `M` is a Boolean minion whose
operations are degree-`≤ k` polynomial threshold functions, and there exists `δ > 0` such that every
operation `f ∈ M` has a coordinate of unbiased influence `≥ δ`, then `M` satisfies the random
2-to-1 condition (`Condition 1.13`). -/
theorem proposition_ptf_minion_randomTwoToOne {k : ℕ} (hk : 1 ≤ k) (M : Minion Bool Bool)
    (hPTF : ∀ n f, f ∈ M.ops n → IsPTFDeg k f)
    {δ : ℝ} (hδ : 0 < δ)
    (hinf : ∀ (n : ℕ) (_hn : 0 < n) (f : (Fin n → Bool) → Bool), f ∈ M.ops n →
      ∃ i : Fin n, δ ≤ biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (f x)) i) :
    RandomTwoToOneCondition M := by
  classical
  obtain ⟨γ, τ₀, n₀, hγ_pos, hτ₀_pos, hn₀_pos, hpres⟩ :=
    influence_preservation_twoToOne (lam := 1 / 3) (by norm_num) (by norm_num) hδ
  let τ : ℝ := min τ₀ δ
  have hτ_pos : 0 < τ := lt_min hτ₀_pos hδ
  have hτ_le_δ : τ ≤ δ := min_le_right _ _
  have hτ_le_τ₀ : τ ≤ τ₀ := min_le_left _ _
  obtain ⟨d₁, hd₁⟩ := proposition_ptf_low_degree_concentrated hk (show 0 < γ / 3 by positivity)
  obtain ⟨d₂, hd₂⟩ := proposition_ptf_low_degree_concentrated hk (show 0 < τ / 2 by positivity)
  -- Ensure `2 * n ≥ 2 * N₀` implies `I^{(1/2)}[f] ≤ γ * n` for every `f ∈ M.ops (2 * n)`.
  let N₀ : ℕ := max n₀ (Nat.ceil (3 * (d₁ : ℝ) / γ) + 1)
  have hN₀_ge_n₀ : n₀ ≤ N₀ := le_max_left _ _
  let C : ChoiceFn M := fun m f _ ↦
    if m < 2 * N₀ then Finset.univ
    else Finset.univ.filter fun i : Fin m ↦ τ ≤ biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (f x)) i
  let K : ℕ := max (2 * N₀) (Nat.ceil (2 * (d₂ : ℝ) / τ))
  rw [randomTwoToOneCondition_iff]
  refine ⟨K, τ, C, hτ_pos, ?_, ?_⟩
  · -- Claim: `|C(f)| ≤ K` for every `f ∈ M.ops m`.
    intro m f hf
    dsimp only [C]
    split_ifs with hm
    · rw [Finset.card_univ, Fintype.card_fin]
      exact (le_of_lt hm).trans (le_max_left _ _)
    · let g : (Fin m → Bool) → ℝ := fun x ↦ bitVal ℝ (f x)
      let S_hi := Finset.univ.filter fun i : Fin m ↦ τ ≤ biasedInfluence (1 / 2) g i
      have htail : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ d₂ < S.card),
          biasedFourierCoeff (1 / 2) g S ^ 2 ≤ τ / 2 := by
        rw [← biasedNormSq_highDegTrunc (by norm_num) (by norm_num)]
        exact hd₂ m f (hPTF m f hf)
      have hlow_lb : ∀ i ∈ S_hi,
          τ / 2 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ i ∈ S ∧ S.card ≤ d₂),
            biasedFourierCoeff (1 / 2) g S ^ 2 := by
        intro i hi
        have hgi : τ ≤ biasedInfluence (1 / 2) g i := (Finset.mem_filter.1 hi).2
        have hsplit : biasedInfluence (1 / 2) g i =
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ i ∈ S ∧ S.card ≤ d₂),
              biasedFourierCoeff (1 / 2) g S ^ 2) +
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ i ∈ S ∧ d₂ < S.card),
              biasedFourierCoeff (1 / 2) g S ^ 2 := by
          rw [biasedInfluence_eq_sum_fourierCoeff_sq (by norm_num) (by norm_num),
            ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (i ∈ ·))
              (fun S : Finset (Fin m) ↦ S.card ≤ d₂)]
          congr 1
          · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext S; simp
          · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext S; simp [not_le]
        have htail_i : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ i ∈ S ∧ d₂ < S.card),
            biasedFourierCoeff (1 / 2) g S ^ 2 ≤
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ d₂ < S.card),
              biasedFourierCoeff (1 / 2) g S ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2.2⟩)
            fun _ _ _ ↦ sq_nonneg _
        linarith
      have hsq_le1 : ∑ S : Finset (Fin m), biasedFourierCoeff (1 / 2) g S ^ 2 ≤ 1 := by
        rw [← biasedNormSq_eq_sum_sq (by norm_num) (by norm_num) g, biasedNormSq_eq]
        simpa only [bernoulliAverage_const] using
          bernoulliAverage_mono (by norm_num) (by norm_num) (g := fun _ ↦ (1 : ℝ)) fun x ↦ by
            dsimp only [g]; cases f x <;> norm_num [bitVal]
      have htot_low :
          ∑ i : Fin m, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ i ∈ S ∧ S.card ≤ d₂),
            biasedFourierCoeff (1 / 2) g S ^ 2 ≤ (d₂ : ℝ) := by
        have hswap : ∑ i : Fin m,
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ i ∈ S ∧ S.card ≤ d₂),
              biasedFourierCoeff (1 / 2) g S ^ 2 =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card ≤ d₂),
              (S.card : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2 := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hS : S.card ≤ d₂
          · simp only [hS, and_true, ite_true]
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          · simp [hS]
        rw [hswap]
        calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card ≤ d₂),
              (S.card : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2
            ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card ≤ d₂),
                (d₂ : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2 :=
              Finset.sum_le_sum fun S hS ↦
                mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.1 hS).2)
                  (sq_nonneg _)
          _ ≤ ∑ S : Finset (Fin m), (d₂ : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
          _ = (d₂ : ℝ) * ∑ S : Finset (Fin m), biasedFourierCoeff (1 / 2) g S ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (d₂ : ℝ) := by nlinarith
      have hcardR : (S_hi.card : ℝ) ≤ 2 * (d₂ : ℝ) / τ := by
        rw [le_div_iff₀ hτ_pos]
        have h1 : (S_hi.card : ℝ) * (τ / 2) ≤
            ∑ i : Fin m,
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ i ∈ S ∧ S.card ≤ d₂),
                biasedFourierCoeff (1 / 2) g S ^ 2 := by
          calc (S_hi.card : ℝ) * (τ / 2) = ∑ _i ∈ S_hi, (τ / 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ S_hi,
                  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ i ∈ S ∧ S.card ≤ d₂),
                    biasedFourierCoeff (1 / 2) g S ^ 2 := Finset.sum_le_sum hlow_lb
            _ ≤ ∑ i : Fin m,
                  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ i ∈ S ∧ S.card ≤ d₂),
                    biasedFourierCoeff (1 / 2) g S ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      exact (Nat.le_ceil _ |> fun h ↦
        Nat.cast_le.1 (hcardR.trans h)).trans (le_max_right _ _)
  · -- Random 2-to-1 compatibility for every `n > 0` and `f ∈ M.ops (2 * n)`.
    intro n hn f hf
    by_cases hn_small : n < 2 * N₀
    · -- Since `n < 2 * N₀`, `C(f^π) = Finset.univ` for every `π`; show `C(f)` is nonempty.
      have hCf_ne : (C (2 * n) f hf).Nonempty := by
        dsimp only [C]
        split_ifs with h2n
        · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        · obtain ⟨i₀, hi₀⟩ := hinf (2 * n) (by omega) f hf
          exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ_le_δ.trans hi₀⟩⟩
      have hall : (twoToOneMaps n).filter (fun π ↦
          ((C (2 * n) f hf).image π ∩
            C n (minor f π) (M.minor_closed (by omega) hn π hf)).Nonempty) =
          twoToOneMaps n := by
        refine Finset.filter_true_of_mem fun π _ ↦ ?_
        obtain ⟨i₀, hi₀⟩ := hCf_ne
        refine ⟨π i₀, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem π hi₀, ?_⟩⟩
        simp [C, hn_small]
      rw [hall]
      have hτ_le1 : τ ≤ 1 := by
        obtain ⟨i₀, hi₀⟩ := hinf (2 * n) (by omega) f hf
        have hle1 := biasedInfluence_bool_le_one (p := 1 / 2) (by norm_num) (by norm_num) f i₀
        linarith
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hτ_le1
    · -- Large regime `2 * N₀ ≤ n`: both `2 * n ≥ 2 * N₀` and `n ≥ 2 * N₀`.
      push Not at hn_small
      have h1 : n₀ ≤ n := hN₀_ge_n₀.trans (by omega)
      have h2 : ¬ (2 * n < 2 * N₀) := by omega
      have h3 : ¬ (n < 2 * N₀) := by omega
      -- Bound total influence `I^{(1/2)}[f] ≤ γ * n` using `d₁`-degree concentration.
      let g : (Fin (2 * n) → Bool) → ℝ := fun x ↦ bitVal ℝ (f x)
      have htot_le : biasedTotalInfluence (1 / 2) g ≤ γ * (n : ℝ) := by
        rw [biasedTotalInfluence_eq_sum_card_mul_sq (by norm_num) (by norm_num)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun S : Finset (Fin (2 * n)) ↦ S.card ≤ d₁)]
        have hsq_le1 : ∑ S : Finset (Fin (2 * n)), biasedFourierCoeff (1 / 2) g S ^ 2 ≤ 1 := by
          rw [← biasedNormSq_eq_sum_sq (by norm_num) (by norm_num) g, biasedNormSq_eq]
          simpa only [bernoulliAverage_const] using
            bernoulliAverage_mono (by norm_num) (by norm_num) (g := fun _ ↦ (1 : ℝ)) fun x ↦ by
              dsimp only [g]; cases f x <;> norm_num [bitVal]
        have hlo : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) ↦ S.card ≤ d₁),
            (S.card : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2 ≤ (d₁ : ℝ) := by
          calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) ↦ S.card ≤ d₁),
                (S.card : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2
              ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) ↦ S.card ≤ d₁),
                  (d₁ : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2 :=
                Finset.sum_le_sum fun S hS ↦
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.1 hS).2)
                    (sq_nonneg _)
            _ ≤ ∑ S : Finset (Fin (2 * n)), (d₁ : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
                  positivity
            _ = (d₁ : ℝ) * ∑ S : Finset (Fin (2 * n)), biasedFourierCoeff (1 / 2) g S ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (d₁ : ℝ) := by nlinarith
        have hhi : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) ↦ ¬S.card ≤ d₁),
            (S.card : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2 ≤ (2 * (n : ℝ)) * (γ / 3) := by
          have htail := hd₁ (2 * n) f (hPTF (2 * n) f hf)
          rw [biasedNormSq_highDegTrunc (by norm_num) (by norm_num)] at htail
          calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) ↦ ¬S.card ≤ d₁),
                (S.card : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2
              ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) ↦ ¬S.card ≤ d₁),
                  ((2 * n : ℕ) : ℝ) * biasedFourierCoeff (1 / 2) g S ^ 2 :=
                Finset.sum_le_sum fun S _ ↦
                  mul_le_mul_of_nonneg_right
                    (by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin _))
                    (sq_nonneg _)
            _ = (2 * (n : ℝ)) *
                  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) ↦ d₁ < S.card),
                    biasedFourierCoeff (1 / 2) g S ^ 2 := by
                rw [← Finset.mul_sum]
                push_cast
                congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                ext S; simp [not_le]
            _ ≤ (2 * (n : ℝ)) * (γ / 3) := mul_le_mul_of_nonneg_left htail (by positivity)
        have hd1_le : (d₁ : ℝ) ≤ (γ / 3) * (n : ℝ) := by
          have hN : 3 * (d₁ : ℝ) / γ ≤ (n : ℝ) := by
            have hceil : 3 * (d₁ : ℝ) / γ ≤ (Nat.ceil (3 * (d₁ : ℝ) / γ) : ℝ) := Nat.le_ceil _
            have hleN_nat : Nat.ceil (3 * (d₁ : ℝ) / γ) ≤ N₀ :=
              le_trans (Nat.le_succ _) (le_max_right n₀ _)
            have hleN : (Nat.ceil (3 * (d₁ : ℝ) / γ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hleN_nat
            have hNn : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n)
            linarith
          have := mul_le_mul_of_nonneg_left hN hγ_pos.le
          rw [mul_div_cancel₀ _ hγ_pos.ne'] at this
          linarith
        linarith
      obtain ⟨i₀, hi₀⟩ := hinf (2 * n) (by omega) f hf
      have hstep := hpres n h1 (1 / 2) (by norm_num) (by norm_num) f htot_le i₀ hi₀
      have hsub : (twoToOneMaps n).filter (fun π ↦
            τ₀ ≤ biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (minor f π x)) (π i₀)) ⊆
          (twoToOneMaps n).filter (fun π ↦
            ((C (2 * n) f hf).image π ∩
              C n (minor f π) (M.minor_closed (by omega) hn π hf)).Nonempty) := by
        intro π hπ
        rw [Finset.mem_filter] at hπ ⊢
        refine ⟨hπ.1, π i₀, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
        · refine Finset.mem_image_of_mem π ?_
          simp only [C, h2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hτ_le_δ.trans hi₀
        · simp only [C, h3, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hτ_le_τ₀.trans hπ.2
      calc τ * ((twoToOneMaps n).card : ℝ)
          ≤ τ₀ * ((twoToOneMaps n).card : ℝ) :=
            mul_le_mul_of_nonneg_right hτ_le_τ₀ (Nat.cast_nonneg _)
        _ ≤ (((twoToOneMaps n).filter (fun π ↦
              τ₀ ≤ biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (minor f π x)) (π i₀))).card : ℝ) :=
            hstep
        _ ≤ (((twoToOneMaps n).filter (fun π ↦
              ((C (2 * n) f hf).image π ∩
                C n (minor f π) (M.minor_closed (by omega) hn π hf)).Nonempty)).card : ℝ) :=
            Nat.cast_le.2 (Finset.card_le_card hsub)

/-- **Theorem 1.21** (`theorem:hardness_for_ptfs_with_large_influences`,
`s.introduction.tex:283-289`): assuming the Rich 2-to-1 Conjecture (Conjecture 1.12), let `(A, B)`
be a finite Boolean PCSP template over a finite signature whose polymorphisms are degree-`≤ k`
polynomial threshold functions (`k ≥ 0`). If there exists `δ > 0` such that every polymorphism
`f ∈ Pol(A, B)` has a coordinate of unbiased influence at least `δ`, then `PCSP(A, B)` is
NP-hard. -/
theorem theorem_ptf_largeInfluence_npHard {Rel : Type} {arity : Rel → ℕ} [Finite Rel]
    (T : PCSPTemplate Rel arity Bool Bool) (encRel : Rel ↪ List Bool)
    (hConj : RichTwoToOneConjecture)
    {k : ℕ}
    (hPTF : ∀ n f, f ∈ (Pol T.left T.right).ops n → IsPTFDeg k f)
    {δ : ℝ} (hδ : 0 < δ)
    (hinf : ∀ (n : ℕ) (_hn : 0 < n) (f : (Fin n → Bool) → Bool),
      f ∈ (Pol T.left T.right).ops n →
      ∃ i : Fin n, δ ≤ biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (f x)) i) :
    PromiseProblem.NPHard (encCSP encRel Turing.MultiTapeTM.encNat) (PCSP T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    obtain ⟨f, hf⟩ := minion_isNonempty_iff.1 T.pol_isNonempty
    obtain ⟨Q, hdeg, rfl⟩ := isPTFDeg_iff.1 (hPTF 1 f hf)
    obtain ⟨i, hi⟩ := hinf 1 Nat.zero_lt_one _ hf
    have hconst : ∀ x y : Fin 1 → Bool, polyThreshold Q 0 x = polyThreshold Q 0 y := by
      intro x y
      have heval : ∀ z : Fin 1 → Bool, polyEval Q z = Q ∅ := fun z ↦ by
        rw [polyEval_eq_sum, Finset.sum_eq_single ∅]
        · simp
        · intro S _ hne
          rw [polyDegreeLE_iff.1 hdeg S (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)),
            zero_mul]
        · intro h; exact absurd (Finset.mem_univ ∅) h
      simp only [polyThreshold_apply, heval]
    have hinf0 : biasedInfluence (1 / 2) (fun x ↦ bitVal ℝ (polyThreshold Q 0 x)) i = 0 := by
      rw [biasedInfluence_bool_eq_mul_prob_flip]
      have h0 : ∀ x : Fin 1 → Bool,
          (if polyThreshold Q 0 x ≠ polyThreshold Q 0 (Function.update x i (!x i))
            then (1 : ℝ) else 0) = 0 := fun x ↦ by
        rw [hconst x (Function.update x i (!x i))]; simp
      simp [h0, bernoulliAverage_const]
    linarith
  · exact theorem_randomTwoToOne_npHard T encRel hConj
      (proposition_ptf_minion_randomTwoToOne hk (Pol T.left T.right) hPTF hδ hinf)

end Papers.arxiv_2509_26248
