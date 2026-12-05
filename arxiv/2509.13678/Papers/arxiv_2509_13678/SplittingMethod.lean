module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13678.Defs

import Mathlib.Analysis.Asymptotics.Defs

/-!
# Splitting Method and Subset Sampling

Formalizes Sections 2.0–2.1 (`splitting.tex:12-75`) of Mayer et al., *Rare Event Simulation of
Quantum Error-Correcting Circuits* (`arXiv:2509.13678v4`): subset-sampling bounds, expected
gate-fault count, and asymptotic `Θ(p ^ t)` scaling (`splitting.tex:12-22`, `result.tex:54-59`),
splitting-sequence product (`splitting_prod_eq`, `splittingRatio_prod_eq`), and step heuristic
(`splitting.tex:58, 69-75`).
-/

public section

open scoped Asymptotics BigOperators Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2509_13678

/-! ### 1. Subset sampling & fault-tolerance threshold -/

section SubsetSampling

variable (G : Type*) [Fintype G]

/-- Every subset probability `iidFaultProb G p S` is nonneg when `0 ≤ p ≤ 1`. -/
theorem iidFaultProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset G) :
    0 ≤ iidFaultProb G p S :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- Total mass of `iidFaultProb G p` over all gate subsets equals `1`. -/
theorem sum_iidFaultProb_eq_one (p : ℝ) :
    ∑ S : Finset G, iidFaultProb G p S = 1 := by
  classical
  have hprod := Fintype.prod_add (fun _ : G ↦ p) (fun _ : G ↦ 1 - p)
  simp only [add_sub_cancel, Finset.prod_const_one] at hprod
  rw [hprod]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [iidFaultProb_apply, Finset.prod_const, Finset.prod_const, Finset.card_compl]

/-- For `p ∈ [0, 1]`, `iidFaultProb G p` is a probability distribution on `Finset G`. -/
theorem isProbDist_iidFaultProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist (iidFaultProb G p) :=
  ⟨iidFaultProb_nonneg G hp0 hp1, sum_iidFaultProb_eq_one G p⟩

private lemma sum_iidFaultProb_filter_card (p : ℝ) (𝒜 : Finset (Finset G)) (k : ℕ) :
    ∑ S ∈ 𝒜 with S.card = k, iidFaultProb G p S =
      ((𝒜.filter fun S ↦ S.card = k).card : ℝ) *
        (p ^ k * (1 - p) ^ (Fintype.card G - k)) := by
  trans ∑ _S ∈ 𝒜.filter (fun S ↦ S.card = k), p ^ k * (1 - p) ^ (Fintype.card G - k)
  · exact Finset.sum_congr rfl fun S hS ↦ by rw [iidFaultProb_apply, (Finset.mem_filter.mp hS).2]
  · rw [Finset.sum_const, nsmul_eq_mul]

/-- Exact subset-sampling binomial expansion of `failureProb G p ℱ` by fault-set cardinality. -/
theorem failureProb_eq_sum_binom (p : ℝ) (ℱ : Finset (Finset G)) :
    failureProb G p ℱ =
      ∑ k ∈ Finset.range (Fintype.card G + 1),
        (Nat.choose (Fintype.card G) k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card G - k) *
          condFailureProbAt G ℱ k := by
  classical
  rw [failureProb_def, ← Finset.sum_fiberwise_of_maps_to
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpos : (Nat.choose (Fintype.card G) k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).ne'
  rw [condFailureProbAt_def, sum_iidFaultProb_filter_card]
  field_simp [hpos]

/-- Under i.i.d. Bernoulli gate failures with `0 < p < 1`, conditioning on `k ≤ |G|` failing
gates yields `condFailureProbAt G ℱ k`. -/
theorem condFailureProbAt_eq_cond_iidFaultProb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ℱ : Finset (Finset G)) {k : ℕ} (hk : k ≤ Fintype.card G) :
    (∑ S ∈ ℱ with S.card = k, iidFaultProb G p S) /
        (∑ S : Finset G with S.card = k, iidFaultProb G p S) =
      condFailureProbAt G ℱ k := by
  classical
  rw [sum_iidFaultProb_filter_card, sum_iidFaultProb_filter_card, condFailureProbAt_def]
  have huniv_card :
      (Finset.univ.filter fun S : Finset G ↦ S.card = k).card = Nat.choose (Fintype.card G) k := by
    have hfilt :
        Finset.univ.filter (fun S : Finset G ↦ S.card = k) = Finset.powersetCard k Finset.univ := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ]
  rw [huniv_card]
  have hwt : p ^ k * (1 - p) ^ (Fintype.card G - k) ≠ 0 :=
    (mul_pos (pow_pos hp0 k) (pow_pos (sub_pos.mpr hp1) _)).ne'
  have hch : (Nat.choose (Fintype.card G) k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp [hwt, hch]

/-- Truncating the subset-sampling binomial expansion at `m ≤ |G|` underestimates `failureProb` by
at most the tail binomial probability over weights `k > m`. -/
theorem subsetSampling_trunc_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ℱ : Finset (Finset G)) {m : ℕ} (hm : m ≤ Fintype.card G) :
    0 ≤ failureProb G p ℱ -
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (Fintype.card G) k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card G - k) *
            condFailureProbAt G ℱ k ∧
      failureProb G p ℱ -
          ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (Fintype.card G) k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card G - k) *
              condFailureProbAt G ℱ k ≤
        ∑ k ∈ Finset.Ico (m + 1) (Fintype.card G + 1),
          (Nat.choose (Fintype.card G) k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card G - k) := by
  classical
  rw [failureProb_eq_sum_binom, ← Finset.sum_range_add_sum_Ico
    (fun k ↦ (Nat.choose (Fintype.card G) k : ℝ) * p ^ k *
      (1 - p) ^ (Fintype.card G - k) * condFailureProbAt G ℱ k)
    (Nat.succ_le_succ hm), add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (sub_nonneg.mpr hp1) _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · have hsub : ℱ.filter (fun S ↦ S.card = k) ⊆ Finset.powersetCard k Finset.univ :=
      fun S hS ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_filter.mp hS).2⟩
    have hcard_le : (ℱ.filter fun S ↦ S.card = k).card ≤ Nat.choose (Fintype.card G) k := by
      simpa [Finset.card_powersetCard, Finset.card_univ] using Finset.card_le_card hsub
    have hcond_le : condFailureProbAt G ℱ k ≤ 1 := by
      rw [condFailureProbAt_def]
      exact div_le_one_of_le₀ (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
    have hcoeff : 0 ≤ (Nat.choose (Fintype.card G) k : ℝ) * p ^ k *
        (1 - p) ^ (Fintype.card G - k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
        (pow_nonneg (sub_nonneg.mpr hp1) _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcond_le hcoeff

/-- For `0 ≤ p ≤ 1` and `m ≤ |G|`, the subset-sampling truncation error at order `m` is bounded by
`2 ^ |G| * p ^ (m + 1)`. -/
theorem subsetSampling_trunc_error_le_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ℱ : Finset (Finset G)) {m : ℕ} (hm : m ≤ Fintype.card G) :
    failureProb G p ℱ -
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (Fintype.card G) k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card G - k) *
            condFailureProbAt G ℱ k ≤
      (2 : ℝ) ^ Fintype.card G * p ^ (m + 1) := by
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have htail := (subsetSampling_trunc_bounds G hp0 hp1 ℱ hm).2
  have hico_le :
      ∑ k ∈ Finset.Ico (m + 1) (Fintype.card G + 1),
          (Nat.choose (Fintype.card G) k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card G - k) ≤
        ∑ k ∈ Finset.Ico (m + 1) (Fintype.card G + 1),
          (Nat.choose (Fintype.card G) k : ℝ) * p ^ (m + 1) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hpk := pow_le_pow_of_le_one hp0 hp1 (Finset.mem_Ico.mp hk).1
    have hq := pow_le_one₀ (n := Fintype.card G - k) h1p0 (sub_le_self 1 hp0)
    simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left hpk (Nat.cast_nonneg _)) hq
      (pow_nonneg h1p0 _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
  have hrange_le :
      ∑ k ∈ Finset.Ico (m + 1) (Fintype.card G + 1),
          (Nat.choose (Fintype.card G) k : ℝ) * p ^ (m + 1) ≤
        ∑ k ∈ Finset.range (Fintype.card G + 1),
          (Nat.choose (Fintype.card G) k : ℝ) * p ^ (m + 1) := by
    rw [← Finset.sum_range_add_sum_Ico
      (fun k ↦ (Nat.choose (Fintype.card G) k : ℝ) * p ^ (m + 1)) (Nat.succ_le_succ hm)]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
  have hsum_choose :
      ∑ k ∈ Finset.range (Fintype.card G + 1),
          (Nat.choose (Fintype.card G) k : ℝ) * p ^ (m + 1) =
        (2 : ℝ) ^ Fintype.card G * p ^ (m + 1) := by
    rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose (Fintype.card G)
  exact htail.trans (hico_le.trans (hrange_le.trans_eq hsum_choose))

/-- If every failing set has cardinality at least `t`, all subset-sampling terms with `k < t`
vanish. -/
theorem condFailureProbAt_eq_zero_of_lt_threshold {ℱ : Finset (Finset G)} {t k : ℕ}
    (hft : ∀ S ∈ ℱ, t ≤ S.card) (hk : k < t) :
    condFailureProbAt G ℱ k = 0 := by
  classical
  rw [condFailureProbAt_def]
  have hemp : ℱ.filter (fun S ↦ S.card = k) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun S hS heq ↦ by have := hft S hS; omega
  simp [hemp]

/-- Subset-sampling sum restricted to `[t, m + 1)` coincides with `[0, m + 1)` when every failing
event has cardinality at least `t`. -/
theorem subsetSampling_sum_Ico_eq_range (p : ℝ) {ℱ : Finset (Finset G)} {t m : ℕ}
    (hft : ∀ S ∈ ℱ, t ≤ S.card) (htm : t ≤ m + 1) :
    ∑ k ∈ Finset.Ico t (m + 1),
        (Nat.choose (Fintype.card G) k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card G - k) *
          condFailureProbAt G ℱ k =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (Fintype.card G) k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card G - k) *
          condFailureProbAt G ℱ k := by
  rw [← Finset.sum_range_add_sum_Ico
    (fun k ↦ (Nat.choose (Fintype.card G) k : ℝ) * p ^ k *
      (1 - p) ^ (Fintype.card G - k) * condFailureProbAt G ℱ k) htm]
  have hzero :
      ∑ k ∈ Finset.range t,
          (Nat.choose (Fintype.card G) k : ℝ) * p ^ k *
            (1 - p) ^ (Fintype.card G - k) * condFailureProbAt G ℱ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [condFailureProbAt_eq_zero_of_lt_threshold G hft (Finset.mem_range.mp hk), mul_zero]
  rw [hzero, zero_add]

/-- Integer ceiling characterization of `faultThreshold d = (d + 1) / 2`. -/
theorem faultThreshold_eq_ceil (d : ℕ) : (faultThreshold d : ℤ) = ⌈(d : ℝ) / 2⌉ := by
  symm; rw [Int.ceil_eq_iff]
  have hlo : (2 : ℝ) * (faultThreshold d : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast (show 2 * faultThreshold d ≤ d + 1 by rw [faultThreshold_def]; omega)
  have hhi : (d : ℝ) ≤ (2 : ℝ) * (faultThreshold d : ℝ) := by
    exact_mod_cast (show d ≤ 2 * faultThreshold d by rw [faultThreshold_def]; omega)
  push_cast; constructor <;> linarith

/-- Real-coerced ceiling characterization of `faultThreshold d`. -/
theorem faultThreshold_cast_eq_ceil (d : ℕ) :
    (faultThreshold d : ℝ) = (⌈(d : ℝ) / 2⌉ : ℤ) := by
  exact_mod_cast faultThreshold_eq_ceil d

/-- Lower bound `(1/2) ^ (|G| - t) * p ^ t ≤ failureProb G p ℱ` whenever `S₀ ∈ ℱ` has
cardinality `t` and `0 ≤ p ≤ 1/2`. -/
theorem failureProb_ge_pow_of_mem_card {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2)
    {ℱ : Finset (Finset G)} {S₀ : Finset G} (hS₀ : S₀ ∈ ℱ) {t : ℕ} (ht : S₀.card = t) :
    (1 / 2 : ℝ) ^ (Fintype.card G - t) * p ^ t ≤ failureProb G p ℱ := by
  have hp1 : p ≤ 1 := hp12.trans (by norm_num)
  have hmem : iidFaultProb G p S₀ ≤ failureProb G p ℱ :=
    Finset.single_le_sum (fun S _ ↦ iidFaultProb_nonneg G hp0 hp1 S) hS₀
  have hpow : (1 / 2 : ℝ) ^ (Fintype.card G - t) ≤ (1 - p) ^ (Fintype.card G - t) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  calc
    (1 / 2 : ℝ) ^ (Fintype.card G - t) * p ^ t
      ≤ (1 - p) ^ (Fintype.card G - t) * p ^ t :=
        mul_le_mul_of_nonneg_right hpow (pow_nonneg hp0 t)
    _ = iidFaultProb G p S₀ := by rw [iidFaultProb_apply, ht, mul_comm]
    _ ≤ failureProb G p ℱ := hmem

/-- Upper bound `failureProb G p ℱ ≤ ℱ.card * p ^ t` when every failing set has cardinality at
least `t` and `0 ≤ p ≤ 1`. -/
theorem failureProb_le_pow_of_threshold {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ℱ : Finset (Finset G)} {t : ℕ} (hft : ∀ S ∈ ℱ, t ≤ S.card) :
    failureProb G p ℱ ≤ (ℱ.card : ℝ) * p ^ t := by
  rw [failureProb_def]
  calc
    ∑ S ∈ ℱ, iidFaultProb G p S ≤ ∑ _S ∈ ℱ, p ^ t := by
      refine Finset.sum_le_sum fun S hS ↦ ?_
      rw [iidFaultProb_apply]
      have hpk := pow_le_pow_of_le_one hp0 hp1 (hft S hS)
      have hq := pow_le_one₀ (n := Fintype.card G - S.card) (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)
      simpa only [mul_one] using
        mul_le_mul hpk hq (pow_nonneg (sub_nonneg.mpr hp1) _) (pow_nonneg hp0 t)
    _ = (ℱ.card : ℝ) * p ^ t := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Exact asymptotic scaling `failureProb G p ℱ = Θ(p ^ t)` as `p → 0⁺` when `t` is the minimum
failing-event weight. -/
theorem failureProb_isTheta_pow {ℱ : Finset (Finset G)} {t : ℕ}
    (hft : ∀ S ∈ ℱ, t ≤ S.card) (hex : ∃ S₀ ∈ ℱ, S₀.card = t) :
    (fun p : ℝ ↦ failureProb G p ℱ) =Θ[𝓝[≥] 0] (fun p : ℝ ↦ p ^ t) := by
  obtain ⟨S₀, hS₀, ht⟩ := hex
  have hIcc : Set.Icc (0 : ℝ) (1 / 2) ∈ 𝓝[≥] (0 : ℝ) :=
    Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1 / 2)
  have hnn : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ failureProb G p ℱ := fun p hp ↦
    Finset.sum_nonneg fun S _ ↦ iidFaultProb_nonneg G hp.1 (hp.2.trans (by norm_num)) S
  refine ⟨Asymptotics.IsBigO.of_bound (ℱ.card : ℝ) ?_,
    Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (Fintype.card G - t)) ?_⟩
  · refine Filter.Eventually.mono hIcc fun p hp ↦ ?_
    rw [Real.norm_of_nonneg (hnn p hp), Real.norm_of_nonneg (pow_nonneg hp.1 t)]
    exact failureProb_le_pow_of_threshold G hp.1 (hp.2.trans (by norm_num)) hft
  · refine Filter.Eventually.mono hIcc fun p hp ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg hp.1 t), Real.norm_of_nonneg (hnn p hp)]
    have hge := failureProb_ge_pow_of_mem_card G hp.1 hp.2 hS₀ ht
    have htwo : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card G - t) := by positivity
    calc
      p ^ t = (2 : ℝ) ^ (Fintype.card G - t) * ((1 / 2 : ℝ) ^ (Fintype.card G - t) * p ^ t) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ (2 : ℝ) ^ (Fintype.card G - t) * failureProb G p ℱ :=
        mul_le_mul_of_nonneg_left hge htwo.le

private lemma sum_iidFaultProb_mem [DecidableEq G] (p : ℝ) (g : G) :
    ∑ S : Finset G with g ∈ S, iidFaultProb G p S = p := by
  let U' := {x : G // x ≠ g}
  have hcard : Fintype.card U' = Fintype.card G - 1 := by
    simp [U']
  have hbij :
      ∑ T : Finset U', iidFaultProb U' p T * p =
        ∑ S : Finset G with g ∈ S, iidFaultProb G p S := by
    refine Finset.sum_bij
      (fun T _ ↦ insert g (T.image Subtype.val))
      (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self g _⟩)
      (fun T₁ _ T₂ _ h ↦ ?_)
      (fun S hS ↦ ?_)
      (fun T _ ↦ ?_)
    · have hg₁ : g ∉ T₁.image Subtype.val := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx; exact x.2 hx
      have hg₂ : g ∉ T₂.image Subtype.val := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx; exact x.2 hx
      have heq := congrArg (Finset.erase · g) h
      rw [Finset.erase_insert hg₁, Finset.erase_insert hg₂] at heq
      exact Finset.image_injective Subtype.val_injective heq
    · have hgS : g ∈ S := (Finset.mem_filter.mp hS).2
      refine ⟨(S.erase g).subtype (· ≠ g), Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_subtype,
        Finset.mem_erase, Subtype.exists, exists_and_right, exists_eq_right]
      by_cases hx : x = g
      · subst hx; simp [hgS]
      · simp [hx]
    · have hgT : g ∉ T.image Subtype.val := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx; exact x.2 hx
      have hscard : (insert g (T.image Subtype.val)).card = T.card + 1 := by
        rw [Finset.card_insert_of_notMem hgT,
          Finset.card_image_of_injective _ Subtype.val_injective]
      have hTle : T.card ≤ Fintype.card U' := Finset.card_le_univ T
      have hGpos : 1 ≤ Fintype.card G := Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨g⟩)
      have hsub : Fintype.card G - (T.card + 1) = Fintype.card U' - T.card := by omega
      rw [iidFaultProb_apply, iidFaultProb_apply, hscard, hsub, pow_succ]
      ring
  rw [← hbij, ← Finset.sum_mul, sum_iidFaultProb_eq_one, one_mul]

/-- Expected number of failing gates under `iidFaultProb G p` equals `|G| * p`
(`result.tex:55`). -/
theorem expected_card_iidFaultProb (p : ℝ) :
    ∑ S : Finset G, iidFaultProb G p S * (S.card : ℝ) = (Fintype.card G : ℝ) * p := by
  classical
  calc
    ∑ S : Finset G, iidFaultProb G p S * (S.card : ℝ)
      = ∑ S : Finset G, ∑ g : G, if g ∈ S then iidFaultProb G p S else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ g : G, ∑ S : Finset G, if g ∈ S then iidFaultProb G p S else 0 := Finset.sum_comm
    _ = ∑ g : G, ∑ S : Finset G with g ∈ S, iidFaultProb G p S := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Finset.sum_filter]
    _ = ∑ _g : G, p := Finset.sum_congr rfl fun g _ ↦ sum_iidFaultProb_mem G p g
    _ = (Fintype.card G : ℝ) * p := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- As `p → 0⁺`, the conditional probability of minimum-weight (`card = t`) failing events
given failure converges to `1` (`result.tex:54-59`). -/
theorem tendsto_condProb_minCard {ℱ : Finset (Finset G)} {t : ℕ}
    (hft : ∀ S ∈ ℱ, t ≤ S.card) (hex : ∃ S₀ ∈ ℱ, S₀.card = t) :
    Tendsto (fun p : ℝ ↦ (∑ S ∈ ℱ with S.card = t, iidFaultProb G p S) / failureProb G p ℱ)
      (𝓝[>] 0) (𝓝 1) := by
  classical
  let ℱ_eq := ℱ.filter (fun S ↦ S.card = t)
  let ℱ_gt := ℱ.filter (fun S ↦ S.card ≠ t)
  obtain ⟨S₀, hS₀, ht₀⟩ := hex
  have hℱ_eq_ne : ℱ_eq.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨hS₀, ht₀⟩⟩
  let c : ℝ := (ℱ_eq.card : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr hℱ_eq_ne.card_pos
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hcongr :
      (fun p : ℝ ↦ (∑ S ∈ ℱ with S.card = t, iidFaultProb G p S) / failureProb G p ℱ) =ᶠ[𝓝[>] 0]
        fun p : ℝ ↦ c / (c + ∑ S ∈ ℱ_gt, (p / (1 - p)) ^ (S.card - t)) := by
    refine Filter.Eventually.mono hIoo fun p hp ↦ ?_
    have hp0 : 0 < p := hp.1
    have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
    let w : ℝ := p ^ t * (1 - p) ^ (Fintype.card G - t)
    have hw_pos : 0 < w := mul_pos (pow_pos hp0 t) (pow_pos hp1 _)
    have hnum : ∑ S ∈ ℱ with S.card = t, iidFaultProb G p S = c * w := by
      rw [sum_iidFaultProb_filter_card]
    have hterm : ∀ S ∈ ℱ,
        iidFaultProb G p S = w * (p / (1 - p)) ^ (S.card - t) := by
      intro S hS
      have htS : t ≤ S.card := hft S hS
      have hSG : S.card ≤ Fintype.card G := Finset.card_le_univ S
      have hp_eq : p ^ S.card = p ^ t * p ^ (S.card - t) := by
        rw [← pow_add, Nat.add_sub_of_le htS]
      have h1p_eq :
          (1 - p) ^ (Fintype.card G - t) =
            (1 - p) ^ (Fintype.card G - S.card) * (1 - p) ^ (S.card - t) := by
        rw [← pow_add, show Fintype.card G - S.card + (S.card - t) = Fintype.card G - t by omega]
      rw [iidFaultProb_apply, hp_eq, div_pow]
      dsimp only [w]
      rw [h1p_eq]
      have hpow_ne : (1 - p) ^ (S.card - t) ≠ 0 := (pow_pos hp1 _).ne'
      field_simp [hpow_ne]
    have hden :
        failureProb G p ℱ = w * (c + ∑ S ∈ ℱ_gt, (p / (1 - p)) ^ (S.card - t)) := by
      rw [failureProb_def, ← Finset.sum_filter_add_sum_filter_not ℱ (fun S ↦ S.card = t)]
      change (∑ S ∈ ℱ_eq, iidFaultProb G p S) + (∑ S ∈ ℱ_gt, iidFaultProb G p S) = _
      have hgt :
          ∑ S ∈ ℱ_gt, iidFaultProb G p S = ∑ S ∈ ℱ_gt, w * (p / (1 - p)) ^ (S.card - t) :=
        Finset.sum_congr rfl fun S hS ↦ hterm S (Finset.mem_filter.mp hS).1
      rw [show ∑ S ∈ ℱ_eq, iidFaultProb G p S = c * w from hnum, hgt, ← Finset.mul_sum]
      ring
    dsimp only
    rw [hnum, hden, mul_comm c w, mul_div_mul_left _ _ hw_pos.ne']
  have hlim_ratio : Tendsto (fun p : ℝ ↦ p / (1 - p)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun p : ℝ ↦ p / (1 - p)) (𝓝 0) (𝓝 (0 / (1 - 0))) :=
      tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
    simp only [sub_zero, div_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim_sum :
      Tendsto (fun p : ℝ ↦ ∑ S ∈ ℱ_gt, (p / (1 - p)) ^ (S.card - t)) (𝓝[>] 0) (𝓝 0) := by
    have haux : ∀ s : Finset (Finset G),
        (∀ S ∈ s, Tendsto (fun p : ℝ ↦ (p / (1 - p)) ^ (S.card - t)) (𝓝[>] 0) (𝓝 0)) →
        Tendsto (fun p : ℝ ↦ ∑ S ∈ s, (p / (1 - p)) ^ (S.card - t)) (𝓝[>] 0) (𝓝 0) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert S s hS ih =>
        have hfn :
            (fun p : ℝ ↦ ∑ X ∈ insert S s, (p / (1 - p)) ^ (X.card - t)) =
              fun p : ℝ ↦ (p / (1 - p)) ^ (S.card - t) +
                ∑ X ∈ s, (p / (1 - p)) ^ (X.card - t) :=
          funext fun p ↦ Finset.sum_insert hS
        rw [hfn]
        simpa [add_zero] using (hs S (Finset.mem_insert_self S s)).add
          (ih fun X hX ↦ hs X (Finset.mem_insert_of_mem hX))
    refine haux ℱ_gt fun S hS ↦ ?_
    have hSmem := Finset.mem_filter.mp hS
    have hne0 : S.card - t ≠ 0 := by have := hft S hSmem.1; have := hSmem.2; omega
    simpa [zero_pow hne0] using hlim_ratio.pow (S.card - t)
  have hlim_rhs :
      Tendsto (fun p : ℝ ↦ c / (c + ∑ S ∈ ℱ_gt, (p / (1 - p)) ^ (S.card - t)))
        (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun p : ℝ ↦ c / (c + ∑ S ∈ ℱ_gt, (p / (1 - p)) ^ (S.card - t)))
        (𝓝[>] 0) (𝓝 (c / (c + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hlim_sum) (by linarith)
    simpa [add_zero, div_self hc_pos.ne'] using h1
  exact hlim_rhs.congr' hcongr.symm

end SubsetSampling

/-! ### 2. Splitting sequence & heuristic -/

section SplittingHeuristic

/-- Telescoping splitting-product ratio identity for any nonzero failure-rate sequence. -/
theorem splittingRatio_prod_eq {r : ℕ → ℝ} (hr : ∀ i, r i ≠ 0) (t : ℕ) :
    r t / r 0 = ∏ i ∈ Finset.range t, (r (i + 1) / r i) := by
  induction t with
  | zero => simp [div_self (hr 0)]
  | succ t ih => rw [Finset.prod_range_succ, ← ih]; field_simp [hr 0, hr t]

/-- Telescoping splitting-product decomposition `r t = r 0 * ∏ i < t, r (i + 1) / r i`. -/
theorem splitting_prod_eq {r : ℕ → ℝ} (hr : ∀ i, r i ≠ 0) (t : ℕ) :
    r t = r 0 * ∏ i ∈ Finset.range t, (r (i + 1) / r i) := by
  rw [← splittingRatio_prod_eq hr t, mul_div_cancel₀ _ (hr 0)]

/-- Positivity of the heuristic next failure rate `heuristicNextRate d nGates inc p` for `p > 0`. -/
theorem heuristicNextRate_pos (d nGates : ℕ) (inc : Bool) {p : ℝ} (hp : 0 < p) :
    0 < heuristicNextRate d nGates inc p :=
  mul_pos hp (Real.rpow_pos_of_pos (by norm_num) _)

/-- Decreasing splitting schedule (`inc = false`) strictly reduces positive error rates when
`0 < d`. -/
theorem heuristicNextRate_lt_of_false {d nGates : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 < p) :
    heuristicNextRate d nGates false p < p := by
  have hw : 0 < splittingWeight d nGates p :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (d : ℝ) / 2) (le_max_left _ _)
  have hneg : (-1 : ℝ) / Real.sqrt (splittingWeight d nGates p) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr hw)
  have hmul : p * (2 : ℝ) ^ ((-1 : ℝ) / Real.sqrt (splittingWeight d nGates p)) < p := by
    simpa using mul_lt_mul_of_pos_left (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg) hp
  exact hmul

/-- Increasing splitting schedule (`inc = true`) strictly increases positive error rates when
`0 < d`. -/
theorem heuristicNextRate_gt_of_true {d nGates : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 < p) :
    p < heuristicNextRate d nGates true p := by
  have hw : 0 < splittingWeight d nGates p :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (d : ℝ) / 2) (le_max_left _ _)
  have hpos : 0 < (1 : ℝ) / Real.sqrt (splittingWeight d nGates p) :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr hw)
  have hmul : p < p * (2 : ℝ) ^ ((1 : ℝ) / Real.sqrt (splittingWeight d nGates p)) := by
    simpa using mul_lt_mul_of_pos_left (Real.one_lt_rpow (by norm_num) hpos) hp
  exact hmul

/-- Geometric symmetry between upward and downward heuristic steps: their product equals `p ^ 2`. -/
theorem heuristicNextRate_mul_symm (d nGates : ℕ) (p : ℝ) :
    heuristicNextRate d nGates true p * heuristicNextRate d nGates false p = p ^ 2 := by
  change (p * (2 : ℝ) ^ ((1 : ℝ) / Real.sqrt (splittingWeight d nGates p))) *
      (p * (2 : ℝ) ^ ((-1 : ℝ) / Real.sqrt (splittingWeight d nGates p))) = p ^ 2
  set s := Real.sqrt (splittingWeight d nGates p)
  calc
    p * (2 : ℝ) ^ ((1 : ℝ) / s) * (p * (2 : ℝ) ^ ((-1 : ℝ) / s))
      = (p * p) * ((2 : ℝ) ^ ((1 : ℝ) / s) * (2 : ℝ) ^ ((-1 : ℝ) / s)) := by ring
    _ = p ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / s + (-1 : ℝ) / s) := by
        rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ = p ^ 2 := by
        rw [show (1 : ℝ) / s + (-1 : ℝ) / s = 0 by ring, Real.rpow_zero, mul_one]

end SplittingHeuristic
end Papers.arxiv_2509_13678
