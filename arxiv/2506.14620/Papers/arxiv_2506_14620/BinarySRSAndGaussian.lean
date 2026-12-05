module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bernard Bonnéry, Julien Jamme,
   "Differential Privacy and Survey Sampling", arXiv:2506.14620,
   https://arxiv.org/abs/2506.14620v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14620.Defs
public import Papers.arxiv_2506_14620.ConditionalMomentsAndGaussian
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Papers.arxiv_2506_14620.LaplacePrivacyLoss

/-!
# Simple Random Sampling on Binary Data

Formalization of Section 2.3 (lines 748–841: simple random sampling on binary data, Results 8
and 9, and exact support-equality equivalence) of Bonnéry and Jamme (*Differential Privacy and
Survey Sampling*, `arXiv:2506.14620`). Section 2.4 declarations are re-exported from
`Papers.arxiv_2506_14620.ConditionalMomentsAndGaussian`.

## Main declarations

* `Papers.arxiv_2506_14620.srsPlan`, `Papers.arxiv_2506_14620.srsPlan_def`,
  `Papers.arxiv_2506_14620.isSamplingPlan_srsPlan`,
  `Papers.arxiv_2506_14620.planMeasure_srsPlan_eq_uniformSubsetMeasure`,
  `Papers.arxiv_2506_14620.inclProb₁_srsPlan`.
* `Papers.arxiv_2506_14620.binaryDomain`, `Papers.arxiv_2506_14620.binaryDomain_def`,
  `Papers.arxiv_2506_14620.mem_binaryDomain_iff`,
  `Papers.arxiv_2506_14620.hypergeomWeight`, `Papers.arxiv_2506_14620.hypergeomWeight_def`,
  `Papers.arxiv_2506_14620.srs_binary_density_eq_hypergeom`,
  `Papers.arxiv_2506_14620.srs_binary_density_eq_hypergeom_Icc`.
* `Papers.arxiv_2506_14620.result8_srs_binary_delta_zero`,
  `Papers.arxiv_2506_14620.result8_srs_binary_delta_zero_eq_adjacentTotals`,
  `Papers.arxiv_2506_14620.srs_binary_support_eq_iff`,
  `Papers.arxiv_2506_14620.counterexample_srs_support_max_typo`,
  `Papers.arxiv_2506_14620.hypergeom_adjacent_ratio`,
  `Papers.arxiv_2506_14620.result9_srs_binary_eps_zero_eq_top`,
  `Papers.arxiv_2506_14620.result9_srs_binary_eps_zero_of_ge`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_14620

/-! ### 1. Simple random sampling plan and binary hypergeometric density -/

/-- Simple random sampling plan without replacement of fixed size `n` on a finite universe `U`. -/
noncomputable def srsPlan (U : Type*) [Fintype U] (n : ℕ) (s : Finset U) : ℝ :=
  if s.card = n then ((Nat.choose (Fintype.card U) n : ℝ))⁻¹ else 0

theorem srsPlan_def (U : Type*) [Fintype U] (n : ℕ) (s : Finset U) :
    srsPlan U n s = if s.card = n then ((Nat.choose (Fintype.card U) n : ℝ))⁻¹ else 0 := rfl

/-- For `n ≤ Fintype.card U`, `srsPlan U n` is a valid without-replacement sampling plan. -/
theorem isSamplingPlan_srsPlan {U : Type*} [Fintype U] {n : ℕ} (hn : n ≤ Fintype.card U) :
    IsSamplingPlan (srsPlan U n) := by
  classical
  refine ⟨fun s ↦ by rw [srsPlan_def]; split_ifs <;> positivity, ?_⟩
  have hpos : (Nat.choose (Fintype.card U) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hsum : (∑ s : Finset U, srsPlan U n s) =
      ∑ s ∈ (Finset.univ : Finset U).powersetCard n,
        ((Nat.choose (Fintype.card U) n : ℝ))⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · exact Finset.sum_congr rfl fun s hs ↦ by
        rw [srsPlan_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_powersetCard.mp hs).2 h)]
    · intro s _ hnot
      have hne : s.card ≠ n :=
        fun hc ↦ hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hc⟩)
      rw [srsPlan_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    mul_inv_cancel₀ hpos]

/-- For `n ≤ Fintype.card U`, `planMeasure (srsPlan U n)` coincides with
`ProbabilityTheory.uniformSubsetMeasure U n`. -/
theorem planMeasure_srsPlan_eq_uniformSubsetMeasure {U : Type*} [Fintype U] {n : ℕ}
    (hn : n ≤ Fintype.card U) :
    planMeasure (srsPlan U n) = ProbabilityTheory.uniformSubsetMeasure U n := by
  classical
  rw [Measure.ext_iff_singleton]; intro s
  have hcard : #((Finset.univ : Finset U).powersetCard n) = Nat.choose (Fintype.card U) n := by
    simp [Finset.card_powersetCard]
  have hpos : 0 < (Nat.choose (Fintype.card U) n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [ProbabilityTheory.uniformSubsetMeasure_def,
    show ({s} : Set (Finset U)) = (({s} : Finset (Finset U)) : Set (Finset U)) by simp,
    ProbabilityTheory.uniformOn_apply_finset, hcard, planMeasure_apply, Finset.sum_eq_single s]
  · rw [Set.indicator_of_mem (Finset.mem_singleton_self s), Pi.one_apply, mul_one, srsPlan_def]
    by_cases hs : s.card = n
    · have hinter : (Finset.univ : Finset U).powersetCard n ∩ {s} = {s} :=
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), hinter, Finset.card_singleton,
        Nat.cast_one, one_div, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
    · have hinter : (Finset.univ : Finset U).powersetCard n ∩ {s} = ∅ := by
        ext t; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro htn rfl; exact hs htn
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), hinter, Finset.card_empty, Nat.cast_zero]
      simp
  · intro t _ hts; simp [hts]
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

/-- First-order inclusion probability under simple random sampling without replacement of size
`n` (`1 ≤ n ≤ Fintype.card U`). -/
theorem inclProb₁_srsPlan {U : Type*} [Fintype U] {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U) (i : U) :
    inclProb₁ (srsPlan U n) i = (n : ℝ) / (Fintype.card U : ℝ) := by
  rw [inclProb₁_eq_inclusionProb (isSamplingPlan_srsPlan hnN) i,
    planMeasure_srsPlan_eq_uniformSubsetMeasure hnN,
    ProbabilityTheory.inclusionProb_uniformSubsetMeasure hn1 hnN i]

/-- Binary characteristic domain `X = {x ∈ {0, 1}^U : t(x) ∈ [m_t, M_t]}`. -/
def binaryDomain (U : Type*) [Fintype U] (m_t M_t : ℕ) : Set (U → ℝ) :=
  characteristicDomain ({0, 1} : Set ℝ) (m_t : ℝ) (M_t : ℝ)

theorem binaryDomain_def (U : Type*) [Fintype U] (m_t M_t : ℕ) :
    binaryDomain U m_t M_t = characteristicDomain ({0, 1} : Set ℝ) (m_t : ℝ) (M_t : ℝ) := rfl

@[simp, grind =]
theorem mem_binaryDomain_iff {U : Type*} [Fintype U] {m_t M_t : ℕ} {x : U → ℝ} :
    x ∈ binaryDomain U m_t M_t ↔
      (∀ i : U, x i ∈ ({0, 1} : Set ℝ)) ∧ totalChar x ∈ Set.Icc (m_t : ℝ) (M_t : ℝ) := Iff.rfl

/-- Hypergeometric probability mass `C(t_x, y) C(N - t_x, n - y) / C(N, n)`. -/
noncomputable def hypergeomWeight (N n t_x y : ℕ) : ℝ :=
  ((Nat.choose t_x y * Nat.choose (N - t_x) (n - y) : ℕ) : ℝ) / (Nat.choose N n : ℝ)

theorem hypergeomWeight_def (N n t_x y : ℕ) :
    hypergeomWeight N n t_x y =
      ((Nat.choose t_x y * Nat.choose (N - t_x) (n - y) : ℕ) : ℝ) / (Nat.choose N n : ℝ) := rfl

private lemma binary_sum_eq_card_filter {U : Type*} {x : U → ℝ}
    (hx : ∀ i : U, x i ∈ ({0, 1} : Set ℝ)) (s : Finset U) :
    ∑ i ∈ s, x i = ((s.filter fun i ↦ x i = 1).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hx i with h0 | h1
  · simp [h0]
  · rw [Set.mem_singleton_iff] at h1; simp [h1]

private lemma binary_count_bounds_and_adj {U : Type*} [Fintype U]
    {m_t M_t : ℕ} {x x' : U → ℝ}
    (hx : x ∈ binaryDomain U m_t M_t) (hx' : x' ∈ binaryDomain U m_t M_t)
    (hdist : hammingDist x x' ≤ 1) :
    let t_x := (Finset.univ.filter fun i : U ↦ x i = 1).card
    let t'_x := (Finset.univ.filter fun i : U ↦ x' i = 1).card
    (t_x : ℝ) = totalChar x ∧ (t'_x : ℝ) = totalChar x' ∧
    m_t ≤ t_x ∧ t_x ≤ M_t ∧ m_t ≤ t'_x ∧ t'_x ≤ M_t ∧
    Int.natAbs ((t_x : ℤ) - (t'_x : ℤ)) ≤ 1 := by
  classical
  intro t_x t'_x
  have htx : (t_x : ℝ) = totalChar x := by
    rw [totalChar_def, binary_sum_eq_card_filter hx.1 Finset.univ]
  have ht'x : (t'_x : ℝ) = totalChar x' := by
    rw [totalChar_def, binary_sum_eq_card_filter hx'.1 Finset.univ]
  have hbound : ∀ {w : U → ℝ} {tw : ℕ}, w ∈ binaryDomain U m_t M_t →
      (tw : ℝ) = totalChar w → m_t ≤ tw ∧ tw ≤ M_t := fun hw htw ↦ by
    have hIcc := hw.2; rw [← htw, Set.mem_Icc] at hIcc
    exact ⟨Nat.cast_le.mp hIcc.1, Nat.cast_le.mp hIcc.2⟩
  have hdiff : ∀ (a b : U → ℝ),
      (Finset.univ.filter fun i : U ↦ a i = 1).card ≤
        (Finset.univ.filter fun i : U ↦ b i = 1).card + hammingDist a b := by
    intro a b
    have hsub : (Finset.univ.filter fun i : U ↦ a i = 1) \
        (Finset.univ.filter fun i : U ↦ b i = 1) ⊆
        Finset.univ.filter fun i : U ↦ a i ≠ b i := fun i hi ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun heq ↦ hi.2 (heq ▸ hi.1)
    have h1 := Finset.card_le_card_sdiff_add_card
      (s := Finset.univ.filter fun i : U ↦ a i = 1)
      (t := Finset.univ.filter fun i : U ↦ b i = 1)
    have h2 := Finset.card_le_card hsub
    dsimp only [hammingDist]; omega
  have h1 := hdiff x x'; have h2 := hdiff x' x; rw [hammingDist_comm] at h2
  obtain ⟨ht1, ht2⟩ := hbound hx htx; obtain ⟨ht'1, ht'2⟩ := hbound hx' ht'x
  exact ⟨htx, ht'x, ht1, ht2, ht'1, ht'2, by dsimp only [t_x, t'_x]; omega⟩

private lemma card_powersetCard_inter_eq {U : Type*} [Fintype U] [DecidableEq U]
    (A : Finset U) (n y : ℕ) (hy : y ≤ n) :
    #(((Finset.univ : Finset U).powersetCard n).filter fun s ↦ (s ∩ A).card = y) =
      Nat.choose A.card y * Nat.choose (Fintype.card U - A.card) (n - y) := by
  have hbij :
      #(((Finset.univ : Finset U).powersetCard n).filter fun s ↦ (s ∩ A).card = y) =
        #((A.powersetCard y) ×ˢ ((Finset.univ \ A).powersetCard (n - y))) := by
    refine Finset.card_bij (fun s _ ↦ (s ∩ A, s \ A)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      have hpart := Finset.card_inter_add_card_sdiff s A
      refine ⟨⟨Finset.inter_subset_right, hs.2⟩, ⟨fun j hj ↦ ?_, by dsimp only; omega⟩⟩
      rw [Finset.mem_sdiff] at hj ⊢; exact ⟨Finset.mem_univ j, hj.2⟩
    · intro s₁ _ s₂ _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
      rw [← Finset.sdiff_union_inter s₁ A, ← Finset.sdiff_union_inter s₂ A, h1, h2]
    · rintro ⟨s₁, s₂⟩ hmem
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hmem
      rcases hmem with ⟨⟨hs₁A, hc₁⟩, ⟨hs₂A, hc₂⟩⟩
      have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
        (Finset.mem_sdiff.mp (hs₂A hj₂)).2 (hs₁A hj₁)
      have hinter : (s₁ ∪ s₂) ∩ A = s₁ := by
        ext j; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hj, hjA⟩ ↦ hj.elim id (fun h2 ↦ absurd hjA (Finset.mem_sdiff.mp (hs₂A h2)).2),
          fun h1 ↦ ⟨Or.inl h1, hs₁A h1⟩⟩
      have hsdiff : (s₁ ∪ s₂) \ A = s₂ := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hj, hjnot⟩ ↦ hj.elim (fun h1 ↦ absurd (hs₁A h1) hjnot) id,
          fun h2 ↦ ⟨Or.inr h2, (Finset.mem_sdiff.mp (hs₂A h2)).2⟩⟩
      refine ⟨s₁ ∪ s₂, ?_, Prod.ext hinter hsdiff⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hc₁, hc₂]; omega, by rw [hinter, hc₁]⟩
  have hsdiff : #(Finset.univ \ A) = Fintype.card U - #A := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ] at h; omega
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hsdiff]

private lemma hypergeomWeight_eq_zero_of_notMem_Icc {N n t_x y : ℕ}
    (htN : t_x ≤ N) (hyn : y ≤ n)
    (hnot : y ∉ Finset.Icc (max 0 (n + t_x - N)) (min t_x n)) :
    hypergeomWeight N n t_x y = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot; rw [hypergeomWeight_def]
  rcases hnot with hlt | hgt
  · rw [Nat.choose_eq_zero_of_lt (by omega : N - t_x < n - y), mul_zero, Nat.cast_zero, zero_div]
  · rw [Nat.choose_eq_zero_of_lt (by omega : t_x < y), zero_mul, Nat.cast_zero, zero_div]

/-- Marginal density of `Z_b = t̂(X, S) + b W` under simple random sampling on binary data,
expressed as a hypergeometric mixture over `y ∈ {0, …, n}`. -/
theorem srs_binary_density_eq_hypergeom {U : Type*} [Fintype U]
    {n m_t M_t : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U)
    {x : U → ℝ} (hx : x ∈ binaryDomain U m_t M_t) {t_x : ℕ} (htx : (t_x : ℝ) = totalChar x)
    (b z : ℝ) :
    perturbedHTDensity (srsPlan U n) b x z =
      ∑ y ∈ Finset.range (n + 1),
        laplaceKernelDensity b (z - (Fintype.card U : ℝ) / (n : ℝ) * (y : ℝ)) *
          hypergeomWeight (Fintype.card U) n t_x y := by
  classical
  let A : Finset U := Finset.univ.filter fun i : U ↦ x i = 1
  have htA : t_x = A.card := Nat.cast_injective (R := ℝ)
    (by rw [htx, totalChar_def, binary_sum_eq_card_filter hx.1 Finset.univ])
  have hest : ∀ s : Finset U,
      htEstimator (srsPlan U n) x s = (Fintype.card U : ℝ) / (n : ℝ) * ((s ∩ A).card : ℝ) := by
    intro s; rw [htEstimator_def]
    have hterm : ∀ i ∈ s, x i / inclProb₁ (srsPlan U n) i =
        ((Fintype.card U : ℝ) / (n : ℝ)) * x i := fun i _ ↦ by
      rw [inclProb₁_srsPlan hn1 hnN i, div_div_eq_mul_div]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binary_sum_eq_card_filter hx.1 s]
    congr 1; exact congrArg Nat.cast (by congr 1; ext i; simp [A])
  rw [perturbedHTDensity_def]
  have hsum_pow :
      (∑ s : Finset U, srsPlan U n s * laplaceKernelDensity b (z - htEstimator (srsPlan U n) x s)) =
        ∑ s ∈ (Finset.univ : Finset U).powersetCard n,
          ((Nat.choose (Fintype.card U) n : ℝ))⁻¹ *
            laplaceKernelDensity b (z - (Fintype.card U : ℝ) / (n : ℝ) * ((s ∩ A).card : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [srsPlan_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_powersetCard.mp hs).2 h),
        hest]
    · intro s _ hnot
      have hne : s.card ≠ n :=
        fun hc ↦ hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hc⟩)
      rw [srsPlan_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  rw [hsum_pow, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range (n + 1)) (g := fun s : Finset U ↦ (s ∩ A).card)
    (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.mem_powersetCard.mp hs).2)))]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyn : y ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  have hcongr_y :
      (∑ s ∈ ((Finset.univ : Finset U).powersetCard n).filter (fun s ↦ (s ∩ A).card = y),
        ((Nat.choose (Fintype.card U) n : ℝ))⁻¹ *
          laplaceKernelDensity b (z - (Fintype.card U : ℝ) / (n : ℝ) * ((s ∩ A).card : ℝ))) =
        (#(((Finset.univ : Finset U).powersetCard n).filter fun s ↦ (s ∩ A).card = y) : ℝ) *
          (((Nat.choose (Fintype.card U) n : ℝ))⁻¹ *
            laplaceKernelDensity b (z - (Fintype.card U : ℝ) / (n : ℝ) * (y : ℝ))) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [hcongr_y, card_powersetCard_inter_eq A n y hyn, ← htA, hypergeomWeight_def, Nat.cast_mul,
    div_eq_mul_inv]
  ring

/-- Restricted support version of `srs_binary_density_eq_hypergeom` over
`Finset.Icc (max 0 (n + t_x - Fintype.card U)) (min t_x n)`. -/
theorem srs_binary_density_eq_hypergeom_Icc {U : Type*} [Fintype U]
    {n m_t M_t : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U)
    {x : U → ℝ} (hx : x ∈ binaryDomain U m_t M_t) {t_x : ℕ} (htx : (t_x : ℝ) = totalChar x)
    (b z : ℝ) :
    perturbedHTDensity (srsPlan U n) b x z =
      ∑ y ∈ Finset.Icc (max 0 (n + t_x - Fintype.card U)) (min t_x n),
        laplaceKernelDensity b (z - (Fintype.card U : ℝ) / (n : ℝ) * (y : ℝ)) *
          hypergeomWeight (Fintype.card U) n t_x y := by
  classical
  have htN : t_x ≤ Fintype.card U := Nat.cast_le.mp (by
    rw [htx, totalChar_def, binary_sum_eq_card_filter hx.1 Finset.univ]
    exact Nat.cast_le.mpr (Finset.card_le_univ _))
  rw [srs_binary_density_eq_hypergeom hn1 hnN hx htx b z]; symm
  refine Finset.sum_subset (fun y hy ↦ Finset.mem_range.mpr (by
    rw [Finset.mem_Icc] at hy; omega)) fun y hy hnot ↦ ?_
  rw [hypergeomWeight_eq_zero_of_notMem_Icc htN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) hnot,
    mul_zero]

/-! ### 2. Result 8: Exact `δ_{Z_0, X}(ε)` for SRS on binary data -/

private lemma exists_binary_pair_of_counts {U : Type*} [Fintype U]
    {m_t M_t : ℕ} (t_x t'_x : ℕ) (hMN : M_t ≤ Fintype.card U)
    (ht1 : m_t ≤ t_x) (ht2 : t_x ≤ M_t) (ht'1 : m_t ≤ t'_x) (ht'2 : t'_x ≤ M_t)
    (hadj : Int.natAbs ((t_x : ℤ) - (t'_x : ℤ)) ≤ 1) :
    ∃ x ∈ binaryDomain U m_t M_t, ∃ x' ∈ binaryDomain U m_t M_t,
      hammingDist x x' ≤ 1 ∧ (t_x : ℝ) = totalChar x ∧ (t'_x : ℝ) = totalChar x' := by
  classical
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let vec : ℕ → U → ℝ := fun k i ↦ if (e i).1 < k then 1 else 0
  have hvec_tot : ∀ k : ℕ, k ≤ Fintype.card U → (k : ℝ) = totalChar (vec k) := by
    intro k hk
    have hbin : ∀ i : U, vec k i ∈ ({0, 1} : Set ℝ) := fun i ↦ by
      dsimp only [vec]; split_ifs <;> simp
    rw [totalChar_def, binary_sum_eq_card_filter hbin Finset.univ]; congr 1
    have hcard : (Finset.univ.filter fun i : U ↦ vec k i = 1).card =
        (Finset.univ.filter fun a : Fin (Fintype.card U) ↦ a.1 < k).card :=
      Finset.card_bij (fun i _ ↦ e i)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, vec] at hi ⊢
          by_contra hnot; simp [hnot] at hi)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun a ha ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact ⟨e.symm a, by simp [vec, ha], e.apply_symm_apply a⟩)
    have hfin : (Finset.univ.filter fun a : Fin (Fintype.card U) ↦ a.1 < k) =
        (Finset.range k).attachFin (fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hk) := by
      ext a; simp
    rw [hcard, hfin, Finset.card_attachFin, Finset.card_range]
  have hvec_mem : ∀ k : ℕ, k ≤ Fintype.card U → m_t ≤ k → k ≤ M_t →
      vec k ∈ binaryDomain U m_t M_t := fun k hk h1 h2 ↦ by
    rw [mem_binaryDomain_iff, ← hvec_tot k hk]
    exact ⟨fun i ↦ by dsimp only [vec]; split_ifs <;> simp,
      ⟨Nat.cast_le.mpr h1, Nat.cast_le.mpr h2⟩⟩
  have hvec_dist : ∀ k : ℕ, k + 1 ≤ Fintype.card U → hammingDist (vec k) (vec (k + 1)) ≤ 1 := by
    intro k hk; let i₀ : U := e.symm ⟨k, hk⟩
    have hsub : (Finset.univ.filter fun i : U ↦ vec k i ≠ vec (k + 1) i) ⊆ {i₀} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      by_contra hne
      have hval : (e i).1 ≠ k :=
        fun hv ↦ hne (e.injective (by simp [i₀, Fin.ext_iff, hv]))
      dsimp only [vec] at hi
      by_cases hlt : (e i).1 < k
      · simp [hlt, Nat.lt_succ_of_lt hlt] at hi
      · simp [hlt, show ¬ (e i).1 < k + 1 by omega] at hi
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton i₀)
  refine ⟨vec t_x, hvec_mem t_x (ht2.trans hMN) ht1 ht2,
    vec t'_x, hvec_mem t'_x (ht'2.trans hMN) ht'1 ht'2, ?_,
    hvec_tot t_x (ht2.trans hMN), hvec_tot t'_x (ht'2.trans hMN)⟩
  rcases (by omega : t'_x = t_x ∨ t'_x = t_x + 1 ∨ t_x = t'_x + 1) with rfl | rfl | rfl
  · simp
  · exact hvec_dist t_x (ht'2.trans hMN)
  · rw [hammingDist_comm]; exact hvec_dist t'_x (ht2.trans hMN)

private lemma srs_binary_density_zero_at_grid {U : Type*} [Fintype U]
    {n m_t M_t : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U)
    {x : U → ℝ} (hx : x ∈ binaryDomain U m_t M_t) {t_x : ℕ} (htx : (t_x : ℝ) = totalChar x)
    {k : ℕ} (hk : k ∈ Finset.range (n + 1)) :
    perturbedHTDensity (srsPlan U n) 0 x ((Fintype.card U : ℝ) / (n : ℝ) * (k : ℝ)) =
      hypergeomWeight (Fintype.card U) n t_x k := by
  classical
  have hfrac_ne : (Fintype.card U : ℝ) / (n : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [srs_binary_density_eq_hypergeom hn1 hnN hx htx 0, Finset.sum_eq_single k]
  · simp [laplaceKernelDensity_of_nonpos le_rfl]
  · intro y _ hyk; rw [laplaceKernelDensity_of_nonpos le_rfl]
    have hne : (Fintype.card U : ℝ) / (n : ℝ) * (k : ℝ) -
        (Fintype.card U : ℝ) / (n : ℝ) * (y : ℝ) ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hyk (Nat.cast_injective (mul_left_cancel₀ hfrac_ne heq)).symm
    simp [hne]
  · intro hnot; exact absurd hk hnot

private lemma srs_binary_hockeyStick_zero {U : Type*} [Fintype U]
    {n m_t M_t : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U)
    {x x' : U → ℝ} (hx : x ∈ binaryDomain U m_t M_t) (hx' : x' ∈ binaryDomain U m_t M_t)
    {t_x t'_x : ℕ} (htx : (t_x : ℝ) = totalChar x) (ht'x : (t'_x : ℝ) = totalChar x')
    (ε : ℝ) :
    hockeyStickAt (srsPlan U n) 0 ε x x' =
      ∑ y ∈ Finset.range (n + 1),
        max (hypergeomWeight (Fintype.card U) n t_x y -
          Real.exp ε * hypergeomWeight (Fintype.card U) n t'_x y) 0 := by
  classical
  have hfrac_ne : (Fintype.card U : ℝ) / (n : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  let f : ℕ → ℝ := fun k ↦ (Fintype.card U : ℝ) / (n : ℝ) * (k : ℝ)
  have hf_inj : Function.Injective f := fun a b hab ↦
    Nat.cast_injective (mul_left_cancel₀ hfrac_ne hab)
  let grid : Finset ℝ := (Finset.range (n + 1)).image f
  let supp : Finset ℝ :=
    Finset.univ.image (htEstimator (srsPlan U n) x) ∪
      Finset.univ.image (htEstimator (srsPlan U n) x')
  have hzero_grid : ∀ z : ℝ, z ∉ grid →
      max (perturbedHTDensity (srsPlan U n) 0 x z -
        Real.exp ε * perturbedHTDensity (srsPlan U n) 0 x' z) 0 = 0 := by
    intro z hz
    have hd : ∀ (w : U → ℝ), w ∈ binaryDomain U m_t M_t →
        ∀ t_w : ℕ, (t_w : ℝ) = totalChar w → perturbedHTDensity (srsPlan U n) 0 w z = 0 := by
      intro w hw t_w htw; rw [srs_binary_density_eq_hypergeom hn1 hnN hw htw 0 z]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [laplaceKernelDensity_of_nonpos le_rfl]
      have hne : z - f y ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hz (Finset.mem_image.mpr ⟨y, hy, heq.symm⟩)
      simp [f, hne]
    rw [hd x hx t_x htx, hd x' hx' t'_x ht'x]; simp
  have hzero_supp : ∀ z : ℝ, z ∉ supp →
      max (perturbedHTDensity (srsPlan U n) 0 x z -
        Real.exp ε * perturbedHTDensity (srsPlan U n) 0 x' z) 0 = 0 := by
    intro z hz
    have hd : ∀ w : U → ℝ, (∀ s : Finset U, htEstimator (srsPlan U n) w s ≠ z) →
        perturbedHTDensity (srsPlan U n) 0 w z = 0 := by
      intro w hw; rw [perturbedHTDensity_def]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [laplaceKernelDensity_of_nonpos le_rfl,
        ite_eq_right_iff.mpr (fun h ↦ absurd (sub_eq_zero.mp h).symm (hw s)), mul_zero]
    rw [hd x fun s h ↦
          hz (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, h⟩)),
      hd x' fun s h ↦
          hz (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, h⟩))]
    simp
  rw [hockeyStickAt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]; dsimp only
  calc ∑ z ∈ supp,
        max (perturbedHTDensity (srsPlan U n) 0 x z -
          Real.exp ε * perturbedHTDensity (srsPlan U n) 0 x' z) 0
      = ∑ z ∈ supp ∪ grid,
          max (perturbedHTDensity (srsPlan U n) 0 x z -
            Real.exp ε * perturbedHTDensity (srsPlan U n) 0 x' z) 0 :=
        Finset.sum_subset Finset.subset_union_left fun z _ hznot ↦ hzero_supp z hznot
    _ = ∑ z ∈ grid,
          max (perturbedHTDensity (srsPlan U n) 0 x z -
            Real.exp ε * perturbedHTDensity (srsPlan U n) 0 x' z) 0 :=
        (Finset.sum_subset Finset.subset_union_right fun z _ hznot ↦ hzero_grid z hznot).symm
    _ = ∑ y ∈ Finset.range (n + 1),
          max (perturbedHTDensity (srsPlan U n) 0 x (f y) -
            Real.exp ε * perturbedHTDensity (srsPlan U n) 0 x' (f y)) 0 :=
        Finset.sum_image fun a _ b _ hab ↦ hf_inj hab
    _ = ∑ y ∈ Finset.range (n + 1),
          max (hypergeomWeight (Fintype.card U) n t_x y -
            Real.exp ε * hypergeomWeight (Fintype.card U) n t'_x y) 0 :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [srs_binary_density_zero_at_grid hn1 hnN hx htx hy,
            srs_binary_density_zero_at_grid hn1 hnN hx' ht'x hy]

/-- Result 8 (`arXiv:2506.14620`, Section 2.3): exact expression for `δ_{Z_0, X}(ε)` under
simple random sampling without replacement of size `n` on binary data with totals in
`[m_t, M_t]`. -/
theorem result8_srs_binary_delta_zero {U : Type*} [Fintype U]
    {n m_t M_t : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U)
    (hmM : m_t < M_t) (hMN : M_t ≤ Fintype.card U) (ε : ℝ) :
    minDelta (binaryDomain U m_t M_t) (perturbedHTMeasure (srsPlan U n) 0) ε =
      sSup {d : ℝ | ∃ t_x t'_x : ℕ,
        m_t ≤ t_x ∧ t_x ≤ M_t ∧ m_t ≤ t'_x ∧ t'_x ≤ M_t ∧
        Int.natAbs ((t_x : ℤ) - (t'_x : ℤ)) ≤ 1 ∧
        d = ∑ y ∈ Finset.range (n + 1),
          max (hypergeomWeight (Fintype.card U) n t_x y -
            Real.exp ε * hypergeomWeight (Fintype.card U) n t'_x y) 0} := by
  classical
  have _ := hmM; have hp := isSamplingPlan_srsPlan (U := U) hnN
  refine congrArg sSup (Set.ext fun d ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, x', hx', hdist, rfl⟩
    obtain ⟨htx, ht'x, ht1, ht2, ht'1, ht'2, hadj⟩ := binary_count_bounds_and_adj hx hx' hdist
    refine ⟨_, _, ht1, ht2, ht'1, ht'2, hadj, ?_⟩
    rw [hockeyStickAt_eq_minDeltaPair hp le_rfl ε x x',
      srs_binary_hockeyStick_zero hn1 hnN hx hx' htx ht'x ε]
  · rintro ⟨t_x, t'_x, ht1, ht2, ht'1, ht'2, hadj, rfl⟩
    obtain ⟨x, hx, x', hx', hdist, htx, ht'x⟩ :=
      exists_binary_pair_of_counts t_x t'_x hMN ht1 ht2 ht'1 ht'2 hadj
    refine ⟨x, hx, x', hx', hdist, ?_⟩
    rw [hockeyStickAt_eq_minDeltaPair hp le_rfl ε x x',
      srs_binary_hockeyStick_zero hn1 hnN hx hx' htx ht'x ε]

/-! ### 3. Hypergeometric ratio identity and Result 9 -/

private lemma succ_choose_mul_sub_eq (a b : ℕ) (hb : b ≤ a) :
    (a + 1 - b) * Nat.choose (a + 1) b = (a + 1) * Nat.choose a b := by
  let m := a - b
  have ha : a = m + b := (Nat.sub_add_cancel hb).symm
  have hsym1 : (m + b + 1).choose b = (m + b + 1).choose (m + 1) := by
    have h := Nat.choose_symm (by omega : b ≤ m + b + 1)
    rw [show m + b + 1 - b = m + 1 by omega] at h; exact h.symm
  have hsym2 : (m + b).choose b = (m + b).choose m := by
    have h := Nat.choose_symm (by omega : b ≤ m + b)
    rw [show m + b - b = m by omega] at h; exact h.symm
  rw [show a + 1 - b = m + 1 by omega, ha, hsym1, hsym2, mul_comm (m + 1)]
  exact (Nat.add_one_mul_choose_eq (m + b) m).symm

/-- Ratio of adjacent hypergeometric weights (lines 807–811 of `article_en.tex`). -/
theorem hypergeom_adjacent_ratio {N n t_x z : ℕ}
    (htN : t_x + 1 ≤ N) (hnN : n ≤ N) (hz1 : 1 ≤ z) (hzn : z ≤ n)
    (hzt : z ≤ t_x) (hrem : n - z ≤ N - t_x - 1) (hnrem : n ≤ N - t_x) :
    hypergeomWeight N n t_x z / hypergeomWeight N n (t_x + 1) z =
      ((t_x + 1 - z : ℕ) : ℝ) * ((N - t_x : ℕ) : ℝ) /
        (((t_x + 1 : ℕ) : ℝ) * ((N - t_x - n + z : ℕ) : ℝ)) := by
  have _ := hz1; have _ := hzn
  have h1 := succ_choose_mul_sub_eq t_x z hzt
  have hsubN : N - (t_x + 1) = N - t_x - 1 := Nat.sub_sub N t_x 1
  have h2 := succ_choose_mul_sub_eq (N - (t_x + 1)) (n - z) (hsubN ▸ hrem)
  have ha1 : N - (t_x + 1) + 1 = N - t_x := by omega
  have hsub2 : N - t_x - (n - z) = N - t_x - n + z := by
    rw [← Nat.sub_add_comm hnrem, Nat.sub_sub_right _ hzn]
  rw [ha1] at h2; rw [hsub2] at h2
  have hnat :
      Nat.choose t_x z * Nat.choose (N - t_x) (n - z) * ((t_x + 1) * (N - t_x - n + z)) =
        (t_x + 1 - z) * (N - t_x) *
          (Nat.choose (t_x + 1) z * Nat.choose (N - (t_x + 1)) (n - z)) := by
    calc Nat.choose t_x z * Nat.choose (N - t_x) (n - z) * ((t_x + 1) * (N - t_x - n + z))
        = ((t_x + 1) * Nat.choose t_x z) * ((N - t_x - n + z) * Nat.choose (N - t_x) (n - z)) := by
          ring
      _ = ((t_x + 1 - z) * Nat.choose (t_x + 1) z) *
            ((N - t_x) * Nat.choose (N - (t_x + 1)) (n - z)) := by rw [← h1, ← h2]
      _ = (t_x + 1 - z) * (N - t_x) *
            (Nat.choose (t_x + 1) z * Nat.choose (N - (t_x + 1)) (n - z)) := by ring
  have hch_N : (Nat.choose N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
  have hden1 : hypergeomWeight N n (t_x + 1) z ≠ 0 := by
    rw [hypergeomWeight_def, Nat.cast_mul]
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (hsubN ▸ hrem)).ne')) hch_N
  have hden2 : (((t_x + 1 : ℕ) : ℝ) * ((N - t_x - n + z : ℕ) : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [div_eq_div_iff hden1 hden2, hypergeomWeight_def, hypergeomWeight_def]
  field_simp [hch_N]
  rw [mul_assoc]
  exact_mod_cast hnat

/-- Result 9 (`arXiv:2506.14620`, Section 2.3, degenerate regime): when
`min m_t (N - M_t) < n`, pure `(ε, 0)`-differential privacy fails (`ε_{Z_0, X}(0) = +∞`). -/
theorem result9_srs_binary_eps_zero_eq_top {U : Type*} [Fintype U]
    {n m_t M_t : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U)
    (hmM : m_t < M_t) (hMN : M_t ≤ Fintype.card U)
    (hlt : min m_t (Fintype.card U - M_t) < n) :
    minEps (binaryDomain U m_t M_t) (perturbedHTMeasure (srsPlan U n) 0) 0 = ⊤ := by
  classical
  have hp := isSamplingPlan_srsPlan (U := U) hnN; rw [eq_top_iff]
  rcases min_lt_iff.mp hlt with hmt | hMt
  · obtain ⟨x, hx, x', hx', hdist, htx, ht'x⟩ :=
      exists_binary_pair_of_counts (m_t + 1) m_t hMN (by omega) (by omega) le_rfl hmM.le (by omega)
    refine le_sSup ⟨x, hx, x', hx', hdist, ?_⟩; symm
    refine result5_eps_ht_laplace_at_delta_zero_of_not_subset hp x x' fun hsub ↦ ?_
    have hy_mem : m_t + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hz₀_in : (Fintype.card U : ℝ) / (n : ℝ) * ((m_t + 1 : ℕ) : ℝ) ∈
        perturbedHTSupport (srsPlan U n) 0 x := by
      rw [mem_perturbedHTSupport_iff, srs_binary_density_zero_at_grid hn1 hnN hx htx hy_mem,
        hypergeomWeight_def]
      exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos le_rfl)
        (Nat.choose_pos (by omega)))) (Nat.cast_pos.mpr (Nat.choose_pos hnN))
    have hz₀_out := hsub hz₀_in
    rw [mem_perturbedHTSupport_iff, srs_binary_density_zero_at_grid hn1 hnN hx' ht'x hy_mem,
      hypergeomWeight_def, Nat.choose_eq_zero_of_lt (by omega : m_t < m_t + 1)] at hz₀_out
    simp at hz₀_out
  · obtain ⟨x, hx, x', hx', hdist, htx, ht'x⟩ :=
      exists_binary_pair_of_counts (M_t - 1) M_t hMN (by omega) (by omega) hmM.le le_rfl (by omega)
    refine le_sSup ⟨x, hx, x', hx', hdist, ?_⟩; symm
    refine result5_eps_ht_laplace_at_delta_zero_of_not_subset hp x x' fun hsub ↦ ?_
    let y₀ : ℕ := n - (Fintype.card U - M_t + 1)
    have hy₀_mem : y₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hz₀_in : (Fintype.card U : ℝ) / (n : ℝ) * (y₀ : ℝ) ∈
        perturbedHTSupport (srsPlan U n) 0 x := by
      rw [mem_perturbedHTSupport_iff, srs_binary_density_zero_at_grid hn1 hnN hx htx hy₀_mem,
        hypergeomWeight_def]
      exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos (by omega : y₀ ≤ M_t - 1))
        (Nat.choose_pos (by omega : n - y₀ ≤ Fintype.card U - (M_t - 1)))))
        (Nat.cast_pos.mpr (Nat.choose_pos hnN))
    have hz₀_out := hsub hz₀_in
    rw [mem_perturbedHTSupport_iff, srs_binary_density_zero_at_grid hn1 hnN hx' ht'x hy₀_mem,
      hypergeomWeight_def,
      Nat.choose_eq_zero_of_lt (by omega : Fintype.card U - M_t < n - y₀)] at hz₀_out
    simp at hz₀_out

/-- Result 9 (`arXiv:2506.14620`, Section 2.3, non-degenerate regime): when
`n ≤ min m_t (N - M_t)`, exact pure differential privacy loss `ε_{Z_0, X}(0)`. -/
theorem result9_srs_binary_eps_zero_of_ge {U : Type*} [Fintype U]
    {n m_t M_t : ℕ} (hn1 : 1 ≤ n) (hmM : m_t < M_t) (hMN : M_t ≤ Fintype.card U)
    (hge : n ≤ min m_t (Fintype.card U - M_t)) :
    minEps (binaryDomain U m_t M_t) (perturbedHTMeasure (srsPlan U n) 0) 0 =
      (Real.log (max
        (((Fintype.card U - M_t + 1 : ℕ) : ℝ) / ((Fintype.card U - M_t + 1 - n : ℕ) : ℝ))
        (((m_t + 1 : ℕ) : ℝ) / ((m_t + 1 - n : ℕ) : ℝ))) : EReal) := by
  classical
  let N := Fintype.card U
  have hnm : n ≤ m_t := (le_min_iff.mp hge).1
  have hnNM : n ≤ N - M_t := (le_min_iff.mp hge).2
  have hnN : n ≤ N := by omega
  have hp := isSamplingPlan_srsPlan (U := U) hnN
  let R₁ : ℝ := ((N - M_t + 1 : ℕ) : ℝ) / ((N - M_t + 1 - n : ℕ) : ℝ)
  let R₂ : ℝ := ((m_t + 1 : ℕ) : ℝ) / ((m_t + 1 - n : ℕ) : ℝ)
  let B : ℝ := max R₁ R₂
  have hB_ge_one : 1 ≤ B := le_trans
    ((one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega)))
    (le_max_left R₁ R₂)
  have hw_pos : ∀ (t y : ℕ), m_t ≤ t → t ≤ M_t → y ≤ n → 0 < hypergeomWeight N n t y :=
    fun t y ht1 ht2 hyn ↦ div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos (by omega))
      (Nat.choose_pos (by omega)))) (Nat.cast_pos.mpr (Nat.choose_pos hnN))
  let f : ℕ → ℝ := fun k ↦ (N : ℝ) / (n : ℝ) * (k : ℝ)
  have hsupp_eq : ∀ {w : U → ℝ} (hw : w ∈ binaryDomain U m_t M_t) {t_w : ℕ},
      (t_w : ℝ) = totalChar w → m_t ≤ t_w → t_w ≤ M_t →
      perturbedHTSupport (srsPlan U n) 0 w = ((Finset.range (n + 1)).image f : Set ℝ) := by
    intro w hw t_w htw ht1 ht2; ext z
    rw [mem_perturbedHTSupport_iff, Finset.mem_coe, Finset.mem_image]; constructor
    · intro hpos; by_contra hnot
      rw [srs_binary_density_eq_hypergeom hn1 hnN hw htw 0 z] at hpos
      have h0 : ∑ y ∈ Finset.range (n + 1),
          laplaceKernelDensity 0 (z - f y) * hypergeomWeight N n t_w y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          rw [laplaceKernelDensity_of_nonpos le_rfl]
          have hne : z - f y ≠ 0 := sub_ne_zero.mpr fun heq ↦ hnot ⟨y, hy, heq.symm⟩
          simp [hne]
      linarith
    · rintro ⟨y, hy, rfl⟩; rw [srs_binary_density_zero_at_grid hn1 hnN hw htw hy]
      exact hw_pos t_w y ht1 ht2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy))
  have hratio_zero_adj : ∀ t : ℕ, t + 1 ≤ N → n ≤ N - (t + 1) →
      hypergeomWeight N n t 0 / hypergeomWeight N n (t + 1) 0 =
        ((N - t : ℕ) : ℝ) / ((N - t - n : ℕ) : ℝ) := by
    intro t htN hrem0
    rw [hypergeomWeight_def, hypergeomWeight_def, Nat.choose_zero_right, Nat.choose_zero_right,
      one_mul, one_mul, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne')]
    have h := succ_choose_mul_sub_eq (N - (t + 1)) n hrem0
    have ha1 : N - (t + 1) + 1 = N - t := by omega
    rw [ha1] at h; simp only [Nat.sub_zero]
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hrem0).ne')
      (Nat.cast_ne_zero.mpr (by omega))]
    exact_mod_cast (show (N - t).choose n * (N - t - n) = (N - t) * (N - (t + 1)).choose n by
      linarith [h])
  have hdiv_mono : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      ((b + n : ℕ) : ℝ) / (b : ℝ) ≤ ((a + n : ℕ) : ℝ) / (a : ℝ) := by
    intro a b ha1 hab
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast (by nlinarith : (b + n) * a ≤ (a + n) * b)
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_; rintro e ⟨x, hx, x', hx', hdist, rfl⟩
    obtain ⟨htx, ht'x, ht1, ht2, ht'1, ht'2, hadj⟩ := binary_count_bounds_and_adj hx hx' hdist
    set t_x := (Finset.univ.filter fun i : U ↦ x i = 1).card
    set t'_x := (Finset.univ.filter fun i : U ↦ x' i = 1).card
    have hsx := hsupp_eq hx htx ht1 ht2; have hsx' := hsupp_eq hx' ht'x ht'1 ht'2
    rw [result5_eps_ht_laplace_at_delta_zero hp le_rfl x x' (Or.inr (hsx.trans hsx'.symm).subset),
      EReal.coe_le_coe_iff]
    refine Real.log_le_log ?_ ?_
    · rw [hsx]
      have hz₀ : f 0 ∈ ((Finset.range (n + 1)).image f : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)))
      have hr_pos : 0 < perturbedHTDensity (srsPlan U n) 0 x (f 0) /
          perturbedHTDensity (srsPlan U n) 0 x' (f 0) := by
        rw [srs_binary_density_zero_at_grid hn1 hnN hx htx (Finset.mem_range.mpr (by omega)),
          srs_binary_density_zero_at_grid hn1 hnN hx' ht'x (Finset.mem_range.mpr (by omega))]
        exact div_pos (hw_pos t_x 0 ht1 ht2 (Nat.zero_le n))
          (hw_pos t'_x 0 ht'1 ht'2 (Nat.zero_le n))
      refine lt_of_lt_of_le hr_pos (le_csSup ?_ ⟨f 0, hz₀, rfl⟩)
      exact ((Finset.range (n + 1)).image f).finite_toSet.image
        (fun z ↦ perturbedHTDensity (srsPlan U n) 0 x z /
          perturbedHTDensity (srsPlan U n) 0 x' z) |>.subset
        (by rintro r ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩) |>.bddAbove
    · refine csSup_le ?_ ?_
      · rw [hsx]; exact ⟨_, ⟨f 0, Finset.mem_coe.mpr
          (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))), rfl⟩⟩
      · rintro r ⟨z, hz, rfl⟩; rw [hsx, Finset.mem_coe, Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        have hyn : y ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
        rw [srs_binary_density_zero_at_grid hn1 hnN hx htx hy,
          srs_binary_density_zero_at_grid hn1 hnN hx' ht'x hy]
        rcases (by omega : t'_x = t_x ∨ t'_x = t_x + 1 ∨ t_x = t'_x + 1) with heq | hsucc | hpred
        · rw [heq, div_self (ne_of_gt (hw_pos t_x y ht1 ht2 hyn))]; exact hB_ge_one
        · rw [hsucc]; refine le_trans ?_ (le_max_left R₁ R₂)
          have hle_y0 : hypergeomWeight N n t_x y / hypergeomWeight N n (t_x + 1) y ≤
              ((N - t_x : ℕ) : ℝ) / ((N - t_x - n : ℕ) : ℝ) := by
            by_cases hy0 : y = 0
            · subst hy0; rw [hratio_zero_adj t_x (by omega) (by omega)]
            · rw [hypergeom_adjacent_ratio (by omega) hnN (by omega) hyn (by omega) (by omega)
                (by omega)]
              calc ((t_x + 1 - y : ℕ) : ℝ) * ((N - t_x : ℕ) : ℝ) /
                      (((t_x + 1 : ℕ) : ℝ) * ((N - t_x - n + y : ℕ) : ℝ))
                  ≤ ((t_x + 1 : ℕ) : ℝ) * ((N - t_x : ℕ) : ℝ) /
                      (((t_x + 1 : ℕ) : ℝ) * ((N - t_x - n : ℕ) : ℝ)) :=
                    div_le_div₀ (by positivity)
                      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
                      (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
                      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
                _ = ((N - t_x : ℕ) : ℝ) / ((N - t_x - n : ℕ) : ℝ) :=
                    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))
          refine le_trans hle_y0 ?_
          have hm1 : N - M_t + 1 - n + n = N - M_t + 1 := Nat.sub_add_cancel (by omega)
          have hm2 : N - t_x - n + n = N - t_x := Nat.sub_add_cancel (by omega)
          have hmono := hdiv_mono (N - M_t + 1 - n) (N - t_x - n) (by omega) (by omega)
          rwa [hm1, hm2] at hmono
        · rw [hpred]; refine le_trans ?_ (le_max_right R₁ R₂)
          have hle_yn : hypergeomWeight N n (t'_x + 1) y / hypergeomWeight N n t'_x y ≤
              ((t'_x + 1 : ℕ) : ℝ) / ((t'_x + 1 - n : ℕ) : ℝ) := by
            by_cases hy0 : y = 0
            · subst hy0; rw [← inv_div, hratio_zero_adj t'_x (by omega) (by omega), inv_div]
              exact le_trans
                ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega)))
                ((one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega)))
            · rw [← inv_div, hypergeom_adjacent_ratio (by omega) hnN (by omega) hyn (by omega)
                (by omega) (by omega), inv_div]
              calc ((t'_x + 1 : ℕ) : ℝ) * ((N - t'_x - n + y : ℕ) : ℝ) /
                      (((t'_x + 1 - y : ℕ) : ℝ) * ((N - t'_x : ℕ) : ℝ))
                  ≤ ((t'_x + 1 : ℕ) : ℝ) * ((N - t'_x : ℕ) : ℝ) /
                      (((t'_x + 1 - n : ℕ) : ℝ) * ((N - t'_x : ℕ) : ℝ)) :=
                    div_le_div₀ (by positivity)
                      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
                      (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
                      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
                _ = ((t'_x + 1 : ℕ) : ℝ) / ((t'_x + 1 - n : ℕ) : ℝ) :=
                    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (by omega))
          refine le_trans hle_yn ?_
          have hm1 : m_t + 1 - n + n = m_t + 1 := Nat.sub_add_cancel (by omega)
          have hm2 : t'_x + 1 - n + n = t'_x + 1 := Nat.sub_add_cancel (by omega)
          have hmono := hdiv_mono (m_t + 1 - n) (t'_x + 1 - n) (by omega) (by omega)
          rwa [hm1, hm2] at hmono
  · have hbound : ∀ (t_a t_b y : ℕ),
        m_t ≤ t_a → t_a ≤ M_t → m_t ≤ t_b → t_b ≤ M_t →
        Int.natAbs ((t_a : ℤ) - (t_b : ℤ)) ≤ 1 → y ≤ n →
        (Real.log (hypergeomWeight N n t_a y / hypergeomWeight N n t_b y) : EReal) ≤
          minEps (binaryDomain U m_t M_t) (perturbedHTMeasure (srsPlan U n) 0) 0 := by
      intro t_a t_b y hta1 hta2 htb1 htb2 hadj hyn
      obtain ⟨x, hx, x', hx', hdist, htx, ht'x⟩ :=
        exists_binary_pair_of_counts t_a t_b hMN hta1 hta2 htb1 htb2 hadj
      have hsx := hsupp_eq hx htx hta1 hta2; have hsx' := hsupp_eq hx' ht'x htb1 htb2
      refine le_trans ?_ (le_sSup ⟨x, hx, x', hx', hdist, rfl⟩)
      rw [result5_eps_ht_laplace_at_delta_zero hp le_rfl x x' (Or.inr (hsx.trans hsx'.symm).subset),
        EReal.coe_le_coe_iff]
      have hy_mem : y ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hb_bdd : BddAbove {r : ℝ | ∃ z ∈ perturbedHTSupport (srsPlan U n) 0 x,
          r = perturbedHTDensity (srsPlan U n) 0 x z /
            perturbedHTDensity (srsPlan U n) 0 x' z} := by
        rw [hsx]
        exact ((Finset.range (n + 1)).image f).finite_toSet.image
          (fun z ↦ perturbedHTDensity (srsPlan U n) 0 x z /
            perturbedHTDensity (srsPlan U n) 0 x' z) |>.subset
          (by rintro r ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩) |>.bddAbove
      refine Real.log_le_log
        (div_pos (hw_pos t_a y hta1 hta2 hyn) (hw_pos t_b y htb1 htb2 hyn)) ?_
      rw [← srs_binary_density_zero_at_grid hn1 hnN hx htx hy_mem,
        ← srs_binary_density_zero_at_grid hn1 hnN hx' ht'x hy_mem]
      exact le_csSup hb_bdd ⟨f y, hsx ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem f hy_mem), rfl⟩
    have hR₁_le : (Real.log R₁ : EReal) ≤
        minEps (binaryDomain U m_t M_t) (perturbedHTMeasure (srsPlan U n) 0) 0 := by
      have h1 :=
        hbound (M_t - 1) M_t 0 (by omega) (by omega) hmM.le le_rfl (by omega) (Nat.zero_le n)
      have heq1 : hypergeomWeight N n (M_t - 1) 0 / hypergeomWeight N n M_t 0 = R₁ := by
        have hr := hratio_zero_adj (M_t - 1) (by omega) (by omega)
        rw [show M_t - 1 + 1 = M_t by omega] at hr; rw [hr]; dsimp only [R₁]; congr 2 <;> omega
      rwa [heq1] at h1
    have hR₂_le : (Real.log R₂ : EReal) ≤
        minEps (binaryDomain U m_t M_t) (perturbedHTMeasure (srsPlan U n) 0) 0 := by
      have h2 := hbound (m_t + 1) m_t n (by omega) (by omega) le_rfl hmM.le (by omega) le_rfl
      have heq2 : hypergeomWeight N n (m_t + 1) n / hypergeomWeight N n m_t n = R₂ := by
        have hsubN : N - m_t - n + n = N - m_t := Nat.sub_add_cancel (by omega)
        rw [← inv_div, hypergeom_adjacent_ratio (by omega) hnN hn1 le_rfl hnm (by omega) (by omega),
          inv_div, hsubN]
        exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (by omega))
      rwa [heq2] at h2
    rcases le_total R₁ R₂ with h12 | h21
    · rw [show (Real.log B : EReal) = (Real.log R₂ : EReal) by
        rw [show B = R₂ from max_eq_right h12]]
      exact hR₂_le
    · rw [show (Real.log B : EReal) = (Real.log R₁ : EReal) by
        rw [show B = R₁ from max_eq_left h21]]
      exact hR₁_le

/-- Result 8 (`arXiv:2506.14620`, Section 2.3): formulation indexed by adjacent population totals
`(t_x, t'_x) ∈ H₁^t(X)` matching line 771 of `article_en.tex`. -/
theorem result8_srs_binary_delta_zero_eq_adjacentTotals {U : Type*} [Fintype U]
    {n m_t M_t : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ Fintype.card U)
    (hmM : m_t < M_t) (hMN : M_t ≤ Fintype.card U) (ε : ℝ) :
    minDelta (binaryDomain U m_t M_t) (perturbedHTMeasure (srsPlan U n) 0) ε =
      sSup {d : ℝ | ∃ r ∈ adjacentTotals (binaryDomain U m_t M_t),
        ∃ t_x t'_x : ℕ, (t_x : ℝ) = r.1 ∧ (t'_x : ℝ) = r.2 ∧
          d = ∑ y ∈ Finset.range (n + 1),
            max (hypergeomWeight (Fintype.card U) n t_x y -
              Real.exp ε * hypergeomWeight (Fintype.card U) n t'_x y) 0} := by
  rw [result8_srs_binary_delta_zero hn1 hnN hmM hMN ε]
  refine congrArg sSup (Set.ext fun d ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t_x, t'_x, ht1, ht2, ht'1, ht'2, hadj, hd⟩
    obtain ⟨x, hx, x', hx', hdist, htx, ht'x⟩ :=
      exists_binary_pair_of_counts t_x t'_x hMN ht1 ht2 ht'1 ht'2 hadj
    exact ⟨((t_x : ℝ), (t'_x : ℝ)), ⟨(x, x'), ⟨hx, hx', hdist⟩, Prod.ext htx ht'x⟩,
      t_x, t'_x, rfl, rfl, hd⟩
  · rintro ⟨r, ⟨q, ⟨hq1, hq2, hdist⟩, rfl⟩, t_x, t'_x, htx_eq, ht'x_eq, hd⟩
    obtain ⟨hc1, hc2, ht1, ht2, ht'1, ht'2, hadj⟩ := binary_count_bounds_and_adj hq1 hq2 hdist
    have heq1 : t_x = (Finset.univ.filter fun i : U ↦ q.1 i = 1).card :=
      Nat.cast_injective (R := ℝ) (htx_eq.trans hc1.symm)
    have heq2 : t'_x = (Finset.univ.filter fun i : U ↦ q.2 i = 1).card :=
      Nat.cast_injective (R := ℝ) (ht'x_eq.trans hc2.symm)
    subst heq1; subst heq2
    exact ⟨_, _, ht1, ht2, ht'1, ht'2, hadj, hd⟩

/-- Sharp equivalence for equality of consecutive hypergeometric supports (repairing the `max`
typographical error at line 806 of `article_en.tex`). -/
theorem srs_binary_support_eq_iff {N n t_x : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (htN : t_x + 1 ≤ N) :
    Finset.Icc (max 0 (n + t_x - N)) (min n t_x) =
      Finset.Icc (max 0 (n + (t_x + 1) - N)) (min n (t_x + 1)) ↔
        n ≤ min (N - 1 - t_x) t_x := by
  have hle1 : max 0 (n + t_x - N) ≤ min n t_x := by omega
  have hle2 : max 0 (n + (t_x + 1) - N) ≤ min n (t_x + 1) := by omega
  constructor
  · intro heq
    have hmem1 : max 0 (n + t_x - N) ∈
        Finset.Icc (max 0 (n + (t_x + 1) - N)) (min n (t_x + 1)) :=
      heq ▸ Finset.left_mem_Icc.mpr hle1
    have hmem2 : max 0 (n + (t_x + 1) - N) ∈
        Finset.Icc (max 0 (n + t_x - N)) (min n t_x) :=
      heq.symm ▸ Finset.left_mem_Icc.mpr hle2
    have hmem3 : min n t_x ∈
        Finset.Icc (max 0 (n + (t_x + 1) - N)) (min n (t_x + 1)) :=
      heq ▸ Finset.right_mem_Icc.mpr hle1
    have hmem4 : min n (t_x + 1) ∈
        Finset.Icc (max 0 (n + t_x - N)) (min n t_x) :=
      heq.symm ▸ Finset.right_mem_Icc.mpr hle2
    rw [Finset.mem_Icc] at hmem1 hmem2 hmem3 hmem4
    omega
  · intro hle
    have hlow : max 0 (n + t_x - N) = max 0 (n + (t_x + 1) - N) := by omega
    have hhigh : min n t_x = min n (t_x + 1) := by omega
    rw [hlow, hhigh]

/-- Explicit witness `(N, n, t_x) = (10, 3, 1)` refuting the `max` typographical error at line 806
of `article_en.tex`. -/
theorem counterexample_srs_support_max_typo :
    3 ≤ max (10 - 1 - 1) 1 ∧
      Finset.Icc (max 0 (3 + 1 - 10)) (min 3 1) ≠
        Finset.Icc (max 0 (3 + (1 + 1) - 10)) (min 3 (1 + 1)) := by
  decide

end Papers.arxiv_2506_14620
