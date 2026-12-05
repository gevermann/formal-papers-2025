module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Cesar dos Santos Filho, "Regular
   orders on triangular fuzzy numbers and the weak law of trichotomy", arXiv:2504.21001 (v1),
   https://arxiv.org/abs/2504.21001v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21001.AbsoluteValue

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference Equations and Double-Margin Ball Characterizations

This module formalizes fuzzy difference equations and order-interval characterizations of open and
closed fuzzy balls under double margin bounds in Section 3.3 of arXiv:2504.21001v1.

## Main declarations

- `TriangularFuzzy.lem_SolucoesEquacoesDiferencas_i`,
  `TriangularFuzzy.sub_eq_iff_coords_of_margins`,
  `TriangularFuzzy.lem_SolucoesEquacoesDiferencas_ii`,
  `TriangularFuzzy.sub_right_eq_iff_coords_of_margins`: solvability and unique formulas for
  triangular fuzzy difference equations (`lem:SolucoesEquacoesDiferencas`).
- `TriangularFuzzy.fuzzyAbs_sub_eq_iff_of_mem_zeroSymmSet`,
  `TriangularFuzzy.closedFuzzyBall_eq_of_mem_zeroSymmSet`,
  `TriangularFuzzy.openFuzzyBall_eq_of_mem_zeroSymmSet`,
  `TriangularFuzzy.fuzzyAbs_sub_eq_iff_of_not_mem_zeroSymmSet`,
  `TriangularFuzzy.closedFuzzyBall_eq_of_not_mem_zeroSymmSet`,
  `TriangularFuzzy.openFuzzyBall_eq_of_not_mem_zeroSymmSet`,
  `TriangularFuzzy.closedFuzzyBall_eq_empty_of_mem_zeroSymmSet_of_gt`,
  `TriangularFuzzy.center_not_mem_closedFuzzyBall_of_mem_zeroSymmSet`: interval characterizations of
  balls under double margin bounds (`thm:BolaseIntervalos1`) and associated remarks.

## Source correspondence

Formalizes `lem:SolucoesEquacoesDiferencas` (L1001-1031) and `thm:BolaseIntervalos1` with its
remarks (L1037-1120) of arXiv:2504.21001v1.
-/

namespace Papers.arxiv_2504_21001

public section

namespace TriangularFuzzy

private lemma not_mem_nullifyingSet_zero_of_strictPos
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    {γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet) :
    γ ∉ nullifyingSet 0 := by
  have hγ_ne0 : γ ≠ 0 := fun h0 ↦ ((Order.strictPart_iff).mp hγ).2 (h0 ▸ refl_of r 0)
  rw [nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff, not_or]
  exact ⟨hγnI, hγ_ne0⟩

/-! ### Difference Equations (`lem:SolucoesEquacoesDiferencas`) -/

/-- Existence criterion for `β - α = γ` (`lem:SolucoesEquacoesDiferencas` (i)). -/
theorem lem_SolucoesEquacoesDiferencas_i (β γ : TriangularFuzzy) :
    (∃ α : TriangularFuzzy, β - α = γ) ↔
      β.mid - β.lo ≤ γ.mid - γ.lo ∧ β.hi - β.mid ≤ γ.hi - γ.mid := by
  constructor
  · rintro ⟨α, rfl⟩
    simp only [lo_sub, mid_sub, hi_sub]
    exact ⟨by linarith [α.mid_le_hi], by linarith [α.lo_le_mid]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo)
      (by linarith) (by linarith), ?_⟩
    exact ext_coords (by simp only [lo_sub, hi_triangular]; ring)
      (by simp only [mid_sub, mid_triangular]; ring)
      (by simp only [hi_sub, lo_triangular]; ring)

/-- Unique coordinate formula for solutions of `β - α = γ` under the margin bounds. -/
theorem sub_eq_iff_coords_of_margins {β γ : TriangularFuzzy}
    (h1 : β.mid - β.lo ≤ γ.mid - γ.lo) (h2 : β.hi - β.mid ≤ γ.hi - γ.mid)
    (α : TriangularFuzzy) :
    β - α = γ ↔
      α = triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo)
        (by linarith) (by linarith) := by
  constructor
  · intro heq
    have hlo := congrArg lo heq
    have hmid := congrArg mid heq
    have hhi := congrArg hi heq
    simp only [lo_sub, mid_sub, hi_sub] at hlo hmid hhi
    exact ext_coords (by simp; linarith) (by simp; linarith) (by simp; linarith)
  · rintro rfl
    exact ext_coords (by simp only [lo_sub, hi_triangular]; ring)
      (by simp only [mid_sub, mid_triangular]; ring)
      (by simp only [hi_sub, lo_triangular]; ring)

/-- Existence criterion for `α - β = γ` (`lem:SolucoesEquacoesDiferencas` (ii)). -/
theorem lem_SolucoesEquacoesDiferencas_ii (β γ : TriangularFuzzy) :
    (∃ α : TriangularFuzzy, α - β = γ) ↔
      β.mid - β.lo ≤ γ.hi - γ.mid ∧ β.hi - β.mid ≤ γ.mid - γ.lo := by
  constructor
  · rintro ⟨α, rfl⟩
    simp only [lo_sub, mid_sub, hi_sub]
    exact ⟨by linarith [α.mid_le_hi], by linarith [α.lo_le_mid]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi)
      (by linarith) (by linarith), ?_⟩
    exact ext_coords (by simp only [lo_sub, lo_triangular]; ring)
      (by simp only [mid_sub, mid_triangular]; ring)
      (by simp only [hi_sub, hi_triangular]; ring)

/-- Unique coordinate formula for solutions of `α - β = γ` under the margin bounds. -/
theorem sub_right_eq_iff_coords_of_margins {β γ : TriangularFuzzy}
    (h1 : β.mid - β.lo ≤ γ.hi - γ.mid) (h2 : β.hi - β.mid ≤ γ.mid - γ.lo)
    (α : TriangularFuzzy) :
    α - β = γ ↔
      α = triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi)
        (by linarith) (by linarith) := by
  constructor
  · intro heq
    have hlo := congrArg lo heq
    have hmid := congrArg mid heq
    have hhi := congrArg hi heq
    simp only [lo_sub, mid_sub, hi_sub] at hlo hmid hhi
    exact ext_coords (by simp; linarith) (by simp; linarith) (by simp; linarith)
  · rintro rfl
    exact ext_coords (by simp only [lo_sub, lo_triangular]; ring)
      (by simp only [mid_sub, mid_triangular]; ring)
      (by simp only [hi_sub, hi_triangular]; ring)

/-! ### Balls as Order Intervals, Case I (`thm:BolaseIntervalos1` & Remarks) -/

private lemma fuzzyAbs_eq_iff_of_zero_le
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hwlt : IsWeakTrichotomy r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {γ : TriangularFuzzy} (hγ0 : r 0 γ) (x : TriangularFuzzy) :
    fuzzyAbs r x = γ ↔ x = γ ∨ -x = γ := by
  constructor
  · intro h
    rcases fuzzyAbs_or r x with h1 | h2
    · exact Or.inl (h1 ▸ h)
    · exact Or.inr (h2 ▸ h)
  · rintro (rfl | rfl)
    · exact (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr hγ0
    · rw [← fuzzyAbs_neg]
      exact (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr hγ0

/-- Unique solution to `|α - β|_⪯ = γ` when `γ ∈ I_0` under the double margin bound
(`thm:BolaseIntervalos1` (i), first part). -/
theorem fuzzyAbs_sub_eq_iff_of_mem_zeroSymmSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hwlt : IsWeakTrichotomy r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγ0 : γ ∈ zeroSymmSet)
    (hmargin : max (β.mid - β.lo) (β.hi - β.mid) ≤ min (γ.mid - γ.lo) (γ.hi - γ.mid))
    (α : TriangularFuzzy) :
    fuzzyAbs r (α - β) = γ ↔
      α = triangular (β.hi - γ.hi) β.mid (β.lo + γ.hi)
        (by
          have h1 := (max_le_iff.mp hmargin).2.trans (min_le_right _ _)
          have h2 := ((mem_zeroSymmSet_coords_iff).mp hγ0).2.1
          linarith)
        (by
          have h1 := (max_le_iff.mp hmargin).1.trans (min_le_left _ _)
          have h2 := ((mem_zeroSymmSet_coords_iff).mp hγ0).1
          have h3 := ((mem_zeroSymmSet_coords_iff).mp hγ0).2.1
          linarith) := by
  have hc := (mem_zeroSymmSet_coords_iff).mp hγ0
  have hm1 : β.mid - β.lo ≤ γ.mid - γ.lo := (max_le_iff.mp hmargin).1.trans (min_le_left _ _)
  have hm2 : β.hi - β.mid ≤ γ.hi - γ.mid := (max_le_iff.mp hmargin).2.trans (min_le_right _ _)
  have hm3 : β.mid - β.lo ≤ γ.hi - γ.mid := (max_le_iff.mp hmargin).1.trans (min_le_right _ _)
  have hm4 : β.hi - β.mid ≤ γ.mid - γ.lo := (max_le_iff.mp hmargin).2.trans (min_le_left _ _)
  rw [fuzzyAbs_eq_iff_of_zero_le hwlt hpos ((Order.strictPart_iff).mp hγ).1, neg_sub_tfn,
    sub_right_eq_iff_coords_of_margins hm3 hm4, sub_eq_iff_coords_of_margins hm1 hm2]
  have h1 : triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi)
      (by linarith) (by linarith) =
      triangular (β.hi - γ.hi) β.mid (β.lo + γ.hi) (by linarith) (by linarith) :=
    ext_coords (by simp [hc.1]; ring) (by simp [hc.2.1]) (by simp)
  have h2 : triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo)
      (by linarith) (by linarith) =
      triangular (β.hi - γ.hi) β.mid (β.lo + γ.hi) (by linarith) (by linarith) :=
    ext_coords (by simp) (by simp [hc.2.1]) (by simp [hc.1])
  rw [h1, h2, or_self]

/-- Closed ball characterization when `γ ∈ I_0` under the double margin bound
(`thm:BolaseIntervalos1` (i), second part). -/
theorem closedFuzzyBall_eq_of_mem_zeroSymmSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγ0 : γ ∈ zeroSymmSet)
    (hmargin : max (β.mid - β.lo) (β.hi - β.mid) ≤ min (γ.mid - γ.lo) (γ.hi - γ.mid)) :
    closedFuzzyBall r β γ =
      closedOrderInterval r (nullifyingMin β)
        (triangular (β.hi - γ.hi) β.mid (β.lo + γ.hi)
          (by
            have h1 := (max_le_iff.mp hmargin).2.trans (min_le_right _ _)
            have h2 := ((mem_zeroSymmSet_coords_iff).mp hγ0).2.1
            linarith)
          (by
            have h1 := (max_le_iff.mp hmargin).1.trans (min_le_left _ _)
            have h2 := ((mem_zeroSymmSet_coords_iff).mp hγ0).1
            have h3 := ((mem_zeroSymmSet_coords_iff).mp hγ0).2.1
            linarith)) := by
  have hc := (mem_zeroSymmSet_coords_iff).mp hγ0
  set βhat := nullifyingMin β
  set α₀ := triangular (β.hi - γ.hi) β.mid (β.lo + γ.hi)
    (by
      have h1 := (max_le_iff.mp hmargin).2.trans (min_le_right _ _)
      linarith [hc.2.1])
    (by
      have h1 := (max_le_iff.mp hmargin).1.trans (min_le_left _ _)
      linarith [hc.1, hc.2.1])
  have hα₀_mem : α₀ ∈ nullifyingSet β := by
    rw [mem_nullifyingSet_iff]
    refine ⟨by simp [α₀], ?_⟩
    simp only [lo_triangular, hi_triangular, α₀]
    ring
  have hα₀_sub : α₀ - β = γ := ext_coords
    (by simp [α₀, hc.1]) (by simp [α₀, hc.2.1]) (by simp [α₀])
  ext α
  simp only [mem_closedFuzzyBall_iff, mem_closedOrderInterval_iff]
  constructor
  · intro hball
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hst_hat : StrictPart r α βhat := (Order.strictPart_iff_not_swap).mpr hnot
      have hα_nmem : α ∉ nullifyingSet β := fun hmem ↦
        ((Order.strictPart_iff).mp hst_hat).2 (nullifyingMin_le hr hpos hmem)
      have hne_β : nullifyingSet α ≠ nullifyingSet β := fun heq ↦
        hα_nmem (heq ▸ self_mem_nullifyingSet α)
      have hne_hat : nullifyingSet α ≠ nullifyingSet βhat := by
        rwa [← nullifyingSet_eq_iff.mpr (nullifyingMin_mem β)]
      have hst_αβ : StrictPart r α β :=
        (prop_PropriedadeReciproca hr hwlt hne_hat).2.1 hst_hat β
          (nullifyingSet_eq_iff.mp (nullifyingSet_eq_iff.mpr (nullifyingMin_mem β)).symm)
      have h0_sub : r 0 (β - α) :=
        (cor_PropriedadeNormaLTP hr ((Order.strictPart_iff).mp hst_αβ).1).1 hpos
      have habs_eq : fuzzyAbs r (α - β) = β - α := by
        rw [← fuzzyAbs_neg, neg_sub_tfn]
        exact (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr h0_sub
      rw [habs_eq] at hball
      have hsub_nmem : β - α ∉ nullifyingSet γ := by
        rw [← nullifyingSet_eq_iff.mpr (by rw [nullifyingSet_zero]; exact Or.inl hγ0),
          mem_nullifyingSet_iff]
        simp only [mid_zero, lo_zero, hi_zero, mid_sub, lo_sub, hi_sub, add_zero]
        intro ⟨h1, h2⟩
        exact hα_nmem (mem_nullifyingSet_iff.mpr ⟨by linarith, by linarith⟩)
      have hst_sub_γ : StrictPart r (β - α) γ :=
        (Order.strictPart_iff).mpr ⟨hball, fun hle ↦
          hsub_nmem (by rw [antisymm_of r hball hle]; exact self_mem_nullifyingSet γ)⟩
      have hne_sub_γ : nullifyingSet (β - α) ≠ nullifyingSet γ := fun heq ↦
        hsub_nmem (heq ▸ self_mem_nullifyingSet (β - α))
      have hβhat_diff : β - βhat ∈ nullifyingSet γ := by
        rw [← nullifyingSet_eq_iff.mpr (by rw [nullifyingSet_zero]; exact Or.inl hγ0),
          mem_nullifyingSet_iff]
        have hhm := (mem_nullifyingSet_iff).mp (nullifyingMin_mem β)
        simp only [mid_zero, lo_zero, hi_zero, mid_sub, lo_sub, hi_sub, add_zero]
        exact ⟨sub_eq_zero.mpr hhm.1.symm, by linarith [hhm.2]⟩
      have hst1 : StrictPart r (β - α) (β - βhat) :=
        (prop_PropriedadeReciproca hr hwlt hne_sub_γ).2.1 hst_sub_γ (β - βhat) hβhat_diff
      have hneg : StrictPart r (-βhat) (-α) :=
        ((prop_PropriedadeReciproca hr hwlt hne_hat).1.2.2).mp hst_hat
      have hst2 : StrictPart r (β - βhat) (β - α) := by
        simpa only [sub_eq_add_neg, add_comm β] using hr.strict_add_compat β hneg
      exact Order.strictPart_asymm hst1 hst2
    · by_contra hnot
      have hst : StrictPart r α₀ α := (Order.strictPart_iff_not_swap).mpr hnot
      have hadd : StrictPart r (α₀ - β) (α - β) := by
        simpa only [sub_eq_add_neg] using hr.strict_add_compat (-β) hst
      rw [hα₀_sub] at hadd
      have hr0 : r 0 (α - β) :=
        trans_of r ((Order.strictPart_iff).mp hγ).1 ((Order.strictPart_iff).mp hadd).1
      rw [(fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr hr0] at hball
      exact ((Order.strictPart_iff).mp hadd).2 hball
  · rintro ⟨hlow, hhigh⟩
    have hα_mem : α ∈ nullifyingSet β := by
      by_cases h1 : α = βhat
      · exact h1 ▸ nullifyingMin_mem β
      · by_cases h2 : α = α₀
        · exact h2 ▸ hα₀_mem
        · refine (cor_AnuladoresSaoIntervalos hr hwlt).1 β (nullifyingMin_mem β) hα₀_mem ?_ ?_
          · exact (Order.strictPart_iff).mpr ⟨hlow, fun h ↦ h1 (antisymm_of r h hlow)⟩
          · exact (Order.strictPart_iff).mpr ⟨hhigh, fun h ↦ h2 (antisymm_of r hhigh h)⟩
    have hdiff_mem : α - β ∈ nullifyingSet 0 := by
      rw [mem_nullifyingSet_iff] at hα_mem ⊢
      simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero, hα_mem.1]
      exact ⟨sub_self _, by linarith [hα_mem.2]⟩
    rw [(fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr
      (zero_le_of_mem_nullifyingSet_zero hpos hdiff_mem), ← hα₀_sub]
    simpa only [sub_eq_add_neg] using hr.add_compat (-β) hhigh

/-- Open ball characterization when `γ ∈ I_0` under the double margin bound (L1112). -/
theorem openFuzzyBall_eq_of_mem_zeroSymmSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hwlt : IsWeakTrichotomy r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγ0 : γ ∈ zeroSymmSet)
    (hmargin : max (β.mid - β.lo) (β.hi - β.mid) ≤ min (γ.mid - γ.lo) (γ.hi - γ.mid)) :
    openFuzzyBall r β γ =
      closedFuzzyBall r β γ \
        {triangular (β.hi - γ.hi) β.mid (β.lo + γ.hi)
          (by
            have h1 := (max_le_iff.mp hmargin).2.trans (min_le_right _ _)
            have h2 := ((mem_zeroSymmSet_coords_iff).mp hγ0).2.1
            linarith)
          (by
            have h1 := (max_le_iff.mp hmargin).1.trans (min_le_left _ _)
            have h2 := ((mem_zeroSymmSet_coords_iff).mp hγ0).1
            have h3 := ((mem_zeroSymmSet_coords_iff).mp hγ0).2.1
            linarith)} := by
  ext α
  simp only [mem_openFuzzyBall_iff, Set.mem_sdiff, mem_closedFuzzyBall_iff, Set.mem_singleton_iff,
    Order.strictPart_iff,
    ← fuzzyAbs_sub_eq_iff_of_mem_zeroSymmSet hwlt hpos hγ hγ0 hmargin α]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (heq ▸ refl_of r γ)⟩,
    fun ⟨h1, hne⟩ ↦ ⟨h1, fun h2 ↦ hne (antisymm_of r h1 h2)⟩⟩

lemma left_ball_iff_of_margins
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hm1 : β.mid - β.lo ≤ γ.mid - γ.lo) (hm2 : β.hi - β.mid ≤ γ.hi - γ.mid)
    {α : TriangularFuzzy} (hαβ : StrictPart r α β) :
    let α₁ := triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo) (by linarith) (by linarith)
    (α ∈ closedFuzzyBall r β γ ↔
      r (nullifyingMin α₁) α ∧ α ∉ (fun δ ↦ α₁ + δ) '' zeroSymmSet) ∧
    (α ∈ openFuzzyBall r β γ ↔ α ∈ closedFuzzyBall r β γ ∧ α ≠ α₁) := by
  intro α₁
  have hγ_nnull0 : γ ∉ nullifyingSet 0 := not_mem_nullifyingSet_zero_of_strictPos hγ hγnI
  have hβα₁ : β - α₁ = γ := ext_coords
    (by simp only [α₁, lo_sub, hi_triangular]; ring)
    (by simp only [α₁, mid_sub, mid_triangular]; ring)
    (by simp only [α₁, hi_sub, lo_triangular]; ring)
  have hα₁_nnullβ : α₁ ∉ nullifyingSet β := fun hmem ↦ by
    have hdiff : β - α₁ ∈ nullifyingSet 0 := by
      rw [mem_nullifyingSet_iff] at hmem ⊢
      simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero, hmem.1]
      exact ⟨sub_self _, by linarith [hmem.2]⟩
    exact hγ_nnull0 (by rwa [hβα₁] at hdiff)
  have hne_α₁β : nullifyingSet α₁ ≠ nullifyingSet β := fun heq ↦
    hα₁_nnullβ (heq ▸ self_mem_nullifyingSet α₁)
  have hst_α₁β : StrictPart r α₁ β := by
    refine ((prop_PropriedadeReciproca hr hwlt hne_α₁β).1.1).mpr ?_
    rwa [hβα₁]
  have habs_eq : fuzzyAbs r (α - β) = β - α :=
    (fuzzyAbs_sub_of_le hr hwlt hpos ((Order.strictPart_iff).mp hαβ).1).1
  have hclosed : α ∈ closedFuzzyBall r β γ ↔
      r (nullifyingMin α₁) α ∧ α ∉ (fun δ ↦ α₁ + δ) '' zeroSymmSet := by
    rw [mem_closedFuzzyBall_iff, habs_eq, ← hβα₁, not_mem_image_zeroSymmSet_iff hr hpos]
    constructor
    · intro hle
      refine ⟨?_, fun hmem ↦ ?_⟩
      · by_contra hnot
        have hst : StrictPart r α (nullifyingMin α₁) := (Order.strictPart_iff_not_swap).mpr hnot
        have hα_nmem : α ∉ nullifyingSet α₁ := fun hmem ↦
          ((Order.strictPart_iff).mp hst).2 (nullifyingMin_le hr hpos hmem)
        have hne : nullifyingSet α ≠ nullifyingSet α₁ := fun heq ↦
          hα_nmem (heq ▸ self_mem_nullifyingSet α)
        have hst_αα₁ : StrictPart r α α₁ :=
          Order.StrictPart.trans_rel hst (nullifyingMin_le hr hpos (self_mem_nullifyingSet α₁))
        have hneg : StrictPart r (-α₁) (-α) :=
          ((prop_PropriedadeReciproca hr hwlt hne).1.2.2).mp hst_αα₁
        have hadd : StrictPart r (β - α₁) (β - α) := by
          simpa only [sub_eq_add_neg, add_comm β] using hr.strict_add_compat β hneg
        exact ((Order.strictPart_iff).mp hadd).2 hle
      · by_contra hnot
        have hst : StrictPart r α₁ α := (Order.strictPart_iff_not_swap).mpr hnot
        have hhi_lt : α₁.hi < α.hi := by
          have hord := (th_OrdemNosAnuladores hr (self_mem_nullifyingSet α₁) hmem).1 hpos
          have hle_hi : α₁.hi ≤ α.hi := hord.mp ((Order.strictPart_iff).mp hst).1
          refine lt_of_le_of_ne hle_hi fun heq ↦ ?_
          rw [mem_nullifyingSet_iff] at hmem
          have heq_α : α = α₁ := ext_coords (by linarith) hmem.1 heq.symm
          exact ((Order.strictPart_iff).mp hst).2 (heq_α ▸ refl_of r α₁)
        have hneg : StrictPart r (-α₁) (-α) :=
          strictPart_neg_of_mem_nullifyingSet_of_hi_lt hr hpos hmem hhi_lt
        have hadd : StrictPart r (β - α₁) (β - α) := by
          simpa only [sub_eq_add_neg, add_comm β] using hr.strict_add_compat β hneg
        exact ((Order.strictPart_iff).mp hadd).2 hle
    · rintro ⟨hmin, himg⟩
      by_cases hmem : α ∈ nullifyingSet α₁
      · have hle' : α.hi ≤ α₁.hi :=
          ((th_OrdemNosAnuladores hr hmem (self_mem_nullifyingSet α₁)).1 hpos).mp (himg hmem)
        have hneg : r (-α) (-α₁) := rel_neg_of_mem_nullifyingSet_of_hi_le hr hpos hmem hle'
        simpa only [sub_eq_add_neg, add_comm β] using hr.add_compat β hneg
      · have hne : nullifyingSet (nullifyingMin α₁) ≠ nullifyingSet α := by
          rw [← nullifyingSet_eq_iff.mpr (nullifyingMin_mem α₁)]
          exact fun heq ↦ hmem (heq ▸ self_mem_nullifyingSet α)
        have hst_min : StrictPart r (nullifyingMin α₁) α :=
          (Order.strictPart_iff).mpr
            ⟨hmin, fun h ↦ hmem (antisymm_of r hmin h ▸ nullifyingMin_mem α₁)⟩
        have hst_α₁α : StrictPart r α₁ α :=
          (prop_PropriedadeReciproca hr hwlt hne.symm).2.2 hst_min α₁
            (nullifyingSet_eq_iff.mp (nullifyingSet_eq_iff.mpr (nullifyingMin_mem α₁)).symm)
        have hne' : nullifyingSet α₁ ≠ nullifyingSet α := fun heq ↦
          hmem (heq ▸ self_mem_nullifyingSet α)
        have hneg : StrictPart r (-α) (-α₁) :=
          ((prop_PropriedadeReciproca hr hwlt hne').1.2.2).mp hst_α₁α
        simpa only [sub_eq_add_neg, add_comm β] using
          hr.add_compat β ((Order.strictPart_iff).mp hneg).1
  refine ⟨hclosed, ?_⟩
  rw [mem_openFuzzyBall_iff, mem_closedFuzzyBall_iff, habs_eq, ← hβα₁]
  constructor
  · intro h
    have ⟨h1, h2⟩ := Order.strictPart_iff.mp h
    refine ⟨h1, fun heq ↦ h2 (heq ▸ refl_of r (β - α₁))⟩
  · rintro ⟨h1, hne⟩
    refine Order.strictPart_iff.mpr ⟨h1, fun h2 ↦ hne ?_⟩
    have heq_sub : β - α = β - α₁ := antisymm_of r h1 h2
    exact (sub_eq_iff_coords_of_margins hm1 hm2 α).mp (heq_sub.trans hβα₁)

lemma right_ball_iff_of_margins
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hm1 : β.mid - β.lo ≤ γ.hi - γ.mid)
    (hm2 : β.hi - β.mid ≤ γ.mid - γ.lo)
    {α : TriangularFuzzy} (hβα : r β α) :
    let α₂ := triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi) (by linarith) (by linarith)
    (α ∈ closedFuzzyBall r β γ ↔ r α α₂) ∧
    (α ∈ openFuzzyBall r β γ ↔ StrictPart r α α₂) := by
  intro α₂
  have hα₂β : α₂ - β = γ := ext_coords
    (by simp only [α₂, lo_sub, lo_triangular]; ring)
    (by simp only [α₂, mid_sub, mid_triangular]; ring)
    (by simp only [α₂, hi_sub, hi_triangular]; ring)
  have habs_eq : fuzzyAbs r (α - β) = α - β :=
    (fuzzyAbs_sub_of_le hr hwlt hpos hβα).2
  rw [mem_closedFuzzyBall_iff, mem_openFuzzyBall_iff, habs_eq, ← hα₂β]
  have hle_iff : r (α - β) (α₂ - β) ↔ r α α₂ := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact ⟨fun h ↦ hr.add_cancel h, fun h ↦ hr.add_compat (-β) h⟩
  have hle_iff' : r (α₂ - β) (α - β) ↔ r α₂ α := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact ⟨fun h ↦ hr.add_cancel h, fun h ↦ hr.add_compat (-β) h⟩
  refine ⟨hle_iff, ?_⟩
  constructor
  · intro h
    have ⟨h1, h2⟩ := Order.strictPart_iff.mp h
    exact Order.strictPart_iff.mpr ⟨hle_iff.mp h1, fun h3 ↦ h2 (hle_iff'.mpr h3)⟩
  · intro h
    have ⟨h1, h2⟩ := Order.strictPart_iff.mp h
    exact Order.strictPart_iff.mpr ⟨hle_iff.mpr h1, fun h3 ↦ h2 (hle_iff'.mp h3)⟩

/-- Strict ordering of the two boundary solutions `α₁ ≺ β ≺ α₂` when `γ ∉ I_0`
(`thm:BolaseIntervalos1` (ii)). -/
theorem strictPart_endpoints_of_not_mem_zeroSymmSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hmargin : max (β.mid - β.lo) (β.hi - β.mid) ≤ min (γ.mid - γ.lo) (γ.hi - γ.mid)) :
    StrictPart r
      (triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo)
        (by have := (max_le_iff.mp hmargin).2.trans (min_le_right _ _); linarith)
        (by have := (max_le_iff.mp hmargin).1.trans (min_le_left _ _); linarith)) β ∧
    StrictPart r β
      (triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi)
        (by have := (max_le_iff.mp hmargin).2.trans (min_le_left _ _); linarith)
        (by have := (max_le_iff.mp hmargin).1.trans (min_le_right _ _); linarith)) := by
  have hm1 : β.mid - β.lo ≤ γ.mid - γ.lo := (max_le_iff.mp hmargin).1.trans (min_le_left _ _)
  have hm2 : β.hi - β.mid ≤ γ.hi - γ.mid := (max_le_iff.mp hmargin).2.trans (min_le_right _ _)
  have hm3 : β.mid - β.lo ≤ γ.hi - γ.mid := (max_le_iff.mp hmargin).1.trans (min_le_right _ _)
  have hm4 : β.hi - β.mid ≤ γ.mid - γ.lo := (max_le_iff.mp hmargin).2.trans (min_le_left _ _)
  set α₁ := triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo)
    (by linarith [hm2]) (by linarith [hm1])
  set α₂ := triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi)
    (by linarith [hm4]) (by linarith [hm3])
  have hγ_nnull0 : γ ∉ nullifyingSet 0 := not_mem_nullifyingSet_zero_of_strictPos hγ hγnI
  have hβα₁ : β - α₁ = γ := ext_coords
    (by simp only [α₁, lo_sub, hi_triangular]; ring)
    (by simp only [α₁, mid_sub, mid_triangular]; ring)
    (by simp only [α₁, hi_sub, lo_triangular]; ring)
  have hα₂β : α₂ - β = γ := ext_coords
    (by simp only [α₂, lo_sub, lo_triangular]; ring)
    (by simp only [α₂, mid_sub, mid_triangular]; ring)
    (by simp only [α₂, hi_sub, hi_triangular]; ring)
  have hne₁ : nullifyingSet α₁ ≠ nullifyingSet β := fun heq ↦ by
    have hmem : α₁ ∈ nullifyingSet β := heq ▸ self_mem_nullifyingSet α₁
    have hdiff : β - α₁ ∈ nullifyingSet 0 := by
      rw [mem_nullifyingSet_iff] at hmem ⊢
      simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero, hmem.1]
      exact ⟨sub_self _, by linarith [hmem.2]⟩
    exact hγ_nnull0 (by rwa [hβα₁] at hdiff)
  have hne₂ : nullifyingSet β ≠ nullifyingSet α₂ := fun heq ↦ by
    have hmem : α₂ ∈ nullifyingSet β := heq ▸ self_mem_nullifyingSet α₂
    have hdiff : α₂ - β ∈ nullifyingSet 0 := by
      rw [mem_nullifyingSet_iff] at hmem ⊢
      simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero, hmem.1]
      exact ⟨sub_self _, by linarith [hmem.2]⟩
    exact hγ_nnull0 (by rwa [hα₂β] at hdiff)
  exact ⟨((prop_PropriedadeReciproca hr hwlt hne₁).1.1).mpr (by rwa [hβα₁]),
    ((prop_PropriedadeReciproca hr hwlt hne₂).1.1).mpr (by rwa [hα₂β])⟩

/-- Two-solution characterization of `|α - β|_⪯ = γ` when `γ ∉ I_0` under the double margin
bound (`thm:BolaseIntervalos1` (ii), first part). -/
theorem fuzzyAbs_sub_eq_iff_of_not_mem_zeroSymmSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hwlt : IsWeakTrichotomy r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ)
    (hmargin : max (β.mid - β.lo) (β.hi - β.mid) ≤ min (γ.mid - γ.lo) (γ.hi - γ.mid))
    (α : TriangularFuzzy) :
    fuzzyAbs r (α - β) = γ ↔
      α = triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo)
        (by have := (max_le_iff.mp hmargin).2.trans (min_le_right _ _); linarith)
        (by have := (max_le_iff.mp hmargin).1.trans (min_le_left _ _); linarith) ∨
      α = triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi)
        (by have := (max_le_iff.mp hmargin).2.trans (min_le_left _ _); linarith)
        (by have := (max_le_iff.mp hmargin).1.trans (min_le_right _ _); linarith) := by
  have hm1 : β.mid - β.lo ≤ γ.mid - γ.lo := (max_le_iff.mp hmargin).1.trans (min_le_left _ _)
  have hm2 : β.hi - β.mid ≤ γ.hi - γ.mid := (max_le_iff.mp hmargin).2.trans (min_le_right _ _)
  have hm3 : β.mid - β.lo ≤ γ.hi - γ.mid := (max_le_iff.mp hmargin).1.trans (min_le_right _ _)
  have hm4 : β.hi - β.mid ≤ γ.mid - γ.lo := (max_le_iff.mp hmargin).2.trans (min_le_left _ _)
  rw [fuzzyAbs_eq_iff_of_zero_le hwlt hpos ((Order.strictPart_iff).mp hγ).1, neg_sub_tfn,
    sub_right_eq_iff_coords_of_margins hm3 hm4, sub_eq_iff_coords_of_margins hm1 hm2, or_comm]

/-- Closed ball characterization when `γ ∉ I_0` under the double margin bound
(`thm:BolaseIntervalos1` (ii), second part). -/
theorem closedFuzzyBall_eq_of_not_mem_zeroSymmSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hmargin : max (β.mid - β.lo) (β.hi - β.mid) ≤ min (γ.mid - γ.lo) (γ.hi - γ.mid)) :
    let α₁ := triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo)
      (by have := (max_le_iff.mp hmargin).2.trans (min_le_right _ _); linarith)
      (by have := (max_le_iff.mp hmargin).1.trans (min_le_left _ _); linarith)
    let α₂ := triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi)
      (by have := (max_le_iff.mp hmargin).2.trans (min_le_left _ _); linarith)
      (by have := (max_le_iff.mp hmargin).1.trans (min_le_right _ _); linarith)
    closedFuzzyBall r β γ =
      (closedOrderInterval r α₁ α₂ ∪ nullifyingSet α₁) \ ((fun δ ↦ α₁ + δ) '' zeroSymmSet) ∧
    closedFuzzyBall r β γ =
      closedOrderInterval r (nullifyingMin α₁) α₂ \ ((fun δ ↦ α₁ + δ) '' zeroSymmSet) := by
  intro α₁ α₂
  have hm1 : β.mid - β.lo ≤ γ.mid - γ.lo := (max_le_iff.mp hmargin).1.trans (min_le_left _ _)
  have hm2 : β.hi - β.mid ≤ γ.hi - γ.mid := (max_le_iff.mp hmargin).2.trans (min_le_right _ _)
  have hm3 : β.mid - β.lo ≤ γ.hi - γ.mid := (max_le_iff.mp hmargin).1.trans (min_le_right _ _)
  have hm4 : β.hi - β.mid ≤ γ.mid - γ.lo := (max_le_iff.mp hmargin).2.trans (min_le_left _ _)
  obtain ⟨hst₁, hst₂⟩ := strictPart_endpoints_of_not_mem_zeroSymmSet hr hwlt hγ hγnI hmargin
  have hα₁_le_β : r α₁ β := ((Order.strictPart_iff).mp hst₁).1
  have hβ_le_α₂ : r β α₂ := ((Order.strictPart_iff).mp hst₂).1
  have hα₁_le_α₂ : r α₁ α₂ := trans_of r hα₁_le_β hβ_le_α₂
  have hmin_le_α₁ : r (nullifyingMin α₁) α₁ := nullifyingMin_le hr hpos (self_mem_nullifyingSet α₁)
  have hsecond : closedFuzzyBall r β γ =
      closedOrderInterval r (nullifyingMin α₁) α₂ \ ((fun δ ↦ α₁ + δ) '' zeroSymmSet) := by
    ext α
    simp only [Set.mem_sdiff, mem_closedOrderInterval_iff]
    by_cases hβα : r β α
    · have hright := (right_ball_iff_of_margins hr hwlt hpos hm3 hm4 hβα).1
      rw [hright]
      refine ⟨fun h ↦ ⟨⟨trans_of r (trans_of r hmin_le_α₁ hα₁_le_β) hβα, h⟩, fun himg ↦ ?_⟩,
        fun ⟨⟨_, h⟩, _⟩ ↦ h⟩
      rcases (mem_image_zeroSymmSet_iff hr hpos).mp himg with ⟨hmem, _⟩
      have hne : nullifyingSet α₁ ≠ nullifyingSet β := fun heq ↦ by
        have hmemβ : α₁ ∈ nullifyingSet β := heq ▸ self_mem_nullifyingSet α₁
        have hdiff : β - α₁ ∈ nullifyingSet 0 := by
          rw [mem_nullifyingSet_iff] at hmemβ ⊢
          simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero, hmemβ.1]
          exact ⟨sub_self _, by linarith [hmemβ.2]⟩
        have hβα₁ : β - α₁ = γ := ext_coords
          (by simp only [α₁, lo_sub, hi_triangular]; ring)
          (by simp only [α₁, mid_sub, mid_triangular]; ring)
          (by simp only [α₁, hi_sub, lo_triangular]; ring)
        rw [hβα₁, nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff] at hdiff
        rcases hdiff with h0 | h0
        · exact hγnI h0
        · exact ((Order.strictPart_iff).mp hγ).2 (h0 ▸ refl_of r 0)
      have hneg_mem : -α ∈ nullifyingSet (-α₁) := by
        rw [mem_nullifyingSet_iff] at hmem ⊢
        simp only [mid_neg, lo_neg, hi_neg, hmem.1]
        exact ⟨trivial, by linarith [hmem.2]⟩
      have hne_neg : nullifyingSet (-β) ≠ nullifyingSet (-α₁) := fun heq ↦ by
        have hmem_neg : -α₁ ∈ nullifyingSet (-β) := heq ▸ self_mem_nullifyingSet (-α₁)
        rw [mem_nullifyingSet_iff] at hmem_neg
        apply hne
        rw [nullifyingSet_eq_iff, mem_nullifyingSet_iff]
        simp only [mid_neg, lo_neg, hi_neg] at hmem_neg
        exact ⟨by linarith [hmem_neg.1], by linarith [hmem_neg.2]⟩
      have hne_αβ : nullifyingSet α ≠ nullifyingSet β := fun heq ↦
        hne ((nullifyingSet_eq_iff.mpr hmem).trans heq)
      have hst_neg₁ : StrictPart r (-β) (-α₁) :=
        ((prop_PropriedadeReciproca hr hwlt hne).1.2.2).mp hst₁
      have hst_neg₂ : StrictPart r (-β) (-α) :=
        (prop_PropriedadeReciproca hr hwlt hne_neg).2.1 hst_neg₁ (-α) hneg_mem
      have hst_αβ : StrictPart r α β :=
        ((prop_PropriedadeReciproca hr hwlt hne_αβ).1.2.2).mpr hst_neg₂
      exact ((Order.strictPart_iff).mp hst_αβ).2 hβα
    · have hαβ : StrictPart r α β := (Order.strictPart_iff_not_swap).mpr hβα
      rw [(left_ball_iff_of_margins hr hwlt hpos hγ hγnI hm1 hm2 hαβ).1]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, trans_of r ((Order.strictPart_iff).mp hαβ).1 hβ_le_α₂⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  refine ⟨?_, hsecond⟩
  rw [hsecond]
  ext α
  simp only [Set.mem_sdiff, mem_closedOrderInterval_iff, Set.mem_union,
    not_mem_image_zeroSymmSet_iff hr hpos]
  refine and_congr_left fun hnot ↦ ?_
  constructor
  · rintro ⟨hmin, hα₂⟩
    by_cases hmem : α ∈ nullifyingSet α₁
    · exact Or.inr hmem
    · left
      have hne : nullifyingSet (nullifyingMin α₁) ≠ nullifyingSet α := by
        rw [← nullifyingSet_eq_iff.mpr (nullifyingMin_mem α₁)]
        exact fun heq ↦ hmem (heq ▸ self_mem_nullifyingSet α)
      have hst_min : StrictPart r (nullifyingMin α₁) α :=
        (Order.strictPart_iff).mpr
          ⟨hmin, fun h ↦ hmem (antisymm_of r hmin h ▸ nullifyingMin_mem α₁)⟩
      have hst_α₁α : StrictPart r α₁ α :=
        (prop_PropriedadeReciproca hr hwlt hne.symm).2.2 hst_min α₁
          (nullifyingSet_eq_iff.mp (nullifyingSet_eq_iff.mpr (nullifyingMin_mem α₁)).symm)
      exact ⟨((Order.strictPart_iff).mp hst_α₁α).1, hα₂⟩
  · rintro (⟨h1, h2⟩ | hmem)
    · exact ⟨trans_of r hmin_le_α₁ h1, h2⟩
    · exact ⟨nullifyingMin_le hr hpos hmem, trans_of r (hnot hmem) hα₁_le_α₂⟩

/-- Open ball characterization when `γ ∉ I_0` under the double margin bound (L1113). -/
theorem openFuzzyBall_eq_of_not_mem_zeroSymmSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hwlt : IsWeakTrichotomy r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ)
    (hmargin : max (β.mid - β.lo) (β.hi - β.mid) ≤ min (γ.mid - γ.lo) (γ.hi - γ.mid)) :
    let α₁ := triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo)
      (by have := (max_le_iff.mp hmargin).2.trans (min_le_right _ _); linarith)
      (by have := (max_le_iff.mp hmargin).1.trans (min_le_left _ _); linarith)
    let α₂ := triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi)
      (by have := (max_le_iff.mp hmargin).2.trans (min_le_left _ _); linarith)
      (by have := (max_le_iff.mp hmargin).1.trans (min_le_right _ _); linarith)
    openFuzzyBall r β γ = closedFuzzyBall r β γ \ {α₁, α₂} := by
  intro α₁ α₂
  ext α
  simp only [mem_openFuzzyBall_iff, Set.mem_sdiff, mem_closedFuzzyBall_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Order.strictPart_iff]
  rw [← fuzzyAbs_sub_eq_iff_of_not_mem_zeroSymmSet hwlt hpos hγ hmargin α]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ by rcases heq with rfl | rfl; exact h2 (refl_of r _)⟩,
    fun ⟨h1, hne⟩ ↦ ⟨h1, fun h2 ↦ hne (antisymm_of r h1 h2)⟩⟩

/-- When `γ = (-k, 0, k) ∈ I_0` and `k < max(b - b₁, b₂ - b)`, `|α - β|_⪯ = γ` has no solution
and the closed ball is empty (L1116–1118). -/
theorem closedFuzzyBall_eq_empty_of_mem_zeroSymmSet_of_gt
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγ0 : γ ∈ zeroSymmSet)
    (hgt : γ.hi < max (β.mid - β.lo) (β.hi - β.mid)) :
    (∀ α : TriangularFuzzy, fuzzyAbs r (α - β) ≠ γ) ∧ closedFuzzyBall r β γ = ∅ := by
  have hc := (mem_zeroSymmSet_coords_iff).mp hγ0
  have hnosol : ∀ α : TriangularFuzzy, fuzzyAbs r (α - β) ≠ γ := by
    intro α heq
    rw [fuzzyAbs_eq_iff_of_zero_le hwlt hpos ((Order.strictPart_iff).mp hγ).1, neg_sub_tfn] at heq
    rcases heq with h1 | h2
    · have hm := (lem_SolucoesEquacoesDiferencas_ii β γ).mp ⟨α, h1⟩
      have hle : max (β.mid - β.lo) (β.hi - β.mid) ≤ γ.hi :=
        max_le (by linarith [hm.1, hc.2.1]) (by linarith [hm.2, hc.1, hc.2.1])
      linarith
    · have hm := (lem_SolucoesEquacoesDiferencas_i β γ).mp ⟨α, h2⟩
      have hle : max (β.mid - β.lo) (β.hi - β.mid) ≤ γ.hi :=
        max_le (by linarith [hm.1, hc.1, hc.2.1]) (by linarith [hm.2, hc.2.1])
      linarith
  refine ⟨hnosol, ?_⟩
  ext α
  simp only [mem_closedFuzzyBall_iff, Set.mem_empty_iff_false, iff_false]
  intro hball
  have hst_γ : StrictPart r (fuzzyAbs r (α - β)) γ :=
    (Order.strictPart_iff).mpr ⟨hball, fun hle ↦ hnosol α (antisymm_of r hball hle)⟩
  have hne0 : fuzzyAbs r (α - β) ≠ 0 := by
    intro h0
    obtain ⟨rfl, t, rfl⟩ := (fuzzyDist_eq_zero_iff α β).mp h0
    simp only [mid_crisp, lo_crisp, hi_crisp, sub_self, max_self] at hgt
    linarith [hc.2.2]
  have hst0 : StrictPart r 0 (fuzzyAbs r (α - β)) :=
    (Order.strictPart_iff).mpr ⟨fuzzyDist_nonneg hr hwlt hpos α β,
      fun hle ↦ hne0 (antisymm_of r hle (fuzzyDist_nonneg hr hwlt hpos α β))⟩
  have hγ_null0 : γ ∈ nullifyingSet 0 := by
    rw [nullifyingSet_zero]
    exact Or.inl hγ0
  have habs_null0 : fuzzyAbs r (α - β) ∈ nullifyingSet 0 :=
    (cor_AnuladoresSaoIntervalos hr hwlt).1 0 (self_mem_nullifyingSet 0) hγ_null0 hst0 hst_γ
  have hhi_le : (fuzzyAbs r (α - β)).hi ≤ γ.hi :=
    ((th_OrdemNosAnuladores hr habs_null0 hγ_null0).1 hpos).mp hball
  have hmargin_le : ∀ x y : TriangularFuzzy, x - y ∈ nullifyingSet 0 →
      max (y.mid - y.lo) (y.hi - y.mid) ≤ (x - y).hi := by
    intro x y hxy
    rw [mem_nullifyingSet_iff] at hxy
    simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero] at hxy ⊢
    exact max_le (by linarith [x.mid_le_hi]) (by linarith [x.lo_le_mid])
  rcases fuzzyAbs_or r (α - β) with h1 | h2
  · rw [h1] at habs_null0 hhi_le
    linarith [hmargin_le α β habs_null0]
  · rw [h2, neg_sub_tfn] at habs_null0 hhi_le
    have hmem' : α - β ∈ nullifyingSet 0 := by
      rw [mem_nullifyingSet_iff] at habs_null0 ⊢
      simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero] at habs_null0 ⊢
      exact ⟨by linarith, by linarith⟩
    have hhi_eq : (β - α).hi = (α - β).hi := by
      rw [mem_nullifyingSet_iff] at hmem'
      simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero] at hmem' ⊢
      linarith
    linarith [hmargin_le α β hmem', hhi_eq]

/-- When `γ = (-k, 0, k) ∈ I_0` and `b₁ + k < b₂`, the center `β` does not lie in its own
closed fuzzy ball `B̄_⪯(β, γ)` (L1119–1120). -/
theorem center_not_mem_closedFuzzyBall_of_mem_zeroSymmSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγ0 : γ ∈ zeroSymmSet)
    (hmargin : max (β.mid - β.lo) (β.hi - β.mid) ≤ min (γ.mid - γ.lo) (γ.hi - γ.mid))
    (hlt : β.lo + γ.hi < β.hi) :
    β ∉ closedFuzzyBall r β γ := by
  rw [closedFuzzyBall_eq_of_mem_zeroSymmSet hr hwlt hpos hγ hγ0 hmargin,
    mem_closedOrderInterval_iff]
  rintro ⟨_, hle⟩
  set α₀ := triangular (β.hi - γ.hi) β.mid (β.lo + γ.hi)
    (by
      have h1 := (max_le_iff.mp hmargin).2.trans (min_le_right _ _)
      have h2 := ((mem_zeroSymmSet_coords_iff).mp hγ0).2.1
      linarith)
    (by
      have h1 := (max_le_iff.mp hmargin).1.trans (min_le_left _ _)
      have h2 := ((mem_zeroSymmSet_coords_iff).mp hγ0).1
      have h3 := ((mem_zeroSymmSet_coords_iff).mp hγ0).2.1
      linarith)
  have hα₀_mem : α₀ ∈ nullifyingSet β := by
    rw [mem_nullifyingSet_iff]
    refine ⟨by simp [α₀], ?_⟩
    simp only [lo_triangular, hi_triangular, α₀]
    ring
  have hhi_le : β.hi ≤ α₀.hi :=
    ((th_OrdemNosAnuladores hr (self_mem_nullifyingSet β) hα₀_mem).1 hpos).mp hle
  simp only [hi_triangular, α₀] at hhi_le
  linarith


end TriangularFuzzy

end

end Papers.arxiv_2504_21001
