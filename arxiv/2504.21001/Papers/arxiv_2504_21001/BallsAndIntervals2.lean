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

public import Papers.arxiv_2504_21001.BallsAndIntervals1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal-Element Distance Bounds and General Ball Characterizations

This module formalizes the minimal-element distance bounds and general interval characterizations
of open and closed fuzzy balls for regular orders satisfying WLT in Section 4 of arXiv:2504.21001v1.

## Main declarations

- `TriangularFuzzy.lem_DesigualdadeComOsMinimais_i`,
  `TriangularFuzzy.lem_DesigualdadeComOsMinimais_ii`: strict distance bounds for minimal elements
  of shifted nullifying sets (`lem:DesigualdadeComOsMinimais`).
- `TriangularFuzzy.thm_BolasEIntervalos2_i`, `TriangularFuzzy.thm_BolasEIntervalos2_ii`,
  `TriangularFuzzy.thm_BolasEIntervalos2_iii`,
  `TriangularFuzzy.thm_BolasEIntervalos2_iii_literal_counterexample`: ball characterizations in
  the remaining margin regimes (`thm:BolasEIntervalos2`), including the repaired lower-tail
  formula and universal counterexample for item (iii).

## Source correspondence

Formalizes `lem:DesigualdadeComOsMinimais` (L1312-1362) and `thm:BolasEIntervalos2` (L1365-1445) of
arXiv:2504.21001v1.

## Formalization Notes

- `thm:BolasEIntervalos2` (iii) (L1383-1388): the source writes
  `\overline{\mathcal{B}}(\beta, \gamma) = [\alpha_1, \alpha_2)_\preceq \setminus (\alpha_1 + I_0)`,
  omitting the lower tail `[min(N_{ull}(\alpha_1)), \alpha_1)_\preceq` of `N_{ull}(\alpha_1)`.
  `thm_BolasEIntervalos2_iii` establishes the exact identity
  `(halfOpenRightInterval r α₁ (nullifyingMin (β + γ)) ∪ nullifyingSet α₁) \ ((α₁ + ·) '' I₀)`
  `= halfOpenRightInterval r (nullifyingMin α₁) (nullifyingMin (β + γ)) \ ((α₁ + ·) '' I₀)`,
  and `thm_BolasEIntervalos2_iii_literal_counterexample` exhibits the universal counterexample
  `\beta = (0, 0, 2)`, `\gamma = (0, 1, 4)`, `\alpha = (-1, -1, -1)` valid for every regular WLT
  order with `I_0 \subseteq P_\preceq`.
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

private lemma sub_strictPart_self_of_pos_not_mem_zeroSymmSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (β : TriangularFuzzy) {γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet) :
    StrictPart r (β - γ) β := by
  have hγ_nnull0 : γ ∉ nullifyingSet 0 := not_mem_nullifyingSet_zero_of_strictPos hγ hγnI
  have hne_0γ : nullifyingSet (0 : TriangularFuzzy) ≠ nullifyingSet γ := fun heq ↦
    hγ_nnull0 (heq ▸ self_mem_nullifyingSet γ)
  have hnegγ : StrictPart r (-γ) 0 := by
    have h0sub : StrictPart r (0 - γ) 0 :=
      ((prop_PropriedadeReciproca hr hwlt hne_0γ).1.2.1).mp hγ
    have heq : 0 - γ = -γ := ext_coords (by simp) (by simp) (by simp)
    rwa [heq] at h0sub
  simpa only [sub_eq_add_neg, add_comm β, zero_add] using hr.strict_add_compat β hnegγ

/-! ### Minimal-Element Distance Bounds (`lem:DesigualdadeComOsMinimais`) -/

private lemma strictPart_of_mem_nullifyingSet_of_hi_lt
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {α α' α'' : TriangularFuzzy} (hα' : α' ∈ nullifyingSet α)
    (hα'' : α'' ∈ nullifyingSet α) (hlt : α'.hi < α''.hi) :
    StrictPart r α' α'' := by
  refine (Order.strictPart_iff).mpr
    ⟨((th_OrdemNosAnuladores hr hα' hα'').1 hpos).mpr hlt.le, fun hge ↦ ?_⟩
  have heq := congrArg hi (antisymm_of r
    (((th_OrdemNosAnuladores hr hα' hα'').1 hpos).mpr hlt.le) hge)
  linarith

/-- Strict distance bound `|min(N_ull(β - γ)) - β|_⪯ = β - min(N_ull(β - γ)) ≻ γ` when the
lower or upper margin of `β` exceeds that of `γ` (`lem:DesigualdadeComOsMinimais` (i)). -/
theorem lem_DesigualdadeComOsMinimais_i
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hgt : β.mid - β.lo > γ.mid - γ.lo ∨ β.hi - β.mid > γ.hi - γ.mid) :
    fuzzyAbs r (nullifyingMin (β - γ) - β) = β - nullifyingMin (β - γ) ∧
    StrictPart r γ (β - nullifyingMin (β - γ)) := by
  have hr := hreg.arith_compat
  set α₀ := nullifyingMin (β - γ)
  have hβγ_β : StrictPart r (β - γ) β :=
    sub_strictPart_self_of_pos_not_mem_zeroSymmSet hr hwlt β hγ hγnI
  have hα₀_le : r α₀ (β - γ) := nullifyingMin_le hr hpos (self_mem_nullifyingSet (β - γ))
  have hα₀_β : StrictPart r α₀ β := Order.StrictPart.of_rel_trans hα₀_le hβγ_β
  have habs : fuzzyAbs r (α₀ - β) = β - α₀ :=
    (fuzzyAbs_sub_of_le hr hwlt hpos ((Order.strictPart_iff).mp hα₀_β).1).1
  have hα₀_mem : α₀ ∈ nullifyingSet (β - γ) := nullifyingMin_mem (β - γ)
  rw [mem_nullifyingSet_iff] at hα₀_mem
  have hdiff_mem : β - α₀ ∈ nullifyingSet γ := by
    rw [mem_nullifyingSet_iff]
    simp only [mid_sub, lo_sub, hi_sub] at hα₀_mem ⊢
    exact ⟨by linarith [hα₀_mem.1], by linarith [hα₀_mem.2]⟩
  have hhi_gt : γ.hi < (β - α₀).hi := by
    simp only [α₀, hi_sub, lo_nullifyingMin, lo_sub, mid_sub]
    have hmin : min ((β.lo - γ.hi) + (β.hi - γ.lo) - (β.mid - γ.mid)) (β.mid - γ.mid) <
        β.hi - γ.hi := by
      rw [min_lt_iff]
      rcases hgt with hlt1 | hlt2
      · left; linarith
      · right; linarith
    linarith
  exact ⟨habs, strictPart_of_mem_nullifyingSet_of_hi_lt hr hpos
    (self_mem_nullifyingSet γ) hdiff_mem hhi_gt⟩

private lemma nullifyingSet_ne_of_sub_not_mem {α β : TriangularFuzzy}
    (h : β - α ∉ nullifyingSet 0) : nullifyingSet α ≠ nullifyingSet β := by
  intro heq
  have hmem : α ∈ nullifyingSet β := heq ▸ self_mem_nullifyingSet α
  apply h
  rw [mem_nullifyingSet_iff] at hmem ⊢
  simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero, hmem.1]
  exact ⟨sub_self _, by linarith [hmem.2]⟩

private lemma add_sub_self_not_mem_nullifyingSet_zero
    {γ : TriangularFuzzy} (hγ_nnull0 : γ ∉ nullifyingSet 0) (β : TriangularFuzzy) :
    (β + γ) - β ∉ nullifyingSet 0 := by
  intro hmem
  apply hγ_nnull0
  rw [mem_nullifyingSet_iff] at hmem ⊢
  simp only [mid_sub, lo_sub, hi_sub, mid_add, lo_add, hi_add, mid_zero, lo_zero, hi_zero,
    add_zero] at hmem ⊢
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Strict distance bound `|min(N_ull(β + γ)) - β|_⪯ = min(N_ull(β + γ)) - β ≻ γ` when the
lower or upper margin of `β` exceeds the opposite margin of `γ`
(`lem:DesigualdadeComOsMinimais` (ii)). -/
theorem lem_DesigualdadeComOsMinimais_ii
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hgt : β.mid - β.lo > γ.hi - γ.mid ∨ β.hi - β.mid > γ.mid - γ.lo) :
    fuzzyAbs r (nullifyingMin (β + γ) - β) = nullifyingMin (β + γ) - β ∧
    StrictPart r γ (nullifyingMin (β + γ) - β) := by
  have hr := hreg.arith_compat
  set α₂ := nullifyingMin (β + γ)
  have hγ_nnull0 : γ ∉ nullifyingSet 0 := not_mem_nullifyingSet_zero_of_strictPos hγ hγnI
  have hβ_bg : StrictPart r β (β + γ) := by
    simpa only [zero_add, add_comm γ] using hr.strict_add_compat β hγ
  have hne : nullifyingSet β ≠ nullifyingSet (β + γ) :=
    nullifyingSet_ne_of_sub_not_mem (add_sub_self_not_mem_nullifyingSet_zero hγ_nnull0 β)
  have hβ_α₂ : StrictPart r β α₂ :=
    (prop_PropriedadeReciproca hr hwlt hne).2.1 hβ_bg α₂ (nullifyingMin_mem (β + γ))
  have habs : fuzzyAbs r (α₂ - β) = α₂ - β :=
    (fuzzyAbs_sub_of_le hr hwlt hpos ((Order.strictPart_iff).mp hβ_α₂).1).2
  have hα₂_mem : α₂ ∈ nullifyingSet (β + γ) := nullifyingMin_mem (β + γ)
  rw [mem_nullifyingSet_iff] at hα₂_mem
  have hdiff_mem : α₂ - β ∈ nullifyingSet γ := by
    rw [mem_nullifyingSet_iff]
    simp only [mid_sub, lo_sub, hi_sub, mid_add, lo_add, hi_add] at hα₂_mem ⊢
    exact ⟨by linarith [hα₂_mem.1], by linarith [hα₂_mem.2]⟩
  have hhi_gt : γ.hi < (α₂ - β).hi := by
    simp only [α₂, hi_sub, hi_nullifyingMin, lo_add, hi_add, mid_add]
    have hlt' : β.lo + γ.hi <
        max ((β.lo + γ.lo) + (β.hi + γ.hi) - (β.mid + γ.mid)) (β.mid + γ.mid) := by
      rw [lt_max_iff]
      rcases hgt with hlt1 | hlt2
      · right; linarith
      · left; linarith
    linarith
  exact ⟨habs, strictPart_of_mem_nullifyingSet_of_hi_lt hr hpos
    (self_mem_nullifyingSet γ) hdiff_mem hhi_gt⟩

/-! ### Balls as Order Intervals, Case II (`thm:BolasEIntervalos2` & Erratum Counterexample) -/

private lemma left_ball_iff_of_gt
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hgt : β.mid - β.lo > γ.mid - γ.lo ∨ β.hi - β.mid > γ.hi - γ.mid)
    {α : TriangularFuzzy} (hαβ : StrictPart r α β) :
    let α₁ := nullifyingMin (β - γ)
    (α ∈ closedFuzzyBall r β γ ↔ StrictPart r α₁ α ∧ α ∉ nullifyingSet α₁) ∧
    (α ∈ openFuzzyBall r β γ ↔ StrictPart r α₁ α ∧ α ∉ nullifyingSet α₁) := by
  intro α₁
  have hr := hreg.arith_compat
  obtain ⟨_, hγ_lt⟩ := lem_DesigualdadeComOsMinimais_i hreg hwlt hpos hγ hγnI hgt
  have habs_eq : fuzzyAbs r (α - β) = β - α :=
    (fuzzyAbs_sub_of_le hr hwlt hpos ((Order.strictPart_iff).mp hαβ).1).1
  have hα₁_mem : α₁ ∈ nullifyingSet (β - γ) := nullifyingMin_mem (β - γ)
  have hβα₁_γ : β - α₁ ∈ nullifyingSet γ := by
    rw [mem_nullifyingSet_iff] at hα₁_mem ⊢
    simp only [mid_sub, lo_sub, hi_sub] at hα₁_mem ⊢
    exact ⟨by linarith [hα₁_mem.1], by linarith [hα₁_mem.2]⟩
  have hclosed : α ∈ closedFuzzyBall r β γ ↔ StrictPart r α₁ α ∧ α ∉ nullifyingSet α₁ := by
    rw [mem_closedFuzzyBall_iff, habs_eq]
    constructor
    · intro hle
      have hα_nmem : α ∉ nullifyingSet α₁ := by
        intro hmem
        have hmin_le : r α₁ α := nullifyingMin_le hr hpos
          ((nullifyingSet_eq_iff.mpr (nullifyingMin_mem (β - γ))).symm ▸ hmem)
        have hhi_le : α₁.hi ≤ α.hi :=
          ((th_OrdemNosAnuladores hr (self_mem_nullifyingSet α₁) hmem).1 hpos).mp hmin_le
        have hneg : r (-α₁) (-α) := by
          have hmem' : α₁ ∈ nullifyingSet α :=
            nullifyingSet_eq_iff.mp (nullifyingSet_eq_iff.mpr hmem).symm
          exact rel_neg_of_mem_nullifyingSet_of_hi_le hr hpos hmem' hhi_le
        have hadd : r (β - α₁) (β - α) := by
          simpa only [sub_eq_add_neg, add_comm β] using hr.add_compat β hneg
        exact ((Order.strictPart_iff).mp (Order.StrictPart.trans_rel hγ_lt hadd)).2 hle
      refine ⟨?_, hα_nmem⟩
      by_contra hnot
      have hαα₁_le : r α α₁ := (Order.not_strictPart_iff).mp hnot
      have hst : StrictPart r α α₁ := (Order.strictPart_iff).mpr
        ⟨hαα₁_le, fun hle' ↦ hα_nmem (antisymm_of r hαα₁_le hle' ▸ self_mem_nullifyingSet α₁)⟩
      have hne : nullifyingSet α ≠ nullifyingSet α₁ := fun heq ↦
        hα_nmem (heq ▸ self_mem_nullifyingSet α)
      have hneg : StrictPart r (-α₁) (-α) :=
        ((prop_PropriedadeReciproca hr hwlt hne).1.2.2).mp hst
      have hadd : StrictPart r (β - α₁) (β - α) := by
        simpa only [sub_eq_add_neg, add_comm β] using hr.strict_add_compat β hneg
      exact ((Order.strictPart_iff).mp (Order.StrictPart.trans hγ_lt hadd)).2 hle
    · rintro ⟨hst, hα_nmem⟩
      have hne : nullifyingSet α₁ ≠ nullifyingSet α := fun heq ↦
        hα_nmem (heq ▸ self_mem_nullifyingSet α)
      have hneg : StrictPart r (-α) (-α₁) :=
        ((prop_PropriedadeReciproca hr hwlt hne).1.2.2).mp hst
      have hadd : StrictPart r (β - α) (β - α₁) := by
        simpa only [sub_eq_add_neg, add_comm β] using hr.strict_add_compat β hneg
      have hdiff_nmem : β - α ∉ nullifyingSet (β - α₁) := by
        rw [← nullifyingSet_eq_iff.mpr hβα₁_γ, mem_nullifyingSet_iff]
        simp only [mid_sub, lo_sub, hi_sub]
        intro ⟨h1, h2⟩
        apply hα_nmem
        rw [← nullifyingSet_eq_iff.mpr (nullifyingMin_mem (β - γ)), mem_nullifyingSet_iff]
        simp only [mid_sub, lo_sub, hi_sub]
        exact ⟨by linarith, by linarith⟩
      have hne' : nullifyingSet (β - α) ≠ nullifyingSet (β - α₁) := fun heq ↦
        hdiff_nmem (heq ▸ self_mem_nullifyingSet (β - α))
      have hst_γ : StrictPart r (β - α) γ :=
        (prop_PropriedadeReciproca hr hwlt hne').2.1 hadd γ
          (nullifyingSet_eq_iff.mp (nullifyingSet_eq_iff.mpr hβα₁_γ).symm)
      exact ((Order.strictPart_iff).mp hst_γ).1
  refine ⟨hclosed, ?_⟩
  rw [mem_openFuzzyBall_iff, habs_eq]
  constructor
  · intro hst
    exact hclosed.mp ((mem_closedFuzzyBall_iff).mpr
      (by rw [habs_eq]; exact ((Order.strictPart_iff).mp hst).1))
  · rintro ⟨hst, hα_nmem⟩
    have hne : nullifyingSet α₁ ≠ nullifyingSet α := fun heq ↦
      hα_nmem (heq ▸ self_mem_nullifyingSet α)
    have hneg : StrictPart r (-α) (-α₁) :=
      ((prop_PropriedadeReciproca hr hwlt hne).1.2.2).mp hst
    have hadd : StrictPart r (β - α) (β - α₁) := by
      simpa only [sub_eq_add_neg, add_comm β] using hr.strict_add_compat β hneg
    have hdiff_nmem : β - α ∉ nullifyingSet (β - α₁) := by
      rw [← nullifyingSet_eq_iff.mpr hβα₁_γ, mem_nullifyingSet_iff]
      simp only [mid_sub, lo_sub, hi_sub]
      intro ⟨h1, h2⟩
      apply hα_nmem
      rw [← nullifyingSet_eq_iff.mpr (nullifyingMin_mem (β - γ)), mem_nullifyingSet_iff]
      simp only [mid_sub, lo_sub, hi_sub]
      exact ⟨by linarith, by linarith⟩
    have hne' : nullifyingSet (β - α) ≠ nullifyingSet (β - α₁) := fun heq ↦
      hdiff_nmem (heq ▸ self_mem_nullifyingSet (β - α))
    exact (prop_PropriedadeReciproca hr hwlt hne').2.1 hadd γ
      (nullifyingSet_eq_iff.mp (nullifyingSet_eq_iff.mpr hβα₁_γ).symm)

private lemma right_ball_iff_of_gt
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hgt : β.mid - β.lo > γ.hi - γ.mid ∨ β.hi - β.mid > γ.mid - γ.lo)
    {α : TriangularFuzzy} (hβα : r β α) :
    let α₂ := nullifyingMin (β + γ)
    (α ∈ closedFuzzyBall r β γ ↔ StrictPart r α α₂) ∧
    (α ∈ openFuzzyBall r β γ ↔ StrictPart r α α₂) := by
  intro α₂
  have hr := hreg.arith_compat
  obtain ⟨_, hγ_lt⟩ := lem_DesigualdadeComOsMinimais_ii hreg hwlt hpos hγ hγnI hgt
  have habs_eq : fuzzyAbs r (α - β) = α - β :=
    (fuzzyAbs_sub_of_le hr hwlt hpos hβα).2
  have hα₂_mem : α₂ ∈ nullifyingSet (β + γ) := nullifyingMin_mem (β + γ)
  have hα₂β_γ : α₂ - β ∈ nullifyingSet γ := by
    rw [mem_nullifyingSet_iff] at hα₂_mem ⊢
    simp only [mid_sub, lo_sub, hi_sub, mid_add, lo_add, hi_add] at hα₂_mem ⊢
    exact ⟨by linarith [hα₂_mem.1], by linarith [hα₂_mem.2]⟩
  have hopen_of_st : StrictPart r α α₂ → StrictPart r (α - β) γ := by
    intro hst
    have hadd : StrictPart r (α - β) (α₂ - β) := by
      simpa only [sub_eq_add_neg] using hr.strict_add_compat (-β) hst
    have hdiff_nmem : α - β ∉ nullifyingSet (α₂ - β) := by
      rw [← nullifyingSet_eq_iff.mpr hα₂β_γ, mem_nullifyingSet_iff]
      simp only [mid_sub, lo_sub, hi_sub]
      intro ⟨h1, h2⟩
      have hα_mem : α ∈ nullifyingSet (β + γ) := by
        rw [mem_nullifyingSet_iff]
        simp only [mid_add, lo_add, hi_add]
        exact ⟨by linarith, by linarith⟩
      exact ((Order.strictPart_iff).mp hst).2 (nullifyingMin_le hr hpos hα_mem)
    have hne : nullifyingSet (α - β) ≠ nullifyingSet (α₂ - β) := fun heq ↦
      hdiff_nmem (heq ▸ self_mem_nullifyingSet (α - β))
    exact (prop_PropriedadeReciproca hr hwlt hne).2.1 hadd γ
      (nullifyingSet_eq_iff.mp (nullifyingSet_eq_iff.mpr hα₂β_γ).symm)
  rw [mem_closedFuzzyBall_iff, mem_openFuzzyBall_iff, habs_eq]
  refine ⟨⟨fun hle ↦ ?_, fun hst ↦ ((Order.strictPart_iff).mp (hopen_of_st hst)).1⟩,
    ⟨fun hst ↦ ?_, hopen_of_st⟩⟩
  · by_contra hnot
    have hle' : r α₂ α := (Order.not_strictPart_iff).mp hnot
    have hadd : r (α₂ - β) (α - β) := by
      simpa only [sub_eq_add_neg] using hr.add_compat (-β) hle'
    exact ((Order.strictPart_iff).mp (Order.StrictPart.trans_rel hγ_lt hadd)).2 hle
  · by_contra hnot
    have hle' : r α₂ α := (Order.not_strictPart_iff).mp hnot
    have hadd : r (α₂ - β) (α - β) := by
      simpa only [sub_eq_add_neg] using hr.add_compat (-β) hle'
    exact ((Order.strictPart_iff).mp (Order.StrictPart.trans_rel hγ_lt hadd)).2
      ((Order.strictPart_iff).mp hst).1

/-- Ball characterization when both margin conditions fail (`thm:BolasEIntervalos2` (i)). -/
theorem thm_BolasEIntervalos2_i
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hgt1 : β.mid - β.lo > γ.mid - γ.lo ∨ β.hi - β.mid > γ.hi - γ.mid)
    (hgt2 : β.mid - β.lo > γ.hi - γ.mid ∨ β.hi - β.mid > γ.mid - γ.lo) :
    closedFuzzyBall r β γ = openFuzzyBall r β γ ∧
    openFuzzyBall r β γ =
      openOrderInterval r (nullifyingMin (β - γ)) (nullifyingMin (β + γ)) \
        nullifyingSet (nullifyingMin (β - γ)) := by
  have hr := hreg.arith_compat
  set α₁ := nullifyingMin (β - γ)
  set α₂ := nullifyingMin (β + γ)
  have hst₁ : StrictPart r α₁ β := Order.StrictPart.of_rel_trans
    (nullifyingMin_le hr hpos (self_mem_nullifyingSet (β - γ)))
    (sub_strictPart_self_of_pos_not_mem_zeroSymmSet hr hwlt β hγ hγnI)
  have hβ_bg : StrictPart r β (β + γ) := by
    simpa only [zero_add, add_comm γ] using hr.strict_add_compat β hγ
  have hγ_nnull0 : γ ∉ nullifyingSet 0 := not_mem_nullifyingSet_zero_of_strictPos hγ hγnI
  have hne_bg : nullifyingSet β ≠ nullifyingSet (β + γ) :=
    nullifyingSet_ne_of_sub_not_mem (add_sub_self_not_mem_nullifyingSet_zero hγ_nnull0 β)
  have hst₂ : StrictPart r β α₂ :=
    (prop_PropriedadeReciproca hr hwlt hne_bg).2.1 hβ_bg α₂ (nullifyingMin_mem (β + γ))
  have hopen : openFuzzyBall r β γ =
      openOrderInterval r α₁ α₂ \ nullifyingSet α₁ := by
    ext α
    simp only [Set.mem_sdiff, mem_openOrderInterval_iff]
    by_cases hβα : r β α
    · rw [(right_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt2 hβα).2]
      refine ⟨fun h ↦ ⟨⟨Order.StrictPart.trans_rel hst₁ hβα, h⟩, fun hmem ↦ ?_⟩,
        fun ⟨⟨_, h⟩, _⟩ ↦ h⟩
      have hne : nullifyingSet α₁ ≠ nullifyingSet β := fun heq ↦ by
        have hβ_mem : β ∈ nullifyingSet (β - γ) :=
          (nullifyingSet_eq_iff.mpr (nullifyingMin_mem (β - γ))).symm ▸
            (heq ▸ self_mem_nullifyingSet β)
        rw [mem_nullifyingSet_iff] at hβ_mem
        simp only [mid_sub, lo_sub, hi_sub] at hβ_mem
        refine hγ_nnull0 (mem_nullifyingSet_iff.mpr ?_)
        simp only [mid_zero, lo_zero, hi_zero]
        exact ⟨by linarith [hβ_mem.1], by linarith [hβ_mem.2]⟩
      have hst_αβ : StrictPart r α β :=
        (prop_PropriedadeReciproca hr hwlt hne.symm).2.2 hst₁ α hmem
      exact ((Order.strictPart_iff).mp hst_αβ).2 hβα
    · have hαβ : StrictPart r α β := (Order.strictPart_iff_not_swap).mpr hβα
      rw [(left_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt1 hαβ).2]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Order.StrictPart.trans hαβ hst₂⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  refine ⟨?_, hopen⟩
  ext α
  by_cases hβα : r β α
  · rw [(right_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt2 hβα).1,
      (right_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt2 hβα).2]
  · have hαβ : StrictPart r α β := (Order.strictPart_iff_not_swap).mpr hβα
    rw [(left_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt1 hαβ).1,
      (left_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt1 hαβ).2]

/-- Ball characterization when only the first margin condition fails (`thm:BolasEIntervalos2` (ii)).
-/
theorem thm_BolasEIntervalos2_ii
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hgt1 : β.mid - β.lo > γ.mid - γ.lo ∨ β.hi - β.mid > γ.hi - γ.mid)
    (hm3 : β.mid - β.lo ≤ γ.hi - γ.mid) (hm4 : β.hi - β.mid ≤ γ.mid - γ.lo) :
    let α₁ := nullifyingMin (β - γ)
    let α₂ := triangular (β.hi + γ.lo) (β.mid + γ.mid) (β.lo + γ.hi) (by linarith) (by linarith)
    closedFuzzyBall r β γ = closedOrderInterval r α₁ α₂ \ nullifyingSet α₁ ∧
    openFuzzyBall r β γ = closedFuzzyBall r β γ \ {α₂} := by
  intro α₁ α₂
  have hr := hreg.arith_compat
  have hγ_nnull0 : γ ∉ nullifyingSet 0 := not_mem_nullifyingSet_zero_of_strictPos hγ hγnI
  have hst₁ : StrictPart r α₁ β := Order.StrictPart.of_rel_trans
    (nullifyingMin_le hr hpos (self_mem_nullifyingSet (β - γ)))
    (sub_strictPart_self_of_pos_not_mem_zeroSymmSet hr hwlt β hγ hγnI)
  have hα₂β : α₂ - β = γ := ext_coords
    (by simp only [α₂, lo_sub, lo_triangular]; ring)
    (by simp only [α₂, mid_sub, mid_triangular]; ring)
    (by simp only [α₂, hi_sub, hi_triangular]; ring)
  have hne₂ : nullifyingSet β ≠ nullifyingSet α₂ :=
    nullifyingSet_ne_of_sub_not_mem (by rwa [hα₂β])
  have hst₂ : StrictPart r β α₂ :=
    ((prop_PropriedadeReciproca hr hwlt hne₂).1.1).mpr (by rwa [hα₂β])
  have hclosed : closedFuzzyBall r β γ = closedOrderInterval r α₁ α₂ \ nullifyingSet α₁ := by
    ext α
    simp only [Set.mem_sdiff, mem_closedOrderInterval_iff]
    by_cases hβα : r β α
    · rw [(right_ball_iff_of_margins hr hwlt hpos hm3 hm4 hβα).1]
      refine ⟨fun h ↦ ⟨⟨trans_of r ((Order.strictPart_iff).mp hst₁).1 hβα, h⟩, fun hmem ↦ ?_⟩,
        fun ⟨⟨_, h⟩, _⟩ ↦ h⟩
      have hne : nullifyingSet α₁ ≠ nullifyingSet β := fun heq ↦ by
        have hβ_mem : β ∈ nullifyingSet (β - γ) :=
          (nullifyingSet_eq_iff.mpr (nullifyingMin_mem (β - γ))).symm ▸
            (heq ▸ self_mem_nullifyingSet β)
        rw [mem_nullifyingSet_iff] at hβ_mem
        simp only [mid_sub, lo_sub, hi_sub] at hβ_mem
        refine hγ_nnull0 (mem_nullifyingSet_iff.mpr ?_)
        simp only [mid_zero, lo_zero, hi_zero]
        exact ⟨by linarith [hβ_mem.1], by linarith [hβ_mem.2]⟩
      have hst_αβ : StrictPart r α β :=
        (prop_PropriedadeReciproca hr hwlt hne.symm).2.2 hst₁ α hmem
      exact ((Order.strictPart_iff).mp hst_αβ).2 hβα
    · have hαβ : StrictPart r α β := (Order.strictPart_iff_not_swap).mpr hβα
      rw [(left_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt1 hαβ).1]
      exact ⟨fun ⟨h1, h2⟩ ↦
          ⟨⟨((Order.strictPart_iff).mp h1).1,
            trans_of r ((Order.strictPart_iff).mp hαβ).1 ((Order.strictPart_iff).mp hst₂).1⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦
          ⟨(Order.strictPart_iff).mpr
            ⟨h1, fun hle ↦ h2 (antisymm_of r h1 hle ▸ self_mem_nullifyingSet α₁)⟩,
           h2⟩⟩
  refine ⟨hclosed, ?_⟩
  ext α
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hβα : r β α
  · rw [(right_ball_iff_of_margins hr hwlt hpos hm3 hm4 hβα).2,
      (right_ball_iff_of_margins hr hwlt hpos hm3 hm4 hβα).1]
    constructor
    · intro h
      have ⟨h1, h2⟩ := Order.strictPart_iff.mp h
      exact ⟨h1, fun heq ↦ h2 (heq ▸ refl_of r α₂)⟩
    · rintro ⟨h1, hne⟩
      exact Order.strictPart_iff.mpr ⟨h1, fun h2 ↦ hne (antisymm_of r h1 h2)⟩
  · have hαβ : StrictPart r α β := (Order.strictPart_iff_not_swap).mpr hβα
    rw [(left_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt1 hαβ).2,
      (left_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt1 hαβ).1]
    refine ⟨fun h ↦ ⟨h, fun heq ↦ ?_⟩, fun ⟨h, _⟩ ↦ h⟩
    rw [heq] at hαβ
    exact Order.strictPart_asymm hαβ hst₂

/-- Repaired ball characterization when only the second margin condition fails
(`thm:BolasEIntervalos2` (iii)), restoring the lower tail `[min(N_ull(α₁)), α₁)_⪯` of
`N_ull(α₁)`. -/
theorem thm_BolasEIntervalos2_iii
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r)
    {β γ : TriangularFuzzy} (hγ : StrictPart r 0 γ) (hγnI : γ ∉ zeroSymmSet)
    (hm1 : β.mid - β.lo ≤ γ.mid - γ.lo) (hm2 : β.hi - β.mid ≤ γ.hi - γ.mid)
    (hgt2 : β.mid - β.lo > γ.hi - γ.mid ∨ β.hi - β.mid > γ.mid - γ.lo) :
    let α₁ := triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo) (by linarith) (by linarith)
    let α₂ := nullifyingMin (β + γ)
    closedFuzzyBall r β γ =
      (halfOpenRightInterval r α₁ α₂ ∪ nullifyingSet α₁) \ ((fun δ ↦ α₁ + δ) '' zeroSymmSet) ∧
    closedFuzzyBall r β γ =
      halfOpenRightInterval r (nullifyingMin α₁) α₂ \ ((fun δ ↦ α₁ + δ) '' zeroSymmSet) ∧
    openFuzzyBall r β γ = closedFuzzyBall r β γ \ {α₁} := by
  intro α₁ α₂
  have hr := hreg.arith_compat
  have hγ_nnull0 : γ ∉ nullifyingSet 0 := not_mem_nullifyingSet_zero_of_strictPos hγ hγnI
  have hβα₁ : β - α₁ = γ := ext_coords
    (by simp only [α₁, lo_sub, hi_triangular]; ring)
    (by simp only [α₁, mid_sub, mid_triangular]; ring)
    (by simp only [α₁, hi_sub, lo_triangular]; ring)
  have hne₁ : nullifyingSet α₁ ≠ nullifyingSet β :=
    nullifyingSet_ne_of_sub_not_mem (by rwa [hβα₁])
  have hst₁ : StrictPart r α₁ β :=
    ((prop_PropriedadeReciproca hr hwlt hne₁).1.1).mpr (by rwa [hβα₁])
  have hβ_bg : StrictPart r β (β + γ) := by
    simpa only [zero_add, add_comm γ] using hr.strict_add_compat β hγ
  have hne_bg : nullifyingSet β ≠ nullifyingSet (β + γ) :=
    nullifyingSet_ne_of_sub_not_mem (add_sub_self_not_mem_nullifyingSet_zero hγ_nnull0 β)
  have hst₂ : StrictPart r β α₂ :=
    (prop_PropriedadeReciproca hr hwlt hne_bg).2.1 hβ_bg α₂ (nullifyingMin_mem (β + γ))
  have hst₁₂ : StrictPart r α₁ α₂ := Order.StrictPart.trans hst₁ hst₂
  have hmin_le_α₁ : r (nullifyingMin α₁) α₁ := nullifyingMin_le hr hpos (self_mem_nullifyingSet α₁)
  have hsecond : closedFuzzyBall r β γ =
      halfOpenRightInterval r (nullifyingMin α₁) α₂ \ ((fun δ ↦ α₁ + δ) '' zeroSymmSet) := by
    ext α
    simp only [Set.mem_sdiff, mem_halfOpenRightInterval_iff]
    by_cases hβα : r β α
    · rw [(right_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt2 hβα).1]
      refine ⟨fun h ↦ ⟨⟨trans_of r
          (trans_of r hmin_le_α₁ ((Order.strictPart_iff).mp hst₁).1) hβα, h⟩,
          fun himg ↦ ?_⟩,
        fun ⟨⟨_, h⟩, _⟩ ↦ h⟩
      rcases (mem_image_zeroSymmSet_iff hr hpos).mp himg with ⟨hmem, _⟩
      have hst_αβ : StrictPart r α β :=
        (prop_PropriedadeReciproca hr hwlt hne₁.symm).2.2 hst₁ α hmem
      exact ((Order.strictPart_iff).mp hst_αβ).2 hβα
    · have hαβ : StrictPart r α β := (Order.strictPart_iff_not_swap).mpr hβα
      rw [(left_ball_iff_of_margins hr hwlt hpos hγ hγnI hm1 hm2 hαβ).1]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Order.StrictPart.trans hαβ hst₂⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hfirst : closedFuzzyBall r β γ =
      (halfOpenRightInterval r α₁ α₂ ∪ nullifyingSet α₁) \ ((fun δ ↦ α₁ + δ) '' zeroSymmSet) := by
    rw [hsecond]
    ext α
    simp only [Set.mem_sdiff, mem_halfOpenRightInterval_iff, Set.mem_union,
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
      · exact ⟨nullifyingMin_le hr hpos hmem, Order.StrictPart.of_rel_trans (hnot hmem) hst₁₂⟩
  refine ⟨hfirst, hsecond, ?_⟩
  ext α
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hβα : r β α
  · rw [(right_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt2 hβα).2,
      (right_ball_iff_of_gt hreg hwlt hpos hγ hγnI hgt2 hβα).1]
    refine ⟨fun h ↦ ⟨h, fun heq ↦ ?_⟩, fun ⟨h, _⟩ ↦ h⟩
    rw [heq] at hβα
    exact ((Order.strictPart_iff).mp hst₁).2 hβα
  · have hαβ : StrictPart r α β := (Order.strictPart_iff_not_swap).mpr hβα
    rw [(left_ball_iff_of_margins hr hwlt hpos hγ hγnI hm1 hm2 hαβ).2,
      (left_ball_iff_of_margins hr hwlt hpos hγ hγnI hm1 hm2 hαβ).1]

/-- Universal source erratum counterexample for literal `thm:BolasEIntervalos2` (iii): for every
regular WLT order `r` with `I_0 ⊆ P_⪯`, taking `β = (0, 0, 2)`, `γ = (0, 1, 4)`, and
`α = (-1, -1, -1)` satisfies all hypotheses of item (iii) and `α ∈ B̄_⪯(β, γ)`, yet
`α ∉ [α₁, α₂)_⪯ \ (α₁ + I_0)` because `α ≺ α₁` in `N_ull(α₁)`. -/
theorem thm_BolasEIntervalos2_iii_literal_counterexample
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hpos : zeroSymmSet ⊆ positiveSet r) :
    ∃ (β γ α : TriangularFuzzy)
      (h₁ : β.hi - γ.hi ≤ β.mid - γ.mid) (h₂ : β.mid - γ.mid ≤ β.lo - γ.lo),
      StrictPart r 0 γ ∧ γ ∉ zeroSymmSet ∧
      β.mid - β.lo ≤ γ.mid - γ.lo ∧ β.hi - β.mid ≤ γ.hi - γ.mid ∧
      (β.mid - β.lo > γ.hi - γ.mid ∨ β.hi - β.mid > γ.mid - γ.lo) ∧
      α ∈ closedFuzzyBall r β γ ∧
      α ∉ halfOpenRightInterval r
        (triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo) h₁ h₂)
        (nullifyingMin (β + γ)) \
        ((fun δ ↦
          triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo) h₁ h₂ + δ) ''
            zeroSymmSet) := by
  let β := triangular 0 0 2 (by norm_num) (by norm_num)
  let γ := triangular 0 1 4 (by norm_num) (by norm_num)
  let α := triangular (-1) (-1) (-1) (by norm_num) (by norm_num)
  have h₁ : β.hi - γ.hi ≤ β.mid - γ.mid := by simp [β, γ]; norm_num
  have h₂ : β.mid - γ.mid ≤ β.lo - γ.lo := by simp [β, γ]
  have h0γ : StrictPart r 0 γ := by
    have hle : r 0 γ := (isMinMaxCompatible_iff_klirYuanRel r).mp hreg.minmax_compat 0 γ
      ⟨by simp [γ], by simp [γ], by simp [γ]⟩
    refine (Order.strictPart_iff).mpr ⟨hle, fun hge ↦ ?_⟩
    have hmid := congrArg mid (antisymm_of r hle hge)
    simp [γ] at hmid
  have hγnI : γ ∉ zeroSymmSet := by
    rw [mem_zeroSymmSet_coords_iff]
    simp [γ]
  have hm1 : β.mid - β.lo ≤ γ.mid - γ.lo := by simp [β, γ]
  have hm2 : β.hi - β.mid ≤ γ.hi - γ.mid := by simp [β, γ]; norm_num
  have hgt2 : β.mid - β.lo > γ.hi - γ.mid ∨ β.hi - β.mid > γ.mid - γ.lo := by
    right; simp [β, γ]
  have hball : α ∈ closedFuzzyBall r β γ := by
    rw [mem_closedFuzzyBall_iff, ← fuzzyAbs_neg, neg_sub_tfn]
    have h0_sub : r 0 (β - α) :=
      (isMinMaxCompatible_iff_klirYuanRel r).mp hreg.minmax_compat 0 (β - α)
        ⟨by simp only [α, β, lo_sub, lo_zero, lo_triangular, hi_triangular]; norm_num,
         by simp only [α, β, mid_sub, mid_zero, mid_triangular]; norm_num,
         by simp only [α, β, hi_sub, hi_zero, lo_triangular, hi_triangular]; norm_num⟩
    rw [fuzzyAbs_eq_self_iff.mpr (trans_of r
      ((isMinMaxCompatible_iff_klirYuanRel r).mp hreg.minmax_compat (-(β - α)) 0
        ⟨by simp only [α, β, lo_neg, hi_sub, lo_zero, lo_triangular, hi_triangular]; norm_num,
         by simp only [α, β, mid_neg, mid_sub, mid_zero, mid_triangular]; norm_num,
         by simp only [α, β, hi_neg, lo_sub, hi_zero, lo_triangular, hi_triangular]; norm_num⟩)
      h0_sub)]
    have hmem : β - α ∈ nullifyingSet γ := by
      rw [mem_nullifyingSet_iff]
      simp only [mid_sub, lo_sub, hi_sub, α, β, γ, mid_triangular, lo_triangular, hi_triangular]
      exact ⟨by norm_num, by norm_num⟩
    exact ((th_OrdemNosAnuladores hreg.arith_compat hmem (self_mem_nullifyingSet γ)).1 hpos).mpr
      (by simp [α, β, γ]; norm_num)
  have hnot_int : α ∉ halfOpenRightInterval r
      (triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo) h₁ h₂)
      (nullifyingMin (β + γ)) \
      ((fun δ ↦
        triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo) h₁ h₂ + δ) ''
          zeroSymmSet) := by
    rintro ⟨⟨hle, _⟩, _⟩
    set α₁ := triangular (β.hi - γ.hi) (β.mid - γ.mid) (β.lo - γ.lo) h₁ h₂
    have hmem : α ∈ nullifyingSet α₁ := by
      rw [mem_nullifyingSet_iff]
      simp only [α, β, γ, α₁, mid_triangular, lo_triangular, hi_triangular]
      exact ⟨by norm_num, by norm_num⟩
    have hhi_le : α₁.hi ≤ α.hi :=
      ((th_OrdemNosAnuladores hreg.arith_compat (self_mem_nullifyingSet α₁) hmem).1 hpos).mp hle
    simp only [α, β, γ, α₁, lo_triangular, hi_triangular] at hhi_le
    linarith
  exact ⟨β, γ, α, h₁, h₂, h0γ, hγnI, hm1, hm2, hgt2, hball, hnot_int⟩


end TriangularFuzzy

end

end Papers.arxiv_2504_21001
