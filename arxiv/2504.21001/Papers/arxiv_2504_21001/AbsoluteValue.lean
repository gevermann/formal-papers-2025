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

public import Papers.arxiv_2504_21001.NullifyingAndWLT

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fuzzy Absolute Value and Fuzzy Distance

This module formalizes the theory of induced fuzzy absolute values and fuzzy distances in Section
3.3 of arXiv:2504.21001v1.

## Main declarations

- `TriangularFuzzy.fuzzyAbs_eq_self_iff_zero_le`,
  `TriangularFuzzy.fuzzyAbs_smul`, `TriangularFuzzy.fuzzyAbs_add_le`,
  `TriangularFuzzy.fuzzyAbs_triangle`, `TriangularFuzzy.fuzzyAbs_sub_fuzzyAbs_le`,
  `TriangularFuzzy.thm_LFTeValorAbsoluto`: fuzzy absolute value properties induced by an
  arithmetic-compatible total order satisfying WLT with positive $0$-symmetric numbers
  (`thm:LFTeValorAbsoluto`).
- `TriangularFuzzy.fuzzyDist_nonneg`, `TriangularFuzzy.fuzzyDist_triangle`,
  `TriangularFuzzy.fuzzyDist_self_mem_nullifyingZero`, `TriangularFuzzy.fuzzyDist_self_eq_zero_iff`,
  `TriangularFuzzy.fuzzyDist_nullifyingMin_le`:
  fuzzy distance properties and minimal-distance remarks.

## Source correspondence

Formalizes `thm:LFTeValorAbsoluto` (L853-957) and the fuzzy distance remarks (L967-996) of
arXiv:2504.21001v1.

## Formalization Notes

- `def:ValorAbsolutoDifuso` (i) (L510) / L973: the source prints `\alpha = \beta \in` (and
  `\alpha = \beta \in \mathbb{R}`); `fuzzyDist_eq_zero_iff` (`OrderDefs.lean`) and
  `fuzzyDist_self_eq_zero_iff` establish the exact scalar criteria.
-/

namespace Papers.arxiv_2504_21001

public section

namespace TriangularFuzzy

private lemma neg_smul_tfn (t : ℝ) (α : TriangularFuzzy) : (-t) • α = -(t • α) := by
  rcases le_total 0 t with ht | ht
  · refine ext_coords ?_ ?_ ?_
    · rw [lo_smul_of_nonpos (neg_nonpos.mpr ht), lo_neg, hi_smul_of_nonneg ht, neg_mul]
    · rw [mid_smul, mid_neg, mid_smul, neg_mul]
    · rw [hi_smul_of_nonpos (neg_nonpos.mpr ht), hi_neg, lo_smul_of_nonneg ht, neg_mul]
  · refine ext_coords ?_ ?_ ?_
    · rw [lo_smul_of_nonneg (neg_nonneg.mpr ht), lo_neg, hi_smul_of_nonpos ht, neg_mul]
    · rw [mid_smul, mid_neg, mid_smul, neg_mul]
    · rw [hi_smul_of_nonneg (neg_nonneg.mpr ht), hi_neg, lo_smul_of_nonpos ht, neg_mul]

private lemma smul_neg_tfn (t : ℝ) (α : TriangularFuzzy) : t • (-α) = -(t • α) := by
  rcases le_total 0 t with ht | ht
  · refine ext_coords ?_ ?_ ?_
    · rw [lo_smul_of_nonneg ht, lo_neg, lo_neg, hi_smul_of_nonneg ht, mul_neg]
    · rw [mid_smul, mid_neg, mid_neg, mid_smul, mul_neg]
    · rw [hi_smul_of_nonneg ht, hi_neg, hi_neg, lo_smul_of_nonneg ht, mul_neg]
  · refine ext_coords ?_ ?_ ?_
    · rw [lo_smul_of_nonpos ht, hi_neg, lo_neg, hi_smul_of_nonpos ht, mul_neg]
    · rw [mid_smul, mid_neg, mid_neg, mid_smul, mul_neg]
    · rw [hi_smul_of_nonpos ht, lo_neg, hi_neg, lo_smul_of_nonpos ht, mul_neg]

lemma fuzzyAbs_or (r : TriangularFuzzy → TriangularFuzzy → Prop) (α : TriangularFuzzy) :
    fuzzyAbs r α = α ∨ fuzzyAbs r α = -α := by
  rw [fuzzyAbs_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zero_le_of_mem_nullifyingSet_zero
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hpos : zeroSymmSet ⊆ positiveSet r) {δ : TriangularFuzzy} (hδ : δ ∈ nullifyingSet 0) :
    r 0 δ := by
  rw [nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff] at hδ
  rcases hδ with hδ | rfl
  · exact ((Order.strictPart_iff).mp (mem_positiveSet_iff.mp (hpos hδ))).1
  · exact refl_of r 0

private lemma strictPart_of_mem_nullifyingSet_of_hi_lt'
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {α α' α'' : TriangularFuzzy} (hα' : α' ∈ nullifyingSet α)
    (hα'' : α'' ∈ nullifyingSet α) (hlt : α'.hi < α''.hi) :
    StrictPart r α' α'' := by
  have hord := (th_OrdemNosAnuladores hr hα' hα'').1 hpos
  have hord' := (th_OrdemNosAnuladores hr hα'' hα').1 hpos
  exact (Order.strictPart_iff).mpr ⟨hord.mpr hlt.le, fun h ↦ not_le.mpr hlt (hord'.mp h)⟩

lemma strictPart_neg_of_mem_nullifyingSet_of_hi_lt
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {x y : TriangularFuzzy} (hmem : x ∈ nullifyingSet y) (hlt : y.hi < x.hi) :
    StrictPart r (-y) (-x) := by
  rw [mem_nullifyingSet_iff] at hmem
  have hnx : -x ∈ nullifyingSet (-y) := by
    rw [mem_nullifyingSet_iff]
    simp only [mid_neg, lo_neg, hi_neg, hmem.1]
    exact ⟨trivial, by linarith [hmem.2]⟩
  exact strictPart_of_mem_nullifyingSet_of_hi_lt' hr hpos (self_mem_nullifyingSet (-y)) hnx
    (by simp only [hi_neg]; linarith [hmem.2])

lemma rel_neg_of_mem_nullifyingSet_of_hi_le
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {x y : TriangularFuzzy} (hmem : x ∈ nullifyingSet y) (hle : x.hi ≤ y.hi) :
    r (-x) (-y) := by
  rw [mem_nullifyingSet_iff] at hmem
  have hnx : -x ∈ nullifyingSet (-y) := by
    rw [mem_nullifyingSet_iff]
    simp only [mid_neg, lo_neg, hi_neg, hmem.1]
    exact ⟨trivial, by linarith [hmem.2]⟩
  exact ((th_OrdemNosAnuladores hr hnx (self_mem_nullifyingSet (-y))).1 hpos).mpr
    (by simp only [hi_neg]; linarith [hmem.2])

lemma mem_image_zeroSymmSet_iff
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {α₁ x : TriangularFuzzy} :
    x ∈ (fun δ ↦ α₁ + δ) '' zeroSymmSet ↔ x ∈ nullifyingSet α₁ ∧ StrictPart r α₁ x := by
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    rw [mem_zeroSymmSet_coords_iff] at hδ
    have hmem : α₁ + δ ∈ nullifyingSet α₁ := by
      rw [mem_nullifyingSet_iff]
      simp only [mid_add, lo_add, hi_add, hδ.1, hδ.2.1, add_zero]
      exact ⟨trivial, by ring⟩
    refine ⟨hmem, strictPart_of_mem_nullifyingSet_of_hi_lt' hr hpos
      (self_mem_nullifyingSet α₁) hmem ?_⟩
    simp only [hi_add]
    linarith [hδ.2.2]
  · rintro ⟨hx, hst⟩
    have hle : α₁.hi ≤ x.hi :=
      ((th_OrdemNosAnuladores hr (self_mem_nullifyingSet α₁) hx).1 hpos).mp
        ((Order.strictPart_iff).mp hst).1
    have hlt : α₁.hi < x.hi := lt_of_le_of_ne hle fun heq ↦ by
      rw [mem_nullifyingSet_iff] at hx
      have heqx : x = α₁ := ext_coords (by linarith) hx.1 heq.symm
      exact ((Order.strictPart_iff).mp hst).2 (heqx ▸ refl_of r α₁)
    have hmem_img : x ∈ (fun δ ↦ α₁ + δ) '' nullifyingSet 0 := by
      rw [add_nullifyingSet_zero]
      exact ⟨hx, hle⟩
    rcases hmem_img with ⟨δ, hδ0, rfl⟩
    rw [nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff] at hδ0
    rcases hδ0 with hδ | rfl
    · exact ⟨δ, hδ, rfl⟩
    · simp only [add_zero, lt_self_iff_false] at hlt

lemma not_mem_image_zeroSymmSet_iff
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {α₁ x : TriangularFuzzy} :
    x ∉ (fun δ ↦ α₁ + δ) '' zeroSymmSet ↔ (x ∈ nullifyingSet α₁ → r x α₁) := by
  rw [mem_image_zeroSymmSet_iff hr hpos, not_and, Order.not_strictPart_iff]

/-! ### Induced Fuzzy Absolute Value (`thm:LFTeValorAbsoluto`) -/

/-- Characterization of `|α|_⪯ = α` by `0 ⪯ α` (`thm:LFTeValorAbsoluto` (i), first part). -/
theorem fuzzyAbs_eq_self_iff_zero_le
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hwlt : IsWeakTrichotomy r) (hpos : zeroSymmSet ⊆ positiveSet r)
    (α : TriangularFuzzy) :
    fuzzyAbs r α = α ↔ r 0 α := by
  rw [fuzzyAbs_eq_self_iff]
  by_cases hα : α ∈ zeroSymmSet
  · have hsym : -α = α := ((mem_zeroSymmSet_iff).mp hα).2.symm
    rw [hsym]
    exact ⟨fun _ ↦ ((Order.strictPart_iff).mp (mem_positiveSet_iff.mp (hpos hα))).1,
      fun _ ↦ refl_of r α⟩
  · rw [isWeakTrichotomy_def] at hwlt
    rcases hwlt α hα with ⟨rfl, _, _⟩ | ⟨_, h0a, hna⟩ | ⟨hne, hna, h0na⟩
    · simp [neg_zero_tfn, refl_of r 0]
    · have hr0a : r 0 α := ((Order.strictPart_iff).mp h0a).1
      have hrna0 : r (-α) 0 := (Order.not_strictPart_iff).mp hna
      exact ⟨fun _ ↦ hr0a, fun _ ↦ trans_of r hrna0 hr0a⟩
    · have hnr0a : ¬ r 0 α := fun h0 ↦ hna ((Order.strictPart_iff).mpr
        ⟨h0, fun ha0 ↦ hne (antisymm_of r ha0 h0)⟩)
      have hst0na := (Order.strictPart_iff).mp h0na
      exact ⟨fun hnaa ↦ absurd (trans_of r hst0na.1 hnaa) hnr0a, fun h0 ↦ absurd h0 hnr0a⟩

/-- Positive homogeneity `|t • α|_⪯ = |t| • |α|_⪯` (`thm:LFTeValorAbsoluto` (ii)). -/
theorem fuzzyAbs_smul
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r) (t : ℝ) (α : TriangularFuzzy) :
    fuzzyAbs r (t • α) = |t| • fuzzyAbs r α := by
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : (0 : ℝ) • α = 0 := ext_coords
      (by rw [lo_smul_of_nonneg le_rfl, zero_mul, lo_zero])
      (by rw [mid_smul, zero_mul, mid_zero])
      (by rw [hi_smul_of_nonneg le_rfl, zero_mul, hi_zero])
    have habs0 : (0 : ℝ) • fuzzyAbs r α = 0 := ext_coords
      (by rw [lo_smul_of_nonneg le_rfl, zero_mul, lo_zero])
      (by rw [mid_smul, zero_mul, mid_zero])
      (by rw [hi_smul_of_nonneg le_rfl, zero_mul, hi_zero])
    rw [h0, abs_zero, habs0, (fuzzyAbs_eq_zero_iff 0).mpr rfl]
  by_cases hα : α ∈ zeroSymmSet
  · have htα : t • α ∈ zeroSymmSet := smul_mem_zeroSymmSet ht0 hα
    have habs_α : |t| • α ∈ zeroSymmSet := smul_mem_zeroSymmSet (abs_ne_zero.mpr ht0) hα
    have h1 : fuzzyAbs r (t • α) = t • α :=
      (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr
        ((Order.strictPart_iff).mp (mem_positiveSet_iff.mp (hpos htα))).1
    have h2 : fuzzyAbs r α = α :=
      (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr
        ((Order.strictPart_iff).mp (mem_positiveSet_iff.mp (hpos hα))).1
    rw [h1, h2]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, neg_smul_tfn, ← smul_neg_tfn, ← ((mem_zeroSymmSet_iff).mp hα).2]
  · have hpos_case : ∀ β : TriangularFuzzy, StrictPart r 0 β →
        fuzzyAbs r (t • β) = |t| • fuzzyAbs r β := by
      intro β h0β
      have hr0β : r 0 β := ((Order.strictPart_iff).mp h0β).1
      have hβ_abs : fuzzyAbs r β = β := (fuzzyAbs_eq_self_iff_zero_le hwlt hpos β).mpr hr0β
      rw [hβ_abs]
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        have hr0tβ : r 0 (t • β) := by simpa only [smul_zero] using hr.smul_compat ht hr0β
        exact (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr hr0tβ
      · rw [abs_of_nonpos ht, neg_smul_tfn, ← fuzzyAbs_neg]
        have hr0ntβ : r 0 ((-t) • β) := by
          simpa only [smul_zero] using hr.smul_compat (neg_nonneg.mpr ht) hr0β
        rw [neg_smul_tfn] at hr0ntβ
        exact (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr hr0ntβ
    rcases ((prop_CompatibilidadeComPositivos hr).2.1.mp hpos) α with rfl | h0α | h0na
    · simp [(fuzzyAbs_eq_zero_iff 0).mpr rfl]
    · exact hpos_case α h0α
    · rw [← fuzzyAbs_neg α, ← fuzzyAbs_neg (t • α), ← smul_neg_tfn]
      exact hpos_case (-α) h0na

/-- Subadditivity `|α + β|_⪯ ⪯ |α|_⪯ + |β|_⪯` (`thm:LFTeValorAbsoluto` (iii)). -/
theorem fuzzyAbs_add_le
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (α β : TriangularFuzzy) :
    r (fuzzyAbs r (α + β)) (fuzzyAbs r α + fuzzyAbs r β) := by
  have hpos_sum : r (α + β) (fuzzyAbs r α + fuzzyAbs r β) := by
    have h1 : r (α + β) (fuzzyAbs r α + β) := hr.add_compat β (le_fuzzyAbs α)
    have h2 : r (fuzzyAbs r α + β) (fuzzyAbs r α + fuzzyAbs r β) := by
      simpa only [add_comm] using hr.add_compat (fuzzyAbs r α) (le_fuzzyAbs β)
    exact trans_of r h1 h2
  have hneg_sum : r (-(α + β)) (fuzzyAbs r α + fuzzyAbs r β) := by
    rw [neg_add_tfn]
    have h1 : r (-α + -β) (fuzzyAbs r α + -β) := hr.add_compat (-β) (neg_le_fuzzyAbs α)
    have h2 : r (fuzzyAbs r α + -β) (fuzzyAbs r α + fuzzyAbs r β) := by
      simpa only [add_comm] using hr.add_compat (fuzzyAbs r α) (neg_le_fuzzyAbs β)
    exact trans_of r h1 h2
  rcases fuzzyAbs_or r (α + β) with h1 | h2
  · rwa [h1]
  · rwa [h2]

lemma fuzzyAbs_sub_of_le
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r) {x y : TriangularFuzzy} (hxy : r x y) :
    fuzzyAbs r (x - y) = y - x ∧ fuzzyAbs r (y - x) = y - x := by
  have hr0 : r 0 (y - x) := (cor_PropriedadeNormaLTP hr hxy).1 hpos
  have h1 : fuzzyAbs r (y - x) = y - x := (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr hr0
  refine ⟨?_, h1⟩
  rw [← fuzzyAbs_neg, neg_sub_tfn]
  exact h1

/-- Triangle inequality `|α - γ|_⪯ ⪯ |α - β|_⪯ + |β - γ|_⪯` (`thm:LFTeValorAbsoluto` (iv)). -/
theorem fuzzyAbs_triangle
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r) (α β γ : TriangularFuzzy) :
    r (fuzzyAbs r (α - γ)) (fuzzyAbs r (α - β) + fuzzyAbs r (β - γ)) := by
  have hself : ∀ x : TriangularFuzzy, r 0 (x - x) := fun x ↦
    (cor_PropriedadeNormaLTP hr (refl_of r x)).1 hpos
  rcases total_of r α β with hab | hba <;> rcases total_of r β γ with hbc | hcb
  · -- Case 1: α ⪯ β ⪯ γ
    have hac : r α γ := trans_of r hab hbc
    rw [(fuzzyAbs_sub_of_le hr hwlt hpos hac).1, (fuzzyAbs_sub_of_le hr hwlt hpos hab).1,
      (fuzzyAbs_sub_of_le hr hwlt hpos hbc).1]
    have heq : (β - α) + (γ - β) = (γ - α) + (β - β) :=
      ext_coords (by simp only [lo_add, lo_sub]; ring)
        (by simp only [mid_add, mid_sub]; ring)
        (by simp only [hi_add, hi_sub]; ring)
    rw [heq]
    simpa only [zero_add, add_comm (β - β) (γ - α)] using hr.add_compat (γ - α) (hself β)
  · rcases total_of r α γ with hac | hca
    · -- Case 2: α ⪯ γ ⪯ β
      rw [(fuzzyAbs_sub_of_le hr hwlt hpos hac).1, (fuzzyAbs_sub_of_le hr hwlt hpos hab).1,
        (fuzzyAbs_sub_of_le hr hwlt hpos hcb).2]
      have h1 : r (γ - α) (β - α) := by
        simpa only [sub_eq_add_neg] using hr.add_compat (-α) hcb
      have h2 : r (β - α) ((β - α) + (β - γ)) := by
        simpa only [zero_add, add_comm (β - γ) (β - α)] using
          hr.add_compat (β - α) ((cor_PropriedadeNormaLTP hr hcb).1 hpos)
      exact trans_of r h1 h2
    · -- Case 5: γ ⪯ α ⪯ β
      rw [(fuzzyAbs_sub_of_le hr hwlt hpos hca).2, (fuzzyAbs_sub_of_le hr hwlt hpos hab).1,
        (fuzzyAbs_sub_of_le hr hwlt hpos hcb).2]
      have h1 : r (α - γ) (β - γ) := by
        simpa only [sub_eq_add_neg] using hr.add_compat (-γ) hab
      have h2 : r (β - γ) ((β - α) + (β - γ)) := by
        simpa only [zero_add] using hr.add_compat (β - γ) ((cor_PropriedadeNormaLTP hr hab).1 hpos)
      exact trans_of r h1 h2
  · rcases total_of r α γ with hac | hca
    · -- Case 3: β ⪯ α ⪯ γ
      rw [(fuzzyAbs_sub_of_le hr hwlt hpos hac).1, (fuzzyAbs_sub_of_le hr hwlt hpos hba).2,
        (fuzzyAbs_sub_of_le hr hwlt hpos hbc).1]
      by_cases hnull : nullifyingSet α = nullifyingSet β
      · have hβ : β ∈ nullifyingSet α := hnull ▸ self_mem_nullifyingSet β
        rw [mem_nullifyingSet_iff] at hβ
        have heq : (α - β) + (γ - β) = (γ - α) + (β - β) :=
          ext_coords (by simp; linarith) (by simp; linarith) (by simp; linarith)
        rw [heq]
        simpa only [zero_add, add_comm (β - β) (γ - α)] using hr.add_compat (γ - α) (hself β)
      · have hst : StrictPart r β α :=
          (Order.strictPart_iff).mpr ⟨hba, fun h ↦ hnull (by rw [antisymm_of r hba h])⟩
        have hneg : r (-α) (-β) :=
          ((Order.strictPart_iff).mp
            ((prop_PropriedadeReciproca hr hwlt (Ne.symm hnull)).1.2.2.mp hst)).1
        have h1 : r (γ - α) (γ - β) := by
          simpa only [sub_eq_add_neg, add_comm γ] using hr.add_compat γ hneg
        have h2 : r (γ - β) ((α - β) + (γ - β)) := by
          simpa only [zero_add] using
            hr.add_compat (γ - β) ((cor_PropriedadeNormaLTP hr hba).1 hpos)
        exact trans_of r h1 h2
    · -- Case 4: β ⪯ γ ⪯ α
      rw [(fuzzyAbs_sub_of_le hr hwlt hpos hca).2, (fuzzyAbs_sub_of_le hr hwlt hpos hba).2,
        (fuzzyAbs_sub_of_le hr hwlt hpos hbc).1]
      by_cases hnull : nullifyingSet β = nullifyingSet γ
      · have hγ : γ ∈ nullifyingSet β := hnull ▸ self_mem_nullifyingSet γ
        rw [mem_nullifyingSet_iff] at hγ
        have heq : (α - β) + (γ - β) = (α - γ) + (β - β) :=
          ext_coords (by simp; linarith) (by simp; linarith) (by simp; linarith)
        rw [heq]
        simpa only [zero_add, add_comm (β - β) (α - γ)] using hr.add_compat (α - γ) (hself β)
      · have hst : StrictPart r β γ :=
          (Order.strictPart_iff).mpr ⟨hbc, fun h ↦ hnull (by rw [antisymm_of r hbc h])⟩
        have hneg : r (-γ) (-β) :=
          ((Order.strictPart_iff).mp ((prop_PropriedadeReciproca hr hwlt hnull).1.2.2.mp hst)).1
        have h1 : r (α - γ) (α - β) := by
          simpa only [sub_eq_add_neg, add_comm α] using hr.add_compat α hneg
        have h2 : r (α - β) ((α - β) + (γ - β)) := by
          simpa only [zero_add, add_comm (γ - β) (α - β)] using
            hr.add_compat (α - β) ((cor_PropriedadeNormaLTP hr hbc).1 hpos)
        exact trans_of r h1 h2
  · -- Case 6: γ ⪯ β ⪯ α
    have hca : r γ α := trans_of r hcb hba
    rw [(fuzzyAbs_sub_of_le hr hwlt hpos hca).2, (fuzzyAbs_sub_of_le hr hwlt hpos hba).2,
      (fuzzyAbs_sub_of_le hr hwlt hpos hcb).2]
    have heq : (α - β) + (β - γ) = (α - γ) + (β - β) :=
      ext_coords (by simp only [lo_add, lo_sub]; ring)
        (by simp only [mid_add, mid_sub]; ring)
        (by simp only [hi_add, hi_sub]; ring)
    rw [heq]
    simpa only [zero_add, add_comm (β - β) (α - γ)] using hr.add_compat (α - γ) (hself β)

/-- Reverse triangle inequality `||α|_⪯ - |β|_⪯|_⪯ ⪯ |α - β|_⪯` (`thm:LFTeValorAbsoluto` (v)).
-/
theorem fuzzyAbs_sub_fuzzyAbs_le
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r) (α β : TriangularFuzzy) :
    r (fuzzyAbs r (fuzzyAbs r α - fuzzyAbs r β)) (fuzzyAbs r (α - β)) := by
  have hle_case : ∀ x y : TriangularFuzzy, r x y →
      r (fuzzyAbs r (fuzzyAbs r x - fuzzyAbs r y)) (fuzzyAbs r (x - y)) := by
    intro x y hxy
    rw [(fuzzyAbs_sub_of_le hr hwlt hpos hxy).1]
    by_cases h0x : r 0 x
    · have h0y : r 0 y := trans_of r h0x hxy
      rw [(fuzzyAbs_eq_self_iff_zero_le hwlt hpos x).mpr h0x,
        (fuzzyAbs_eq_self_iff_zero_le hwlt hpos y).mpr h0y,
        (fuzzyAbs_sub_of_le hr hwlt hpos hxy).1]
      exact refl_of r (y - x)
    · have hnx : fuzzyAbs r x = -x := by
        rcases fuzzyAbs_or r x with h | h
        · exact absurd ((fuzzyAbs_eq_self_iff_zero_le hwlt hpos x).mp h) h0x
        · exact h
      have hrxnx : r x (-x) := (total_of r x (-x)).resolve_right
        (fun h ↦ h0x ((fuzzyAbs_eq_self_iff_zero_le hwlt hpos x).mp
          ((fuzzyAbs_eq_self_iff).mpr h)))
      rw [hnx]
      rcases fuzzyAbs_or r y with hy | hny
      · rw [hy]
        have heq : (-x) - y = -(x + y) := ext_coords (by simp; ring) (by simp; ring) (by simp; ring)
        rw [heq, fuzzyAbs_neg]
        have h1 : r (x + y) (y - x) := by
          simpa only [sub_eq_add_neg, add_comm y] using hr.add_compat y hrxnx
        have h2 : r (-(x + y)) (y - x) := by
          have hry : r (-y) y := fuzzyAbs_eq_self_iff.mp hy
          have hadd : r (-x + -y) (-x + y) := by
            simpa only [add_comm (-x)] using hr.add_compat (-x) hry
          have heq1 : -(x + y) = -x + -y := neg_add_tfn x y
          have heq2 : y - x = -x + y := by rw [sub_eq_add_neg, add_comm]
          rwa [heq1, heq2]
        rcases fuzzyAbs_or r (x + y) with ha | ha
        · rwa [ha]
        · rwa [ha]
      · rw [hny]
        have heq : (-x) - (-y) = y - x :=
          ext_coords (by simp; ring) (by simp; ring) (by simp; ring)
        rw [heq, (fuzzyAbs_sub_of_le hr hwlt hpos hxy).2]
        exact refl_of r (y - x)
  rcases total_of r α β with hab | hba
  · exact hle_case α β hab
  · have h1 : fuzzyAbs r (fuzzyAbs r α - fuzzyAbs r β) =
        fuzzyAbs r (fuzzyAbs r β - fuzzyAbs r α) := by
      rw [← fuzzyAbs_neg, neg_sub_tfn]
    have h2 : fuzzyAbs r (α - β) = fuzzyAbs r (β - α) := by
      rw [← fuzzyAbs_neg, neg_sub_tfn]
    rw [h1, h2]
    exact hle_case β α hba

/-- An arithmetic-compatible total order satisfying WLT with positive $0$-symmetric numbers
induces a fuzzy absolute value (`thm:LFTeValorAbsoluto`). -/
theorem thm_LFTeValorAbsoluto
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r) :
    InducesFuzzyAbs r where
  nonneg α := (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mp (by
    rcases fuzzyAbs_or r α with h | h
    · conv_lhs => rw [h]
    · conv_lhs => rw [h]
      rw [fuzzyAbs_neg, h])
  smul_hom := fuzzyAbs_smul hr hwlt hpos
  add_le := fuzzyAbs_add_le hr
  triangle := fuzzyAbs_triangle hr hwlt hpos

/-! ### Fuzzy Distance and Minimal-Distance Remarks (L967–996) -/

/-- Nonnegativity `0 ⪯ D_⪯(α, β)`. -/
theorem fuzzyDist_nonneg
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r) (α β : TriangularFuzzy) :
    r 0 (fuzzyDist r α β) :=
  (thm_LFTeValorAbsoluto hr hwlt hpos).nonneg (α - β)

/-- Self-distance vanishes if and only if `α` is a crisp real number (L981). -/
theorem fuzzyDist_self_eq_zero_iff
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (α : TriangularFuzzy) :
    fuzzyDist r α α = 0 ↔ ∃ t : ℝ, α = crisp t := by
  simpa using fuzzyDist_eq_zero_iff (r := r) α α

/-- Triangle inequality `D_⪯(α, γ) ⪯ D_⪯(α, β) + D_⪯(β, γ)`. -/
theorem fuzzyDist_triangle
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r) (α β γ : TriangularFuzzy) :
    r (fuzzyDist r α γ) (fuzzyDist r α β + fuzzyDist r β γ) :=
  fuzzyAbs_triangle hr hwlt hpos α β γ

/-- Self-distance lies in `N_ull(0)` (L980). -/
theorem fuzzyDist_self_mem_nullifyingZero
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hwlt : IsWeakTrichotomy r) (hpos : zeroSymmSet ⊆ positiveSet r)
    (α : TriangularFuzzy) :
    fuzzyDist r α α ∈ nullifyingSet 0 := by
  have hmem : α - α ∈ nullifyingSet 0 := by
    rw [mem_nullifyingSet_iff]
    simp only [mid_sub, sub_self, mid_zero, lo_sub, hi_sub, lo_zero, hi_zero]
    exact ⟨trivial, by ring⟩
  rw [fuzzyDist_apply, (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr
    (zero_le_of_mem_nullifyingSet_zero hpos hmem)]
  exact hmem

/-- `nullifyingMin α` minimizes `D_⪯(·, α)` on `N_ull(α)`, with strict inequality whenever
`α ≠ nullifyingMin α` (L988–995). -/
theorem fuzzyDist_nullifyingMin_le
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r) (α : TriangularFuzzy) :
    r (fuzzyDist r (nullifyingMin α) α) (fuzzyDist r α α) ∧
    (fuzzyDist r (nullifyingMin α) α = fuzzyDist r α α ↔ α = nullifyingMin α) := by
  set α₀ := nullifyingMin α
  have hα₀_mem : α₀ ∈ nullifyingSet α := nullifyingMin_mem α
  have hdiff_mem : α₀ - α ∈ nullifyingSet 0 := by
    rw [mem_nullifyingSet_iff] at hα₀_mem ⊢
    simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero, hα₀_mem.1]
    exact ⟨sub_self _, by linarith [hα₀_mem.2]⟩
  have hd0 : fuzzyDist r α₀ α = α₀ - α := by
    rw [fuzzyDist_apply]
    exact (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr
      (zero_le_of_mem_nullifyingSet_zero hpos hdiff_mem)
  have hda : fuzzyDist r α α = α - α := by
    rw [fuzzyDist_apply]
    exact (fuzzyAbs_eq_self_iff_zero_le hwlt hpos _).mpr
      ((cor_PropriedadeNormaLTP hr (refl_of r α)).1 hpos)
  rcases exists_add_zeroSymm_of_mem_nullifyingSet (self_mem_nullifyingSet α) with h | ⟨δ, hδ, hα⟩
  · have hα_eq : α = α₀ := h
    rw [hα_eq]
    exact ⟨refl_of r _, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hδ_coords := (mem_zeroSymmSet_coords_iff).mp hδ
    have hsum : fuzzyDist r α α = fuzzyDist r α₀ α + δ := by
      rw [hda, hd0, hα]
      refine ext_coords ?_ ?_ ?_
      · simp only [lo_sub, lo_add, hδ_coords.1]; ring
      · simp only [mid_sub, mid_add, hδ_coords.2.1]; ring
      · simp only [hi_sub, hi_add]; ring
    have h0δ : StrictPart r 0 δ := mem_positiveSet_iff.mp (hpos hδ)
    have hst : StrictPart r (fuzzyDist r α₀ α) (fuzzyDist r α α) := by
      rw [hsum]
      simpa only [zero_add, add_comm δ] using hr.strict_add_compat (fuzzyDist r α₀ α) h0δ
    have hne_α : α ≠ α₀ := by
      intro heq
      have hlo := congrArg lo heq
      rw [hα] at hlo
      simp only [lo_add] at hlo
      linarith [hδ_coords.1]
    exact ⟨((Order.strictPart_iff).mp hst).1,
      ⟨fun heq ↦ absurd (heq ▸ refl_of r _) ((Order.strictPart_iff).mp hst).2,
       fun heq ↦ absurd heq hne_α⟩⟩


end TriangularFuzzy

end

end Papers.arxiv_2504_21001
