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

public import Papers.arxiv_2504_21001.NaturalProjection
public import Papers.arxiv_2504_21001.AbsoluteValue

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Impossibility Results, `≤_{231}` Fuzzy Absolute Value, and Numerical Examples

This module formalizes the impossibility results for extensions of the pessimistic and optimistic
preorders (`exa:OrdensPessimistaeOtimista`), the non-WLT witness for `≤'_T` (`exa:Pre-ordemT`),
the proof that the lexicographic order `≤_{231}` induces a fuzzy absolute value without satisfying
the weak law of trichotomy (`exa:Ordem231InduzValorAbsolutoDifuso`), and the comparative numerical
examples of Section 6 (`exa:1`–`exa:4`) of arXiv:2504.21001v1.

## Main declarations

- `TriangularFuzzy.no_wlt_arithCompat_extension_pessimisticPreorder`,
  `TriangularFuzzy.no_fuzzyAbs_extension_pessimisticPreorder`,
  `TriangularFuzzy.no_wlt_arithCompat_extension_optimisticPreorder`,
  `TriangularFuzzy.pessimisticOrder_witness_nonvacuous`,
  `TriangularFuzzy.optimisticOrder_witness_nonvacuous`: impossibility results and non-vacuity
  witnesses in `exa:OrdensPessimistaeOtimista`.
- `TriangularFuzzy.totalSumAltOrder_wlt_witness`: concrete WLT failure witness `(-9, 1, 8)` in
  `exa:Pre-ordemT`.
- `TriangularFuzzy.fuzzyAbs_le231_eq_fuzzyAbs_upperSumOrder`,
  `TriangularFuzzy.le231_inducesFuzzyAbs`, `TriangularFuzzy.le231_fuzzyDist_nonneg`,
  `TriangularFuzzy.le231_fuzzyDist_eq_zero_iff`, `TriangularFuzzy.le231_fuzzyDist_symm`,
  `TriangularFuzzy.le231_fuzzyDist_triangle`: `≤_{231}` induces a fuzzy absolute value and fuzzy
  distance without WLT (`exa:Ordem231InduzValorAbsolutoDifuso`).
- `TriangularFuzzy.example1_reasonable_bounds`,
  `TriangularFuzzy.example1_no_reasonable_extension_of_cheng`,
  `TriangularFuzzy.example1_no_reasonable_extension_of_leeChen`,
  `TriangularFuzzy.example2_no_arithCompat_fuzzyAbs_of_swap`,
  `TriangularFuzzy.example2_no_fuzzyAbs_of_disjointSupport`,
  `TriangularFuzzy.example3_no_arithCompat_fuzzyAbs_of_aad`,
  `TriangularFuzzy.example3_no_fuzzyAbs_of_disjointSupport`,
  `TriangularFuzzy.example2_example3_disjointSupport_witness`,
  `TriangularFuzzy.example4_upperSum_vs_totalSum`: Section 6 numerical comparisons
  (`exa:1`–`exa:4`).

## Source correspondence

Formalizes `exa:OrdensPessimistaeOtimista` (L1223-1228, L1245-1247), `exa:Pre-ordemT` (L1304-1305),
`exa:Ordem231InduzValorAbsolutoDifuso` (L1672-1722), and Section 6 (`sec:ExemplosNumericos`,
`exa:1`–`exa:4`, L1774-1836) of arXiv:2504.21001v1.
-/

namespace Papers.arxiv_2504_21001

public section

namespace TriangularFuzzy

attribute [local instance] le231_isLinearOrder upperSumOrder_isLinearOrder
  totalSumOrder_isLinearOrder totalSumAltOrder_isLinearOrder pessimisticOrder_isLinearOrder

/-! ## Section 1: Impossibility Results for Pessimistic and Optimistic Preorders -/

/-- No arithmetic-compatible total order extending `StrictPart pessimisticPreorder` satisfies the
weak law of trichotomy (`exa:OrdensPessimistaeOtimista`, L1223-1225). -/
theorem no_wlt_arithCompat_extension_pessimisticPreorder
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hext : ∀ α β, StrictPart pessimisticPreorder α β → StrictPart r α β)
    (hr : IsArithmeticCompatible r) :
    ¬ IsWeakTrichotomy r := by
  intro hwlt
  let x := triangular (-1) 0 2 (by norm_num) (by norm_num)
  let w := triangular (-2) 0 2 (by norm_num) (by norm_num)
  let w' := triangular 0 0 0 (by norm_num) (by norm_num)
  have hne : nullifyingSet w ≠ nullifyingSet x := by
    intro heq
    have hmem : w ∈ nullifyingSet x := heq ▸ self_mem_nullifyingSet w
    rw [mem_nullifyingSet_iff] at hmem
    simp only [w, x, lo_triangular, hi_triangular] at hmem
    norm_num at hmem
  have hw_mem : w' ∈ nullifyingSet w := by
    rw [mem_nullifyingSet_iff]
    simp only [w', w, mid_triangular, lo_triangular, hi_triangular]
    norm_num
  have hwx : StrictPart r w x := hext w x <| by
    rw [strictPart_pessimisticPreorder_iff]
    simp only [w, x, lo_triangular, mid_triangular]
    norm_num
  have hxw' : StrictPart r x w' := hext x w' <| by
    rw [strictPart_pessimisticPreorder_iff]
    simp only [x, w', lo_triangular, mid_triangular]
    norm_num
  have hw'x : StrictPart r w' x :=
    (prop_PropriedadeReciproca hr hwlt hne.symm).2.2 hwx w' hw_mem
  exact Order.strictPart_asymm hxw' hw'x

/-- No total order extending `StrictPart pessimisticPreorder` induces a fuzzy absolute value
(`exa:OrdensPessimistaeOtimista`, L1226-1228). -/
theorem no_fuzzyAbs_extension_pessimisticPreorder
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hext : ∀ α β, StrictPart pessimisticPreorder α β → StrictPart r α β) :
    IsEmpty (InducesFuzzyAbs r) := by
  refine ⟨fun habs ↦ ?_⟩
  let δ := triangular (-1) 0 1 (by norm_num) (by norm_num)
  have hsym : -δ = δ := ext_coords (by simp [δ]) (by simp [δ]) (by simp [δ])
  have habs_δ : fuzzyAbs r δ = δ := (fuzzyAbs_eq_self_iff).mpr (by rw [hsym]; exact refl_of r δ)
  have h0δ : r 0 δ := by
    simpa only [habs_δ] using habs.nonneg δ
  have hδ0 : StrictPart r δ 0 := hext δ 0 <| by
    rw [strictPart_pessimisticPreorder_iff]
    simp only [δ, lo_triangular, mid_triangular, lo_zero, mid_zero]
    norm_num
  exact ((Order.strictPart_iff).mp hδ0).2 h0δ

/-- No arithmetic-compatible total order extending `StrictPart optimisticPreorder` satisfies the
weak law of trichotomy (`exa:OrdensPessimistaeOtimista`, L1245-1247). -/
theorem no_wlt_arithCompat_extension_optimisticPreorder
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hext : ∀ α β, StrictPart optimisticPreorder α β → StrictPart r α β)
    (hr : IsArithmeticCompatible r) :
    ¬ IsWeakTrichotomy r := by
  intro hwlt
  let x := triangular (-2) 0 1 (by norm_num) (by norm_num)
  let w := triangular (-2) 0 2 (by norm_num) (by norm_num)
  let w' := triangular 0 0 0 (by norm_num) (by norm_num)
  have hne : nullifyingSet w ≠ nullifyingSet x := by
    intro heq
    have hmem : w ∈ nullifyingSet x := heq ▸ self_mem_nullifyingSet w
    rw [mem_nullifyingSet_iff] at hmem
    simp only [w, x, lo_triangular, hi_triangular] at hmem
    norm_num at hmem
  have hw_mem : w' ∈ nullifyingSet w := by
    rw [mem_nullifyingSet_iff]
    simp only [w', w, mid_triangular, lo_triangular, hi_triangular]
    norm_num
  have hw'x : StrictPart r w' x := hext w' x <| by
    rw [strictPart_optimisticPreorder_iff]
    simp only [w', x, mid_triangular, hi_triangular]
    norm_num
  have hxw : StrictPart r x w := hext x w <| by
    rw [strictPart_optimisticPreorder_iff]
    simp only [x, w, mid_triangular, hi_triangular]
    norm_num
  have hxw' : StrictPart r x w' :=
    (prop_PropriedadeReciproca hr hwlt hne.symm).2.1 hxw w' hw_mem
  exact Order.strictPart_asymm hxw' hw'x

/-- Non-vacuity witness showing `pessimisticOrder` satisfies all hypotheses of
`no_wlt_arithCompat_extension_pessimisticPreorder` and
`no_fuzzyAbs_extension_pessimisticPreorder`. -/
theorem pessimisticOrder_witness_nonvacuous :
    IsLinearOrder TriangularFuzzy pessimisticOrder ∧
      IsArithmeticCompatible pessimisticOrder ∧
      (∀ α β, StrictPart pessimisticPreorder α β → StrictPart pessimisticOrder α β) :=
  ⟨pessimisticOrder_isLinearOrder, pessimisticOrder_isRegular.arith_compat,
    fun _ _ h ↦ strictPart_pessimisticPreorder_imp h⟩

/-- Non-vacuity witness showing `optimisticOrder` satisfies all hypotheses of
`no_wlt_arithCompat_extension_optimisticPreorder`. -/
theorem optimisticOrder_witness_nonvacuous :
    IsLinearOrder TriangularFuzzy optimisticOrder ∧
      IsArithmeticCompatible optimisticOrder ∧
      (∀ α β, StrictPart optimisticPreorder α β → StrictPart optimisticOrder α β) :=
  ⟨optimisticOrder_isLinearOrder, optimisticOrder_isRegular.arith_compat,
    fun _ _ h ↦ strictPart_optimisticPreorder_imp h⟩

/-! ## Section 2: `≤'_T` Witness (`exa:Pre-ordemT`) and `≤_{231}` Fuzzy Absolute Value -/

/-- The triple `α = (-9, 1, 8)` witnesses failure of WLT for `≤'_T` (`exa:Pre-ordemT`, L1304-1305):
`α ∉ I₀`, `0 <'_T α`, and `0 <'_T -α`. -/
theorem totalSumAltOrder_wlt_witness :
    let α := triangular (-9) 1 8 (by norm_num) (by norm_num)
    α ∉ zeroSymmSet ∧ StrictPart totalSumAltOrder 0 α ∧ StrictPart totalSumAltOrder 0 (-α) := by
  intro α
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_zeroSymmSet_coords_iff]
    simp only [α, mid_triangular]
    norm_num
  · rw [strictPart_totalSumAltOrder_iff]
    simp only [α, lo_zero, mid_zero, hi_zero, lo_triangular, mid_triangular, hi_triangular]
    norm_num
  · rw [strictPart_totalSumAltOrder_iff]
    simp only [α, lo_zero, mid_zero, hi_zero, lo_neg, mid_neg, hi_neg,
      lo_triangular, mid_triangular, hi_triangular]
    norm_num

/-- By `thm_OrdensRegularesCompativeisProjNatural`, `|·|_{≤_{231}} = |·|_{≤^+}`
(`exa:Ordem231InduzValorAbsolutoDifuso`, L1673-1675). -/
theorem fuzzyAbs_le231_eq_fuzzyAbs_upperSumOrder :
    fuzzyAbs le231 = fuzzyAbs upperSumOrder :=
  (thm_OrdensRegularesCompativeisProjNatural
    le231_isRegular le231_isProjectionCompatible zeroSymmSet_subset_positiveSet_le231).1

private lemma fuzzyAbs_upperSumOrder_of_mid_pos {z : TriangularFuzzy} (hz : 0 < z.mid) :
    fuzzyAbs upperSumOrder z = z :=
  (fuzzyAbs_eq_self_iff).mpr (upperSumOrder_iff.mpr (Or.inl (by simpa)))

private lemma fuzzyAbs_upperSumOrder_of_mid_neg {z : TriangularFuzzy} (hz : z.mid < 0) :
    fuzzyAbs upperSumOrder z = -z :=
  (fuzzyAbs_eq_neg_iff).mpr (upperSumOrder_iff.mpr (Or.inl (by simpa)))

private lemma mid_fuzzyAbs_upperSumOrder_eq_abs (z : TriangularFuzzy) :
    (fuzzyAbs upperSumOrder z).mid = |z.mid| := by
  rcases lt_trichotomy z.mid 0 with hneg | hzero | hpos
  · rw [fuzzyAbs_upperSumOrder_of_mid_neg hneg, mid_neg, abs_of_neg hneg]
  · simp only [hzero, abs_zero]
    rcases fuzzyAbs_or upperSumOrder z with h | h <;> simp [h, hzero]
  · rw [fuzzyAbs_upperSumOrder_of_mid_pos hpos, abs_of_pos hpos]

private lemma hi_fuzzyAbs_upperSumOrder_eq_max_of_mid_eq_zero
    {z : TriangularFuzzy} (hz : z.mid = 0) :
    (fuzzyAbs upperSumOrder z).hi = max z.hi (-z.lo) := by
  have h0 : upperSumOrder 0 (fuzzyAbs upperSumOrder z) :=
    upperSumOrder_inducesFuzzyAbs.nonneg z
  rw [upperSumOrder_iff] at h0
  simp only [lo_zero, mid_zero, hi_zero, add_zero] at h0
  rcases fuzzyAbs_or upperSumOrder z with h | h
  · rw [h] at h0 ⊢
    rcases h0 with hmid | ⟨_, hsum | ⟨hsum, _⟩⟩
    · linarith
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_left (by linarith)).symm
  · rw [h] at h0 ⊢
    simp only [lo_neg, mid_neg, hi_neg] at h0 ⊢
    rcases h0 with hmid | ⟨_, hsum | ⟨hsum, _⟩⟩
    · linarith
    · exact (max_eq_right (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm

private lemma hi_fuzzyAbs_upperSumOrder_add_le (x y : TriangularFuzzy)
    (hmid : (fuzzyAbs upperSumOrder (x + y)).mid =
      (fuzzyAbs upperSumOrder x + fuzzyAbs upperSumOrder y).mid) :
    (fuzzyAbs upperSumOrder (x + y)).hi ≤
      (fuzzyAbs upperSumOrder x + fuzzyAbs upperSumOrder y).hi := by
  rw [mid_add, mid_fuzzyAbs_upperSumOrder_eq_abs, mid_fuzzyAbs_upperSumOrder_eq_abs,
    mid_fuzzyAbs_upperSumOrder_eq_abs, mid_add] at hmid
  rw [hi_add]
  rcases lt_trichotomy x.mid 0 with hx | hx | hx <;>
    rcases lt_trichotomy y.mid 0 with hy | hy | hy
  · rw [fuzzyAbs_upperSumOrder_of_mid_neg (by rw [mid_add]; linarith),
      fuzzyAbs_upperSumOrder_of_mid_neg hx, fuzzyAbs_upperSumOrder_of_mid_neg hy,
      hi_neg, hi_neg, hi_neg, lo_add]
    linarith
  · rw [fuzzyAbs_upperSumOrder_of_mid_neg (by rw [mid_add]; linarith),
      fuzzyAbs_upperSumOrder_of_mid_neg hx,
      hi_fuzzyAbs_upperSumOrder_eq_max_of_mid_eq_zero hy, hi_neg, hi_neg, lo_add]
    linarith [le_max_right y.hi (-y.lo)]
  · rw [abs_of_neg hx, abs_of_pos hy] at hmid
    rcases le_total 0 (x.mid + y.mid) with hnn | hnp
    · rw [abs_of_nonneg hnn] at hmid; linarith
    · rw [abs_of_nonpos hnp] at hmid; linarith
  · rw [fuzzyAbs_upperSumOrder_of_mid_neg (by rw [mid_add]; linarith),
      hi_fuzzyAbs_upperSumOrder_eq_max_of_mid_eq_zero hx,
      fuzzyAbs_upperSumOrder_of_mid_neg hy, hi_neg, hi_neg, lo_add]
    linarith [le_max_right x.hi (-x.lo)]
  · rw [hi_fuzzyAbs_upperSumOrder_eq_max_of_mid_eq_zero (by rw [mid_add]; linarith),
      hi_fuzzyAbs_upperSumOrder_eq_max_of_mid_eq_zero hx,
      hi_fuzzyAbs_upperSumOrder_eq_max_of_mid_eq_zero hy, hi_add, lo_add]
    exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (by linarith [le_max_right x.hi (-x.lo), le_max_right y.hi (-y.lo)])
  · rw [fuzzyAbs_upperSumOrder_of_mid_pos (by rw [mid_add]; linarith),
      hi_fuzzyAbs_upperSumOrder_eq_max_of_mid_eq_zero hx,
      fuzzyAbs_upperSumOrder_of_mid_pos hy, hi_add]
    linarith [le_max_left x.hi (-x.lo)]
  · rw [abs_of_pos hx, abs_of_neg hy] at hmid
    rcases le_total 0 (x.mid + y.mid) with hnn | hnp
    · rw [abs_of_nonneg hnn] at hmid; linarith
    · rw [abs_of_nonpos hnp] at hmid; linarith
  · rw [fuzzyAbs_upperSumOrder_of_mid_pos (by rw [mid_add]; linarith),
      fuzzyAbs_upperSumOrder_of_mid_pos hx,
      hi_fuzzyAbs_upperSumOrder_eq_max_of_mid_eq_zero hy, hi_add]
    linarith [le_max_left y.hi (-y.lo)]
  · rw [fuzzyAbs_upperSumOrder_of_mid_pos (by rw [mid_add]; linarith),
      fuzzyAbs_upperSumOrder_of_mid_pos hx, fuzzyAbs_upperSumOrder_of_mid_pos hy, hi_add]

private lemma fuzzyAbs_upperSumOrder_add_le_le231 (x y : TriangularFuzzy) :
    le231 (fuzzyAbs upperSumOrder (x + y))
      (fuzzyAbs upperSumOrder x + fuzzyAbs upperSumOrder y) := by
  have h := upperSumOrder_inducesFuzzyAbs.add_le x y
  rw [upperSumOrder_iff] at h
  rw [le231_iff]
  rcases h with hmid | ⟨hmid, hsum | ⟨hsum, hhi⟩⟩
  · exact Or.inl hmid
  · have hhi_le := hi_fuzzyAbs_upperSumOrder_add_le x y hmid
    rcases lt_or_eq_of_le hhi_le with hlt | heq
    · exact Or.inr ⟨hmid, Or.inl hlt⟩
    · exact Or.inr ⟨hmid, Or.inr ⟨heq, by linarith⟩⟩
  · rcases lt_or_eq_of_le hhi with hlt | heq
    · exact Or.inr ⟨hmid, Or.inl hlt⟩
    · exact Or.inr ⟨hmid, Or.inr ⟨heq, by linarith⟩⟩

private lemma fuzzyAbs_upperSumOrder_le231_of_nullifying_shrink {z w : TriangularFuzzy}
    (hmid : z.mid = w.mid) (hsum : z.lo + z.hi = w.lo + w.hi) (hhi : z.hi ≤ w.hi) :
    le231 (fuzzyAbs upperSumOrder z) (fuzzyAbs upperSumOrder w) := by
  have := upperSumOrder_isLinearOrder
  have hlo : w.lo ≤ z.lo := by linarith
  rcases lt_trichotomy z.mid 0 with hlt | hzero | hgt
  · have hw : w.mid < 0 := hmid ▸ hlt
    rw [(fuzzyAbs_eq_neg_iff).mpr (upperSumOrder_iff.mpr (Or.inl (by simp [hlt]))),
      (fuzzyAbs_eq_neg_iff).mpr (upperSumOrder_iff.mpr (Or.inl (by simp [hw]))), le231_iff]
    rcases lt_or_eq_of_le hlo with hlo_lt | hlo_eq
    · exact Or.inr ⟨by simp [hmid], Or.inl (by simp [hlo_lt])⟩
    · exact Or.inr ⟨by simp [hmid], Or.inr ⟨by simp [hlo_eq], by simp only [lo_neg]; linarith⟩⟩
  · have hw : w.mid = 0 := hmid ▸ hzero
    rcases le_or_gt 0 (z.lo + z.hi) with hpos | hneg
    · have hw_pos : 0 ≤ w.lo + w.hi := hsum ▸ hpos
      have hz_abs : fuzzyAbs upperSumOrder z = z := by
        refine (fuzzyAbs_eq_self_iff).mpr (upperSumOrder_iff.mpr (Or.inr ⟨by simp [hzero], ?_⟩))
        simp only [lo_neg, hi_neg]
        rcases lt_or_eq_of_le (by linarith : -z.hi + -z.lo ≤ z.lo + z.hi) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, by linarith⟩
      have hw_abs : fuzzyAbs upperSumOrder w = w := by
        refine (fuzzyAbs_eq_self_iff).mpr (upperSumOrder_iff.mpr (Or.inr ⟨by simp [hw], ?_⟩))
        simp only [lo_neg, hi_neg]
        rcases lt_or_eq_of_le (by linarith : -w.hi + -w.lo ≤ w.lo + w.hi) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, by linarith⟩
      rw [hz_abs, hw_abs, le231_iff]
      rcases lt_or_eq_of_le hhi with hhi_lt | hhi_eq
      · exact Or.inr ⟨hmid, Or.inl hhi_lt⟩
      · exact Or.inr ⟨hmid, Or.inr ⟨hhi_eq, by linarith⟩⟩
    · have hw_neg : w.lo + w.hi < 0 := hsum ▸ hneg
      have hz_abs : fuzzyAbs upperSumOrder z = -z :=
        (fuzzyAbs_eq_neg_iff).mpr (upperSumOrder_iff.mpr
          (Or.inr ⟨by simp [hzero], Or.inl (by simp only [lo_neg, hi_neg]; linarith)⟩))
      have hw_abs : fuzzyAbs upperSumOrder w = -w :=
        (fuzzyAbs_eq_neg_iff).mpr (upperSumOrder_iff.mpr
          (Or.inr ⟨by simp [hw], Or.inl (by simp only [lo_neg, hi_neg]; linarith)⟩))
      rw [hz_abs, hw_abs, le231_iff]
      rcases lt_or_eq_of_le hlo with hlo_lt | hlo_eq
      · exact Or.inr ⟨by simp [hmid], Or.inl (by simp [hlo_lt])⟩
      · exact Or.inr ⟨by simp [hmid], Or.inr ⟨by simp [hlo_eq], by simp only [lo_neg]; linarith⟩⟩
  · have hw : 0 < w.mid := hmid ▸ hgt
    rw [(fuzzyAbs_eq_self_iff).mpr (upperSumOrder_iff.mpr (Or.inl (by simp [hgt]))),
      (fuzzyAbs_eq_self_iff).mpr (upperSumOrder_iff.mpr (Or.inl (by simp [hw]))), le231_iff]
    rcases lt_or_eq_of_le hhi with hhi_lt | hhi_eq
    · exact Or.inr ⟨hmid, Or.inl hhi_lt⟩
    · exact Or.inr ⟨hmid, Or.inr ⟨hhi_eq, by linarith⟩⟩

/-- Even though `≤_{231}` fails the weak law of trichotomy (`not_isWeakTrichotomy_le231`), it
induces a genuine fuzzy absolute value (`exa:Ordem231InduzValorAbsolutoDifuso`, L1676-1721). -/
theorem le231_inducesFuzzyAbs : InducesFuzzyAbs le231 where
  nonneg α := by
    rw [fuzzyAbs_le231_eq_fuzzyAbs_upperSumOrder]
    have h0 : upperSumOrder 0 (fuzzyAbs upperSumOrder α) :=
      upperSumOrder_inducesFuzzyAbs.nonneg α
    rw [upperSumOrder_iff] at h0
    rw [le231_iff]
    simp only [lo_zero, mid_zero, hi_zero, add_zero] at h0 ⊢
    rcases h0 with hmid | ⟨hmid, hsum | ⟨hsum, hhi⟩⟩
    · exact Or.inl hmid
    · refine Or.inr ⟨hmid, Or.inl ?_⟩
      have hlo : (fuzzyAbs upperSumOrder α).lo ≤ 0 := hmid ▸ (fuzzyAbs upperSumOrder α).lo_le_mid
      linarith
    · refine Or.inr ⟨hmid, ?_⟩
      rcases lt_or_eq_of_le hhi with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, by linarith⟩
  smul_hom t α := by
    rw [fuzzyAbs_le231_eq_fuzzyAbs_upperSumOrder]
    exact upperSumOrder_inducesFuzzyAbs.smul_hom t α
  add_le α β := by
    rw [fuzzyAbs_le231_eq_fuzzyAbs_upperSumOrder]
    exact fuzzyAbs_upperSumOrder_add_le_le231 α β
  triangle α β γ := by
    repeat rw [fuzzyAbs_le231_eq_fuzzyAbs_upperSumOrder]
    have hstep := fuzzyAbs_upperSumOrder_le231_of_nullifying_shrink
      (z := α - γ) (w := (α - β) + (β - γ))
      (by simp only [mid_sub, mid_add]; ring)
      (by simp only [lo_sub, hi_sub, lo_add, hi_add]; ring)
      (by simp only [hi_sub, hi_add]; linarith [β.lo_le_hi])
    exact trans_of le231 hstep (fuzzyAbs_upperSumOrder_add_le_le231 (α - β) (β - γ))

/-- `|α|_{≤_{231}} = 0 ↔ α = 0` (`exa:Ordem231InduzValorAbsolutoDifuso`, L1678-1679). -/
theorem le231_fuzzyAbs_eq_zero_iff (α : TriangularFuzzy) :
    fuzzyAbs le231 α = 0 ↔ α = 0 :=
  fuzzyAbs_eq_zero_iff (r := le231) α

/-- Nonnegativity `0 ≤_{231} D_{≤_{231}}(α, β)` (`exa:Ordem231InduzValorAbsolutoDifuso`,
L1719-1721). -/
theorem le231_fuzzyDist_nonneg (α β : TriangularFuzzy) :
    le231 0 (fuzzyDist le231 α β) :=
  le231_inducesFuzzyAbs.fuzzyDist_nonneg α β

/-- Scalar-equality criterion `D_{≤_{231}}(α, β) = 0 ↔ α = β ∧ ∃ t : ℝ, α = crisp t`
(`exa:Ordem231InduzValorAbsolutoDifuso`, L1719-1721). -/
theorem le231_fuzzyDist_eq_zero_iff (α β : TriangularFuzzy) :
    fuzzyDist le231 α β = 0 ↔ α = β ∧ ∃ t : ℝ, α = crisp t :=
  fuzzyDist_eq_zero_iff (r := le231) α β

/-- Symmetry `D_{≤_{231}}(α, β) = D_{≤_{231}}(β, α)` (`exa:Ordem231InduzValorAbsolutoDifuso`,
L1719-1721). -/
theorem le231_fuzzyDist_symm (α β : TriangularFuzzy) :
    fuzzyDist le231 α β = fuzzyDist le231 β α :=
  fuzzyDist_symm (r := le231) α β

/-- Triangle inequality `D_{≤_{231}}(α, γ) ≤_{231} D_{≤_{231}}(α, β) + D_{≤_{231}}(β, γ)`
(`exa:Ordem231InduzValorAbsolutoDifuso`, L1685-1721). -/
theorem le231_fuzzyDist_triangle (α β γ : TriangularFuzzy) :
    le231 (fuzzyDist le231 α γ) (fuzzyDist le231 α β + fuzzyDist le231 β γ) :=
  le231_inducesFuzzyAbs.fuzzyDist_triangle α β γ

/-! ## Section 3: Numerical Examples (`sec:ExemplosNumericos`, `exa:1`–`exa:4`) -/

/-- `exa:1` (L1774-1792): for `α = (-0.5, -0.3, -0.1)`, `β = (0.2806, 0.4806, 0.6806)`, and
`γ = (0.7, 0.7, 0.7)`, any reasonable ranking method satisfies `α ≺ -α` and `β ≺ γ`, as do both
`≤_T` and `≤^+`. -/
theorem example1_reasonable_bounds :
    let α := triangular (-0.5) (-0.3) (-0.1) (by norm_num) (by norm_num)
    let β := triangular 0.2806 0.4806 0.6806 (by norm_num) (by norm_num)
    let γ := crisp 0.7
    (∀ {r : TriangularFuzzy → TriangularFuzzy → Prop},
      IsReasonableRankingMethod r → StrictPart r α (-α) ∧ StrictPart r β γ) ∧
    (StrictPart totalSumOrder α (-α) ∧ StrictPart totalSumOrder β γ) ∧
    (StrictPart upperSumOrder α (-α) ∧ StrictPart upperSumOrder β γ) := by
  intro α β γ
  refine ⟨fun hr ↦ ⟨hr.disjoint_support_strict (by
        simp only [α, lo_neg, hi_triangular]; norm_num),
      hr.disjoint_support_strict (by
        simp only [β, γ, hi_triangular, lo_crisp]; norm_num)⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [strictPart_totalSumOrder_iff]
      simp only [α, lo_neg, mid_neg, hi_neg, lo_triangular, mid_triangular, hi_triangular]
      norm_num
    · rw [strictPart_totalSumOrder_iff]
      simp only [β, γ, lo_crisp, mid_crisp, hi_crisp, lo_triangular, mid_triangular, hi_triangular]
      norm_num
  · refine ⟨?_, ?_⟩
    · rw [strictPart_upperSumOrder_iff]
      simp only [α, lo_neg, mid_neg, hi_neg, lo_triangular, mid_triangular, hi_triangular]
      norm_num
    · rw [strictPart_upperSumOrder_iff]
      simp only [β, γ, lo_crisp, mid_crisp, hi_crisp, lo_triangular, mid_triangular, hi_triangular]
      norm_num

/-- `exa:1` (L1781-1787): no relation ranking `-α ≺ α` (such as Cheng's method `⪯_C`) admits any
extension to a reasonable ranking method. -/
theorem example1_no_reasonable_extension_of_cheng
    {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hcheng : StrictPart r (-triangular (-0.5) (-0.3) (-0.1) (by norm_num) (by norm_num))
      (triangular (-0.5) (-0.3) (-0.1) (by norm_num) (by norm_num))) :
    IsEmpty (IsReasonableRankingMethod r) :=
  ⟨fun hr ↦ Order.strictPart_asymm hcheng
    (hr.disjoint_support_strict (by
      simp only [lo_neg, hi_triangular]; norm_num))⟩

/-- `exa:1` (L1783-1787): no relation ranking `γ ≺ β` (such as Lee–Chen's method `⪯_LC`) admits
any extension to a reasonable ranking method. -/
theorem example1_no_reasonable_extension_of_leeChen
    {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hleechen : StrictPart r (crisp 0.7)
      (triangular 0.2806 0.4806 0.6806 (by norm_num) (by norm_num))) :
    IsEmpty (IsReasonableRankingMethod r) :=
  ⟨fun hr ↦ Order.strictPart_asymm hleechen
    (hr.disjoint_support_strict (by simp only [hi_triangular, lo_crisp]; norm_num))⟩

/-- `exa:2` (L1794-1815): `α = (0.2, 0.5, 0.8)` and `β = (0.4, 0.5, 0.6)` share a nullifying set;
both `≤_T` and `≤^+` rank `β < α` (whereas `≤_P` ranks `α < β`), and no arithmetic-compatible
total order ranking `α ≺ β` can induce a fuzzy absolute value. -/
theorem example2_no_arithCompat_fuzzyAbs_of_swap :
    let α := triangular 0.2 0.5 0.8 (by norm_num) (by norm_num)
    let β := triangular 0.4 0.5 0.6 (by norm_num) (by norm_num)
    β ∈ nullifyingSet α ∧
    StrictPart totalSumOrder β α ∧
    StrictPart upperSumOrder β α ∧
    StrictPart pessimisticOrder α β ∧
    ∀ {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r],
      IsArithmeticCompatible r → StrictPart r α β → IsEmpty (InducesFuzzyAbs r) := by
  intro α β
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_nullifyingSet_iff]
    simp only [α, β, lo_triangular, mid_triangular, hi_triangular]
    exact ⟨trivial, by norm_num⟩
  · rw [strictPart_totalSumOrder_iff]
    simp only [α, β, lo_triangular, mid_triangular, hi_triangular]
    right; refine ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · rw [strictPart_upperSumOrder_iff]
    simp only [α, β, lo_triangular, mid_triangular, hi_triangular]
    right; refine ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · rw [strictPart_pessimisticOrder_iff]
    simp only [α, β, lo_triangular, mid_triangular, hi_triangular]
    left; norm_num
  · intro r _ hr hαβ
    refine ⟨fun habs ↦ ?_⟩
    let δ := triangular (-0.4) 0 0.4 (by norm_num) (by norm_num)
    have hδI : δ ∈ zeroSymmSet := by
      rw [mem_zeroSymmSet_coords_iff]
      simp only [δ, lo_triangular, mid_triangular, hi_triangular]
      norm_num
    have hsym : -δ = δ := ((mem_zeroSymmSet_iff).mp hδI).2.symm
    have h0δ_le : r 0 δ := by
      have heq : fuzzyAbs r δ = δ := (fuzzyAbs_eq_self_iff).mpr (by rw [hsym]; exact refl_of r δ)
      simpa only [heq] using habs.nonneg δ
    have h0δ : StrictPart r 0 δ :=
      (Order.strictPart_iff).mpr ⟨h0δ_le, fun hδ0 ↦ ((mem_zeroSymmSet_iff).mp hδI).1
        (antisymm_of r hδ0 h0δ_le)⟩
    have hpos : zeroSymmSet ⊆ positiveSet r :=
      (prop_CompatibilidadeComPositivos hr).1.resolve_right
        (Set.not_disjoint_iff.mpr ⟨δ, hδI, mem_positiveSet_iff.mpr h0δ⟩)
    have hmem : β ∈ nullifyingSet α := by
      rw [mem_nullifyingSet_iff]
      simp only [α, β, lo_triangular, mid_triangular, hi_triangular]
      exact ⟨trivial, by norm_num⟩
    have hle : r β α :=
      ((th_OrdemNosAnuladores hr hmem (self_mem_nullifyingSet α)).1 hpos).mpr
        (by simp only [α, β, hi_triangular]; norm_num)
    exact ((Order.strictPart_iff).mp hαβ).2 hle

/-- `exa:3` (L1817-1826): `α = (0.1, 0.3, 0.5)` and `β = (0.2, 0.3, 0.4)` lie in the same
nullifying set, and no arithmetic-compatible total order ranking `α ≺ β` (such as `⪯_{AAD}`) can
induce a fuzzy absolute value. -/
theorem example3_no_arithCompat_fuzzyAbs_of_aad :
    let α := triangular 0.1 0.3 0.5 (by norm_num) (by norm_num)
    let β := triangular 0.2 0.3 0.4 (by norm_num) (by norm_num)
    β ∈ nullifyingSet α ∧
    ∀ {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r],
      IsArithmeticCompatible r → StrictPart r α β → IsEmpty (InducesFuzzyAbs r) := by
  intro α β
  refine ⟨?_, ?_⟩
  · rw [mem_nullifyingSet_iff]
    simp only [α, β, lo_triangular, mid_triangular, hi_triangular]
    exact ⟨trivial, by norm_num⟩
  · intro r _ hr hαβ
    refine ⟨fun habs ↦ ?_⟩
    let δ := triangular (-0.1) 0 0.1 (by norm_num) (by norm_num)
    have hδI : δ ∈ zeroSymmSet := by
      rw [mem_zeroSymmSet_coords_iff]
      simp only [δ, lo_triangular, mid_triangular, hi_triangular]
      norm_num
    have hsym : -δ = δ := ((mem_zeroSymmSet_iff).mp hδI).2.symm
    have h0δ_le : r 0 δ := by
      have heq : fuzzyAbs r δ = δ := (fuzzyAbs_eq_self_iff).mpr (by rw [hsym]; exact refl_of r δ)
      simpa only [heq] using habs.nonneg δ
    have h0δ : StrictPart r 0 δ :=
      (Order.strictPart_iff).mpr ⟨h0δ_le, fun hδ0 ↦ ((mem_zeroSymmSet_iff).mp hδI).1
        (antisymm_of r hδ0 h0δ_le)⟩
    have hpos : zeroSymmSet ⊆ positiveSet r :=
      (prop_CompatibilidadeComPositivos hr).1.resolve_right
        (Set.not_disjoint_iff.mpr ⟨δ, hδI, mem_positiveSet_iff.mpr h0δ⟩)
    have hmem : β ∈ nullifyingSet α := by
      rw [mem_nullifyingSet_iff]
      simp only [α, β, lo_triangular, mid_triangular, hi_triangular]
      exact ⟨trivial, by norm_num⟩
    have hle : r β α :=
      ((th_OrdemNosAnuladores hr hmem (self_mem_nullifyingSet α)).1 hpos).mpr
        (by simp only [α, β, hi_triangular]; norm_num)
    exact ((Order.strictPart_iff).mp hαβ).2 hle

/-- `exa:2` (L1811-1814): any total order satisfying disjoint-support strictness
(`def:MetodoRazoavel` (vi), satisfied by every method cited in `exa:2` — `BG₁`, `BG₃`, `DP₃`,
`FGM₁`, `FGM₃`, and `≤_P`) and ranking `(0.2, 0.5, 0.8) ≺ (0.4, 0.5, 0.6)` cannot induce a fuzzy
absolute value. Neither arithmetic compatibility nor projection compatibility is required. -/
theorem example2_no_fuzzyAbs_of_disjointSupport
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hsupp : ∀ {x y : TriangularFuzzy}, x.hi < y.lo → StrictPart r x y)
    (hαβ : StrictPart r (triangular 0.2 0.5 0.8 (by norm_num) (by norm_num))
      (triangular 0.4 0.5 0.6 (by norm_num) (by norm_num))) :
    IsEmpty (InducesFuzzyAbs r) := by
  refine ⟨fun habs ↦ ?_⟩
  let α := triangular 0.2 0.5 0.8 (by norm_num) (by norm_num)
  let β := triangular 0.4 0.5 0.6 (by norm_num) (by norm_num)
  let δ := triangular (-0.1) 0 0.1 (by norm_num) (by norm_num)
  have hβ_abs : fuzzyAbs r (β - 0) = β := by
    rw [sub_eq_add_neg, neg_zero_tfn, add_zero]
    refine (fuzzyAbs_eq_self_iff).mpr ((Order.strictPart_iff).mp ?_).1
    exact hsupp (by simp [β]; norm_num)
  have hβδ_abs : fuzzyAbs r (β - δ) = β - δ := by
    refine (fuzzyAbs_eq_self_iff).mpr ((Order.strictPart_iff).mp ?_).1
    exact hsupp (by simp [β, δ]; norm_num)
  have hδ_abs : fuzzyAbs r (δ - 0) = δ := by
    rw [sub_eq_add_neg, neg_zero_tfn, add_zero]
    have hsym : -δ = δ := ext_coords (by simp [δ]) (by simp [δ]) (by simp [δ])
    exact (fuzzyAbs_eq_self_iff).mpr (by rw [hsym]; exact refl_of r δ)
  have hsum : (β - δ) + δ = α :=
    ext_coords (by simp [α, β, δ]; norm_num) (by simp [α, β, δ])
      (by simp [α, β, δ]; norm_num)
  have htri : r β α := by
    have h := habs.triangle β δ 0
    rwa [hβ_abs, hβδ_abs, hδ_abs, hsum] at h
  exact ((Order.strictPart_iff).mp hαβ).2 htri

/-- `exa:3` (L1818-1820): any total order satisfying disjoint-support strictness
(`def:MetodoRazoavel` (vi), satisfied by `⪯_{AAD}` as noted in `exa:1`, L1789-1790) and ranking
`(0.1, 0.3, 0.5) ≺ (0.2, 0.3, 0.4)` cannot induce a fuzzy absolute value. Neither arithmetic
compatibility nor projection compatibility is required. -/
theorem example3_no_fuzzyAbs_of_disjointSupport
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hsupp : ∀ {x y : TriangularFuzzy}, x.hi < y.lo → StrictPart r x y)
    (hαβ : StrictPart r (triangular 0.1 0.3 0.5 (by norm_num) (by norm_num))
      (triangular 0.2 0.3 0.4 (by norm_num) (by norm_num))) :
    IsEmpty (InducesFuzzyAbs r) := by
  refine ⟨fun habs ↦ ?_⟩
  let α := triangular 0.1 0.3 0.5 (by norm_num) (by norm_num)
  let β := triangular 0.2 0.3 0.4 (by norm_num) (by norm_num)
  let δ := triangular (-0.05) 0 0.05 (by norm_num) (by norm_num)
  have hβ_abs : fuzzyAbs r (β - 0) = β := by
    rw [sub_eq_add_neg, neg_zero_tfn, add_zero]
    refine (fuzzyAbs_eq_self_iff).mpr ((Order.strictPart_iff).mp ?_).1
    exact hsupp (by simp [β]; norm_num)
  have hβδ_abs : fuzzyAbs r (β - δ) = β - δ := by
    refine (fuzzyAbs_eq_self_iff).mpr ((Order.strictPart_iff).mp ?_).1
    exact hsupp (by simp [β, δ]; norm_num)
  have hδ_abs : fuzzyAbs r (δ - 0) = δ := by
    rw [sub_eq_add_neg, neg_zero_tfn, add_zero]
    have hsym : -δ = δ := ext_coords (by simp [δ]) (by simp [δ]) (by simp [δ])
    exact (fuzzyAbs_eq_self_iff).mpr (by rw [hsym]; exact refl_of r δ)
  have hsum : (β - δ) + δ = α :=
    ext_coords (by simp [α, β, δ]; norm_num) (by simp [α, β, δ])
      (by simp [α, β, δ]; norm_num)
  have htri : r β α := by
    have h := habs.triangle β δ 0
    rwa [hβ_abs, hβδ_abs, hδ_abs, hsum] at h
  exact ((Order.strictPart_iff).mp hαβ).2 htri

/-- Non-vacuity witness for `example2_no_fuzzyAbs_of_disjointSupport` and
`example3_no_fuzzyAbs_of_disjointSupport`: `pessimisticOrder` is a linear order satisfying
disjoint-support strictness (`def:MetodoRazoavel` (vi)) and arithmetic compatibility that strictly
ranks `(0.2, 0.5, 0.8) ≺ (0.4, 0.5, 0.6)` and `(0.1, 0.3, 0.5) ≺ (0.2, 0.3, 0.4)`. -/
theorem example2_example3_disjointSupport_witness :
    IsLinearOrder TriangularFuzzy pessimisticOrder ∧
      IsArithmeticCompatible pessimisticOrder ∧
      (∀ {x y : TriangularFuzzy}, x.hi < y.lo → StrictPart pessimisticOrder x y) ∧
      StrictPart pessimisticOrder
        (triangular 0.2 0.5 0.8 (by norm_num) (by norm_num))
        (triangular 0.4 0.5 0.6 (by norm_num) (by norm_num)) ∧
      StrictPart pessimisticOrder
        (triangular 0.1 0.3 0.5 (by norm_num) (by norm_num))
        (triangular 0.2 0.3 0.4 (by norm_num) (by norm_num)) := by
  refine ⟨pessimisticOrder_isLinearOrder, pessimisticOrder_isRegular.arith_compat, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [strictPart_pessimisticOrder_iff]
    exact Or.inl (by linarith [x.lo_le_mid, x.mid_le_hi, y.lo_le_mid])
  · rw [strictPart_pessimisticOrder_iff]
    left
    simp only [lo_triangular, mid_triangular]
    norm_num
  · rw [strictPart_pessimisticOrder_iff]
    left
    simp only [lo_triangular, mid_triangular]
    norm_num

/-- `exa:4` (L1828-1836): for `α = (0.35, 0.5, 1)` and `β = (0.15, 0.65, 0.8)`, the upper-sum
order ranks `α <^+ β` while the total-sum order ranks `β <_T α`. -/
theorem example4_upperSum_vs_totalSum :
    let α := triangular 0.35 0.5 1 (by norm_num) (by norm_num)
    let β := triangular 0.15 0.65 0.8 (by norm_num) (by norm_num)
    StrictPart upperSumOrder α β ∧ StrictPart totalSumOrder β α := by
  intro α β
  refine ⟨?_, ?_⟩
  · rw [strictPart_upperSumOrder_iff]
    simp only [α, β, lo_triangular, mid_triangular, hi_triangular]
    norm_num
  · rw [strictPart_totalSumOrder_iff]
    simp only [α, β, lo_triangular, mid_triangular, hi_triangular]
    norm_num

end TriangularFuzzy

end

end Papers.arxiv_2504_21001
