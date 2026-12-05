module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24574.Section4

/-!
# PBW Support Invariants and Degree-$0$ Action for $(\mathfrak{g}, \mathfrak{g}_{-1})$

Formalization of the PBW monomial sorting invariants, weight-drop estimates, and degree-$0$
shifted action for $W(\mathfrak{g}_{-1}, \varphi)$ in Section 4 of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`.

## Main Results

* `gNegOneShiftedOp`: the shifted operator $\iota(\mathrm{D}(-1, k)) - \varphi(t^k)$.
* `word_sort_support_invariant_main`: PBW weight and mode-sum bounds for sorted monomial words.
* `pbwWeight_lt_of_mem_support_gNegOneShiftedOp`: strict PBW weight decrease under the shifted
  action of $\mathrm{D}(-1, k) - \varphi(t^k)$.
* `gNegOneShiftedOp_smul_gNegOnePBWBasis_deg_zero_expand`: degree-$0$ PBW expansion of
  $(\mathrm{D}(-1, k) - \varphi(t^k)) \cdot u$.
-/

public section

namespace Papers.arxiv_2509_24574

open LieAlgebra LieModule UniversalEnvelopingAlgebra TauCeti.UniversalEnvelopingAlgebra
  LaurentPolynomial
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. PBW Basis Helpers and Word-Sorting Support Invariants -/

private abbrev MMode := PBWMode GeZeroDeg

private noncomputable abbrev gMon (w : List MMode) : UniversalEnvelopingAlgebra ℂ LoopWitt :=
  pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w

private lemma gMon_nil : gMon [] = 1 := pbwMonomial_nil _ _ _

private lemma gMon_cons (i : MMode) (w : List MMode) :
    gMon (i :: w) = UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis i : LoopWitt) * gMon w :=
  pbwMonomial_cons _ _ _ i w

private lemma gMon_append (w₁ w₂ : List MMode) : gMon (w₁ ++ w₂) = gMon w₁ * gMon w₂ :=
  pbwMonomial_append _ _ _ w₁ w₂

private noncomputable abbrev vGen (φ : WhittakerFunction gNegOne) := whittakerGen gNegOne φ

private noncomputable abbrev gPBW (φ : WhittakerFunction gNegOne) := gNegOnePBWBasis φ

private noncomputable abbrev gRep (φ : WhittakerFunction gNegOne) := (gNegOnePBWBasis φ).repr

/-- Shifted enveloping-algebra operator $\mathrm{D}(-1, k) - \varphi(\mathrm{D}(-1, k))$ in
$U(\mathfrak{g})$. -/
@[expose] noncomputable def gNegOneShiftedOp (φ : WhittakerFunction gNegOne) (k : ℤ) :
    UniversalEnvelopingAlgebra ℂ LoopWitt :=
  UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k) -
    algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
      (gNegOneModeFun φ (LaurentPolynomial.T k))

lemma gNegOneShiftedOp_def (φ : WhittakerFunction gNegOne) (k : ℤ) :
    gNegOneShiftedOp φ k =
      UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
          (gNegOneModeFun φ (LaurentPolynomial.T k)) := rfl

lemma gNegOneShiftedOp_smul_whittakerGen (φ : WhittakerFunction gNegOne) (k : ℤ) :
    gNegOneShiftedOp φ k • whittakerGen gNegOne φ = 0 := by
  have hact :=
    whittakerGen_mem_whittakerSpace gNegOne φ ⟨D (-1) (by omega) k, D_negOne_mem_gNegOne k⟩
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
  rw [gNegOneShiftedOp, sub_smul, algebraMap_smul, gNegOneModeFun_T, hact, sub_self]

lemma mem_whittakerSpace_gNegOne_iff (φ : WhittakerFunction gNegOne)
    (v : UniversalWhittakerModule gNegOne φ) :
    v ∈ whittakerSpace gNegOne φ (UniversalWhittakerModule gNegOne φ) ↔
      ∀ k : ℤ, gNegOneShiftedOp φ k • v = 0 := by
  rw [mem_whittakerSpace_iff]
  refine ⟨fun hv k ↦ ?_, fun hk x ↦ ?_⟩
  · have h := hv ⟨D (-1) (by omega) k, D_negOne_mem_gNegOne k⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at h
    rw [gNegOneShiftedOp, sub_smul, algebraMap_smul, gNegOneModeFun_T, h, sub_self]
  · rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket]
    have hx : x = ∑ k ∈ (gNegOneBasis.repr x).support, gNegOneBasis.repr x k • gNegOneBasis k := by
      conv_lhs => rw [← gNegOneBasis.linearCombination_repr x, Finsupp.linearCombination_apply]
      rfl
    rw [hx, Submodule.coe_sum, map_sum, Finset.sum_smul]
    have hphi : φ.apply (∑ k ∈ (gNegOneBasis.repr x).support,
        gNegOneBasis.repr x k • gNegOneBasis k) =
        ∑ k ∈ (gNegOneBasis.repr x).support, φ.apply (gNegOneBasis.repr x k • gNegOneBasis k) :=
      map_sum φ.toLinearMap _ _
    rw [hphi, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [SetLike.val_smul, map_smul, smul_assoc, coe_gNegOneBasis]
    have h0 := hk k
    rw [gNegOneShiftedOp, sub_smul, algebraMap_smul, gNegOneModeFun_T, sub_eq_zero] at h0
    have hsub : (⟨D (-1) (by omega) k, D_negOne_mem_gNegOne k⟩ : gNegOne) = gNegOneBasis k :=
      Subtype.ext (coe_gNegOneBasis k).symm
    rw [h0, hsub, WhittakerFunction.apply_smul, mul_smul]

lemma mem_support_finset_sum_gNegOne {ι α M : Type*} [AddCommMonoid M]
    {s : Finset ι} {F : ι → α →₀ M} {x : α} (hx : x ∈ (∑ i ∈ s, F i).support) :
    ∃ i ∈ s, x ∈ (F i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, his, hxi⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem his, hxi⟩

lemma finsupp_sum_apply_eval {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (F : ι → α →₀ M) (a : α) : (∑ i ∈ s, F i) a = ∑ i ∈ s, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

lemma laurent_coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ[T;T⁻¹]) (m : ℤ) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ _ => simp [Finset.sum_insert ‹_›]

lemma toFinsupp_sort_eq (α : PBWMode GeZeroDeg →₀ ℕ) :
    Multiset.toFinsupp
      ((α.toMultiset.sort (· ≤ ·) : List (PBWMode GeZeroDeg)) :
        Multiset (PBWMode GeZeroDeg)) = α := by
  rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

lemma single_le_of_mem_support {α : PBWMode GeZeroDeg →₀ ℕ} {p : PBWMode GeZeroDeg}
    (hp : p ∈ α.support) : Finsupp.single p 1 ≤ α :=
  Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp))

lemma lth_single_sub_add {α : PBWMode GeZeroDeg →₀ ℕ} {p q : PBWMode GeZeroDeg}
    (hp : p ∈ α.support) :
    lth (α - Finsupp.single p 1 + Finsupp.single q 1) = lth α := by
  rw [lth_add, lth_single]
  conv_rhs => rw [← tsub_add_cancel_of_le (single_le_of_mem_support hp), lth_add, lth_single]

lemma split_pos_zero_spec (α : PBWMode GeZeroDeg →₀ ℕ) :
    α.filter (fun p ↦ 0 < p.deg.1) + α.filter (fun p ↦ p.deg.1 = 0) = α ∧
      (∀ p ∈ (α.filter (fun p ↦ 0 < p.deg.1)).support, 0 < p.deg.1) ∧
      (∀ q ∈ (α.filter (fun p ↦ p.deg.1 = 0)).support, q.deg.1 = 0) := by
  refine ⟨?_, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · ext p; simp only [Finsupp.add_apply, Finsupp.filter_apply]; have := p.deg.2; split_ifs <;> omega
  · rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hp; split_ifs at hp with h <;> simp_all
  · rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hq; split_ifs at hq with h <;> simp_all

lemma lthAt_zero_eq_zero_of_pos {posPart : PBWMode GeZeroDeg →₀ ℕ}
    (hpos : ∀ p ∈ posPart.support, 0 < p.deg.1) : lthAt posPart ⟨0, le_rfl⟩ = 0 := by
  classical
  simp only [lthAt_def, Finsupp.sum]; refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hqp := hpos q hq; split_ifs with h0q
  · have hq0 : q.deg.1 = 0 := congrArg Subtype.val h0q; omega
  · rfl

private lemma mem_support_repr_span_gNegOnePBWBasis (φ : WhittakerFunction gNegOne)
    {P : (MMode →₀ ℕ) → Prop} {v : UniversalWhittakerModule gNegOne φ}
    (hv : v ∈ Submodule.span ℂ {u | ∃ γ : MMode →₀ ℕ, P γ ∧ u = gPBW φ γ})
    {β : MMode →₀ ℕ} (hβ : β ∈ (gRep φ v).support) : P β := by
  revert hβ
  refine Submodule.span_induction (p := fun u _ ↦ β ∈ (gRep φ u).support → P β) ?_ (by simp)
    (fun _ _ _ _ ih₁ ih₂ h ↦ by
      rw [map_add] at h
      rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h2
      · exact ih₁ h1
      · exact ih₂ h2)
    (fun _ _ _ ih h ↦ by rw [map_smul] at h; exact ih (Finsupp.support_smul h)) hv
  rintro _ ⟨γ, hγ, rfl⟩ h
  change β ∈ (gRep φ (gPBW φ γ)).support at h
  simp only [(gPBW φ).repr_self, Finsupp.support_single, ne_eq, one_ne_zero,
    not_false_eq_true, Finset.mem_singleton] at h
  rwa [h]

lemma pbwBasisVec_gNegOne_eq (φ : WhittakerFunction gNegOne) (α : PBWMode GeZeroDeg →₀ ℕ) :
    pbwBasisVec gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis α =
      gNegOnePBWBasis φ α :=
  (pbwBasisVec_apply gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis α).trans
    (gNegOnePBWBasis_apply φ α).symm

lemma mem_support_repr_of_mem_pbwSpanLt_gNegOne (φ : WhittakerFunction gNegOne)
    {k : ℕ} {v : UniversalWhittakerModule gNegOne φ}
    (hv : v ∈ pbwSpanLt gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis k)
    {β : PBWMode GeZeroDeg →₀ ℕ} (hβ : β ∈ ((gNegOnePBWBasis φ).repr v).support) : lth β < k := by
  revert hβ
  refine pbwSpanLt_induction gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis
    (p := fun u ↦ β ∈ (gRep φ u).support → lth β < k) ?_ (by simp)
    (fun _ _ ih₁ ih₂ h ↦ by
      rw [LinearEquiv.map_add] at h
      rcases Finset.mem_union.mp (Finsupp.support_add h) with h1 | h2
      · exact ih₁ h1
      · exact ih₂ h2)
    (fun _ _ ih h ↦ by rw [LinearEquiv.map_smul] at h; exact ih (Finsupp.support_smul h)) hv
  intro γ hγ h; rw [pbwBasisVec_gNegOne_eq] at h
  change β ∈ (gRep φ (gPBW φ γ)).support at h
  simp only [(gPBW φ).repr_self, Finsupp.support_single, ne_eq, one_ne_zero,
    not_false_eq_true, Finset.mem_singleton] at h
  rwa [h]

lemma lth_toFinsupp_coe_gNegOne (u : List (PBWMode GeZeroDeg)) :
    lth (Multiset.toFinsupp (u : Multiset (PBWMode GeZeroDeg))) = u.length := by
  rw [lth_def, ← Finsupp.card_toMultiset_eq_degree, Multiset.toFinsupp_toMultiset,
    Multiset.coe_card]

lemma lth_lt_length_of_mem_support_ne_gNegOne (φ : WhittakerFunction gNegOne)
    (w : List (PBWMode GeZeroDeg)) {δ : PBWMode GeZeroDeg →₀ ℕ}
    (hδ : δ ∈ ((gNegOnePBWBasis φ).repr
      (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w •
        whittakerGen gNegOne φ)).support)
    (hne_w : δ ≠ Multiset.toFinsupp (w : Multiset (PBWMode GeZeroDeg))) : lth δ < w.length := by
  obtain ⟨err, herr_mem, hsort_eq⟩ := pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt gNegOne φ
    isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis w
  rw [hsort_eq, pbwBasisVec_gNegOne_eq, map_add (gRep φ), (gPBW φ).repr_self] at hδ
  rcases Finset.mem_union.mp (Finsupp.support_add hδ) with h1 | h2
  · exact absurd (Finsupp.single_eq_of_ne (by convert hne_w)) (Finsupp.mem_support_iff.mp h1)
  · exact mem_support_repr_of_mem_pbwSpanLt_gNegOne φ herr_mem h2

lemma expand_in_gNegOnePBWBasis (φ : WhittakerFunction gNegOne)
    (v : UniversalWhittakerModule gNegOne φ) :
    v = ∑ β ∈ ((gNegOnePBWBasis φ).repr v).support,
      ((gNegOnePBWBasis φ).repr v β) • gNegOnePBWBasis φ β := by
  conv_lhs => rw [← (gPBW φ).linearCombination_repr v, Finsupp.linearCombination_apply]
  rfl

lemma count_get_eq_list_count {α : Type*} [DecidableEq α] (p : α) :
    ∀ l : List α, (Finset.univ.filter (fun j : Fin l.length ↦ l.get j = p)).card = l.count p
  | [] => by simp
  | a :: as => by
    have hset : Finset.univ.filter (fun j : Fin (a :: as).length ↦ (a :: as).get j = p) =
        (if a = p then ({0} : Finset (Fin (a :: as).length)) else ∅) ∪
          (Finset.univ.filter (fun j : Fin as.length ↦ as.get j = p)).map
            ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext j; refine Fin.cases ?_ ?_ j
      · by_cases hpa : a = p <;> simp [hpa]
      · intro i; by_cases hpa : a = p <;> simp [hpa]
    rw [hset, Finset.card_union_of_disjoint (by split_ifs <;> simp), Finset.card_map,
      count_get_eq_list_count p as]
    simp only [List.count_cons, beq_iff_eq]; split_ifs <;> simp; omega

lemma toFinsupp_take_cons_drop_append {α : Type*} [DecidableEq α]
    (w w₀ : List α) (j : Fin w.length) (y' : α) :
    Multiset.toFinsupp (((w.take j ++ y' :: w.drop (j + 1)) ++ w₀ : List α) : Multiset α) =
      Multiset.toFinsupp (w : Multiset α) - Finsupp.single (w.get j) 1 +
        Finsupp.single y' 1 + Multiset.toFinsupp (w₀ : Multiset α) := by
  have hsplit : w = w.take j ++ w.get j :: w.drop (j + 1) := by simp
  have hms_w : (w : Multiset α) =
      {w.get j} + ((w.take j ++ w.drop (j + 1) : List α) : Multiset α) := by
    conv_lhs => rw [hsplit]
    have hc : ((w.get j :: w.drop (j + 1) : List α) : Multiset α) =
        {w.get j} + (w.drop (j + 1) : Multiset α) := rfl
    rw [← Multiset.coe_add, hc, ← Multiset.coe_add]; abel
  have hms_u : (((w.take j ++ y' :: w.drop (j + 1)) ++ w₀ : List α) : Multiset α) =
      {y'} + ((w.take j ++ w.drop (j + 1) : List α) : Multiset α) + (w₀ : Multiset α) := by
    have hc : ((y' :: w.drop (j + 1) : List α) : Multiset α) =
        {y'} + (w.drop (j + 1) : Multiset α) := rfl
    rw [← Multiset.coe_add, ← Multiset.coe_add, hc, ← Multiset.coe_add]; abel
  rw [hms_u, map_add, map_add, Multiset.toFinsupp_singleton, hms_w, map_add,
    Multiset.toFinsupp_singleton, add_tsub_cancel_left]; abel

private lemma lie_gGeZeroBasis_of_lt {x y : MMode} :
    ⁅(gGeZeroBasis x : LoopWitt), (gGeZeroBasis y : LoopWitt)⁆ =
      ((y.deg.1 - x.deg.1 : ℤ) : ℂ) •
        (gGeZeroBasis ⟨⟨x.deg.1 + y.deg.1, by have := x.deg.2; have := y.deg.2; omega⟩,
          x.mode + y.mode⟩ : LoopWitt) := by
  rw [coe_gGeZeroBasis, coe_gGeZeroBasis, coe_gGeZeroBasis, lie_D]
  have hdeg_ge : -1 ≤ x.deg.1 + y.deg.1 := by have := x.deg.2; have := y.deg.2; omega
  simp only [hdeg_ge, ↓reduceDIte]
  rw [← Int.cast_smul_eq_zsmul ℂ]

lemma pbwMonomial_cons_cons_swap (x y : PBWMode GeZeroDeg) (ys : List (PBWMode GeZeroDeg)) :
    pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) (x :: y :: ys) =
      pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) (y :: x :: ys) +
        ((y.deg.1 - x.deg.1 : ℤ) : ℂ) •
          pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
            (⟨⟨x.deg.1 + y.deg.1, by have := x.deg.2; have := y.deg.2; omega⟩,
              x.mode + y.mode⟩ :: ys) := by
  simp only [gMon_cons]
  have hlie : UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt) *
        UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) =
      UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) *
          UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt) +
        UniversalEnvelopingAlgebra.ι ℂ
          ⁅(gGeZeroBasis x : LoopWitt), (gGeZeroBasis y : LoopWitt)⁆ := by
    simpa using sub_algebraMap_mul_ι (gGeZeroBasis x : LoopWitt) (gGeZeroBasis y : LoopWitt) 0
  rw [← mul_assoc, hlie, lie_gGeZeroBasis_of_lt, map_smul, add_mul, mul_assoc, smul_mul_assoc]

private lemma commute_ι_gGeZeroBasis_of_deg_eq {x z : MMode} (hdeg : x.deg = z.deg) :
    Commute (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt))
      (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis z : LoopWitt)) := by
  rw [commute_iff_eq]; have h := pbwMonomial_cons_cons_swap x z []
  simp only [gMon_cons, gMon_nil, mul_one, hdeg, sub_self, Int.cast_zero,
    zero_smul, add_zero] at h; exact h

lemma pairwise_perm_eq_ordered {ι : Type*} [LinearOrder ι] :
    ∀ {l₁ l₂ : List ι}, l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h.length_eq (by simp)
  | _ :: _, [], _, _, h => absurd h.length_eq (by simp)
  | a :: l₁, b :: l₂, hp₁, hp₂, hperm => by
    have hab : a = b := le_antisymm
      (by rcases List.mem_cons.mp (hperm.symm.subset (List.mem_cons_self ..)) with rfl | hb₁
          · exact le_rfl
          · exact (List.pairwise_cons.mp hp₁).1 b hb₁)
      (by rcases List.mem_cons.mp (hperm.subset (List.mem_cons_self ..)) with rfl | ha₂
          · exact le_rfl
          · exact (List.pairwise_cons.mp hp₂).1 a ha₂)
    subst hab; exact congrArg (a :: ·) (pairwise_perm_eq_ordered
      (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2 ((List.perm_cons a).mp hperm))

private noncomputable def insertModeGeZero (x : MMode) : List MMode → List MMode
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertModeGeZero x ys

private noncomputable def sortModesGeZero : List MMode → List MMode
  | [] => []
  | x :: xs => insertModeGeZero x (sortModesGeZero xs)

private lemma mem_insertModeGeZero (x z : MMode) :
    ∀ ys : List MMode, z ∈ insertModeGeZero x ys ↔ z = x ∨ z ∈ ys
  | [] => by simp [insertModeGeZero]
  | y :: ys => by dsimp [insertModeGeZero]; split_ifs <;> simp [mem_insertModeGeZero, or_left_comm]

private lemma perm_insertModeGeZero (x : MMode) :
    ∀ ys : List MMode, (insertModeGeZero x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    dsimp [insertModeGeZero]; split_ifs
    · exact List.Perm.refl _
    · exact ((perm_insertModeGeZero x ys).cons y).trans (List.Perm.swap x y ys)

private lemma pairwise_insertModeGeZero (x : MMode) :
    ∀ {ys : List MMode}, ys.Pairwise (· ≤ ·) → (insertModeGeZero x ys).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hp => by
    dsimp [insertModeGeZero]; split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hxy
        · exact le_trans hxy ((List.pairwise_cons.mp hp).1 z hzs), hp⟩
    · refine List.pairwise_cons.mpr
        ⟨fun z hz ↦ ?_, pairwise_insertModeGeZero x (List.pairwise_cons.mp hp).2⟩
      rcases (mem_insertModeGeZero x z ys).mp hz with rfl | hzs
      · exact le_of_lt (lt_of_not_ge hxy)
      · exact (List.pairwise_cons.mp hp).1 z hzs

private lemma pbwMonomial_insertModeGeZero_of_deg_ge (x : MMode) :
    ∀ {ys : List MMode}, ys.Pairwise (· ≤ ·) → (∀ z ∈ ys, z.deg ≤ x.deg) →
      gMon (x :: ys) = gMon (insertModeGeZero x ys)
  | [], _, _ => rfl
  | y :: ys, hpair, hdeg => by
    dsimp [insertModeGeZero]; split_ifs with hxy
    · rfl
    · have hdeg_eq : x.deg = y.deg := by
        rcases lt_of_not_ge hxy with hlt | ⟨heq, _⟩
        · exact absurd hlt (not_lt_of_ge (hdeg y (List.mem_cons_self ..)))
        · exact heq.symm
      have ih := pbwMonomial_insertModeGeZero_of_deg_ge x (List.pairwise_cons.mp hpair).2
        (fun z hz ↦ hdeg z (List.mem_cons_of_mem y hz))
      simp only [gMon_cons] at ih ⊢
      rw [← mul_assoc, (commute_ι_gGeZeroBasis_of_deg_eq hdeg_eq).eq, mul_assoc, ih]

lemma pbwMonomial_append_eq_gNegOnePBWBasis (φ : WhittakerFunction gNegOne)
    {w₁ w₂ : List (PBWMode GeZeroDeg)} (hp₁ : w₁.Pairwise (· ≤ ·)) (hp₂ : w₂.Pairwise (· ≤ ·))
    (hdeg : ∀ x ∈ w₁, ∀ z ∈ w₂, z.deg ≤ x.deg) :
    pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) (w₁ ++ w₂) •
        whittakerGen gNegOne φ =
      gNegOnePBWBasis φ
        (Multiset.toFinsupp ((w₁ ++ w₂ : List _) : Multiset (PBWMode GeZeroDeg))) := by
  have hsort : ∀ {u₁ : List MMode},
      u₁.Pairwise (· ≤ ·) → (∀ x ∈ u₁, ∀ z ∈ w₂, z.deg ≤ x.deg) →
      (sortModesGeZero (u₁ ++ w₂)).Pairwise (· ≤ ·) ∧ (sortModesGeZero (u₁ ++ w₂)).Perm (u₁ ++ w₂) ∧
      gMon (u₁ ++ w₂) = gMon (sortModesGeZero (u₁ ++ w₂)) := by
    intro u₁; induction u₁ with
    | nil =>
      intro _ _
      have hw₂_base : ∀ {l : List MMode}, l.Pairwise (· ≤ ·) → sortModesGeZero l = l := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a as iha =>
          intro hpa; dsimp [sortModesGeZero]; rw [iha (List.pairwise_cons.mp hpa).2]
          cases as with
          | nil => rfl
          | cons b bs =>
            dsimp [insertModeGeZero]
            rw [ite_eq_left_iff.mpr fun h ↦
              absurd ((List.pairwise_cons.mp hpa).1 b (List.mem_cons_self ..)) h]
      rw [List.nil_append, hw₂_base hp₂]; exact ⟨hp₂, List.Perm.refl _, rfl⟩
    | cons x xs ih =>
      intro hpx hdegx
      obtain ⟨hp_s, hperm_s, hmon_s⟩ := ih (List.pairwise_cons.mp hpx).2
        (fun a ha z hz ↦ hdegx a (List.mem_cons_of_mem x ha) z hz)
      refine ⟨pairwise_insertModeGeZero x hp_s,
        (perm_insertModeGeZero x _).trans (hperm_s.cons x), ?_⟩
      simp only [List.cons_append, sortModesGeZero]
      rw [gMon_cons, hmon_s, ← gMon_cons]
      exact pbwMonomial_insertModeGeZero_of_deg_ge x hp_s fun z hz ↦ by
        rcases List.mem_append.mp (hperm_s.mem_iff.mp hz) with hzs | hzw
        · rcases (List.pairwise_cons.mp hpx).1 z hzs with hlt | ⟨heq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq heq.symm
        · exact hdegx x (List.mem_cons_self ..) z hzw
  obtain ⟨hp_s, hperm_s, hmon_s⟩ := hsort hp₁ hdeg
  let α := Multiset.toFinsupp ((w₁ ++ w₂ : List _) : Multiset MMode)
  have hperm : (α.toMultiset.sort (· ≤ ·)).Perm (sortModesGeZero (w₁ ++ w₂)) := by
    have hp1 : (α.toMultiset.sort (· ≤ ·)).Perm (w₁ ++ w₂) := by
      dsimp only [α]; rw [Multiset.toFinsupp_toMultiset]
      exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))
    exact hp1.trans hperm_s.symm
  change gMon (w₁ ++ w₂) • vGen φ = _
  rw [hmon_s, ← pairwise_perm_eq_ordered (Multiset.pairwise_sort _ (· ≤ ·)) hp_s hperm,
    ← gNegOnePBWBasis_apply]

private lemma pbwMonomial_eq_gNegOnePBWBasis_of_deg_zero (φ : WhittakerFunction gNegOne)
    {w : List MMode} (h0 : ∀ p ∈ w, p.deg.1 = 0) :
    gMon w • vGen φ = gPBW φ (Multiset.toFinsupp (w : Multiset MMode)) := by
  induction w with
  | nil => simp [Multiset.toFinsupp_zero]
  | cons x xs ih =>
    have hx0 : x.deg.1 = 0 := h0 x (List.mem_cons_self ..)
    have hxs0 : ∀ p ∈ xs, p.deg.1 = 0 := fun p hp ↦ h0 p (List.mem_cons_of_mem x hp)
    rw [gMon_cons, mul_smul, ih hxs0, gNegOnePBWBasis_apply, Multiset.toFinsupp_toMultiset,
      ← mul_smul, ← gMon_cons]
    have h1 : [x] ++ (xs : Multiset MMode).sort (· ≤ ·) =
        x :: (xs : Multiset MMode).sort (· ≤ ·) := rfl
    rw [← h1, pbwMonomial_append_eq_gNegOnePBWBasis φ (List.pairwise_singleton _ _)
      (Multiset.pairwise_sort _ (· ≤ ·))]
    · congr 1
      have hms : ((x :: (xs : Multiset MMode).sort (· ≤ ·) : List MMode) : Multiset MMode) =
          {x} + ((xs : Multiset MMode).sort (· ≤ ·) : Multiset MMode) := rfl
      have hms2 : ((x :: xs : List MMode) : Multiset MMode) = {x} + (xs : Multiset MMode) := rfl
      simp only [List.singleton_append]
      rw [hms, hms2, map_add, map_add, Multiset.toFinsupp_singleton, Multiset.sort_eq]
    · intro a ha z hz; rw [List.mem_singleton.mp ha]
      have hz0 := hxs0 z (by
        rw [← Multiset.mem_coe, ← Multiset.sort_eq (xs : Multiset MMode) (· ≤ ·)]; exact hz)
      change z.deg.1 ≤ x.deg.1; omega

lemma gNegOnePBWBasis_split_pos_zero (φ : WhittakerFunction gNegOne)
    {posPart zeroPart : PBWMode GeZeroDeg →₀ ℕ}
    (hpos : ∀ p ∈ posPart.support, 0 < p.deg.1) (hzero : ∀ q ∈ zeroPart.support, q.deg.1 = 0) :
    gNegOnePBWBasis φ (posPart + zeroPart) =
      pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
        (posPart.toMultiset.sort (· ≤ ·)) • gNegOnePBWBasis φ zeroPart := by
  rw [gNegOnePBWBasis_apply, gNegOnePBWBasis_apply, ← mul_smul, ← gMon_append,
    pbwMonomial_append_eq_gNegOnePBWBasis φ (Multiset.pairwise_sort _ _)
      (Multiset.pairwise_sort _ _)
      (fun x hx z hz ↦ by
        have := hpos x ((Finsupp.mem_toMultiset _ _).1 ((Multiset.mem_sort _).mp hx))
        have := hzero z ((Finsupp.mem_toMultiset _ _).1 ((Multiset.mem_sort _).mp hz))
        change z.deg.1 ≤ x.deg.1; omega)]
  rw [← gNegOnePBWBasis_apply]; congr 1
  rw [← Multiset.coe_add, map_add, Multiset.sort_eq, Multiset.sort_eq,
    Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp]

private noncomputable def invCntMain : List MMode → ℕ
  | [] => 0
  | a :: as => (as.filter (fun b ↦ decide (b < a))).length + invCntMain as

private lemma invCntMain_le_sq : ∀ l : List MMode, invCntMain l ≤ l.length * l.length
  | [] => le_rfl
  | a :: as => by
    simp only [invCntMain, List.length_cons]
    have := List.length_filter_le (fun b ↦ decide (b < a)) as
    have := invCntMain_le_sq as; nlinarith

private lemma invCntMain_swap (u₁ u₂ : List MMode) {x y : MMode} (hyx : y < x) :
    invCntMain (u₁ ++ y :: x :: u₂) < invCntMain (u₁ ++ x :: y :: u₂) := by
  induction u₁ with
  | nil => simp only [List.nil_append, invCntMain, List.filter_cons, decide_eq_true_eq,
      hyx, ↓reduceIte, lt_asymm hyx, List.length_cons]; omega
  | cons a as ih =>
    simp only [List.cons_append, invCntMain]
    have := (((List.Perm.refl as).append (List.Perm.swap x y u₂)).filter
      (fun b ↦ decide (b < a))).length_eq; omega

lemma lthAt_zero_toFinsupp_of_deg_zero :
    ∀ (w : List (PBWMode GeZeroDeg)), (∀ z ∈ w, z.deg.1 = 0) →
      lthAt (Multiset.toFinsupp (w : Multiset (PBWMode GeZeroDeg))) ⟨0, le_rfl⟩ = w.length
  | [], _ => by simp [Multiset.toFinsupp_zero]
  | z :: zs, h0 => by
    have hz0 : z.deg = ⟨0, le_rfl⟩ := Subtype.ext (h0 z (List.mem_cons_self ..))
    have hms : ((z :: zs : List _) : Multiset MMode) = {z} + (zs : Multiset _) := rfl
    rw [hms, map_add, Multiset.toFinsupp_singleton, lthAt_add, lthAt_single, hz0,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      lthAt_zero_toFinsupp_of_deg_zero zs (fun q hq ↦ h0 q (List.mem_cons_of_mem z hq)),
      List.length_cons]; omega

lemma mem_support_pbwMonomial_append_zero_tail (φ : WhittakerFunction gNegOne)
    (u' : List (PBWMode GeZeroDeg)) {w₀ : List (PBWMode GeZeroDeg)}
    (hp₀ : w₀.Pairwise (· ≤ ·)) (h0 : ∀ z ∈ w₀, z.deg.1 = 0)
    {γ : PBWMode GeZeroDeg →₀ ℕ}
    (hγ : γ ∈ ((gNegOnePBWBasis φ).repr
      (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) (u' ++ w₀) •
        whittakerGen gNegOne φ)).support) :
    w₀.length ≤ lthAt γ ⟨0, le_rfl⟩ ∧
      ((u'.filter (fun x ↦ decide (x.deg.1 = 0))).length ≤ 1 →
        lthAt γ ⟨0, le_rfl⟩ = w₀.length →
        modeSetAt γ ⟨0, le_rfl⟩ ⊆ (w₀.map PBWMode.mode).toFinset) := by
  have haux : ∀ (M : ℕ) (u : List MMode),
      (u.length + 1) * ((u ++ w₀).length + 1) ^ 2 + invCntMain (u ++ w₀) ≤ M →
      ∀ β ∈ (gRep φ (gMon (u ++ w₀) • vGen φ)).support,
        w₀.length ≤ lthAt β ⟨0, le_rfl⟩ ∧
          ((u.filter (fun x ↦ decide (x.deg.1 = 0))).length ≤ 1 →
            lthAt β ⟨0, le_rfl⟩ = w₀.length →
            modeSetAt β ⟨0, le_rfl⟩ ⊆ (w₀.map PBWMode.mode).toFinset) := by
    intro M; induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro u hmeas β hβ
      by_cases hpair : u.Pairwise (· ≤ ·)
      · rw [pbwMonomial_append_eq_gNegOnePBWBasis φ hpair hp₀ (fun x _ z hz ↦ by
              have := h0 z hz; have := x.deg.2; change z.deg.1 ≤ x.deg.1; omega),
            (gPBW φ).repr_self] at hβ
        have hms_uw : ((u ++ w₀ : List MMode) : Multiset MMode) =
            (u : Multiset MMode) + (w₀ : Multiset MMode) := Multiset.coe_add u w₀
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hβ), hms_uw, map_add,
          lthAt_add, lthAt_zero_toFinsupp_of_deg_zero w₀ h0]
        refine ⟨by omega, fun hu_le1 hlen_eq ↦ ?_⟩
        have hu_lth0 : lthAt (Multiset.toFinsupp (u : Multiset MMode)) ⟨0, le_rfl⟩ = 0 := by
          omega
        have hu_pos : ∀ q ∈ u, 0 < q.deg.1 := by
          intro q hq; have := q.deg.2; by_contra hq0
          have hq_deg : q.deg = ⟨0, le_rfl⟩ := Subtype.ext (by change q.deg.1 = 0; omega)
          have h1 : 1 ≤ lthAt (Multiset.toFinsupp (u : Multiset MMode)) ⟨0, le_rfl⟩ := by
            classical
            have hq_supp : q ∈ (Multiset.toFinsupp (u : Multiset MMode)).support := by
              rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
              exact Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_coe.mpr hq))
            have hq_pos := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hq_supp)
            have hle :
                (if q.deg = ⟨0, le_rfl⟩ then Multiset.toFinsupp (u : Multiset MMode) q else 0) ≤
                lthAt (Multiset.toFinsupp (u : Multiset MMode)) ⟨0, le_rfl⟩ := by
              rw [lthAt_def, Finsupp.sum]
              convert Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq_supp
              exact congrArg (fun d ↦ @ite ℕ (q.deg = ⟨0, le_rfl⟩) d _ _) (Subsingleton.elim _ _)
            simp only [hq_deg, ↓reduceIte] at hle
            exact Nat.le_trans hq_pos hle
          exact absurd h1 (by omega)
        intro m hm
        rw [modeSetAt_def, Finset.mem_image] at hm; rcases hm with ⟨q, hq_filt, rfl⟩
        have hq_pair : q ∈ (Multiset.toFinsupp ↑u + Multiset.toFinsupp ↑w₀).support ∧
            q.deg = ⟨0, le_rfl⟩ := by simpa only [Finset.mem_filter] using hq_filt
        have hq_mem : q ∈ u ++ w₀ := by
          rw [← Multiset.mem_coe,
            ← Multiset.toFinsupp_toMultiset ((u ++ w₀ : List MMode) : Multiset MMode)]
          refine (Finsupp.mem_toMultiset _ _).2 ?_; rw [hms_uw, map_add]; exact hq_pair.1
        have hq0 : q.deg.1 = 0 := congrArg Subtype.val hq_pair.2
        rcases List.mem_append.mp hq_mem with hqu | hqw
        · exact absurd (hu_pos q hqu) (by omega)
        · exact List.mem_toFinset.mpr (List.mem_map_of_mem hqw)
      · have hex_inv : ∃ (u₁ u₂ : List MMode) (x y : MMode), u = u₁ ++ x :: y :: u₂ ∧ y < x := by
          clear ih hmeas hβ; induction u with
          | nil => exact absurd List.Pairwise.nil hpair
          | cons a as iha =>
            by_cases has : as.Pairwise (· ≤ ·)
            · have hnot : ¬ ∀ b ∈ as, a ≤ b := fun hall ↦
                hpair (List.pairwise_cons.mpr ⟨hall, has⟩)
              push Not at hnot; obtain ⟨b₀, hb₀_mem, hba⟩ := hnot
              cases as with
              | nil => simp at hb₀_mem
              | cons c cs =>
                by_cases hac : a ≤ c
                · exfalso; rcases List.mem_cons.mp hb₀_mem with rfl | hb₀_cs
                  · exact lt_irrefl _ (lt_of_lt_of_le hba hac)
                  · exact lt_irrefl _
                      (lt_of_lt_of_le hba (le_trans hac ((List.pairwise_cons.mp has).1 b₀ hb₀_cs)))
                · exact ⟨[], cs, a, c, rfl, lt_of_not_ge hac⟩
            · obtain ⟨u₁, u₂, x, y, rfl, hyx⟩ := iha has; exact ⟨a :: u₁, u₂, x, y, rfl, hyx⟩
        rcases hex_inv with ⟨u₁, u₂, x, y, rfl, hyx⟩
        let u_swap := u₁ ++ y :: x :: u₂
        let z : MMode :=
          ⟨⟨x.deg.1 + y.deg.1, by have := x.deg.2; have := y.deg.2; omega⟩, x.mode + y.mode⟩
        let u_br := u₁ ++ z :: u₂
        have hsplit_mon : gMon ((u₁ ++ x :: y :: u₂) ++ w₀) =
            gMon (u_swap ++ w₀) + ((y.deg.1 - x.deg.1 : ℤ) : ℂ) • gMon (u_br ++ w₀) := by
          have h1 : (u₁ ++ x :: y :: u₂) ++ w₀ = u₁ ++ (x :: y :: (u₂ ++ w₀)) := by simp
          have h2 : u_swap ++ w₀ = u₁ ++ (y :: x :: (u₂ ++ w₀)) := by simp [u_swap]
          have h3 : u_br ++ w₀ = u₁ ++ (z :: (u₂ ++ w₀)) := by simp [u_br]
          rw [h1, h2, h3, gMon_append, gMon_append, gMon_append]
          dsimp only [gMon]
          rw [pbwMonomial_cons_cons_swap, ← Algebra.mul_smul_comm, ← mul_add]
        have hm_swap : (u_swap.length + 1) * ((u_swap ++ w₀).length + 1) ^ 2 +
            invCntMain (u_swap ++ w₀) < M := by
          have hinv := invCntMain_swap u₁ (u₂ ++ w₀) hyx
          have h1 : u_swap.length = (u₁ ++ x :: y :: u₂).length := by simp [u_swap]
          have h2 : (u_swap ++ w₀).length = ((u₁ ++ x :: y :: u₂) ++ w₀).length := by simp [u_swap]
          have h3 : invCntMain (u_swap ++ w₀) = invCntMain (u₁ ++ y :: x :: (u₂ ++ w₀)) := by
            simp [u_swap]
          have h4 : invCntMain ((u₁ ++ x :: y :: u₂) ++ w₀) =
              invCntMain (u₁ ++ x :: y :: (u₂ ++ w₀)) := by simp
          rw [h1, h2]; omega
        have hm_br : (u_br.length + 1) * ((u_br ++ w₀).length + 1) ^ 2 +
            invCntMain (u_br ++ w₀) < M := by
          have hinv_le := invCntMain_le_sq (u_br ++ w₀)
          have hlen_br : (u₁ ++ x :: y :: u₂).length = u_br.length + 1 := by simp [u_br]; omega
          have hlen_br_w : (u_br ++ w₀).length ≤ ((u₁ ++ x :: y :: u₂) ++ w₀).length := by
            simp [u_br]
          have hinv_lt : invCntMain (u_br ++ w₀) <
              (((u₁ ++ x :: y :: u₂) ++ w₀).length + 1) ^ 2 := by
            nlinarith [Nat.zero_le (u_br ++ w₀).length]
          have hsq_le : (u_br.length + 1) * ((u_br ++ w₀).length + 1) ^ 2 ≤
              (u_br.length + 1) * (((u₁ ++ x :: y :: u₂) ++ w₀).length + 1) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen_br_w 1) 2)
          have hstep : (u_br.length + 1) * (((u₁ ++ x :: y :: u₂) ++ w₀).length + 1) ^ 2 +
              (((u₁ ++ x :: y :: u₂) ++ w₀).length + 1) ^ 2 =
              ((u₁ ++ x :: y :: u₂).length + 1) *
                (((u₁ ++ x :: y :: u₂) ++ w₀).length + 1) ^ 2 := by rw [hlen_br]; ring
          omega
        rw [hsplit_mon, add_smul, smul_assoc, LinearEquiv.map_add (gRep φ),
          LinearEquiv.map_smul (gRep φ)] at hβ
        rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h1 | h2
        · have ih1 := ih _ hm_swap u_swap le_rfl β h1
          refine ⟨ih1.1, fun hu_le1 hlen_eq ↦ ih1.2 ?_ hlen_eq⟩
          have hperm : u_swap.Perm (u₁ ++ x :: y :: u₂) :=
            (List.Perm.refl u₁).append (List.Perm.swap x y u₂)
          rwa [(hperm.filter (fun q ↦ decide (q.deg.1 = 0))).length_eq]
        · have ih2 := ih _ hm_br u_br le_rfl β (Finsupp.support_smul h2)
          refine ⟨ih2.1, fun hu_le1 hlen_eq ↦ ih2.2 ?_ hlen_eq⟩
          have hz_ne0 : z.deg.1 ≠ 0 := by
            intro hz0; dsimp [z] at hz0
            have hx0 : x.deg.1 = 0 := by have := x.deg.2; have := y.deg.2; omega
            have hy0 : y.deg.1 = 0 := by have := x.deg.2; have := y.deg.2; omega
            simp only [List.filter_append, List.filter_cons, decide_eq_true_eq,
              hx0, hy0, ↓reduceIte, List.length_append, List.length_cons] at hu_le1; omega
          simp only [List.filter_append, List.length_append] at hu_le1
          simp only [u_br, List.filter_append, List.filter_cons, decide_eq_true_eq,
            hz_ne0, ↓reduceIte, List.length_append]
          have h_le : (u₂.filter (fun q ↦ decide (q.deg.1 = 0))).length ≤
              ((x :: y :: u₂).filter (fun q ↦ decide (q.deg.1 = 0))).length := by
            simp only [List.filter_cons]; split_ifs <;> simp; omega
          omega
  exact haux _ u' le_rfl γ hγ

/-- Word-level PBW weight invariant on lists of `MMode` (`GeZeroDeg` mode pairs). -/
@[expose] def wordWeightMain (w : List (PBWMode GeZeroDeg)) : ℕ :=
  (w.map fun p ↦ p.deg.1.toNat + 1).sum

private lemma wordWeightMain_toFinsupp (w : List MMode) :
    pbwWeight (Multiset.toFinsupp (w : Multiset MMode)) = wordWeightMain w := by
  induction w with
  | nil => simp [Multiset.toFinsupp_zero, wordWeightMain]
  | cons p ws ih =>
    have hms : ((p :: ws : List _) : Multiset MMode) = {p} + (ws : Multiset _) := rfl
    rw [hms, map_add, Multiset.toFinsupp_singleton, pbwWeight_add, pbwWeight_single,
      one_mul, ih]; simp [wordWeightMain]

private lemma wordWeightMain_sort (α : MMode →₀ ℕ) :
    wordWeightMain (α.toMultiset.sort (· ≤ ·)) = pbwWeight α := by
  rw [← wordWeightMain_toFinsupp, toFinsupp_sort_eq]

/-- Total sum of `|mode|` across a `PBWMode GeZeroDeg` multi-index (with multiplicity). -/
@[expose] noncomputable def pbwModeAbsSumMain (α : PBWMode GeZeroDeg →₀ ℕ) : ℤ :=
  α.sum fun p n ↦ (n : ℤ) * |p.mode|

lemma pbwModeAbsSumMain_def (α : PBWMode GeZeroDeg →₀ ℕ) :
    pbwModeAbsSumMain α = α.sum fun p n ↦ (n : ℤ) * |p.mode| := rfl

/-- Total sum of `|mode|` across a list of `PBWMode GeZeroDeg` modes. -/
@[expose] def wordModeAbsSumMain (w : List (PBWMode GeZeroDeg)) : ℤ :=
  (w.map fun p ↦ |p.mode|).sum

lemma wordModeAbsSumMain_def (w : List (PBWMode GeZeroDeg)) :
    wordModeAbsSumMain w = (w.map fun p ↦ |p.mode|).sum := rfl

lemma pbwModeAbsSumMain_add (α β : PBWMode GeZeroDeg →₀ ℕ) :
    pbwModeAbsSumMain (α + β) = pbwModeAbsSumMain α + pbwModeAbsSumMain β := by
  classical
  simp only [pbwModeAbsSumMain]; rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro p n₁ n₂; push_cast; ring

private lemma wordModeAbsSumMain_toFinsupp (w : List MMode) :
    pbwModeAbsSumMain (Multiset.toFinsupp (w : Multiset MMode)) = wordModeAbsSumMain w := by
  induction w with
  | nil => simp [Multiset.toFinsupp_zero, wordModeAbsSumMain, pbwModeAbsSumMain]
  | cons p ws ih =>
    have hms : ((p :: ws : List _) : Multiset MMode) = {p} + (ws : Multiset _) := rfl
    rw [hms, map_add, Multiset.toFinsupp_singleton, pbwModeAbsSumMain_add,
      pbwModeAbsSumMain, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, ih]; rfl

lemma wordModeAbsSumMain_sort (α : PBWMode GeZeroDeg →₀ ℕ) :
    wordModeAbsSumMain (α.toMultiset.sort (· ≤ ·)) = pbwModeAbsSumMain α := by
  rw [← wordModeAbsSumMain_toFinsupp, toFinsupp_sort_eq]

private lemma sum_abs_mode_eq_pbwModeAbsSumMain_sub {μ : PBWMode GeZeroDeg →₀ ℕ}
    {s₁ s₂ : List (PBWMode GeZeroDeg)} {q : PBWMode GeZeroDeg}
    (hs : μ.toMultiset.sort (· ≤ ·) = s₁ ++ q :: s₂) :
    (s₁.map fun p ↦ |p.mode|).sum + (s₂.map fun p ↦ |p.mode|).sum =
      pbwModeAbsSumMain μ - |q.mode| := by
  have htot := wordModeAbsSumMain_sort μ
  rw [hs, wordModeAbsSumMain, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons] at htot
  rw [← htot]
  ring

/-- Marked-mode invariant tracking the shift offset `k` and absolute mode budget `B` in a PBW
word `w`. -/
@[expose] def HasMarkedModeMain (k B : ℤ) (w : List (PBWMode GeZeroDeg)) : Prop :=
  ∃ (u₁ u₂ : List (PBWMode GeZeroDeg)) (p₀ : PBWMode GeZeroDeg) (w₀ : ℤ),
    w = u₁ ++ p₀ :: u₂ ∧ p₀.mode = k + w₀ ∧
      |w₀| + (u₁.map fun p ↦ |p.mode|).sum + (u₂.map fun p ↦ |p.mode|).sum ≤ B

lemma hasMarkedModeMain_def (k B : ℤ) (w : List (PBWMode GeZeroDeg)) :
    HasMarkedModeMain k B w ↔
      ∃ (u₁ u₂ : List (PBWMode GeZeroDeg)) (p₀ : PBWMode GeZeroDeg) (w₀ : ℤ),
        w = u₁ ++ p₀ :: u₂ ∧ p₀.mode = k + w₀ ∧
          |w₀| + (u₁.map fun p ↦ |p.mode|).sum + (u₂.map fun p ↦ |p.mode|).sum ≤ B :=
  Iff.rfl

private lemma hasMarkedModeMain_cons_of_mem_modeSet (y : PBWMode GeZeroDeg)
    {μ : PBWMode GeZeroDeg →₀ ℕ} {k B m : ℤ}
    (hm_mem : m ∈ modeSet μ) (hm_abs : |m - k| + (pbwModeAbsSumMain μ - |m|) ≤ B - |y.mode|) :
    HasMarkedModeMain k B (y :: μ.toMultiset.sort (· ≤ ·)) := by
  obtain ⟨r, hr⟩ := mem_modeSet_iff.mp hm_mem
  have hmem : ⟨r, m⟩ ∈ μ.toMultiset.sort (· ≤ ·) := by
    rw [Multiset.mem_sort, Finsupp.mem_toMultiset]; exact hr
  obtain ⟨s₁, s₂, hs_eq⟩ := List.append_of_mem hmem
  have hs_sum := sum_abs_mode_eq_pbwModeAbsSumMain_sub hs_eq; dsimp only at hs_sum
  refine ⟨y :: s₁, s₂, ⟨r, m⟩, m - k, by rw [hs_eq]; rfl, by dsimp; ring, ?_⟩
  simp only [List.map_cons, List.sum_cons]
  linarith [hm_abs, hs_sum]

/-- PBW straightening invariant (`wordWeightMain`, `wordModeAbsSumMain`, and `HasMarkedModeMain`
preservation) for an unsorted word `w` acting on $v_\varphi$. -/
@[expose] def SortPropMain (φ : WhittakerFunction gNegOne) (w : List (PBWMode GeZeroDeg)) : Prop :=
  ∀ γ ∈ ((gNegOnePBWBasis φ).repr
      (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w •
        whittakerGen gNegOne φ)).support,
    pbwWeight γ ≤ wordWeightMain w ∧ pbwModeAbsSumMain γ ≤ wordModeAbsSumMain w ∧
      (∀ k B : ℤ, HasMarkedModeMain k B w →
        ∃ m ∈ modeSet γ, |m - k| + (pbwModeAbsSumMain γ - |m|) ≤ B)

lemma sortPropMain_def (φ : WhittakerFunction gNegOne) (w : List (PBWMode GeZeroDeg)) :
    SortPropMain φ w ↔
      ∀ γ ∈ ((gNegOnePBWBasis φ).repr
          (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w •
            whittakerGen gNegOne φ)).support,
        pbwWeight γ ≤ wordWeightMain w ∧ pbwModeAbsSumMain γ ≤ wordModeAbsSumMain w ∧
          (∀ k B : ℤ, HasMarkedModeMain k B w →
            ∃ m ∈ modeSet γ, |m - k| + (pbwModeAbsSumMain γ - |m|) ≤ B) :=
  Iff.rfl

private lemma sortPropMain_of_pairwise (φ : WhittakerFunction gNegOne) (w : List MMode)
    (hp : w.Pairwise (· ≤ ·)) : SortPropMain φ w := by
  intro γ hγ
  have heq : gMon w • vGen φ = gPBW φ (Multiset.toFinsupp (w : Multiset MMode)) := by
    rw [gNegOnePBWBasis_apply, Multiset.toFinsupp_toMultiset, Multiset.coe_sort,
      List.mergeSort_eq_self (· ≤ ·) hp]
  rw [heq, (gPBW φ).repr_self] at hγ
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)]
  refine ⟨le_of_eq (wordWeightMain_toFinsupp w), le_of_eq (wordModeAbsSumMain_toFinsupp w),
    fun k Bnd hm ↦ ?_⟩
  rcases hm with ⟨u₁, u₂, p₀, w₀, heq_list, hmode, hsum⟩
  have hp_mem : p₀ ∈ w := by rw [heq_list]; simp
  have htot := wordModeAbsSumMain_toFinsupp w
  rw [heq_list] at htot; simp only [wordModeAbsSumMain, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons] at htot; rw [← heq_list] at htot
  refine ⟨p₀.mode, mem_modeSet_iff.mpr ⟨p₀.deg, ?_⟩, ?_⟩
  · rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
    exact Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_coe.mpr hp_mem))
  · have : p₀.mode - k = w₀ := by omega
    rw [this, htot]; omega

private noncomputable def consMeasureMain (x : MMode) (l : List MMode) : ℕ :=
  l.length * (l.length + 2) + (l.filter (fun b ↦ decide (b < x))).length

private lemma filter_lt_length_le_main (x : MMode) (l : List MMode) :
    (l.filter (fun b ↦ decide (b < x))).length ≤ l.length := List.length_filter_le _ _

private lemma filter_lt_of_lt_length_le_main {x y : MMode} (hyx : y < x) :
    ∀ (l : List MMode),
      (l.filter (fun b ↦ decide (b < y))).length ≤ (l.filter (fun b ↦ decide (b < x))).length
  | [] => le_rfl
  | a :: as => by
    simp only [List.filter_cons, decide_eq_true_eq]; split_ifs with hay hax hax
    · exact Nat.succ_le_succ (filter_lt_of_lt_length_le_main hyx as)
    · exact absurd (lt_trans hay hyx) hax
    · exact le_trans (filter_lt_of_lt_length_le_main hyx as) (Nat.le_succ _)
    · exact filter_lt_of_lt_length_le_main hyx as

private lemma hasMarkedModeMain_swap_cases {x y : MMode} {ys : List MMode} {μ : MMode →₀ ℕ}
    {k B : ℤ} (hμ_abs : pbwModeAbsSumMain μ ≤ wordModeAbsSumMain (x :: ys))
    (hμ_mark : ∀ k' B' : ℤ, HasMarkedModeMain k' B' (x :: ys) →
      ∃ m ∈ modeSet μ, |m - k'| + (pbwModeAbsSumMain μ - |m|) ≤ B')
    (hm : HasMarkedModeMain k B (x :: y :: ys)) :
    HasMarkedModeMain k B (y :: μ.toMultiset.sort (· ≤ ·)) := by
  rcases hm with ⟨u₁, u₂, p₀, w₀, heq_list, hmode, hsum⟩
  cases u₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq_list; obtain ⟨hx_eq, rfl⟩ := heq_list
    simp only [List.map_nil, List.sum_nil, add_zero, List.map_cons, List.sum_cons] at hsum
    obtain ⟨m, hm_mem, hm_abs⟩ := hμ_mark k (B - |y.mode|)
      ⟨[], ys, p₀, w₀, by rw [hx_eq]; rfl, hmode, by simp; omega⟩
    exact hasMarkedModeMain_cons_of_mem_modeSet y hm_mem hm_abs
  | cons a u₁' =>
    simp only [List.cons_append, List.cons.injEq] at heq_list
    obtain ⟨ha_eq, heq_rest⟩ := heq_list; rw [← ha_eq] at hsum
    simp only [List.map_cons, List.sum_cons] at hsum
    cases u₁' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq_rest; obtain ⟨hy_eq, rfl⟩ := heq_rest
      simp only [List.map_nil, List.sum_nil, add_zero] at hsum
      have hsort_sum := wordModeAbsSumMain_sort μ
      simp only [wordModeAbsSumMain, List.map_cons, List.sum_cons] at hμ_abs hsort_sum
      refine ⟨[], μ.toMultiset.sort (· ≤ ·), y, w₀, rfl, by rw [hy_eq]; exact hmode, ?_⟩
      simp only [List.map_nil, List.sum_nil, add_zero]
      have hx0 : 0 ≤ |x.mode| := abs_nonneg _
      linarith [hμ_abs, hsort_sum, hsum, hx0]
    | cons b u₁'' =>
      simp only [List.cons_append, List.cons.injEq] at heq_rest
      obtain ⟨hb_eq, heq_ys⟩ := heq_rest; rw [← hb_eq] at hsum
      simp only [List.map_cons, List.sum_cons] at hsum
      obtain ⟨m, hm_mem, hm_abs⟩ := hμ_mark k (B - |y.mode|)
        ⟨x :: u₁'', u₂, p₀, w₀, by rw [heq_ys]; rfl, hmode,
          by simp only [List.map_cons, List.sum_cons]; omega⟩
      exact hasMarkedModeMain_cons_of_mem_modeSet y hm_mem hm_abs

private lemma hasMarkedModeMain_merge_cases {x y z : MMode} {ys : List MMode}
    (hz_mode : z.mode = x.mode + y.mode) {k B : ℤ} (hm : HasMarkedModeMain k B (x :: y :: ys)) :
    HasMarkedModeMain k B (z :: ys) := by
  rcases hm with ⟨u₁, u₂, p₀, w₀, heq_list, hmode, hsum⟩
  cases u₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq_list; obtain ⟨hx_eq, rfl⟩ := heq_list
    simp only [List.map_nil, List.sum_nil, add_zero, List.map_cons, List.sum_cons] at hsum
    have := abs_add_le w₀ y.mode
    refine ⟨[], ys, z, w₀ + y.mode, rfl, by rw [hz_mode, hx_eq, hmode]; ring, ?_⟩
    simp only [List.map_nil, List.sum_nil, add_zero]; omega
  | cons a u₁' =>
    simp only [List.cons_append, List.cons.injEq] at heq_list; obtain ⟨hx_eq, heq_rest⟩ := heq_list
    cases u₁' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq_rest; obtain ⟨hy_eq, rfl⟩ := heq_rest
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      have := abs_add_le a.mode w₀
      refine ⟨[], ys, z, a.mode + w₀, rfl, by rw [hz_mode, hx_eq, hy_eq, hmode]; ring, ?_⟩
      simp only [List.map_nil, List.sum_nil, add_zero]; omega
    | cons b u₁'' =>
      simp only [List.cons_append, List.cons.injEq] at heq_rest
      obtain ⟨hb_eq, heq_ys⟩ := heq_rest; rw [← hx_eq, ← hb_eq] at hsum
      simp only [List.map_cons, List.sum_cons] at hsum
      have := abs_add_le x.mode y.mode
      refine ⟨z :: u₁'', u₂, p₀, w₀, by rw [heq_ys]; rfl, hmode, ?_⟩
      simp only [List.map_cons, List.sum_cons, hz_mode]; omega

private lemma cons_sort_support_invariant_main (φ : WhittakerFunction gNegOne) :
    ∀ (M : ℕ) (x : MMode) (l : List MMode),
      l.Pairwise (· ≤ ·) → consMeasureMain x l ≤ M → SortPropMain φ (x :: l) := by
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro x l hl hmeas
    cases l with
    | nil => exact sortPropMain_of_pairwise φ [x] (List.pairwise_singleton _ _)
    | cons y ys =>
      by_cases hxy : x ≤ y
      · refine sortPropMain_of_pairwise φ (x :: y :: ys)
          (List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hl⟩)
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact hxy
        · exact le_trans hxy ((List.pairwise_cons.mp hl).1 z hzys)
      · have hyx : y < x := lt_of_not_ge hxy
        have hys_pair : ys.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hl).2
        have hxs_inv := ih (consMeasureMain x ys) (by
          have := filter_lt_length_le_main x ys; dsimp only [consMeasureMain] at hmeas ⊢
          rw [List.length_cons] at hmeas; nlinarith) x ys hys_pair le_rfl
        let z : MMode :=
          ⟨⟨x.deg.1 + y.deg.1, by have := x.deg.2; have := y.deg.2; omega⟩, x.mode + y.mode⟩
        have hzs_inv := ih (consMeasureMain z ys) (by
          have := filter_lt_length_le_main z ys; dsimp only [consMeasureMain] at hmeas ⊢
          rw [List.length_cons] at hmeas; nlinarith) z ys hys_pair le_rfl
        intro γ hγ
        rw [pbwMonomial_cons_cons_swap, add_smul, smul_assoc,
          map_add (gRep φ), map_smul (gRep φ)] at hγ
        rcases Finset.mem_union.mp (Finsupp.support_add hγ) with hγ₁ | hγ₂
        · rw [pbwMonomial_cons, mul_smul, expand_in_gNegOnePBWBasis φ (gMon (x :: ys) • vGen φ),
            Finset.smul_sum, map_sum (gRep φ)] at hγ₁
          obtain ⟨μ, hμ, hγ_μ⟩ := mem_support_finset_sum_gNegOne hγ₁
          rw [smul_comm (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt)),
            map_smul (gRep φ)] at hγ_μ
          have hγ_μ' := Finsupp.support_smul hγ_μ; have hμ_inv := hxs_inv μ hμ
          let l' := μ.toMultiset.sort (· ≤ ·)
          have hprod_y : UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) • gPBW φ μ =
              gMon (y :: l') • vGen φ := by rw [gNegOnePBWBasis_apply, ← mul_smul, gMon_cons]
          rw [hprod_y] at hγ_μ'
          have hm_yl' : consMeasureMain y l' < M := by
            by_cases hμ_eq : μ = Multiset.toFinsupp ((x :: ys : List _) : Multiset MMode)
            · have hperm : l'.Perm (x :: ys) := by
                dsimp only [l']; rw [hμ_eq, Multiset.toFinsupp_toMultiset]
                exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
              have hlen_eq : l'.length = (y :: ys).length := by rw [hperm.length_eq]; rfl
              have hfilt_eq := (hperm.filter (fun b ↦ decide (b < y))).length_eq
              have hfilt_x : ((x :: ys).filter (fun b ↦ decide (b < y))).length ≤
                  (ys.filter (fun b ↦ decide (b < x))).length := by
                simp only [List.filter_cons, decide_eq_true_eq, lt_asymm hyx, ↓reduceIte]
                exact filter_lt_of_lt_length_le_main hyx ys
              have hfilt_yys : ((y :: ys).filter (fun b ↦ decide (b < x))).length =
                  1 + (ys.filter (fun b ↦ decide (b < x))).length := by
                simp only [List.filter_cons, decide_eq_true_eq, hyx, ↓reduceIte, List.length_cons]
                omega
              dsimp only [consMeasureMain] at hmeas ⊢; rw [hlen_eq]; omega
            · have hlth_lt := lth_lt_length_of_mem_support_ne_gNegOne φ (x :: ys) hμ hμ_eq
              rw [lth_def] at hlth_lt
              have hl'_lt : l'.length < (y :: ys).length := by
                rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]
                simp only [List.length_cons] at hlth_lt ⊢; omega
              have := filter_lt_length_le_main y l'; have := filter_lt_length_le_main x (y :: ys)
              dsimp only [consMeasureMain] at hmeas ⊢; nlinarith
          have hstep_y := ih (consMeasureMain y l') hm_yl' y l' (Multiset.pairwise_sort _ _)
            le_rfl γ hγ_μ'
          refine ⟨?_, ?_, fun k Bnd hm ↦
            hstep_y.2.2 k Bnd (hasMarkedModeMain_swap_cases hμ_inv.2.1 hμ_inv.2.2 hm)⟩
          · calc pbwWeight γ ≤ wordWeightMain (y :: l') := hstep_y.1
              _ = y.deg.1.toNat + 1 + pbwWeight μ := by
                    simp only [wordWeightMain, List.map_cons, List.sum_cons]
                    exact congrArg (y.deg.1.toNat + 1 + ·) (wordWeightMain_sort μ)
              _ ≤ y.deg.1.toNat + 1 + wordWeightMain (x :: ys) := Nat.add_le_add_left hμ_inv.1 _
              _ = wordWeightMain (x :: y :: ys) := by simp [wordWeightMain]; ring
          · calc pbwModeAbsSumMain γ ≤ wordModeAbsSumMain (y :: l') := hstep_y.2.1
              _ = |y.mode| + pbwModeAbsSumMain μ := by
                    simp only [wordModeAbsSumMain, List.map_cons, List.sum_cons]
                    exact congrArg (|y.mode| + ·) (wordModeAbsSumMain_sort μ)
              _ ≤ |y.mode| + wordModeAbsSumMain (x :: ys) := add_le_add_right hμ_inv.2.1 _
              _ = wordModeAbsSumMain (x :: y :: ys) := by simp [wordModeAbsSumMain]; ring
        · have hstep_z := hzs_inv γ (Finsupp.support_smul hγ₂)
          refine ⟨le_trans hstep_z.1 (by
              simp only [wordWeightMain, List.map_cons, List.sum_cons, z]
              have := Int.toNat_add x.deg.2 y.deg.2; omega),
            le_trans hstep_z.2.1 (by
              simp only [wordModeAbsSumMain, List.map_cons, List.sum_cons, z]
              have := abs_add_le x.mode y.mode; omega),
            fun k Bnd hm ↦ hstep_z.2.2 k Bnd (hasMarkedModeMain_merge_cases rfl hm)⟩

lemma word_sort_support_invariant_main (φ : WhittakerFunction gNegOne)
    (w : List (PBWMode GeZeroDeg)) : SortPropMain φ w := by
  induction w with
  | nil => exact sortPropMain_of_pairwise φ [] List.Pairwise.nil
  | cons x xs ih =>
    by_cases hpair : (x :: xs).Pairwise (· ≤ ·)
    · exact sortPropMain_of_pairwise φ (x :: xs) hpair
    intro γ hγ
    rw [pbwMonomial_cons, mul_smul, expand_in_gNegOnePBWBasis φ (gMon xs • vGen φ),
      Finset.smul_sum, map_sum (gRep φ)] at hγ
    obtain ⟨δ, hδ, hγ_δ⟩ := mem_support_finset_sum_gNegOne hγ
    rw [smul_comm (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt)),
      map_smul (gRep φ)] at hγ_δ
    have hγ_δ' := Finsupp.support_smul hγ_δ; have hδ_inv := ih δ hδ
    let l := δ.toMultiset.sort (· ≤ ·)
    have hprod_x : UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt) • gPBW φ δ =
        gMon (x :: l) • vGen φ := by rw [gNegOnePBWBasis_apply, ← mul_smul, gMon_cons]
    rw [hprod_x] at hγ_δ'
    have hstep_x := cons_sort_support_invariant_main φ (consMeasureMain x l) x l
      (Multiset.pairwise_sort _ _) le_rfl γ hγ_δ'
    refine ⟨?_, ?_, fun k Bnd hm ↦ ?_⟩
    · calc pbwWeight γ ≤ wordWeightMain (x :: l) := hstep_x.1
        _ = x.deg.1.toNat + 1 + pbwWeight δ := by
              simp only [wordWeightMain, List.map_cons, List.sum_cons]
              exact congrArg (x.deg.1.toNat + 1 + ·) (wordWeightMain_sort δ)
        _ ≤ x.deg.1.toNat + 1 + wordWeightMain xs := Nat.add_le_add_left hδ_inv.1 _
        _ = wordWeightMain (x :: xs) := by simp [wordWeightMain]
    · calc pbwModeAbsSumMain γ ≤ wordModeAbsSumMain (x :: l) := hstep_x.2.1
        _ = |x.mode| + pbwModeAbsSumMain δ := by
              simp only [wordModeAbsSumMain, List.map_cons, List.sum_cons]
              exact congrArg (|x.mode| + ·) (wordModeAbsSumMain_sort δ)
        _ ≤ |x.mode| + wordModeAbsSumMain xs := add_le_add_right hδ_inv.2.1 _
        _ = wordModeAbsSumMain (x :: xs) := by simp [wordModeAbsSumMain]
    · apply hstep_x.2.2 k Bnd
      rcases hm with ⟨u₁, u₂, p₀, w₀, heq_list, hmode, hsum⟩
      cases u₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq_list; obtain ⟨hx_eq, rfl⟩ := heq_list
        simp only [List.map_nil, List.sum_nil, add_zero] at hsum
        refine ⟨[], l, p₀, w₀, by rw [hx_eq]; rfl, hmode, ?_⟩
        simp only [List.map_nil, List.sum_nil, add_zero]
        have hsort_l := wordModeAbsSumMain_sort δ
        have hδ_le := hδ_inv.2.1
        dsimp only [wordModeAbsSumMain] at hsort_l hδ_le; linarith
      | cons a u₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq_list
        obtain ⟨ha_eq, heq_rest⟩ := heq_list; rw [← ha_eq] at hsum
        simp only [List.map_cons, List.sum_cons] at hsum
        obtain ⟨m, hm_mem, hm_abs⟩ := hδ_inv.2.2 k (Bnd - |x.mode|)
          ⟨u₁', u₂, p₀, w₀, heq_rest, hmode, by omega⟩
        exact hasMarkedModeMain_cons_of_mem_modeSet x hm_mem hm_abs

/-! ### 2. PBW Weight Drop and Degree-$0$ Shifted Action -/

private lemma gMon_smul_c_smul (φ : WhittakerFunction gNegOne) (c : ℂ)
    (w : List MMode) (v : UniversalWhittakerModule gNegOne φ) :
    gMon w • (c • v) = c • (gMon w • v) :=
  smul_comm (gMon w) c v

private lemma gNegOneShiftedOp_smul_pbwMonomial_mem_weight_lt (φ : WhittakerFunction gNegOne) :
    ∀ (n : ℕ) (k : ℤ) (u : List MMode), u.length ≤ n →
      gNegOneShiftedOp φ k • (gMon u • vGen φ) ∈
        Submodule.span ℂ {v | ∃ β : MMode →₀ ℕ, pbwWeight β < wordWeightMain u ∧ v = gPBW φ β} := by
  intro n; induction n with
  | zero =>
    intro k u hu; obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    rw [gMon_nil, one_smul, gNegOneShiftedOp_smul_whittakerGen]; exact Submodule.zero_mem _
  | succ n ih =>
    intro k u hu
    have hleib := shifted_smul_pbwMonomial gNegOne φ (fun i ↦ (gGeZeroBasis i : LoopWitt))
      (D_negOne_mem_gNegOne k) u
    rw [← gNegOneModeFun_T φ k] at hleib; change gNegOneShiftedOp φ k • _ = _ at hleib; rw [hleib]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    let y : MMode := u.get j
    have hw_split : u = u.take j ++ (y :: u.drop (j + 1)) := by simp [y]
    have hwt_u : wordWeightMain u =
        wordWeightMain (u.take j) + (y.deg.1.toNat + 1) + wordWeightMain (u.drop (j + 1)) := by
      conv_lhs => rw [hw_split]
      simp only [wordWeightMain, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    have hbr : ⁅D (-1) (by omega) k, (gGeZeroBasis y : LoopWitt)⁆ =
        ((y.deg.1 + 1 : ℤ) : ℂ) • D (-1 + y.deg.1) (by have := y.deg.2; omega) (k + y.mode) := by
      rw [coe_gGeZeroBasis, lie_D]
      have hge : -1 ≤ -1 + y.deg.1 := by have := y.deg.2; omega
      simp only [hge, ↓reduceDIte]
      rw [← Int.cast_smul_eq_zsmul ℂ, show (y.deg.1 - (-1) : ℤ) = y.deg.1 + 1 by omega]
    rw [hbr, map_smul, smul_assoc, gMon_smul_c_smul]
    refine Submodule.smul_mem _ ((y.deg.1 + 1 : ℤ) : ℂ) ?_
    by_cases hy0 : y.deg.1 = 0
    · have hD_eq : D (-1 + y.deg.1) (by have := y.deg.2; omega) (k + y.mode) =
          D (-1) (by omega) (k + y.mode) := by congr 1; omega
      let c_sc : ℂ := gNegOneModeFun φ (LaurentPolynomial.T (k + y.mode))
      have hsplit : UniversalEnvelopingAlgebra.ι ℂ
            (D (-1 + y.deg.1) (by have := y.deg.2; omega) (k + y.mode)) =
          gNegOneShiftedOp φ (k + y.mode) +
            algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt) c_sc := by
        rw [hD_eq]; exact (sub_add_cancel _ _).symm
      rw [hsplit, add_smul, smul_add]; refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.span_induction (p := fun v _ ↦ gMon (u.take j) • v ∈ _) ?_ (by simp)
          (fun _ _ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ hv₁ hv₂)
          (fun c _ _ hv₁ ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c hv₁)
          (ih (k + y.mode) (u.drop (j + 1)) (by rw [List.length_drop]; omega))
        rintro _ ⟨γ, hγ_wt, rfl⟩
        rw [gNegOnePBWBasis_apply, ← mul_smul, ← gMon_append]
        let w' := u.take j ++ γ.toMultiset.sort (· ≤ ·)
        rw [expand_in_gNegOnePBWBasis φ (gMon w' • vGen φ)]
        refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ ?_
        have hβ_wt := (word_sort_support_invariant_main φ w' β hβ).1
        have hw'_wt : wordWeightMain w' = wordWeightMain (u.take j) + pbwWeight γ := by
          dsimp only [w']; rw [wordWeightMain, List.map_append, List.sum_append]
          exact congrArg (wordWeightMain (u.take j) + ·) (wordWeightMain_sort γ)
        exact Submodule.subset_span ⟨β, by omega, rfl⟩
      · let u'' := u.take j ++ u.drop (j + 1)
        have hsc_eq : gMon (u.take j) • (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt) c_sc •
              (gMon (u.drop (j + 1)) • vGen φ)) = c_sc • (gMon u'' • vGen φ) := by
          rw [algebraMap_smul, smul_comm _ c_sc, ← mul_smul, ← gMon_append]
        rw [hsc_eq]; refine Submodule.smul_mem _ c_sc ?_
        rw [expand_in_gNegOnePBWBasis φ (gMon u'' • vGen φ)]
        refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ ?_
        have hβ_wt := (word_sort_support_invariant_main φ u'' β hβ).1
        have hu''_wt : wordWeightMain u'' =
            wordWeightMain (u.take j) + wordWeightMain (u.drop (j + 1)) := by
          simp only [u'', wordWeightMain, List.map_append, List.sum_append]
        exact Submodule.subset_span ⟨β, by omega, rfl⟩
    · have hy_pos : 1 ≤ y.deg.1 := by have := y.deg.2; omega
      let y' : MMode := ⟨⟨y.deg.1 - 1, by omega⟩, k + y.mode⟩
      have hD_eq : D (-1 + y.deg.1) (by have := y.deg.2; omega) (k + y.mode) =
          (gGeZeroBasis y' : LoopWitt) := by rw [coe_gGeZeroBasis]; congr 1; dsimp [y']; omega
      let u' := u.take j ++ y' :: u.drop (j + 1)
      have hprod : gMon (u.take j) •
            (UniversalEnvelopingAlgebra.ι ℂ
                (D (-1 + y.deg.1) (by have := y.deg.2; omega) (k + y.mode)) •
              (gMon (u.drop (j + 1)) • vGen φ)) = gMon u' • vGen φ := by
        rw [hD_eq, ← mul_smul (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y' : LoopWitt)),
          ← gMon_cons, ← mul_smul, ← gMon_append]
      rw [hprod, expand_in_gNegOnePBWBasis φ (gMon u' • vGen φ)]
      refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ ?_
      have hβ_wt := (word_sort_support_invariant_main φ u' β hβ).1
      have hu'_wt : wordWeightMain u' = wordWeightMain (u.take j) +
          ((y.deg.1 - 1).toNat + 1) + wordWeightMain (u.drop (j + 1)) := by
        simp only [u', wordWeightMain, List.map_append, List.map_cons, List.sum_append,
          List.sum_cons, y']; omega
      exact Submodule.subset_span ⟨β, by omega, rfl⟩

lemma pbwWeight_lt_of_mem_support_gNegOneShiftedOp (φ : WhittakerFunction gNegOne)
    (k : ℤ) (α β : PBWMode GeZeroDeg →₀ ℕ)
    (hβ : β ∈ ((gNegOnePBWBasis φ).repr (gNegOneShiftedOp φ k • gNegOnePBWBasis φ α)).support) :
    pbwWeight β < pbwWeight α := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hmem := gNegOneShiftedOp_smul_pbwMonomial_mem_weight_lt φ w.length k w le_rfl
  rw [← gNegOnePBWBasis_apply, wordWeightMain_sort] at hmem
  exact mem_support_repr_span_gNegOnePBWBasis φ (P := fun γ ↦ pbwWeight γ < pbwWeight α) hmem hβ

lemma comm_ι_pbwMonomial_smul (φ : WhittakerFunction gNegOne) (x : LoopWitt)
    (w : List (PBWMode GeZeroDeg)) (v : UniversalWhittakerModule gNegOne φ) :
    UniversalEnvelopingAlgebra.ι ℂ x •
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w • v) =
      pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w •
          (UniversalEnvelopingAlgebra.ι ℂ x • v) +
        ∑ j : Fin w.length,
          pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) (w.take j) •
            (UniversalEnvelopingAlgebra.ι ℂ ⁅x, (gGeZeroBasis (w.get j) : LoopWitt)⁆ •
              (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
                (w.drop (j + 1)) • v)) := by
  induction w with
  | nil => simp
  | cons y ys ih =>
    simp only [gMon_cons, List.length_cons]
    have hcomm : UniversalEnvelopingAlgebra.ι ℂ x *
        UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) =
        UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) *
          UniversalEnvelopingAlgebra.ι ℂ x +
          UniversalEnvelopingAlgebra.ι ℂ ⁅x, (gGeZeroBasis y : LoopWitt)⁆ := by
      simpa using sub_algebraMap_mul_ι x (gGeZeroBasis y : LoopWitt) 0
    rw [← mul_smul, ← mul_assoc, hcomm, add_mul, add_smul, mul_smul, mul_smul, ih, smul_add,
      Finset.smul_sum, Fin.sum_univ_succ]
    have h0_term : gMon ((y :: ys).take (0 : Fin (ys.length + 1))) •
          (UniversalEnvelopingAlgebra.ι ℂ ⁅x, (gGeZeroBasis ((y :: ys).get 0) : LoopWitt)⁆ •
            (gMon ((y :: ys).drop ((0 : Fin (ys.length + 1)) + 1)) • v)) =
        (UniversalEnvelopingAlgebra.ι ℂ ⁅x, (gGeZeroBasis y : LoopWitt)⁆ * gMon ys) • v := by
      simp only [Fin.val_zero, List.take_zero, gMon_nil, one_smul, List.get_eq_getElem,
        List.getElem_cons_zero, zero_add, List.drop_succ_cons, List.drop_zero, mul_smul]
    rw [h0_term, mul_smul]
    simp only [Fin.val_succ, List.take_succ_cons, List.get_eq_getElem,
      List.getElem_cons_succ, List.drop_succ_cons, gMon_cons, mul_smul]; abel

lemma gNegOneShiftedOp_smul_gNegOnePBWBasis_deg_zero_expand
    (φ : WhittakerFunction gNegOne) (k : ℤ) (α : PBWMode GeZeroDeg →₀ ℕ)
    (h0 : ∀ p ∈ α.support, p.deg.1 = 0) :
    (∃ err ∈ pbwSpanLt gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis
        (lth α - 1),
      gNegOneShiftedOp φ k • gNegOnePBWBasis φ α =
        (∑ p ∈ α.support,
          ((α p : ℂ) * gNegOneModeFun φ (LaurentPolynomial.T (k + p.mode))) •
            gNegOnePBWBasis φ (α - Finsupp.single p 1)) + err) ∧
    (∀ β ∈ ((gNegOnePBWBasis φ).repr (gNegOneShiftedOp φ k • gNegOnePBWBasis φ α)).support,
      (∀ q ∈ β.support, q.deg.1 = 0) ∧ lth β + 1 ≤ lth α ∧ modeSet β ⊆ modeSet α) := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw0 : ∀ p ∈ w, p.deg.1 = 0 := fun p hp ↦
    h0 p ((Finsupp.mem_toMultiset _ _).1 ((Multiset.mem_sort (· ≤ ·)).mp hp))
  have hw_f : Multiset.toFinsupp (w : Multiset MMode) = α := toFinsupp_sort_eq α
  have hlen_w : w.length = lth α := by rw [← lth_toFinsupp_coe_gNegOne w, hw_f]
  have hleib := shifted_smul_pbwMonomial gNegOne φ (fun i ↦ (gGeZeroBasis i : LoopWitt))
    (D_negOne_mem_gNegOne k) w
  rw [← gNegOneModeFun_T φ k, ← gNegOnePBWBasis_apply] at hleib
  change gNegOneShiftedOp φ k • gPBW φ α = _ at hleib
  have hact_gen : ∀ m : ℤ, UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m) • vGen φ =
      gNegOneModeFun φ (LaurentPolynomial.T m) • vGen φ := fun m ↦ by
    have h :=
      whittakerGen_mem_whittakerSpace gNegOne φ ⟨D (-1) (by omega) m, D_negOne_mem_gNegOne m⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at h; rw [h, gNegOneModeFun_T]
  let termMain : Fin w.length → UniversalWhittakerModule gNegOne φ := fun j ↦
    gNegOneModeFun φ (LaurentPolynomial.T (k + (w.get j).mode)) •
      gPBW φ (α - Finsupp.single (w.get j) 1)
  let termErr : Fin w.length → UniversalWhittakerModule gNegOne φ := fun j ↦
    gMon (w.take j) • ∑ i : Fin (w.drop (j + 1)).length,
      gMon ((w.drop (j + 1)).take i) •
        (UniversalEnvelopingAlgebra.ι ℂ
            (D (-1) (by omega) (k + (w.get j).mode + ((w.drop (j + 1)).get i).mode)) •
          (gMon ((w.drop (j + 1)).drop (i + 1)) • vGen φ))
  have hact_split : gNegOneShiftedOp φ k • gPBW φ α =
      (∑ j : Fin w.length, termMain j) + ∑ j : Fin w.length, termErr j := by
    rw [hleib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj0 : (w.get j).deg.1 = 0 := hw0 _ (List.get_mem w j)
    have hbr : ⁅D (-1) (by omega) k, (gGeZeroBasis (w.get j) : LoopWitt)⁆ =
        D (-1) (by omega) (k + (w.get j).mode) := by rw [coe_gGeZeroBasis, lie_D, hj0]; simp
    have hdrop0 : ∀ p ∈ w.drop (j + 1), p.deg.1 = 0 := fun p hp ↦ hw0 p (List.mem_of_mem_drop hp)
    have htake0 : ∀ p ∈ w.take j, p.deg.1 = 0 := fun p hp ↦ hw0 p (List.mem_of_mem_take hp)
    rw [hbr, comm_ι_pbwMonomial_smul, smul_add, hact_gen,
      smul_comm (gMon (w.drop (j + 1))) _, smul_comm (gMon (w.take j)) _,
      ← mul_smul, ← gMon_append, pbwMonomial_eq_gNegOnePBWBasis_of_deg_zero φ (fun p hp ↦ by
        rcases List.mem_append.mp hp with h1 | h2
        · exact htake0 p h1
        · exact hdrop0 p h2)]
    congr 1
    · dsimp only [termMain]; congr 2
      have hsplit : w = w.take j ++ w.get j :: w.drop (j + 1) := by simp
      have hcons : ((w.get j :: w.drop (j + 1) : List _) : Multiset MMode) =
          {w.get j} + (w.drop (j + 1) : Multiset _) := rfl
      have hms : (w : Multiset MMode) =
          {w.get j} + ((w.take j ++ w.drop (j + 1) : List _) : Multiset MMode) := by
        conv_lhs => rw [hsplit]
        rw [← Multiset.coe_add, hcons, ← Multiset.coe_add]; abel
      rw [← hw_f, hms, map_add, Multiset.toFinsupp_singleton, add_tsub_cancel_left]
    · dsimp only [termErr]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi0 : ((w.drop (j + 1)).get i).deg.1 = 0 := hdrop0 _ (List.get_mem _ i)
      have hbr2 : ⁅D (-1) (by omega) (k + (w.get j).mode),
          (gGeZeroBasis ((w.drop (j + 1)).get i) : LoopWitt)⁆ =
          D (-1) (by omega) (k + (w.get j).mode + ((w.drop (j + 1)).get i).mode) := by
        rw [coe_gGeZeroBasis, lie_D, hi0]; simp
      rw [hbr2]
  have hmain_sum : (∑ j : Fin w.length, termMain j) = ∑ p ∈ α.support,
      ((α p : ℂ) * gNegOneModeFun φ (LaurentPolynomial.T (k + p.mode))) •
        gPBW φ (α - Finsupp.single p 1) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (g := fun j : Fin w.length ↦ w.get j) (t := α.support) (fun j _ ↦ by
        rw [← hw_f, Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
        exact Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.get_mem w j))))
      termMain
    rw [← hfib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin w.length ↦ w.get j = p),
        termMain j = gNegOneModeFun φ (LaurentPolynomial.T (k + p.mode)) •
          gPBW φ (α - Finsupp.single p 1) := fun j hj ↦ by
      dsimp only [termMain]; rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, mul_smul]
    congr 2; rw [← hw_f, Multiset.toFinsupp_apply, Multiset.coe_count, count_get_eq_list_count]
  have htail_supp : ∀ (w₂ w₁ : List MMode) (m₀ : ℤ),
      (∀ q ∈ w₁ ++ w₂, q ∈ w) → (w₁ ++ w₂).length + 2 ≤ w.length →
      ∀ β ∈ (gRep φ (gMon w₁ • (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m₀) •
        (gMon w₂ • vGen φ)))).support,
        (∀ q ∈ β.support, q.deg.1 = 0) ∧ lth β + 2 ≤ lth α ∧ modeSet β ⊆ modeSet α := by
    intro w₂; induction w₂ with
    | nil =>
      intro w₁ m₀ hw_sub hw_len β hβ
      rw [gMon_nil, one_smul, hact_gen, smul_comm (gMon w₁) (gNegOneModeFun φ _),
        pbwMonomial_eq_gNegOnePBWBasis_of_deg_zero φ (fun q hq ↦ hw0 q (hw_sub q (by simp [hq]))),
        map_smul, (gPBW φ).repr_self] at hβ
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hβ))]
      have hmem_w₁ : ∀ q ∈ (Multiset.toFinsupp (w₁ : Multiset MMode)).support, q ∈ w :=
        fun q hq ↦ hw_sub q (by
          rw [List.append_nil, ← Multiset.mem_coe,
            (Multiset.toFinsupp_toMultiset (w₁ : Multiset MMode)).symm]
          exact (Finsupp.mem_toMultiset _ _).2 hq)
      refine ⟨fun q hq ↦ hw0 q (hmem_w₁ q hq),
        by rw [lth_toFinsupp_coe_gNegOne, ← hlen_w]; simp at hw_len; omega, fun m hm ↦ ?_⟩
      obtain ⟨r, hr⟩ := mem_modeSet_iff.mp hm
      exact mem_modeSet_iff.mpr ⟨r, Finsupp.mem_support_iff.mpr (by
        rw [← hw_f, Multiset.toFinsupp_apply]
        exact Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_coe.mpr (hmem_w₁ ⟨r, m⟩ hr))))⟩
    | cons y ys ih =>
      intro w₁ m₀ hw_sub hw_len β hβ
      have hy0 : y.deg.1 = 0 := hw0 y (hw_sub y (by simp))
      have hcomm : UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m₀) *
          UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) =
          UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) *
            UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m₀) +
            UniversalEnvelopingAlgebra.ι ℂ ⁅D (-1) (by omega) m₀, (gGeZeroBasis y : LoopWitt)⁆ := by
        simpa using sub_algebraMap_mul_ι (D (-1) (by omega) m₀) (gGeZeroBasis y : LoopWitt) 0
      have hbr : ⁅D (-1) (by omega) m₀, (gGeZeroBasis y : LoopWitt)⁆ =
          D (-1) (by omega) (m₀ + y.mode) := by rw [coe_gGeZeroBasis, lie_D, hy0]; simp
      have hsplit_act : gMon w₁ • (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m₀) •
            (gMon (y :: ys) • vGen φ)) =
          gMon (w₁ ++ [y]) • (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m₀) •
            (gMon ys • vGen φ)) +
          gMon w₁ • (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) (m₀ + y.mode)) •
            (gMon ys • vGen φ)) := by
        rw [gMon_cons, ← mul_smul, ← mul_smul, ← mul_smul,
          ← mul_assoc (gMon w₁ * UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m₀)),
          mul_assoc (gMon w₁), hcomm, hbr, mul_add, add_mul, add_smul, mul_smul, mul_smul,
          mul_smul, mul_smul, gMon_append, gMon_cons, gMon_nil, mul_one,
          mul_smul, mul_smul, mul_smul]
      rw [hsplit_act, map_add] at hβ
      rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h1 | h2
      · exact ih (w₁ ++ [y]) m₀ (fun q hq ↦ hw_sub q (by simpa using hq))
          (by simp at hw_len ⊢; omega) β h1
      · exact ih w₁ (m₀ + y.mode) (fun q hq ↦ hw_sub q (by
          simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto))
          (by simp at hw_len ⊢; omega) β h2
  have herr_supp : ∀ j : Fin w.length, ∀ β ∈ (gRep φ (termErr j)).support,
      (∀ q ∈ β.support, q.deg.1 = 0) ∧ lth β + 2 ≤ lth α ∧ modeSet β ⊆ modeSet α := by
    intro j β hβ; dsimp only [termErr] at hβ
    rw [Finset.smul_sum, map_sum (gRep φ)] at hβ
    obtain ⟨i, _, hβi⟩ := mem_support_finset_sum_gNegOne hβ
    rw [← mul_smul, ← gMon_append] at hβi
    refine htail_supp _ _ _ (fun q hq ↦ ?_) ?_ β hβi
    · simp only [List.mem_append] at hq
      rcases hq with (h1 | h2) | h3
      · exact List.mem_of_mem_take h1
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h2)
      · exact List.mem_of_mem_drop (List.mem_of_mem_drop h3)
    · have hj_lt : (j : ℕ) < w.length := j.isLt
      have hi_lt : (i : ℕ) < w.length - (j + 1) := by simpa [List.length_drop] using i.isLt
      simp only [List.length_append, List.length_take, List.length_drop]; omega
  refine ⟨⟨∑ j : Fin w.length, termErr j, Submodule.sum_mem _ fun j _ ↦ ?_,
    by rw [hact_split, hmain_sum]⟩, fun β hβ ↦ ?_⟩
  · rw [expand_in_gNegOnePBWBasis φ (termErr j)]
    refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ ?_
    have hlt := (herr_supp j β hβ).2.1; rw [← pbwBasisVec_gNegOne_eq]
    exact pbwBasisVec_mem_pbwSpanLt gNegOne φ isCompl_gGeZeroSubmodule_gNegOne
      gGeZeroBasis gNegOneBasis (by omega)
  · rw [hact_split, hmain_sum, map_add] at hβ
    rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h1 | h2
    · rw [map_sum] at h1; obtain ⟨p, hp, hβp⟩ := mem_support_finset_sum_gNegOne h1
      rw [map_smul, (gPBW φ).repr_self] at hβp
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hβp))]
      have hsub_le : α - Finsupp.single p 1 ≤ α := tsub_le_self
      have h1_lt : lth (α - Finsupp.single p 1) + 1 = lth α := by
        conv_rhs => rw [← tsub_add_cancel_of_le (single_le_of_mem_support hp), lth_add, lth_single]
      refine ⟨fun q hq ↦ h0 q (Finsupp.mem_support_iff.mpr fun h0q ↦
        Finsupp.mem_support_iff.mp hq (Nat.eq_zero_of_le_zero (h0q ▸ hsub_le q))),
        by omega, fun m hm ↦ ?_⟩
      obtain ⟨r, hr⟩ := mem_modeSet_iff.mp hm
      exact mem_modeSet_iff.mpr ⟨r, Finsupp.mem_support_iff.mpr fun h0r ↦
        Finsupp.mem_support_iff.mp hr (Nat.eq_zero_of_le_zero (h0r ▸ hsub_le ⟨r, m⟩))⟩
    · rw [map_sum] at h2; obtain ⟨j, _, hβj⟩ := mem_support_finset_sum_gNegOne h2
      obtain ⟨hq0, hlt, hmode⟩ := herr_supp j β hβj; exact ⟨hq0, by omega, hmode⟩


end Papers.arxiv_2509_24574
