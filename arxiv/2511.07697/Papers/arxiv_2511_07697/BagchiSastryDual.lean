module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.LeviEquivalences
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2511_07697.BlockingSets

/-!
# Bagchi–Sastry Dual Code Theorem on Regular Generalised Polygons

Formalization of Theorem `\label{BS}`(i) (Bagchi–Sastry 1989) from Section 1.2.2 of
`arXiv:2511.07697v1` (lines 210–214), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `bagchiSastry_dual_minDist`: the minimum distance of the Euclidean dual code
  `(polygonCode F P L)ᗮ` is at least `2 * ∑ j ∈ Finset.range m, t ^ j` (and equivalently
  `2 * (t ^ m - 1) / (t - 1)`), with equality whenever `(P, L)` is a regular `(2 * m)`-gon
  of order `(s, t)`.

## Main declarations

- `Papers.arxiv_2511_07697.setIndicator_sub_bipartition_dual_mem`
- `Papers.arxiv_2511_07697.bagchiSastry_dual_minDist`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Theorem `\label{BS}`(i) (lines 210–214): `bagchiSastry_dual_minDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Dual Code Lower Bound and Subpolygon Bipartition -/

section DualHelpers

private lemma thick_finite_points_lines {P L : Type*} [Membership P L] (m s t : ℕ)
    [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    Finite P ∧ Finite L :=
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  ⟨HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t),
    HasPolygonOrder.finite_lines (P := P) (L := L) (n := 2 * m) (s := s) (t := t)⟩

private lemma ncard_rel_sum_aux {α β : Type*} [Finite α] [Finite β]
    (A : Set α) [Fintype A] (B : Set β) (R : α → β → Prop) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard =
      ∑ a : A, {b : β | b ∈ B ∧ R a.1 b}.ncard := by
  classical
  have : ∀ a : A, Fintype {b : β // b ∈ B ∧ R a.1 b} := fun _ ↦ Fintype.ofFinite _
  have : Fintype {q : α × β // q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2} := Fintype.ofFinite _
  let e : ↑{q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2} ≃ Σ a : A, {b : β // b ∈ B ∧ R a.1 b} :=
    ⟨fun q ↦ ⟨⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩⟩, fun ab ↦ ⟨(ab.1.1, ab.2.1), ab.1.2, ab.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun a _ ↦
    (Nat.card_eq_fintype_card (α := ↥{b : β | b ∈ B ∧ R a.1 b})).symm.trans
      (Nat.card_coe_set_eq _)

private lemma ncard_rel_le_mul_aux {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {c : ℕ}
    (h : ∀ a ∈ A, {b : β | b ∈ B ∧ R a b}.ncard ≤ c) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard ≤ A.ncard * c := by
  classical
  have : Fintype A := Fintype.ofFinite A
  rw [ncard_rel_sum_aux, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← smul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun (a : A) _ ↦ h a.1 a.2

private lemma mul_le_ncard_rel_aux {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {c : ℕ}
    (h : ∀ a ∈ A, c ≤ {b : β | b ∈ B ∧ R a b}.ncard) :
    A.ncard * c ≤ {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard := by
  classical
  have : Fintype A := Fintype.ofFinite A
  rw [ncard_rel_sum_aux, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← smul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun (a : A) _ ↦ h a.1 a.2

private lemma ncard_rel_swap_aux {α β : Type*} (A : Set α) (B : Set β) (R : α → β → Prop) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard =
      {q : β × α | q.1 ∈ B ∧ q.2 ∈ A ∧ R q.2 q.1}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr ⟨fun q ↦ ⟨q.1.swap, q.2.2.1, q.2.1, q.2.2.2⟩,
    fun q ↦ ⟨q.1.swap, q.2.2.1, q.2.1, q.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma dotProduct_setIndicator_singleton_bs {F P : Type*} [CommSemiring F] [Fintype P]
    (f : P → F) {S : Set P} {x : P} (hinter : S ∩ Function.support f = {x}) :
    setIndicator F S ⬝ᵥ f = f x := by
  classical
  rw [dotProduct, Finset.sum_eq_single x (fun p _ hpx ↦ by
    by_cases hpS : p ∈ S
    · rw [Function.notMem_support.mp fun hpf ↦
        hpx (Set.mem_singleton_iff.mp (hinter ▸ Set.mem_inter hpS hpf)), mul_zero]
    · rw [setIndicator_apply_of_notMem hpS, zero_mul]) (fun h ↦ (h (Finset.mem_univ x)).elim),
    setIndicator_apply_of_mem (hinter.symm ▸ Set.mem_singleton x).1, one_mul]

private lemma two_mul_qSum_eq_div (t m : ℕ) (ht : 2 ≤ t) :
    2 * (t ^ m - 1) / (t - 1) = 2 * ∑ j ∈ Finset.range m, t ^ j := by
  have hq : (t - 1) * ∑ j ∈ Finset.range m, t ^ j = t ^ m - 1 := by
    rw [← Projectivization.qSum_def]; exact Projectivization.mul_sub_one_qSum t m (by omega)
  rw [← hq, show 2 * ((t - 1) * ∑ j ∈ Finset.range m, t ^ j) =
    (2 * ∑ j ∈ Finset.range m, t ^ j) * (t - 1) by ring, Nat.mul_div_cancel _ (by omega)]

private lemma dual_support_other_point_on_line {F P L : Type*} [Field F] [Membership P L]
    [Fintype P] {f : P → F} (hf : f ∈ Submodule.euclideanDual (polygonCode F P L))
    {l : L} {x : P} (hxl : x ∈ l) (hxf : x ∈ Function.support f) :
    ∃ y : P, y ∈ l ∧ y ≠ x ∧ y ∈ Function.support f := by
  by_contra hnone; push Not at hnone
  have hinter : {p : P | p ∈ l} ∩ Function.support f = {x} :=
    Set.ext fun y ↦ ⟨fun ⟨hyl, hyf⟩ ↦ by by_contra hyx; exact hnone y hyl hyx hyf,
      fun hy ↦ Set.mem_singleton_iff.mp hy ▸ ⟨hxl, hxf⟩⟩
  have hdot := dotProduct_setIndicator_singleton_bs f hinter
  rw [← lineIndicator_def l, mem_euclideanDual_polygonCode_iff.mp hf l] at hdot
  exact hxf hdot.symm

private lemma dual_layer_forward_mul {F P L : Type*} [Field F] [Membership P L] [Fintype P]
    {m s t : ℕ} [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {f : P → F} (hf : f ∈ Submodule.euclideanDual (polygonCode F P L)) (p₀ : P)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m) {c : ℕ}
    (hc : ∀ y ∈ Function.support f ∩ {x : P | Sum.inl x ∈ leviSphere P L p₀ (2 * (j + 1))},
      {l : L | (Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1) ∧
        ∃ x ∈ Function.support f ∩ {x : P | Sum.inl x ∈ leviSphere P L p₀ (2 * j)}, x ∈ l) ∧
        y ∈ l}.ncard ≤ c) :
    let S : ℕ → Set P :=
      fun r ↦ Function.support f ∩ {x : P | Sum.inl x ∈ leviSphere P L p₀ (2 * r)}
    (S j).ncard * t ≤ (S (j + 1)).ncard * c := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines (P := P) (L := L) m s t
  let S : ℕ → Set P :=
    fun r ↦ Function.support f ∩ {x : P | Sum.inl x ∈ leviSphere P L p₀ (2 * r)}
  let Lf : Set L := {l : L | Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1) ∧ ∃ x ∈ S j, x ∈ l}
  have hL1 : (S j).ncard * t ≤ {q : P × L | q.1 ∈ S j ∧ q.2 ∈ Lf ∧ q.1 ∈ q.2}.ncard :=
    mul_le_ncard_rel_aux (S j) Lf (fun x l ↦ x ∈ l) fun x hx ↦ by
      rw [show {l : L | l ∈ Lf ∧ x ∈ l} =
          {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)} from
        Set.ext fun l ↦ ⟨fun ⟨hl, hxl⟩ ↦ ⟨hxl, hl.1⟩, fun ⟨hxl, hl⟩ ↦ ⟨⟨hl, x, hx, hxl⟩, hxl⟩⟩]
      exact (ncard_linesThrough_mem_leviSphere_add_one (m := m) (s := s) (t := t)
        hj₁ hj₂ hx.2).ge
  have hL2 : {q : P × L | q.1 ∈ S j ∧ q.2 ∈ Lf ∧ q.1 ∈ q.2}.ncard ≤ Lf.ncard * 1 :=
    (ncard_rel_swap_aux (S j) Lf (fun x l ↦ x ∈ l)).trans_le <|
      ncard_rel_le_mul_aux Lf (S j) (fun l x ↦ x ∈ l) fun l ⟨hl1, x₀, hx₀, hx₀l⟩ ↦
        (Set.ncard_le_ncard (show {x : P | x ∈ S j ∧ x ∈ l} ⊆ {x₀} from fun x ⟨hx, hxl⟩ ↦ by
          obtain ⟨_, _, hu⟩ := existsUnique_point_mem_leviSphere_even (m := m) hj₂ hl1
          exact (hu x ⟨hxl, hx.2⟩).trans (hu x₀ ⟨hx₀l, hx₀.2⟩).symm)
          (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
  have hR1 : Lf.ncard * 1 ≤ {q : L × P | q.1 ∈ Lf ∧ q.2 ∈ S (j + 1) ∧ q.2 ∈ q.1}.ncard :=
    mul_le_ncard_rel_aux Lf (S (j + 1)) (fun l y ↦ y ∈ l) fun l ⟨hl1, x₀, hx₀, hx₀l⟩ ↦ by
      obtain ⟨y, hyl, hyne, hyf⟩ := dual_support_other_point_on_line hf hx₀l hx₀.1
      rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hl1
          (leviGraph_adj_inr_inl.mpr hyl) with hprev | hnext
      · obtain ⟨_, _, hu⟩ := existsUnique_point_mem_leviSphere_even (m := m) hj₂ hl1
        exact False.elim (hyne ((hu y ⟨hyl, hprev⟩).trans (hu x₀ ⟨hx₀l, hx₀.2⟩).symm))
      · exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, ⟨hyf, hnext⟩, hyl⟩
  exact (hL1.trans hL2).trans ((hR1.trans_eq (ncard_rel_swap_aux Lf (S (j + 1)) _)).trans
    (ncard_rel_le_mul_aux (S (j + 1)) Lf (fun y l ↦ y ∈ l) fun y hy ↦ hc y hy))

private lemma dual_support_layer_bounds {F P L : Type*} [Field F] [Membership P L] [Fintype P]
    {m s t : ℕ} [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {f : P → F} (hf : f ∈ Submodule.euclideanDual (polygonCode F P L)) {p₀ : P}
    (hp₀ : p₀ ∈ Function.support f) :
    let S : ℕ → Set P :=
      fun j ↦ Function.support f ∩ {x : P | Sum.inl x ∈ leviSphere P L p₀ (2 * j)}
    (∀ j : ℕ, 1 ≤ j → j < m → (t + 1) * t ^ (j - 1) ≤ (S j).ncard) ∧
      t ^ (m - 1) ≤ (S m).ncard := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines (P := P) (L := L) m s t
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  let S : ℕ → Set P :=
    fun j ↦ Function.support f ∩ {x : P | Sum.inl x ∈ leviSphere P L p₀ (2 * j)}
  have hS1 : t + 1 ≤ (S 1).ncard := by
    let g : ↥{l : L | p₀ ∈ l} → P :=
      fun l ↦ Classical.choose (dual_support_other_point_on_line hf l.2 hp₀)
    have hg : ∀ l : ↥{l : L | p₀ ∈ l}, g l ∈ l.1 ∧ g l ≠ p₀ ∧ g l ∈ Function.support f :=
      fun l ↦ Classical.choose_spec (dual_support_other_point_on_line hf l.2 hp₀)
    have hg_inj : Function.Injective g := fun l₁ l₂ heq ↦ by
      by_contra hne
      exact (hg l₁).2.1 ((IsGeneralizedPolygon.instPartialLinear (P := P) (L := L)
        (n := 2 * m)).eq_of_ne_line (fun h ↦ hne (Subtype.ext h)) l₁.2 (hg l₁).1
        l₂.2 (heq ▸ (hg l₂).1)).symm
    have hrg : (Set.range g).ncard = t + 1 := by
      rw [Set.ncard_range_of_injective hg_inj, Nat.card_coe_set_eq]
      exact HasPolygonOrder.ncard_linesThrough (s := s) (t := t) p₀
    refine hrg ▸ Set.ncard_le_ncard (by
      rintro _ ⟨l, rfl⟩; refine ⟨(hg l).2.2, ?_⟩
      change Sum.inl (g l) ∈ leviSphere P L p₀ 2
      rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega)
          (mem_leviSphere_iff.mpr (SimpleGraph.edist_eq_one_iff_adj.mpr
            (leviGraph_adj_inl_inr (P := P) (L := L).mpr l.2)))
          (leviGraph_adj_inr_inl (P := P) (L := L).mpr (hg l).1) with h0 | h2
      · simp only [Nat.sub_self, leviSphere_zero, Set.mem_singleton_iff, Sum.inl.injEq] at h0
        exact False.elim ((hg l).2.1 h0)
      · exact h2) (Set.toFinite _)
  have hstep : ∀ j : ℕ, 1 ≤ j → j + 1 < m → (S j).ncard * t ≤ (S (j + 1)).ncard :=
    fun j hj₁ hj₂ ↦ by
      simpa [S] using dual_layer_forward_mul (m := m) (s := s) (t := t) hf p₀ hj₁ (by omega)
        (c := 1) fun y hy ↦ by
          obtain ⟨l₀, _, hu⟩ :=
            existsUnique_line_mem_leviSphere_sub_one (m := m) (by omega) hj₂ hy.2
          exact (Set.ncard_le_ncard (show {l : L | (Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1) ∧
              ∃ x ∈ S j, x ∈ l) ∧ y ∈ l} ⊆ {l₀} from fun l ⟨⟨hl, _⟩, hyl⟩ ↦
            hu l ⟨hyl, by simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hl⟩)
            (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
  have hmid : ∀ j : ℕ, 1 ≤ j → j < m → (t + 1) * t ^ (j - 1) ≤ (S j).ncard := fun j ↦ by
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hj₁ hj₂
      rcases eq_or_lt_of_le hj₁ with h1 | _
      · obtain rfl : j = 0 := by omega
        simpa using hS1
      · have hexp : (t + 1) * t ^ (j + 1 - 1) = (t + 1) * t ^ (j - 1) * t := by
          obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ']; ring
        exact hexp ▸ (Nat.mul_le_mul_right t (ih (by omega) (by omega))).trans
          (hstep j (by omega) hj₂)
  refine ⟨hmid, ?_⟩
  obtain ⟨k, hmk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hmul := dual_layer_forward_mul (m := m) (s := s) (t := t) hf p₀ (j := k) (by omega)
    (by omega) (c := t + 1) fun y _ ↦
      (Set.ncard_le_ncard (show {l : L | (Sum.inr l ∈ leviSphere P L p₀ (2 * k + 1) ∧
            ∃ x ∈ S k, x ∈ l) ∧ y ∈ l} ⊆ {l : L | y ∈ l} from fun _ hl ↦ hl.2)
        (HasPolygonOrder.finite_linesThrough_set (s := s) (t := t) y)).trans_eq
        (HasPolygonOrder.ncard_linesThrough (s := s) (t := t) y)
  have h2 : t ^ k * (t + 1) ≤ (S m).ncard * (t + 1) := by
    rw [hmk, mul_comm (t ^ k), show (t + 1) * t ^ k = (t + 1) * t ^ (k - 1) * t by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ']; ring]
    exact (Nat.mul_le_mul_right t (hmid k (by omega) (by omega))).trans hmul
  rw [show m - 1 = k by omega]; exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos t)

private lemma dual_layer_sum_identity (t : ℕ) : ∀ k : ℕ,
    1 + (∑ j ∈ Finset.range k, (t + 1) * t ^ j) + t ^ k = 2 * ∑ j ∈ Finset.range (k + 1), t ^ j
  | 0 => by simp
  | k + 1 => by
    have hle : t ^ k ≤ (t + 1) * t ^ k := Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
    have hdiff : (t + 1) * t ^ k - t ^ k + t ^ (k + 1) = 2 * t ^ (k + 1) := by
      rw [show (t + 1) * t ^ k = t ^ (k + 1) + t ^ k by rw [pow_succ']; ring,
        Nat.add_sub_cancel]; ring
    calc 1 + (∑ j ∈ Finset.range (k + 1), (t + 1) * t ^ j) + t ^ (k + 1)
        = (1 + (∑ j ∈ Finset.range k, (t + 1) * t ^ j) + t ^ k) +
            ((t + 1) * t ^ k - t ^ k + t ^ (k + 1)) := by rw [Finset.sum_range_succ]; omega
      _ = 2 * ∑ j ∈ Finset.range (k + 1), t ^ j + 2 * t ^ (k + 1) := by
          rw [dual_layer_sum_identity t k, hdiff]
      _ = 2 * ∑ j ∈ Finset.range (k + 2), t ^ j := by
          conv_rhs => rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ, mul_add]

private lemma bagchiSastry_dual_lower {F P L : Type*} [Field F] [DecidableEq F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {f : P → F} (hf : f ∈ Submodule.euclideanDual (polygonCode F P L)) (hf0 : f ≠ 0) :
    2 * ∑ j ∈ Finset.range m, t ^ j ≤ hammingNorm f := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines (P := P) (L := L) m s t
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : P, p₀ ∈ Function.support f := by
    by_contra h; push Not at h
    exact hf0 (funext fun x ↦ Classical.byContradiction fun hx ↦ h x hx)
  let S : ℕ → Set P :=
    fun j ↦ Function.support f ∩ {x : P | Sum.inl x ∈ leviSphere P L p₀ (2 * j)}
  have hS0 : (S 0).ncard = 1 := by
    rw [show S 0 = {p₀} from Set.ext fun x ↦ by
      simp only [S, Nat.mul_zero, leviSphere_zero, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, Sum.inl.injEq]
      exact ⟨fun h ↦ h.2, fun h ↦ h.symm ▸ ⟨hp₀, rfl⟩⟩, Set.ncard_singleton]
  obtain ⟨hmid, hm_top⟩ := dual_support_layer_bounds (m := m) (s := s) (t := t) hf hp₀
  let layer : ℕ → Finset P := fun j ↦ (S j).toFinset
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint layer := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro x hxi hxj
    simp only [layer, Set.mem_toFinset, S, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_leviSphere_iff] at hxi hxj
    exact hij (by have := Nat.cast_injective (hxi.2.symm.trans hxj.2); omega)
  have hsum_le : ∑ j ∈ Finset.range (m + 1), (S j).ncard ≤ hammingNorm f := by
    have hcard_le := Finset.card_le_card (show (Finset.range (m + 1)).biUnion layer ⊆
        (Function.support f).toFinset from fun x hx ↦ by
      obtain ⟨j, _, hjx⟩ := Finset.mem_biUnion.mp hx
      exact Set.mem_toFinset.mpr ((Set.mem_toFinset.mp hjx : x ∈ S j).1))
    rw [Finset.card_biUnion hdisj] at hcard_le
    simp_rw [fun j ↦ show (layer j).card = (S j).ncard by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]] at hcard_le
    rwa [← Set.ncard_coe_finset, Set.coe_toFinset, ncard_support_eq_hammingNorm] at hcard_le
  obtain ⟨k, hmk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hsum_split : (S 0).ncard + (∑ j ∈ Finset.range k, (S (j + 1)).ncard) + (S m).ncard ≤
      hammingNorm f := by
    have hr := hsum_le; rw [hmk, Finset.sum_range_succ, Finset.sum_range_succ'] at hr
    rw [show k + 1 = m from hmk.symm] at hr; omega
  have htot : 2 * ∑ j ∈ Finset.range m, t ^ j ≤
      (S 0).ncard + (∑ j ∈ Finset.range k, (S (j + 1)).ncard) + (S m).ncard := by
    conv_lhs => rw [hmk, ← dual_layer_sum_identity t k]
    rw [hS0]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦
      hmid (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega)))
      (by rwa [show m - 1 = k by omega] at hm_top)
  exact htot.trans hsum_split

private lemma weightedPointVec_dotProduct_lineIndicator_bs {F P L : Type*} [CommRing F]
    [Membership P L] [Fintype P] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (v : P) (l : L) :
    weightedPointVec F P L m s v ⬝ᵥ lineIndicator F P l = 1 := by
  classical
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L) (m := m)
  obtain ⟨d, hd1, hdm, hed⟩ := exists_edist_point_line_odd (P := P) (L := L) (m := m) v l
  obtain ⟨w, ⟨hwl, hwd, hw_other⟩, _⟩ :=
    existsUnique_point_edist_even_of_line (P := P) (L := L) (m := m) hd1 hdm hed
  let fl : Finset P := Finset.univ.filter fun p : P ↦ p ∈ l
  have hdot_fl : weightedPointVec F P L m s v ⬝ᵥ lineIndicator F P l =
      ∑ p ∈ fl, weightedPointVec F P L m s v p := by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : P ↦ p ∈ l),
      Finset.sum_eq_zero (s := Finset.univ.filter fun p : P ↦ ¬ p ∈ l) fun p hp ↦ by
        rw [lineIndicator_apply_of_notMem (Finset.mem_filter.mp hp).2, mul_zero], add_zero]
    exact Finset.sum_congr rfl fun p hp ↦
      by rw [lineIndicator_apply_of_mem (Finset.mem_filter.mp hp).2, mul_one]
  have hw_fl : w ∈ fl := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwl⟩
  have hfl_card : fl.card = s + 1 := by
    rw [← Set.ncard_coe_finset, show (fl : Set P) = {p : P | p ∈ l} by ext; simp [fl]]
    exact HasPolygonOrder.ncard_pointsOn (P := P) (L := L) (s := s) (t := t) l
  rw [hdot_fl, ← Finset.add_sum_erase fl _ hw_fl]
  by_cases hdm_eq : d = m
  · have hw_val : weightedPointVec F P L m s v w = altGeomSum F s 0 := by
      simpa [show m - 1 - (m - 1) = 0 by omega] using
        weightedPointVec_apply_of_edist_eq_two_mul (F := F) (P := P) (L := L) (m := m) (s := s)
          (k := m - 1) (by omega)
          (by simpa [hdm_eq, show 2 * m - 2 = 2 * (m - 1) by omega] using hwd)
    have hother_zero : ∀ p ∈ fl.erase w, weightedPointVec F P L m s v p = 0 := fun p hp ↦ by
      apply weightedPointVec_apply_of_notMem_pointBall
      rw [mem_pointBall_iff, not_and]; intro _ hle
      rw [hw_other p (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
        (Finset.mem_erase.mp hp).1, hdm_eq,
        show (2 * (m : ℤ) - 2).toNat = 2 * m - 2 by omega] at hle
      have := Nat.cast_le.mp hle; omega
    rw [hw_val, altGeomSum_zero, Finset.sum_eq_zero hother_zero, add_zero]
  · have hw_val : weightedPointVec F P L m s v w = altGeomSum F s (m - d) := by
      simpa [show m - 1 - (d - 1) = m - d by omega] using
        weightedPointVec_apply_of_edist_eq_two_mul (F := F) (P := P) (L := L) (m := m) (s := s)
          (k := d - 1) (by omega) (by simpa [show 2 * d - 2 = 2 * (d - 1) by omega] using hwd)
    have hother_val : ∀ p ∈ fl.erase w,
        weightedPointVec F P L m s v p = altGeomSum F s (m - d - 1) := fun p hp ↦ by
      simpa [show m - 1 - d = m - d - 1 by omega] using
        weightedPointVec_apply_of_edist_eq_two_mul (F := F) (P := P) (L := L) (m := m) (s := s)
          (k := d) (by omega) (hw_other p (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
            (Finset.mem_erase.mp hp).1)
    rw [hw_val, Finset.sum_congr rfl hother_val, Finset.sum_const, Finset.card_erase_of_mem hw_fl,
      hfl_card, Nat.add_sub_cancel, nsmul_eq_mul]
    simpa [show m - d - 1 + 1 = m - d by omega] using
      altGeomSum_add_mul_eq_one (F := F) s (m - d - 1)

private lemma euclideanDual_polygonCode_ne_bot {F P L : Type*} [Field F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    Submodule.euclideanDual (polygonCode F P L) ≠ ⊥ := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines (P := P) (L := L) m s t
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hs2 : 2 ≤ s := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (t := t)
  have ht2 : 2 ≤ t := HasPolygonOrder.two_le_right (P := P) (L := L) (n := 2 * m) (s := s)
  obtain ⟨z⟩ := IsGeneralizedPolygon.nonempty_points (P := P) (L := L) (n := 2 * m)
  obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by
    rw [ncard_leviSphere_two_mul (P := P) (L := L) (m := m) (s := s) (t := t) z]
    exact Nat.mul_pos (pow_pos (by omega) m) (pow_pos (by omega) (m - 1)))
  rcases u with w | _
  · obtain ⟨l, -, hwl, -⟩ :=
      IsWeakGeneralizedPolygon.two_le_linesThrough (P := P) (L := L) (n := 2 * m) w
    obtain ⟨v, ⟨_, hvd, _⟩, _⟩ := existsUnique_point_edist_even_of_line (P := P) (L := L)
      (m := m) (d := m) (by omega) le_rfl (mem_leviSphere_iff.mp
        (inr_mem_leviSphere_two_mul_sub_one_of_inl_mem_leviSphere_two_mul (m := m) hu hwl))
    have hvz : (leviGraph P L).edist (Sum.inl v) (Sum.inl z) = (2 * (m - 1) : ℕ) := by
      rw [(leviGraph P L).edist_comm]; simpa [show 2 * m - 2 = 2 * (m - 1) by omega] using hvd
    have hwz : z ∉ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl w) := by
      rw [mem_pointBall_iff, not_and]; intro _ hle
      rw [(leviGraph P L).edist_comm, mem_leviSphere_iff.mp hu,
        show (2 * (m : ℤ) - 2).toNat = 2 * m - 2 by omega] at hle
      have := Nat.cast_le.mp hle; omega
    let f : P → F := weightedPointVec F P L m s v - weightedPointVec F P L m s w
    have hf_dual : f ∈ Submodule.euclideanDual (polygonCode F P L) := by
      rw [mem_euclideanDual_polygonCode_iff]; intro l'
      change lineIndicator F P l' ⬝ᵥ
        (weightedPointVec F P L m s v - weightedPointVec F P L m s w) = 0
      rw [dotProduct_sub, dotProduct_comm _ (weightedPointVec F P L m s v),
        dotProduct_comm _ (weightedPointVec F P L m s w),
        weightedPointVec_dotProduct_lineIndicator_bs (t := t) v l',
        weightedPointVec_dotProduct_lineIndicator_bs (t := t) w l', sub_self]
    have hfz : f z = 1 := by
      change weightedPointVec F P L m s v z - weightedPointVec F P L m s w z = 1
      have hv_val := weightedPointVec_apply_of_edist_eq_two_mul
        (F := F) (P := P) (L := L) (m := m) (s := s) (k := m - 1) (by omega) hvz
      rw [show m - 1 - (m - 1) = 0 by omega, altGeomSum_zero] at hv_val
      rw [hv_val, weightedPointVec_apply_of_notMem_pointBall hwz, sub_zero]
    intro hbot; rw [hbot, Submodule.mem_bot] at hf_dual
    have := congrFun hf_dual z; rw [hfz, Pi.zero_apply] at this; exact one_ne_zero this
  · exact False.elim (Nat.not_odd_iff_even.mpr ⟨m, two_mul m⟩ (odd_of_inr_mem_leviSphere hu))

private lemma subpolygon_all_linesThrough {P L : Type*} [Membership P L] {m s t : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (P' : Set P) (L' : Set L) [HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t]
    {a : P} (ha : a ∈ P') {l : L} (hal : a ∈ l) : l ∈ L' := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines (P := P) (L := L) m s t
  let ℓ' : Set L := {l : L | l ∈ L' ∧ a ∈ l}
  have hequiv : {l : SubgeometryLine P P' L' | (⟨a, ha⟩ : ↥P') ∈ l} ≃ ↥ℓ' :=
    ⟨fun l ↦ ⟨l.1.1, l.1.2, l.2⟩, fun l ↦ ⟨⟨l.1, l.2.1⟩, l.2.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hcard_ℓ' : ℓ'.ncard = t + 1 := by
    have hcnt := HasPolygonOrder.ncard_linesThrough (P := ↥P') (L := SubgeometryLine P P' L')
      (s := 1) (t := t) ⟨a, ha⟩
    rw [← Nat.card_coe_set_eq] at hcnt ⊢; rwa [← Nat.card_congr hequiv]
  have hset : ℓ' = {l : L | a ∈ l} := Set.eq_of_subset_of_ncard_le (fun _ h ↦ h.2)
    (by rw [hcard_ℓ', HasPolygonOrder.ncard_linesThrough (s := s) (t := t) a])
    (HasPolygonOrder.finite_linesThrough_set (s := s) (t := t) a)
  exact ((Set.ext_iff.mp hset l).mpr hal).1

private lemma dotProduct_lineIndicator_pair {F P L : Type*} [Field F] [Membership P L] [Fintype P]
    {u : P → F} {l : L} {a b : P} (hne : a ≠ b) (ha : a ∈ l) (hb : b ∈ l)
    (hsupp : {x : P | x ∈ l} ∩ Function.support u ⊆ {a, b}) :
    lineIndicator F P l ⬝ᵥ u = u a + u b := by
  classical
  rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero (fun x hx ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      by_cases hxl : x ∈ l
      · by_cases hxu : x ∈ Function.support u
        · rcases hsupp ⟨hxl, hxu⟩ with rfl | rfl
          · exact (hx.2.1 rfl).elim
          · exact (hx.1 rfl).elim
        · rw [Function.notMem_support.mp hxu, mul_zero]
      · rw [lineIndicator_apply_of_notMem hxl, zero_mul]),
    add_zero, lineIndicator_apply_of_mem ha, one_mul, lineIndicator_apply_of_mem hb, one_mul]

/-- **Subpolygon Bipartition Dual Codeword**: in any finite thick generalised `(2 * m)`-gon, a
nonempty `(1, t)`-subpolygon `(P', L')` admits a dual codeword `u ∈ (polygonCode F P L)ᗮ` with
support `P'` of cardinality `2 * ∑ j ∈ Finset.range m, t ^ j`. -/
lemma setIndicator_sub_bipartition_dual_mem {F P L : Type*} [Field F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (P' : Set P) (L' : Set L) [IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m)]
    [HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t] (hP'_ne : P'.Nonempty) :
    ∃ u : P → F, u ∈ Submodule.euclideanDual (polygonCode F P L) ∧
      Function.support u = P' ∧ P'.ncard = 2 * ∑ j ∈ Finset.range m, t ^ j := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines (P := P) (L := L) m s t
  obtain ⟨p₀_amb, hp₀_mem⟩ := hP'_ne
  let p₀ : ↥P' := ⟨p₀_amb, hp₀_mem⟩
  let u : P → F := fun x ↦ if hx : x ∈ P' then
    if ((leviGraph ↥P' (SubgeometryLine P P' L')).dist (Sum.inl p₀)
        (Sum.inl ⟨x, hx⟩) / 2) % 2 = 0 then (1 : F) else -1 else 0
  have hu_mem : ∀ x : ↥P', u x.1 = if ((leviGraph ↥P' (SubgeometryLine P P' L')).dist
      (Sum.inl p₀) (Sum.inl x) / 2) % 2 = 0 then (1 : F) else -1 :=
    fun x ↦ by simp only [u, x.2, ↓reduceDIte]
  have hu_notMem : ∀ {x : P}, x ∉ P' → u x = 0 := fun {x} hx ↦ by simp only [u, hx, ↓reduceDIte]
  have hu_sup : Function.support u = P' :=
    Set.ext fun x ↦ ⟨fun hne ↦ by by_contra hx; exact Function.mem_support.mp hne (hu_notMem hx),
      fun hx ↦ by rw [Function.mem_support, hu_mem ⟨x, hx⟩]; split_ifs <;> simp⟩
  have hu_dual : u ∈ Submodule.euclideanDual (polygonCode F P L) := by
    rw [mem_euclideanDual_polygonCode_iff]; intro l
    by_cases hmeet : ∃ a : P, a ∈ P' ∧ a ∈ l
    · obtain ⟨a, haP', hal⟩ := hmeet
      let l' : SubgeometryLine P P' L' :=
        ⟨l, subpolygon_all_linesThrough (m := m) (s := s) (t := t) P' L' haP' hal⟩
      obtain ⟨b₁, b₂, hbne, hset⟩ := Set.ncard_eq_two.mp (by
        simpa using HasPolygonOrder.ncard_pointsOn (P := ↥P') (L := SubgeometryLine P P' L')
          (s := 1) (t := t) l')
      have hmem_l' : ∀ x : ↥P', x ∈ l' ↔ x ∈ ({b₁, b₂} : Set ↥P') := fun x ↦ Set.ext_iff.mp hset x
      have hb1_mem : b₁ ∈ l' := (hmem_l' b₁).mpr (Set.mem_insert _ _)
      have hb2_mem : b₂ ∈ l' := (hmem_l' b₂).mpr (Set.mem_insert_of_mem b₁ rfl)
      rw [dotProduct_lineIndicator_pair (fun h ↦ hbne (Subtype.ext h)) hb1_mem hb2_mem
        fun x ⟨hxl, hxu⟩ ↦ ((hmem_l' ⟨x, hu_sup ▸ hxu⟩).mp hxl).elim
          (fun h ↦ Or.inl (congrArg Subtype.val h)) (fun h ↦ Or.inr (congrArg Subtype.val h))]
      obtain ⟨d, hd1, hdm, hed⟩ :=
        exists_edist_point_line_odd (P := ↥P') (L := SubgeometryLine P P' L') (m := m) p₀ l'
      obtain ⟨w, ⟨hwl', hwd, hw_other⟩, -⟩ :=
        existsUnique_point_edist_even_of_line
          (P := ↥P') (L := SubgeometryLine P P' L') hd1 hdm hed
      have hconn' := IsWeakGeneralizedPolygon.connected_leviGraph
        (P := ↥P') (L := SubgeometryLine P P' L') (n := 2 * m)
      have hdist_diff : ∀ w' : ↥P', w' ∈ l' → w' ≠ w →
          ((leviGraph ↥P' (SubgeometryLine P P' L')).dist (Sum.inl p₀) (Sum.inl w') / 2) % 2 ≠
          ((leviGraph ↥P' (SubgeometryLine P P' L')).dist (Sum.inl p₀) (Sum.inl w) / 2) % 2 := by
        intro w' hw'l hne
        rw [Nat.cast_injective (((hconn' _ _).coe_dist_eq_edist).trans hwd),
          Nat.cast_injective (((hconn' _ _).coe_dist_eq_edist).trans (hw_other w' hw'l hne))]
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        rw [show 2 * (k + 1) - 2 = 2 * k by omega, Nat.mul_div_cancel_left _ (by omega),
          Nat.mul_div_cancel_left _ (by omega)]; omega
      have hdiff : ((leviGraph ↥P' (SubgeometryLine P P' L')).dist (Sum.inl p₀)
            (Sum.inl b₁) / 2) % 2 ≠
          ((leviGraph ↥P' (SubgeometryLine P P' L')).dist (Sum.inl p₀) (Sum.inl b₂) / 2) % 2 := by
        rcases (hmem_l' w).mp hwl' with rfl | rfl
        · exact (hdist_diff b₂ hb2_mem hbne.symm).symm
        · exact hdist_diff b₁ hb1_mem hbne
      have hm1 := Nat.mod_lt ((leviGraph ↥P' (SubgeometryLine P P' L')).dist (Sum.inl p₀)
        (Sum.inl b₁) / 2) (by omega : 0 < 2)
      have hm2 := Nat.mod_lt ((leviGraph ↥P' (SubgeometryLine P P' L')).dist (Sum.inl p₀)
        (Sum.inl b₂) / 2) (by omega : 0 < 2)
      rw [hu_mem b₁, hu_mem b₂]; split_ifs with h1 h2
      · exact False.elim (hdiff (by omega))
      · ring
      · ring
      · exact False.elim (hdiff (by omega))
    · push Not at hmeet; rw [dotProduct]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxl : x ∈ l
      · rw [hu_notMem (fun hx ↦ hmeet x hx hxl), mul_zero]
      · rw [lineIndicator_apply_of_notMem hxl, zero_mul]
  have hL' : Finite L' := Set.Finite.to_subtype (Set.toFinite L')
  have : Finite (SubgeometryLine P P' L') :=
    Finite.of_equiv ↥L' (subgeometryLineEquiv P P' L').symm
  have hcard_P' : P'.ncard = 2 * ∑ j ∈ Finset.range m, t ^ j := by
    have hcard_sub := natCard_points_of_weak_even (P := ↥P')
      (L := SubgeometryLine P P' L') (m := m) (s := 1) (t := t)
    simp only [one_add_one_eq_two, one_mul] at hcard_sub; rwa [← Nat.card_coe_set_eq]
  exact ⟨u, hu_dual, hu_sup, hcard_P'⟩

end DualHelpers

/-- **Bagchi–Sastry Dual Code Theorem (`\label{BS}`(i), `main.tex` lines 210–214)**:
Let `(P, L)` be a finite thick generalised `(2 * m)`-gon (`2 ≤ m`) of order `(s, t)` and `F` any
field. Then the Euclidean dual code `(polygonCode F P L)ᗮ` has minimum distance at least
`2 * ∑ j ∈ Finset.range m, t ^ j = 2 * (t ^ m - 1) / (t - 1)`. Moreover, if `(P, L)` is regular
(`IsRegularPolygon P L m t`), then equality holds. -/
theorem bagchiSastry_dual_minDist {F P L : Type*} [Field F] [DecidableEq F] [Membership P L]
    [Fintype P] {m s t : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    let dualC : Set (P → F) := (Submodule.euclideanDual (polygonCode F P L) : Set (P → F))
    2 * ∑ j ∈ Finset.range m, t ^ j ≤ dualC.hammingMinDist ∧
      2 * (t ^ m - 1) / (t - 1) ≤ dualC.hammingMinDist ∧
      (IsRegularPolygon P L m t →
        dualC.hammingMinDist = 2 * ∑ j ∈ Finset.range m, t ^ j ∧
        dualC.hammingMinDist = 2 * (t ^ m - 1) / (t - 1)) := by
  classical
  dsimp only
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines (P := P) (L := L) m s t
  have ht2 : 2 ≤ t := HasPolygonOrder.two_le_right (P := P) (L := L) (n := 2 * m) (s := s)
  have hs2 : 2 ≤ s := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (t := t)
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hdiv_eq : 2 * (t ^ m - 1) / (t - 1) = 2 * ∑ j ∈ Finset.range m, t ^ j :=
    two_mul_qSum_eq_div t m ht2
  have hlower : 2 * ∑ j ∈ Finset.range m, t ^ j ≤
      (Submodule.euclideanDual (polygonCode F P L) : Set (P → F)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm
      (E := (Submodule.euclideanDual (polygonCode F P L)).toAddSubgroup)
      (fun h ↦ euclideanDual_polygonCode_ne_bot (F := F) (P := P) (L := L) (m := m) (s := s)
        (t := t) (Submodule.ext fun x ↦ by simpa using SetLike.ext_iff.mp h x))).mpr
      fun f hf hf0 ↦ bagchiSastry_dual_lower (s := s) (t := t) hf hf0
  refine ⟨hlower, hdiv_eq ▸ hlower, fun hreg ↦ ?_⟩
  obtain ⟨x⟩ := IsGeneralizedPolygon.nonempty_points (P := P) (L := L) (n := 2 * m)
  obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by
    rw [ncard_leviSphere_two_mul (P := P) (L := L) (m := m) (s := s) (t := t) x]
    exact Nat.mul_pos (pow_pos (by omega) m) (pow_pos (by omega) (m - 1)))
  rcases v with y | _
  · obtain ⟨P', L', hxP', _, _, _⟩ :=
      (isRegularPolygon_def m t).mp hreg x y (isOpposite_iff.mpr (mem_leviSphere_iff.mp hv))
    obtain ⟨u, hu_dual, hu_sup, hcard_P'⟩ := setIndicator_sub_bipartition_dual_mem
      (F := F) (P := P) (L := L) (m := m) (s := s) (t := t) P' L' ⟨x, hxP'⟩
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have : x ∈ Function.support u := hu_sup.symm ▸ hxP'
      rw [hu0, Function.support_zero] at this; exact this
    have hle := Set.hammingMinDist_le_hammingNorm
      (Submodule.euclideanDual (polygonCode F P L)).zero_mem hu_dual hu_ne
    rw [← ncard_support_eq_hammingNorm, hu_sup, hcard_P'] at hle
    have heq := le_antisymm hle hlower; exact ⟨heq, heq.trans hdiv_eq.symm⟩
  · exact False.elim (Nat.not_odd_iff_even.mpr ⟨m, two_mul m⟩ (odd_of_inr_mem_leviSphere hv))

end Papers.arxiv_2511_07697
