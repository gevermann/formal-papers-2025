module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Heering,
"On the Erdős-Ko-Rado problem of flags with type {1, n-3} of finite sets",
arXiv:2506.20556 (v1), https://arxiv.org/abs/2506.20556v1.
Original paper copyright (c) 2025 Philipp Heering, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2506_20556.Defs

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm

/-!
# Kneser-Regime and Cyclic-Method Independence Bounds for 2-Flags

Exact independence numbers of 2-flag opposition graphs `twoFlagGraph V a b` and `setFlagGraph V
{a, b}` across the classical Kneser, half-sum, and cyclic-method regimes (Philipp Heering,
arXiv:2506.20556v1):

1. **Small-`b` Kneser regime (`2 * b ≤ Fintype.card V`)**: adjacency in `twoFlagGraph V a b`
   reduces to disjointness of upper sets, so the Erdős–Ko–Rado theorem and fiber counting yield
   `(twoFlagGraph V a b).indepNum = (Fintype.card V - 1).choose (b - 1) * b.choose a`.
2. **Half-sum matching regime (`a + b = Fintype.card V`, `1 ≤ a`)**: adjacency in
   `twoFlagGraph V a b` is given by the fixed-point-free complement involution
   `(A, B) ↦ (Bᶜ, Aᶜ)`, partitioning the vertex set into matched pairs and giving
   `2 * (twoFlagGraph V a b).indepNum = (Fintype.card V).choose b * b.choose a`.
3. **Metsch's cycle-method regime (`Fintype.card V < 2 * b` and `a + 3 * b ≤ 2 * Fintype.card V`)**:
   building a cyclic family of 2-flags whose complements of upper sets are contiguous cyclic arcs of
   length `n - b`, proving that disjoint complement arcs force flag opposition, and double counting
   incidences over `Equiv.Perm (Fin n)` via Katona's intersecting cyclic-arc bound establishes
   `(twoFlagGraph V a b).indepNum = (Fintype.card V - 1).choose b * b.choose a`.
4. **Small-`n` consequences**: immediate specializations for `Γ(n, 1, n - 3)` at `n = 5, 6, 7, 8`
   (`8, 30, 60, 105`) and for `Γ(5, 1, 3)` (`12`).

## Main declarations

- **Small-`b` regime**: `indepNum_twoFlagGraph_of_two_mul_le`,
  `indepNum_setFlagGraph_of_two_mul_le`.
- **Half-sum regime**: `two_mul_indepNum_twoFlagGraph_of_add_eq_card`,
  `indepNum_twoFlagGraph_of_add_eq_card`,
  `two_mul_indepNum_setFlagGraph_of_add_eq_card`,
  `indepNum_setFlagGraph_of_add_eq_card`.
- **Metsch's cycle-method theorem**:
  `indepNum_twoFlagGraph_of_lt_two_mul_of_add_three_mul_le`,
  `indepNum_setFlagGraph_of_lt_two_mul_of_add_three_mul_le`.
- **Small-`n` evaluations**:
  `indepNum_twoFlagGraph_five_one_two`,
  `indepNum_twoFlagGraph_fin_five_one_two`,
  `indepNum_twoFlagGraph_six_one_three`,
  `indepNum_twoFlagGraph_fin_six_one_three`,
  `indepNum_twoFlagGraph_seven_one_four`,
  `indepNum_twoFlagGraph_fin_seven_one_four`,
  `indepNum_twoFlagGraph_eight_one_five`,
  `indepNum_twoFlagGraph_fin_eight_one_five`,
  `indepNum_twoFlagGraph_five_one_three`,
  `indepNum_twoFlagGraph_fin_five_one_three`.

## Source correspondence

Corresponds to `EKR_flags_1,n-3_Heering.tex` (arXiv:2506.20556v1):
- Section 1, line 137 (`a, b ≤ n / 2` and `a + b = n` regimes):
  `indepNum_twoFlagGraph_of_two_mul_le`,
  `indepNum_setFlagGraph_of_two_mul_le`,
  `two_mul_indepNum_twoFlagGraph_of_add_eq_card`,
  `indepNum_twoFlagGraph_of_add_eq_card`,
  `two_mul_indepNum_setFlagGraph_of_add_eq_card`,
  `indepNum_setFlagGraph_of_add_eq_card`.
- Section 1, lines 139–141 (Metsch's cycle-method theorem for `n < 2b` and `a + 3b ≤ 2n`, plus the
  `n = 5` base case of `\label{T: metsch 1,n-2}`):
  `indepNum_twoFlagGraph_of_lt_two_mul_of_add_three_mul_le`,
  `indepNum_setFlagGraph_of_lt_two_mul_of_add_three_mul_le`,
  `indepNum_twoFlagGraph_five_one_three`,
  `indepNum_twoFlagGraph_fin_five_one_three`.
- Section 4, Table 2 `\label{independence number}` (lines 429–456, cases `n = 5, 6, 7, 8`):
  `indepNum_twoFlagGraph_five_one_two`,
  `indepNum_twoFlagGraph_fin_five_one_two`,
  `indepNum_twoFlagGraph_six_one_three`,
  `indepNum_twoFlagGraph_fin_six_one_three`,
  `indepNum_twoFlagGraph_seven_one_four`,
  `indepNum_twoFlagGraph_fin_seven_one_four`,
  `indepNum_twoFlagGraph_eight_one_five`,
  `indepNum_twoFlagGraph_fin_eight_one_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20556

open Finset Function SimpleGraph

open Finset Function PaperLib.Finset
open scoped Nat

/-! ### 1. Small-`b` Kneser Regime (`2 * b ≤ Fintype.card V`) -/

section SmallUpperRegime

variable {V : Type*} [Fintype V] {a b : ℕ}

private lemma twoFlagGraph_adj_iff_disjoint_upper_of_two_mul_le (hb1 : 1 ≤ b)
    (h2b : 2 * b ≤ Fintype.card V) (f₁ f₂ : TwoFlag V a b) :
    (twoFlagGraph V a b).Adj f₁ f₂ ↔ Disjoint f₁.upper f₂.upper := by
  rw [twoFlagGraph_adj, TwoFlag.opposite_def]
  constructor
  · intro ⟨_, _, _, _, huu⟩
    exact (areOppositeSets_iff_disjoint_of_card_eq_of_two_mul_le
      (f₁.card_upper.trans f₂.card_upper.symm) (by rw [f₁.card_upper]; exact h2b)).mp huu
  · intro hdisj
    have hne : f₁ ≠ f₂ := fun heq ↦ by
      subst heq; have hcard := f₁.card_upper
      rw [Disjoint.eq_bot_of_self hdisj] at hcard; simp at hcard; omega
    exact ⟨hne,
      (areOppositeSets_def V _ _).mpr
        (Or.inl (hdisj.mono f₁.lower_subset_upper f₂.lower_subset_upper)),
      (areOppositeSets_def V _ _).mpr (Or.inl (hdisj.mono_left f₁.lower_subset_upper)),
      (areOppositeSets_def V _ _).mpr (Or.inl (hdisj.mono_right f₂.lower_subset_upper)),
      (areOppositeSets_def V _ _).mpr (Or.inl hdisj)⟩

/-- In the small-`b` Kneser regime `1 ≤ b` and `2 * b ≤ Fintype.card V`, the independence number of
`twoFlagGraph V a b` equals `(Fintype.card V - 1).choose (b - 1) * b.choose a`. -/
theorem indepNum_twoFlagGraph_of_two_mul_le (hb1 : 1 ≤ b) (h2b : 2 * b ≤ Fintype.card V) :
    (twoFlagGraph V a b).indepNum = (Fintype.card V - 1).choose (b - 1) * b.choose a := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ⟩ := (twoFlagGraph V a b).exists_isNIndepSet_indepNum
    let ℬ : Finset (Finset V) := ℱ.image TwoFlag.upper
    have hsz : (ℬ : Set (Finset V)).Sized b := by
      intro B hB
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB
      exact f.card_upper
    have hint : (ℬ : Set (Finset V)).Intersecting := by
      intro B₁ hB₁ B₂ hB₂ hdisj
      obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hB₂
      have hadj : (twoFlagGraph V a b).Adj f₁ f₂ :=
        (twoFlagGraph_adj_iff_disjoint_upper_of_two_mul_le hb1 h2b f₁ f₂).mpr hdisj
      exact hℱ.isIndepSet hf₁ hf₂ hadj.ne hadj
    have hcardℬ : #ℬ ≤ (Fintype.card V - 1).choose (b - 1) :=
      card_le_choose_pred_of_sized_intersecting hb1 h2b hsz hint
    rw [← hℱ.card_eq, ← TwoFlag.sum_upperWeight_image_eq_card ℱ]
    calc ∑ B ∈ ℬ, TwoFlag.upperWeight ℱ B
        ≤ ∑ _B ∈ ℬ, b.choose a :=
          Finset.sum_le_sum fun B _ ↦ TwoFlag.upperWeight_le_choose ℱ B
      _ = #ℬ * b.choose a := by simp
      _ ≤ (Fintype.card V - 1).choose (b - 1) * b.choose a :=
          Nat.mul_le_mul_right _ hcardℬ
  · obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    let ℱ₀ : Finset (TwoFlag V a b) := Finset.univ.filter fun f ↦ x₀ ∈ f.upper
    have hind : (twoFlagGraph V a b).IsIndepSet (ℱ₀ : Set (TwoFlag V a b)) := by
      intro f₁ hf₁ f₂ hf₂ _ hadj
      have hdisj := (twoFlagGraph_adj_iff_disjoint_upper_of_two_mul_le hb1 h2b f₁ f₂).mp hadj
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mp hf₁).2 (Finset.mem_filter.mp hf₂).2
    have hbi : ℱ₀ = (starFamily x₀ b).biUnion
        (fun B ↦ Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B) := by
      ext f
      simp only [ℱ₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        mem_starFamily]
      exact ⟨fun hx ↦ ⟨f.upper, ⟨f.card_upper, hx⟩, rfl⟩,
        by rintro ⟨B, ⟨_, hx⟩, rfl⟩; exact hx⟩
    have hpw : Set.PairwiseDisjoint (starFamily x₀ b : Set (Finset V))
        (fun B ↦ Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B) := by
      intro B₁ _ B₂ _ hne
      refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
      exact (Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2
    have hcard₀ : #ℱ₀ = (Fintype.card V - 1).choose (b - 1) * b.choose a := by
      rw [hbi, Finset.card_biUnion hpw]
      have hfib : ∀ B ∈ starFamily x₀ b,
          #(Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B) = b.choose a := by
        intro B hB
        rw [← TwoFlag.upperWeight_def]
        exact TwoFlag.upperWeight_univ (mem_starFamily.mp hB).1
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, card_starFamily x₀ hb1, smul_eq_mul]
    exact hcard₀ ▸ hind.card_le_indepNum

/-- When `a < b` and `2 * b ≤ Fintype.card V`, the independence number of `setFlagGraph V {a, b}`
equals `(Fintype.card V - 1).choose (b - 1) * b.choose a`. -/
theorem indepNum_setFlagGraph_of_two_mul_le (hab : a < b) (h2b : 2 * b ≤ Fintype.card V) :
    (setFlagGraph V {a, b}).indepNum = (Fintype.card V - 1).choose (b - 1) * b.choose a := by
  rw [indepNum_setFlagGraph_pair hab, indepNum_twoFlagGraph_of_two_mul_le (by omega) h2b]

end SmallUpperRegime

/-! ### 2. Half-Sum Perfect-Matching Regime (`a + b = Fintype.card V`) -/

section HalfSumRegime

private lemma eq_compl_of_areOppositeSets_of_card_add_eq {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Finset V} (hcard : X.card + Y.card = Fintype.card V) (hopp : AreOppositeSets V X Y) :
    Y = Xᶜ := by
  have hdisj : Disjoint X Y :=
    (areOppositeSets_iff_disjoint_of_card_add_le hcard.le).mp hopp
  refine Finset.eq_of_subset_of_card_le (Finset.subset_compl_iff_disjoint_left.mpr hdisj) ?_
  rw [Finset.card_compl]
  omega

private def halfSumInvolution {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (hsum : a + b = Fintype.card V) : TwoFlag V a b ≃ TwoFlag V a b where
  toFun f :=
    { lower := f.upperᶜ
      upper := f.lowerᶜ
      card_lower := by rw [Finset.card_compl, f.card_upper]; omega
      card_upper := by rw [Finset.card_compl, f.card_lower]; omega
      lower_subset_upper := Finset.compl_subset_compl.mpr f.lower_subset_upper }
  invFun f :=
    { lower := f.upperᶜ
      upper := f.lowerᶜ
      card_lower := by rw [Finset.card_compl, f.card_upper]; omega
      card_upper := by rw [Finset.card_compl, f.card_lower]; omega
      lower_subset_upper := Finset.compl_subset_compl.mpr f.lower_subset_upper }
  left_inv f := by ext x <;> simp
  right_inv f := by ext x <;> simp

private lemma halfSumInvolution_involutive {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (hsum : a + b = Fintype.card V) (f : TwoFlag V a b) :
    halfSumInvolution hsum (halfSumInvolution hsum f) = f :=
  (halfSumInvolution hsum).left_inv f

private lemma halfSumInvolution_ne_self {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (ha : 1 ≤ a) (hsum : a + b = Fintype.card V) (f : TwoFlag V a b) :
    halfSumInvolution hsum f ≠ f := by
  intro heq
  have hlow : f.upperᶜ = f.lower := congrArg TwoFlag.lower heq
  have hempty : f.lower = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hxc : x ∈ f.upperᶜ := hlow ▸ hx
    exact Finset.mem_compl.mp hxc (f.lower_subset_upper hx)
  have hcard := f.card_lower
  rw [hempty, Finset.card_empty] at hcard
  omega

private lemma twoFlagGraph_adj_iff_eq_halfSumInvolution {V : Type*} [Fintype V] [DecidableEq V]
    {a b : ℕ} (ha : 1 ≤ a) (hsum : a + b = Fintype.card V) (f₁ f₂ : TwoFlag V a b) :
    (twoFlagGraph V a b).Adj f₁ f₂ ↔ f₂ = halfSumInvolution hsum f₁ := by
  rw [twoFlagGraph_adj, TwoFlag.opposite_def]
  constructor
  · intro ⟨_, _, hlu, hul, _⟩
    have hup : f₂.upper = f₁.lowerᶜ :=
      eq_compl_of_areOppositeSets_of_card_add_eq
        (by rw [f₁.card_lower, f₂.card_upper]; exact hsum) hlu
    have hlo : f₂.lower = f₁.upperᶜ :=
      eq_compl_of_areOppositeSets_of_card_add_eq
        (by rw [f₁.card_upper, f₂.card_lower]; omega) hul
    exact TwoFlag.ext hlo hup
  · rintro rfl
    refine ⟨(halfSumInvolution_ne_self ha hsum f₁).symm, ?_, ?_, ?_, ?_⟩
    · exact (areOppositeSets_iff_disjoint_or_union_eq_univ _ _).mpr
        (Or.inl (Finset.disjoint_left.mpr fun x hx hxc ↦
          Finset.mem_compl.mp hxc (f₁.lower_subset_upper hx)))
    · exact (areOppositeSets_iff_disjoint_or_union_eq_univ _ _).mpr
        (Or.inl disjoint_compl_right)
    · exact (areOppositeSets_iff_disjoint_or_union_eq_univ _ _).mpr
        (Or.inl disjoint_compl_right)
    · refine (areOppositeSets_iff_disjoint_or_union_eq_univ _ _).mpr (Or.inr ?_)
      change f₁.upper ∪ f₁.lowerᶜ = Finset.univ
      ext x
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
      exact (Classical.em (x ∈ f₁.lower)).imp (fun hx ↦ f₁.lower_subset_upper hx) id

private lemma two_mul_indepNum_eq_card_of_adj_iff_involution {W : Type*} [Fintype W]
    (G : SimpleGraph W) (τ : W ≃ W) (hinv : ∀ x, τ (τ x) = x)
    (hne : ∀ x, τ x ≠ x) (hadj : ∀ x y, G.Adj x y ↔ y = τ x) :
    2 * G.indepNum = Fintype.card W := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hdisj : Disjoint I (I.map τ.toEmbedding) := by
      refine Finset.disjoint_left.mpr fun y hyI hymap ↦ ?_
      obtain ⟨x, hxI, rfl⟩ := Finset.mem_map.mp hymap
      exact hI.isIndepSet hxI hyI (hne x).symm ((hadj x (τ x)).mpr rfl)
    have hcard : #(I ∪ I.map τ.toEmbedding) = 2 * G.indepNum := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hI.card_eq, two_mul]
    exact hcard ▸ (I ∪ I.map τ.toEmbedding).card_le_univ
  · let idx : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let I₀ : Finset W := Finset.univ.filter fun x ↦ idx x < idx (τ x)
    let I₁ : Finset W := Finset.univ.filter fun x ↦ idx (τ x) < idx x
    have hind₀ : G.IsIndepSet (I₀ : Set W) := by
      intro x hx y hy _ hxy
      have hyx : y = τ x := (hadj x y).mp hxy
      subst hyx
      have h1 : idx x < idx (τ x) := (Finset.mem_filter.mp hx).2
      have h2 : idx (τ x) < idx (τ (τ x)) := (Finset.mem_filter.mp hy).2
      rw [hinv x] at h2
      exact lt_asymm h1 h2
    have hmap : I₀.map τ.toEmbedding = I₁ := by
      ext y
      simp only [I₀, I₁, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [hinv x],
        fun hy ↦ ⟨τ y, by rwa [hinv y], hinv y⟩⟩
    have hdisj : Disjoint I₀ I₁ :=
      Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦
        lt_asymm (Finset.mem_filter.mp hx₀).2 (Finset.mem_filter.mp hx₁).2
    have hunion : I₀ ∪ I₁ = Finset.univ := by
      ext x
      simp only [I₀, I₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne (idx.injective.ne (hne x)).symm
    have hcard_univ : Fintype.card W = 2 * #I₀ := by
      calc Fintype.card W = #(Finset.univ : Finset W) := Finset.card_univ.symm
        _ = #(I₀ ∪ I₁) := by rw [hunion]
        _ = #I₀ + #I₁ := Finset.card_union_of_disjoint hdisj
        _ = 2 * #I₀ := by rw [← hmap, Finset.card_map, two_mul]
    rw [hcard_univ]
    exact Nat.mul_le_mul_left 2 hind₀.card_le_indepNum

variable {V : Type*} [Fintype V] {a b : ℕ}

/-- In the half-sum regime `1 ≤ a` and `a + b = Fintype.card V`, twice the independence number of
`twoFlagGraph V a b` equals `(Fintype.card V).choose b * b.choose a`. -/
theorem two_mul_indepNum_twoFlagGraph_of_add_eq_card (ha : 1 ≤ a)
    (hsum : a + b = Fintype.card V) :
    2 * (twoFlagGraph V a b).indepNum = (Fintype.card V).choose b * b.choose a := by
  classical
  rw [two_mul_indepNum_eq_card_of_adj_iff_involution (twoFlagGraph V a b)
    (halfSumInvolution hsum) (halfSumInvolution_involutive hsum)
    (halfSumInvolution_ne_self ha hsum)
    (twoFlagGraph_adj_iff_eq_halfSumInvolution ha hsum), TwoFlag.card_eq]

/-- In the half-sum regime `1 ≤ a` and `a + b = Fintype.card V`, the independence number of
`twoFlagGraph V a b` equals `(Fintype.card V).choose b * b.choose a / 2`. -/
theorem indepNum_twoFlagGraph_of_add_eq_card (ha : 1 ≤ a) (hsum : a + b = Fintype.card V) :
    (twoFlagGraph V a b).indepNum = (Fintype.card V).choose b * b.choose a / 2 := by
  rw [← two_mul_indepNum_twoFlagGraph_of_add_eq_card ha hsum, Nat.mul_div_right _ (by omega)]

/-- When `1 ≤ a`, `a < b`, and `a + b = Fintype.card V`, twice the independence number of
`setFlagGraph V {a, b}` equals `(Fintype.card V).choose b * b.choose a`. -/
theorem two_mul_indepNum_setFlagGraph_of_add_eq_card (ha : 1 ≤ a) (hab : a < b)
    (hsum : a + b = Fintype.card V) :
    2 * (setFlagGraph V {a, b}).indepNum = (Fintype.card V).choose b * b.choose a := by
  rw [indepNum_setFlagGraph_pair hab, two_mul_indepNum_twoFlagGraph_of_add_eq_card ha hsum]

/-- When `1 ≤ a`, `a < b`, and `a + b = Fintype.card V`, the independence number of
`setFlagGraph V {a, b}` equals `(Fintype.card V).choose b * b.choose a / 2`. -/
theorem indepNum_setFlagGraph_of_add_eq_card (ha : 1 ≤ a) (hab : a < b)
    (hsum : a + b = Fintype.card V) :
    (setFlagGraph V {a, b}).indepNum = (Fintype.card V).choose b * b.choose a / 2 := by
  rw [indepNum_setFlagGraph_pair hab, indepNum_twoFlagGraph_of_add_eq_card ha hsum]

end HalfSumRegime

/-! ### 3. Metsch's Cycle-Method Theorem (`Fintype.card V < 2 * b` and `a + 3 * b ≤ 2 * n`) -/

section CycleMethod

private lemma finCyclicArc_injective {n r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ n) :
    Function.Injective (finCyclicArc n r) := by
  intro i j hij
  have hn : 0 < n := by omega
  let z₀ : Fin n := ⟨0, hn⟩
  let d : Fin n := (finCyclicShift i).symm j
  have hmap_i : (finCyclicArc n r z₀).map (finCyclicShift i).toEmbedding =
      finCyclicArc n r i := by
    rw [map_finCyclicShift_finCyclicArc, finCyclicShift_apply_zero hn i]
  have hmap_j : (finCyclicArc n r d).map (finCyclicShift i).toEmbedding =
      finCyclicArc n r j := by
    rw [map_finCyclicShift_finCyclicArc, Equiv.apply_symm_apply]
  have hzd : finCyclicArc n r z₀ = finCyclicArc n r d :=
    Finset.map_injective (finCyclicShift i).toEmbedding (by rw [hmap_i, hmap_j, hij])
  have hd_mem : d ∈ finCyclicArc n r z₀ := by
    rw [hzd, mem_finCyclicArc]
    exact ⟨⟨0, by omega⟩, by simp [Nat.mod_eq_of_lt d.isLt]⟩
  rw [finCyclicArc_zero_left hn (by omega), Finset.mem_filter] at hd_mem
  have hd_lt : d.val < r := hd_mem.2
  have hlast_lt : d.val + (r - 1) < n := by omega
  have hlast_mem : (⟨d.val + (r - 1), hlast_lt⟩ : Fin n) ∈ finCyclicArc n r z₀ := by
    rw [hzd, mem_finCyclicArc]
    exact ⟨⟨r - 1, by omega⟩, Nat.mod_eq_of_lt hlast_lt⟩
  rw [finCyclicArc_zero_left hn (by omega), Finset.mem_filter] at hlast_mem
  have hd_zero : d = z₀ := Fin.ext (by dsimp only [z₀] at *; omega)
  calc i = finCyclicShift i z₀ := (finCyclicShift_apply_zero hn i).symm
    _ = finCyclicShift i d := by rw [hd_zero]
    _ = j := Equiv.apply_symm_apply _ j

private lemma disjoint_cycArc_lower_zero {n a b : ℕ} (hb : n < 2 * b) (hab : a + 3 * b ≤ 2 * n) :
    Disjoint (finCyclicArc n (n - b) ⟨0, by omega⟩)
      (finCyclicArc n a ⟨b, by omega⟩) := by
  rw [finCyclicArc_zero_left (by omega) (by omega), Finset.disjoint_left]
  intro x hxD hxA
  rw [Finset.mem_filter] at hxD
  obtain ⟨k, hk⟩ := mem_finCyclicArc.mp hxA
  have hlt : b + k.val < n := by omega
  rw [Nat.mod_eq_of_lt hlt] at hk
  omega

private def cycFlag {n a b : ℕ} (hb : n < 2 * b) (hab : a + 3 * b ≤ 2 * n) (i : Fin n) :
    TwoFlag (Fin n) a b where
  lower := finCyclicArc n a (finCyclicShift i ⟨b, by omega⟩)
  upper := (finCyclicArc n (n - b) i)ᶜ
  card_lower := card_finCyclicArc (by omega) _
  card_upper := by
    rw [Finset.card_compl, Fintype.card_fin, card_finCyclicArc (by omega)]
    omega
  lower_subset_upper := by
    rw [Finset.subset_compl_iff_disjoint_left]
    have hn : 0 < n := by omega
    have hD : finCyclicArc n (n - b) i =
        (finCyclicArc n (n - b) ⟨0, hn⟩).map (finCyclicShift i).toEmbedding := by
      rw [map_finCyclicShift_finCyclicArc, finCyclicShift_apply_zero hn i]
    have hA : finCyclicArc n a (finCyclicShift i ⟨b, by omega⟩) =
        (finCyclicArc n a ⟨b, by omega⟩).map (finCyclicShift i).toEmbedding := by
      rw [map_finCyclicShift_finCyclicArc]
    rw [hD, hA, Finset.disjoint_map]
    exact disjoint_cycArc_lower_zero hb hab

private lemma map_compl_perm {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    (s : Finset α) : sᶜ.map π.toEmbedding = (s.map π.toEmbedding)ᶜ := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_compl]
  exact ⟨fun ⟨x, hx, hxy⟩ hmem ↦ hx (by
      obtain ⟨x', hx', hx'y⟩ := hmem
      exact π.injective (hx'y.trans hxy.symm) ▸ hx'),
    fun hy ↦ ⟨π.symm y, fun hx ↦ hy ⟨π.symm y, hx, π.apply_symm_apply y⟩, π.apply_symm_apply y⟩⟩

private lemma mapEquiv_finCyclicShift_cycFlag {n a b : ℕ} (hb : n < 2 * b)
    (hab : a + 3 * b ≤ 2 * n) (c j : Fin n) :
    TwoFlag.mapEquiv (finCyclicShift c) a b (cycFlag hb hab j) =
      cycFlag hb hab (finCyclicShift c j) := by
  apply TwoFlag.ext
  · simp only [TwoFlag.mapEquiv_apply_lower, cycFlag, map_finCyclicShift_finCyclicArc]
    have htrans : finCyclicShift c (finCyclicShift j ⟨b, by omega⟩) =
        finCyclicShift (finCyclicShift c j) ⟨b, by omega⟩ := by
      rw [← Equiv.trans_apply, finCyclicShift_trans]
    rw [htrans]
  · simp only [TwoFlag.mapEquiv_apply_upper, cycFlag, map_compl_perm,
      map_finCyclicShift_finCyclicArc]

private lemma bounds_of_disjoint_finCyclicArc_zero {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r)
    (hrn : r ≤ n) {d : Fin n}
    (hdisj : Disjoint (finCyclicArc n r ⟨0, hn⟩) (finCyclicArc n r d)) :
    r ≤ d.val ∧ d.val + r ≤ n := by
  rw [finCyclicArc_zero_left hn hrn] at hdisj
  constructor
  · by_contra hlt
    have hd₀ : d ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < r) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdd : d ∈ finCyclicArc n r d :=
      mem_finCyclicArc.mpr ⟨⟨0, by omega⟩, by simp [Nat.mod_eq_of_lt d.isLt]⟩
    exact Finset.disjoint_left.mp hdisj hd₀ hdd
  · by_contra hgt
    have hz₀ : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < r) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hzd : (⟨0, hn⟩ : Fin n) ∈ finCyclicArc n r d := by
      rw [mem_finCyclicArc]
      refine ⟨⟨n - d.val, by omega⟩, ?_⟩
      dsimp only
      rw [show d.val + (n - d.val) = n by omega, Nat.mod_self]
    exact Finset.disjoint_left.mp hdisj hz₀ hzd

private lemma twoFlagGraph_adj_cycFlag_zero_of_disjoint {n a b : ℕ} (hb : n < 2 * b)
    (hab : a + 3 * b ≤ 2 * n) {d : Fin n}
    (hdisj : Disjoint (finCyclicArc n (n - b) ⟨0, by omega⟩)
      (finCyclicArc n (n - b) d)) :
    (twoFlagGraph (Fin n) a b).Adj (cycFlag hb hab ⟨0, by omega⟩) (cycFlag hb hab d) := by
  have hn : 0 < n := by omega
  have habn : a + b < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hbcard : Fintype.card (Fin n) < 2 * b := by rw [Fintype.card_fin]; exact hb
  obtain ⟨hrd, hdr⟩ := bounds_of_disjoint_finCyclicArc_zero hn (by omega) (by omega) hdisj
  rw [twoFlagGraph_adj_iff_of_standing habn hbcard]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [cycFlag]
    rw [← Finset.compl_inter, Finset.compl_eq_univ_iff, Finset.disjoint_iff_inter_eq_empty.mp hdisj]
  · dsimp only [cycFlag]
    refine Finset.disjoint_left.mpr fun x hx hxc ↦ Finset.mem_compl.mp hxc ?_
    obtain ⟨k, hk⟩ := mem_finCyclicArc.mp hx
    simp only [val_finCyclicShift_apply, zero_add, Nat.mod_eq_of_lt (by omega : b < n)]
      at hk
    rw [Nat.mod_eq_of_lt (by omega : b + k.val < n)] at hk
    rw [mem_finCyclicArc]
    refine ⟨⟨b + k.val - d.val, by omega⟩, ?_⟩
    dsimp only
    rw [show d.val + (b + k.val - d.val) = b + k.val by omega,
      Nat.mod_eq_of_lt (by omega : b + k.val < n), hk]
  · dsimp only [cycFlag]
    refine Finset.disjoint_left.mpr fun x hx hxc ↦ Finset.mem_compl.mp hxc ?_
    rw [finCyclicArc_zero_left hn (by omega : n - b ≤ n), Finset.mem_filter]
    obtain ⟨k, hk⟩ := mem_finCyclicArc.mp hx
    have hshift : (finCyclicShift d ⟨b, by omega⟩).val = d.val + b - n := by
      simp only [val_finCyclicShift_apply]
      conv_lhs => rw [show d.val + b = (d.val + b - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hshift, Nat.mod_eq_of_lt (by omega : d.val + b - n + k.val < n)] at hk
    exact ⟨Finset.mem_univ x, by omega⟩

private lemma twoFlagGraph_adj_cycFlag_of_disjoint {n a b : ℕ} (hb : n < 2 * b)
    (hab : a + 3 * b ≤ 2 * n) {i j : Fin n}
    (hdisj : Disjoint (finCyclicArc n (n - b) i) (finCyclicArc n (n - b) j)) :
    (twoFlagGraph (Fin n) a b).Adj (cycFlag hb hab i) (cycFlag hb hab j) := by
  have hn : 0 < n := by omega
  let z₀ : Fin n := ⟨0, hn⟩
  let d : Fin n := (finCyclicShift i).symm j
  have hDi : finCyclicArc n (n - b) i =
      (finCyclicArc n (n - b) z₀).map (finCyclicShift i).toEmbedding := by
    rw [map_finCyclicShift_finCyclicArc, finCyclicShift_apply_zero hn i]
  have hDj : finCyclicArc n (n - b) j =
      (finCyclicArc n (n - b) d).map (finCyclicShift i).toEmbedding := by
    rw [map_finCyclicShift_finCyclicArc, Equiv.apply_symm_apply]
  rw [hDi, hDj, Finset.disjoint_map] at hdisj
  have hadj₀ := twoFlagGraph_adj_cycFlag_zero_of_disjoint hb hab hdisj
  have hci : cycFlag hb hab i =
      twoFlagGraphIso (finCyclicShift i) a b (cycFlag hb hab z₀) := by
    rw [twoFlagGraphIso_apply, mapEquiv_finCyclicShift_cycFlag,
      finCyclicShift_apply_zero hn i]
  have hcj : cycFlag hb hab j =
      twoFlagGraphIso (finCyclicShift i) a b (cycFlag hb hab d) := by
    rw [twoFlagGraphIso_apply, mapEquiv_finCyclicShift_cycFlag, Equiv.apply_symm_apply]
  rw [hci, hcj]
  exact (twoFlagGraphIso (finCyclicShift i) a b).map_adj_iff.mpr hadj₀

private lemma card_filter_mapEquiv_cycFlag_le {n a b : ℕ} (hb : n < 2 * b)
    (hab : a + 3 * b ≤ 2 * n) (σ : Equiv.Perm (Fin n)) {ℱ : Finset (TwoFlag (Fin n) a b)}
    (hℱ : (twoFlagGraph (Fin n) a b).IsIndepSet (ℱ : Set (TwoFlag (Fin n) a b))) :
    #(Finset.univ.filter fun i : Fin n ↦
        TwoFlag.mapEquiv σ a b (cycFlag hb hab i) ∈ ℱ) ≤ n - b := by
  classical
  let 𝒞 : Set (Finset (Fin n)) :=
    {C | ∃ i : Fin n, C = finCyclicArc n (n - b) i ∧
      TwoFlag.mapEquiv σ a b (cycFlag hb hab i) ∈ ℱ}
  have hinj : Function.Injective (finCyclicArc n (n - b)) :=
    finCyclicArc_injective (by omega) (by omega)
  have h𝒞 : 𝒞.Intersecting := by
    rintro _ ⟨i, rfl, hi⟩ _ ⟨j, rfl, hj⟩ hdisj
    have hadj_cyc : (twoFlagGraph (Fin n) a b).Adj (cycFlag hb hab i) (cycFlag hb hab j) :=
      twoFlagGraph_adj_cycFlag_of_disjoint hb hab hdisj
    have hadj_σ : (twoFlagGraph (Fin n) a b).Adj
        (TwoFlag.mapEquiv σ a b (cycFlag hb hab i))
        (TwoFlag.mapEquiv σ a b (cycFlag hb hab j)) := by
      rw [← twoFlagGraphIso_apply, ← twoFlagGraphIso_apply]
      exact (twoFlagGraphIso σ a b).map_adj_iff.mpr hadj_cyc
    exact hℱ hi hj hadj_σ.ne hadj_σ
  have hfilt : (Finset.univ.filter fun i : Fin n ↦
        TwoFlag.mapEquiv σ a b (cycFlag hb hab i) ∈ ℱ) =
      Finset.univ.filter (fun i : Fin n ↦ finCyclicArc n (n - b) i ∈ 𝒞) := by
    ext i
    simp only [𝒞, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun hi ↦ ⟨i, rfl, hi⟩, fun ⟨j, hij, hj⟩ ↦ hinj hij ▸ hj⟩
  rw [hfilt]
  exact card_filter_finCyclicArc_le (by omega) h𝒞

private lemma mapEquiv_trans {V : Type*} (σ₁ σ₂ : Equiv.Perm V) (a b : ℕ) (g : TwoFlag V a b) :
    TwoFlag.mapEquiv (σ₁.trans σ₂) a b g =
      TwoFlag.mapEquiv σ₂ a b (TwoFlag.mapEquiv σ₁ a b g) := by
  ext x <;>
    simp only [TwoFlag.mapEquiv_apply_lower, TwoFlag.mapEquiv_apply_upper, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.trans_apply] <;>
    exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨σ₁ u, ⟨u, hu, rfl⟩, hux⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hux⟩ ↦ ⟨u, hu, hux⟩⟩

private lemma exists_perm_mapEquiv_eq {V : Type*} [Finite V] {a b : ℕ}
    (g₁ g₂ : TwoFlag V a b) :
    ∃ π : Equiv.Perm V, TwoFlag.mapEquiv π a b g₁ = g₂ := by
  classical
  have := Fintype.ofFinite V
  let U₁ := {x : V // x ∈ g₁.upper}
  let U₂ := {x : V // x ∈ g₂.upper}
  let p₁ : U₁ → Prop := fun u ↦ u.1 ∈ g₁.lower
  let p₂ : U₂ → Prop := fun u ↦ u.1 ∈ g₂.lower
  have hcard_U₁ : Fintype.card U₁ = b := by rw [Fintype.card_coe, g₁.card_upper]
  have hcard_U₂ : Fintype.card U₂ = b := by rw [Fintype.card_coe, g₂.card_upper]
  have heq_p₁ : {u : U₁ // p₁ u} ≃ {x : V // x ∈ g₁.lower} :=
    ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun x ↦ ⟨⟨x.1, g₁.lower_subset_upper x.2⟩, x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heq_p₂ : {u : U₂ // p₂ u} ≃ {x : V // x ∈ g₂.lower} :=
    ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun x ↦ ⟨⟨x.1, g₂.lower_subset_upper x.2⟩, x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard_p₁ : Fintype.card {u : U₁ // p₁ u} = a := by
    rw [Fintype.card_congr heq_p₁, Fintype.card_coe, g₁.card_lower]
  have hcard_p₂ : Fintype.card {u : U₂ // p₂ u} = a := by
    rw [Fintype.card_congr heq_p₂, Fintype.card_coe, g₂.card_lower]
  have hsum_U₁ := Fintype.card_congr (Equiv.sumCompl p₁)
  have hsum_U₂ := Fintype.card_congr (Equiv.sumCompl p₂)
  rw [Fintype.card_sum, hcard_p₁, hcard_U₁] at hsum_U₁
  rw [Fintype.card_sum, hcard_p₂, hcard_U₂] at hsum_U₂
  let e₁ : {u : U₁ // p₁ u} ≃ {u : U₂ // p₂ u} := Fintype.equivOfCardEq (by omega)
  let e₂ : {u : U₁ // ¬ p₁ u} ≃ {u : U₂ // ¬ p₂ u} := Fintype.equivOfCardEq (by omega)
  let eU : U₁ ≃ U₂ :=
    (Equiv.sumCompl p₁).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl p₂))
  have heU_low : ∀ u : U₁, (eU u).1 ∈ g₂.lower ↔ u.1 ∈ g₁.lower := by
    intro u
    by_cases hu : p₁ u
    · have hsymm : (Equiv.sumCompl p₁).symm u = Sum.inl ⟨u, hu⟩ :=
        (Equiv.sumCompl p₁).symm_apply_eq.mpr rfl
      simp only [eU, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
      exact ⟨fun _ ↦ hu, fun _ ↦ (e₁ ⟨u, hu⟩).2⟩
    · have hsymm : (Equiv.sumCompl p₁).symm u = Sum.inr ⟨u, hu⟩ :=
        (Equiv.sumCompl p₁).symm_apply_eq.mpr rfl
      simp only [eU, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.sumCompl_apply_inr]
      exact ⟨fun h₂ ↦ False.elim ((e₂ ⟨u, hu⟩).2 h₂), fun h₁ ↦ False.elim (hu h₁)⟩
  have hsum_V₁ := Fintype.card_congr (Equiv.sumCompl (· ∈ g₁.upper))
  have hsum_V₂ := Fintype.card_congr (Equiv.sumCompl (· ∈ g₂.upper))
  rw [Fintype.card_sum, hcard_U₁] at hsum_V₁
  rw [Fintype.card_sum, hcard_U₂] at hsum_V₂
  let eC : {x : V // x ∉ g₁.upper} ≃ {x : V // x ∉ g₂.upper} := Fintype.equivOfCardEq (by omega)
  let π : Equiv.Perm V :=
    (Equiv.sumCompl (· ∈ g₁.upper)).symm.trans
      ((eU.sumCongr eC).trans (Equiv.sumCompl (· ∈ g₂.upper)))
  have hπ_up : ∀ x : V, π x ∈ g₂.upper ↔ x ∈ g₁.upper := by
    intro x
    by_cases hx : x ∈ g₁.upper
    · have hsymm : (Equiv.sumCompl (· ∈ g₁.upper)).symm x = Sum.inl ⟨x, hx⟩ :=
        (Equiv.sumCompl (· ∈ g₁.upper)).symm_apply_eq.mpr rfl
      simp only [π, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl]
      exact ⟨fun _ ↦ hx, fun _ ↦ (eU ⟨x, hx⟩).2⟩
    · have hsymm : (Equiv.sumCompl (· ∈ g₁.upper)).symm x = Sum.inr ⟨x, hx⟩ :=
        (Equiv.sumCompl (· ∈ g₁.upper)).symm_apply_eq.mpr rfl
      simp only [π, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inr]
      exact ⟨fun h₂ ↦ False.elim ((eC ⟨x, hx⟩).2 h₂), fun h₁ ↦ False.elim (hx h₁)⟩
  have hπ_low : ∀ x : V, π x ∈ g₂.lower ↔ x ∈ g₁.lower := by
    intro x
    by_cases hx : x ∈ g₁.upper
    · have hsymm : (Equiv.sumCompl (· ∈ g₁.upper)).symm x = Sum.inl ⟨x, hx⟩ :=
        (Equiv.sumCompl (· ∈ g₁.upper)).symm_apply_eq.mpr rfl
      simp only [π, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl]
      exact heU_low ⟨x, hx⟩
    · exact ⟨fun hlow₂ ↦ False.elim (hx ((hπ_up x).mp (g₂.lower_subset_upper hlow₂))),
        fun hlow₁ ↦ False.elim (hx (g₁.lower_subset_upper hlow₁))⟩
  refine ⟨π, TwoFlag.ext ?_ ?_⟩
  · ext y
    simp only [TwoFlag.mapEquiv_apply_lower, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact (hπ_low x).mpr hx,
      fun hy ↦ ⟨π.symm y, (hπ_low (π.symm y)).mp (by simpa using hy), π.apply_symm_apply y⟩⟩
  · ext y
    simp only [TwoFlag.mapEquiv_apply_upper, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact (hπ_up x).mpr hx,
      fun hy ↦ ⟨π.symm y, (hπ_up (π.symm y)).mp (by simpa using hy), π.apply_symm_apply y⟩⟩

private lemma card_twoFlag_mul_card_filter_perm_eq {V : Type*} [Fintype V] [DecidableEq V]
    {a b : ℕ} (g₁ g₂ : TwoFlag V a b) :
    Fintype.card (TwoFlag V a b) *
      #(Finset.univ.filter fun σ : Equiv.Perm V ↦ TwoFlag.mapEquiv σ a b g₁ = g₂) =
      (Fintype.card V)! := by
  have hconst : ∀ h : TwoFlag V a b,
      #(Finset.univ.filter fun σ : Equiv.Perm V ↦ TwoFlag.mapEquiv σ a b g₁ = h) =
        #(Finset.univ.filter fun σ : Equiv.Perm V ↦ TwoFlag.mapEquiv σ a b g₁ = g₁) := by
    intro h
    obtain ⟨π₀, hπ₀⟩ := exists_perm_mapEquiv_eq g₁ h
    let rightMul : Equiv.Perm V ≃ Equiv.Perm V :=
      { toFun := fun σ ↦ σ.trans π₀
        invFun := fun τ ↦ τ.trans π₀.symm
        left_inv := fun σ ↦ by ext x; simp
        right_inv := fun τ ↦ by ext x; simp }
    have hmap : (Finset.univ.filter fun σ : Equiv.Perm V ↦ TwoFlag.mapEquiv σ a b g₁ = g₁).map
        rightMul.toEmbedding =
        Finset.univ.filter fun τ : Equiv.Perm V ↦ TwoFlag.mapEquiv τ a b g₁ = h := by
      ext τ
      simp only [rightMul, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        rw [mapEquiv_trans, hσ, hπ₀]
      · intro hτ
        refine ⟨τ.trans π₀.symm, ?_, by ext x; simp⟩
        apply (TwoFlag.mapEquiv π₀ a b).injective
        rw [← mapEquiv_trans, show (τ.trans π₀.symm).trans π₀ = τ by ext x; simp, hτ, hπ₀]
    rw [← hmap, Finset.card_map]
  have hpart : (Fintype.card V)! =
      ∑ h : TwoFlag V a b,
        #(Finset.univ.filter fun σ : Equiv.Perm V ↦ TwoFlag.mapEquiv σ a b g₁ = h) := by
    rw [← Fintype.card_perm, ← Finset.card_univ]
    have hbi : (Finset.univ : Finset (Equiv.Perm V)) =
        Finset.univ.biUnion fun h : TwoFlag V a b ↦
          Finset.univ.filter fun σ : Equiv.Perm V ↦ TwoFlag.mapEquiv σ a b g₁ = h := by
      ext σ
      simp
    have hpw : Set.PairwiseDisjoint
        (((Finset.univ : Finset (TwoFlag V a b)) : Set (TwoFlag V a b)))
        (fun h ↦ Finset.univ.filter fun σ : Equiv.Perm V ↦ TwoFlag.mapEquiv σ a b g₁ = h) := by
      intro h₁ _ h₂ _ hne
      refine Finset.disjoint_left.mpr fun σ hσ₁ hσ₂ ↦ hne ?_
      exact (Finset.mem_filter.mp hσ₁).2.symm.trans (Finset.mem_filter.mp hσ₂).2
    conv_lhs => rw [hbi, Finset.card_biUnion hpw]
  rw [hpart]
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma nat_mul_sum {α : Type*} (m : ℕ) (s : Finset α) (f : α → ℕ) :
    m * ∑ x ∈ s, f x = ∑ x ∈ s, m * f x := by
  classical
  exact Finset.induction_on s (by simp) fun a s has ih ↦ by
    rw [Finset.sum_insert has, Finset.sum_insert has, Nat.mul_add, ih]

private lemma indepNum_twoFlagGraph_fin_le_of_cycle {n a b : ℕ} (hb : n < 2 * b)
    (hab : a + 3 * b ≤ 2 * n) :
    (twoFlagGraph (Fin n) a b).indepNum ≤ (n - 1).choose b * b.choose a := by
  classical
  obtain ⟨ℱ, hℱ⟩ := (twoFlagGraph (Fin n) a b).exists_isNIndepSet_indepNum
  set r := n - b
  set M := Fintype.card (TwoFlag (Fin n) a b)
  have hsum_le : (∑ σ : Equiv.Perm (Fin n),
      #(Finset.univ.filter fun i : Fin n ↦
        TwoFlag.mapEquiv σ a b (cycFlag hb hab i) ∈ ℱ)) ≤ n ! * r := by
    calc (∑ σ : Equiv.Perm (Fin n),
          #(Finset.univ.filter fun i : Fin n ↦
            TwoFlag.mapEquiv σ a b (cycFlag hb hab i) ∈ ℱ))
        ≤ ∑ _σ : Equiv.Perm (Fin n), r :=
          Finset.sum_le_sum fun σ _ ↦ card_filter_mapEquiv_cycFlag_le hb hab σ hℱ.isIndepSet
      _ = n ! * r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  have hsum_eq : M * (∑ σ : Equiv.Perm (Fin n),
      #(Finset.univ.filter fun i : Fin n ↦
        TwoFlag.mapEquiv σ a b (cycFlag hb hab i) ∈ ℱ)) = #ℱ * n * n ! := by
    have hrewrite : ∀ σ : Equiv.Perm (Fin n),
        #(Finset.univ.filter fun i : Fin n ↦
          TwoFlag.mapEquiv σ a b (cycFlag hb hab i) ∈ ℱ) =
        ∑ i : Fin n, ∑ g ∈ ℱ,
          if TwoFlag.mapEquiv σ a b (cycFlag hb hab i) = g then 1 else 0 := by
      intro σ; rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦
        (Finset.sum_ite_eq ℱ (TwoFlag.mapEquiv σ a b (cycFlag hb hab i)) (fun _ ↦ 1)).symm
    have hinner :
        (∑ σ : Equiv.Perm (Fin n),
          #(Finset.univ.filter fun i : Fin n ↦
            TwoFlag.mapEquiv σ a b (cycFlag hb hab i) ∈ ℱ)) =
        ∑ i : Fin n, ∑ g ∈ ℱ,
          #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            TwoFlag.mapEquiv σ a b (cycFlag hb hab i) = g) := by
      simp_rw [hrewrite]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ by rw [Finset.card_filter]
    rw [hinner, nat_mul_sum]
    calc (∑ i : Fin n, M * ∑ g ∈ ℱ,
            #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
              TwoFlag.mapEquiv σ a b (cycFlag hb hab i) = g))
        = ∑ i : Fin n, ∑ g ∈ ℱ,
            M * #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
              TwoFlag.mapEquiv σ a b (cycFlag hb hab i) = g) :=
          Finset.sum_congr rfl fun _ _ ↦ nat_mul_sum _ _ _
      _ = ∑ _i : Fin n, ∑ _g ∈ ℱ, n ! := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
          simpa [M, Fintype.card_fin] using
            card_twoFlag_mul_card_filter_perm_eq (cycFlag hb hab i) g
      _ = #ℱ * n * n ! := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ac_rfl
  have hM_mul : #ℱ * n * n ! ≤ M * r * n ! := by
    calc #ℱ * n * n !
        = M * (∑ σ : Equiv.Perm (Fin n),
            #(Finset.univ.filter fun i : Fin n ↦
              TwoFlag.mapEquiv σ a b (cycFlag hb hab i) ∈ ℱ)) := hsum_eq.symm
      _ ≤ M * (n ! * r) := Nat.mul_le_mul_left M hsum_le
      _ = M * r * n ! := by ac_rfl
  have hcancel_fact : #ℱ * n ≤ M * r :=
    Nat.le_of_mul_le_mul_right hM_mul (Nat.factorial_pos n)
  have hM_eq : M = n.choose b * b.choose a := by
    simp only [M, TwoFlag.card_eq, Fintype.card_fin]
  have hchoose_abs : n.choose b * r = (n - 1).choose b * n := by
    have habs := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ r)] at habs
    have hsym1 : n.choose r = n.choose b := by
      rw [← Nat.choose_symm (by omega : b ≤ n)]
    have hsym2 : (n - 1).choose (r - 1) = (n - 1).choose b := by
      rw [← Nat.choose_symm (by omega : b ≤ n - 1)]
      congr 1
      omega
    rw [hsym1, hsym2] at habs
    calc n.choose b * r = n * (n - 1).choose b := habs.symm
      _ = (n - 1).choose b * n := Nat.mul_comm _ _
  have hMr : M * r = (n - 1).choose b * b.choose a * n := by
    calc M * r = n.choose b * b.choose a * r := by rw [hM_eq]
      _ = n.choose b * r * b.choose a := by ac_rfl
      _ = (n - 1).choose b * n * b.choose a := by rw [hchoose_abs]
      _ = (n - 1).choose b * b.choose a * n := by ac_rfl
  rw [hMr, hℱ.card_eq] at hcancel_fact
  exact Nat.le_of_mul_le_mul_right hcancel_fact (by omega : 0 < n)

private lemma choose_pred_mul_le_indepNum_twoFlagGraph {V : Type*} [Fintype V] {a b : ℕ}
    (habn : a + b < Fintype.card V) (hb : Fintype.card V < 2 * b) :
    (Fintype.card V - 1).choose b * b.choose a ≤ (twoFlagGraph V a b).indepNum := by
  classical
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let ℱ₀ : Finset (TwoFlag V a b) := Finset.univ.filter fun f ↦ x₀ ∉ f.upper
  have hind : (twoFlagGraph V a b).IsIndepSet (ℱ₀ : Set (TwoFlag V a b)) := by
    intro f₁ hf₁ f₂ hf₂ _ hadj
    have huniv := ((twoFlagGraph_adj_iff_of_standing habn hb f₁ f₂).mp hadj).1
    have hx₀ : x₀ ∈ f₁.upper ∪ f₂.upper := huniv ▸ Finset.mem_univ x₀
    rcases Finset.mem_union.mp hx₀ with h₁ | h₂
    · exact (Finset.mem_filter.mp hf₁).2 h₁
    · exact (Finset.mem_filter.mp hf₂).2 h₂
  have hbi : ℱ₀ = ((Finset.univ.erase x₀).powersetCard b).biUnion
      (fun B ↦ Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B) := by
    ext f
    simp only [ℱ₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_erase]
    exact ⟨fun hx₀ ↦ ⟨f.upper, ⟨⟨Finset.subset_univ _, hx₀⟩, f.card_upper⟩, rfl⟩,
      by rintro ⟨B, ⟨⟨_, hx₀⟩, _⟩, rfl⟩; exact hx₀⟩
  have hpw : Set.PairwiseDisjoint (((Finset.univ.erase x₀).powersetCard b) : Set (Finset V))
      (fun B ↦ Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B) := by
    intro B₁ _ B₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    exact (Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2
  have hcard₀ : #ℱ₀ = (Fintype.card V - 1).choose b * b.choose a := by
    rw [hbi, Finset.card_biUnion hpw]
    have hfib : ∀ B ∈ (Finset.univ.erase x₀).powersetCard b,
        #(Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B) = b.choose a := by
      intro B hB
      rw [← TwoFlag.upperWeight_def]
      exact TwoFlag.upperWeight_univ (Finset.mem_powersetCard.mp hB).2
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, smul_eq_mul]
  exact hcard₀ ▸ hind.card_le_indepNum

variable {V : Type*} [Fintype V] {a b : ℕ}

/-- **Metsch's Cycle-Method Theorem for 2-Flags**: when `Fintype.card V < 2 * b` and
`a + 3 * b ≤ 2 * Fintype.card V`, the independence number of `twoFlagGraph V a b` equals
`(Fintype.card V - 1).choose b * b.choose a`. -/
theorem indepNum_twoFlagGraph_of_lt_two_mul_of_add_three_mul_le (hb : Fintype.card V < 2 * b)
    (hab : a + 3 * b ≤ 2 * Fintype.card V) :
    (twoFlagGraph V a b).indepNum = (Fintype.card V - 1).choose b * b.choose a := by
  refine le_antisymm ?_ (choose_pred_mul_le_indepNum_twoFlagGraph (by omega) hb)
  rw [indepNum_eq_of_iso (twoFlagGraphIso (Fintype.equivFin V) a b)]
  exact indepNum_twoFlagGraph_fin_le_of_cycle hb hab

/-- **Metsch's Cycle-Method Theorem for General Pair-Type Flags**: when `Fintype.card V < 2 * b`
and `a + 3 * b ≤ 2 * Fintype.card V`, the independence number of `setFlagGraph V {a, b}` equals
`(Fintype.card V - 1).choose b * b.choose a`. -/
theorem indepNum_setFlagGraph_of_lt_two_mul_of_add_three_mul_le (hb : Fintype.card V < 2 * b)
    (hab : a + 3 * b ≤ 2 * Fintype.card V) :
    (setFlagGraph V {a, b}).indepNum = (Fintype.card V - 1).choose b * b.choose a := by
  rw [indepNum_setFlagGraph_pair (by omega),
    indepNum_twoFlagGraph_of_lt_two_mul_of_add_three_mul_le hb hab]

end CycleMethod

/-! ### 4. Small-`n` Independence Number Evaluations -/

section SmallCases

variable {V : Type*} [Fintype V]

/-- On a 5-element ground type `V`, the opposition graph `twoFlagGraph V 1 2` of `{1, 2}`-flags
has independence number `8`. -/
theorem indepNum_twoFlagGraph_five_one_two (hV : Fintype.card V = 5) :
    (twoFlagGraph V 1 2).indepNum = 8 := by
  rw [indepNum_twoFlagGraph_of_two_mul_le (by omega) (by omega), hV]; decide

/-- The opposition graph `twoFlagGraph (Fin 5) 1 2` has independence number `8`. -/
theorem indepNum_twoFlagGraph_fin_five_one_two : (twoFlagGraph (Fin 5) 1 2).indepNum = 8 :=
  indepNum_twoFlagGraph_five_one_two (Fintype.card_fin 5)

/-- On a 6-element ground type `V`, the opposition graph `twoFlagGraph V 1 3` of `{1, 3}`-flags
has independence number `30`. -/
theorem indepNum_twoFlagGraph_six_one_three (hV : Fintype.card V = 6) :
    (twoFlagGraph V 1 3).indepNum = 30 := by
  rw [indepNum_twoFlagGraph_of_two_mul_le (by omega) (by omega), hV]; decide

/-- The opposition graph `twoFlagGraph (Fin 6) 1 3` has independence number `30`. -/
theorem indepNum_twoFlagGraph_fin_six_one_three : (twoFlagGraph (Fin 6) 1 3).indepNum = 30 :=
  indepNum_twoFlagGraph_six_one_three (Fintype.card_fin 6)

/-- On a 7-element ground type `V`, the opposition graph `twoFlagGraph V 1 4` of `{1, 4}`-flags
has independence number `60`. -/
theorem indepNum_twoFlagGraph_seven_one_four (hV : Fintype.card V = 7) :
    (twoFlagGraph V 1 4).indepNum = 60 := by
  rw [indepNum_twoFlagGraph_of_lt_two_mul_of_add_three_mul_le (by omega) (by omega), hV]; decide

/-- The opposition graph `twoFlagGraph (Fin 7) 1 4` has independence number `60`. -/
theorem indepNum_twoFlagGraph_fin_seven_one_four : (twoFlagGraph (Fin 7) 1 4).indepNum = 60 :=
  indepNum_twoFlagGraph_seven_one_four (Fintype.card_fin 7)

/-- On an 8-element ground type `V`, the opposition graph `twoFlagGraph V 1 5` of `{1, 5}`-flags
has independence number `105`. -/
theorem indepNum_twoFlagGraph_eight_one_five (hV : Fintype.card V = 8) :
    (twoFlagGraph V 1 5).indepNum = 105 := by
  rw [indepNum_twoFlagGraph_of_lt_two_mul_of_add_three_mul_le (by omega) (by omega), hV]; decide

/-- The opposition graph `twoFlagGraph (Fin 8) 1 5` has independence number `105`. -/
theorem indepNum_twoFlagGraph_fin_eight_one_five : (twoFlagGraph (Fin 8) 1 5).indepNum = 105 :=
  indepNum_twoFlagGraph_eight_one_five (Fintype.card_fin 8)

/-- On a 5-element ground type `V`, the opposition graph `twoFlagGraph V 1 3` of `{1, 3}`-flags
has independence number `12`. -/
theorem indepNum_twoFlagGraph_five_one_three (hV : Fintype.card V = 5) :
    (twoFlagGraph V 1 3).indepNum = 12 := by
  rw [indepNum_twoFlagGraph_of_lt_two_mul_of_add_three_mul_le (by omega) (by omega), hV]; decide

/-- The opposition graph `twoFlagGraph (Fin 5) 1 3` has independence number `12`. -/
theorem indepNum_twoFlagGraph_fin_five_one_three : (twoFlagGraph (Fin 5) 1 3).indepNum = 12 :=
  indepNum_twoFlagGraph_five_one_three (Fintype.card_fin 5)

end SmallCases

end Papers.arxiv_2506_20556
