module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

import PaperLib.Combinatorics.BooleanFunction.ParkPham

/-!
# Tao's Spread Lemma

This module formalizes Tao's spread lemma from Pitchayut Saengrungkongka, *"On $t$-intersecting
Families of Spanning Trees"* (`arXiv:2507.18629v1`, Section 2):

- **Tao's spread lemma**: `Papers.arxiv_2507_18629.spread_lemma` proves from first
  principles via iterative conditional fragment reduction and Kullback–Leibler / Gibbs entropy
  bounds that any $r$-spread family $\mathcal{A}$ of subsets of size at most $k$ satisfies
  $\mu_{\beta \delta}(\{W \mid \exists F \in \mathcal{A},\, F \subseteq W\}) \ge
  1 - k (2 / \log_2(r \delta))^\beta$.

## Main declarations

- `Papers.arxiv_2507_18629.spread_lemma`

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`, Section 2):

- `\label{lem:spread_lemma}`: `Papers.arxiv_2507_18629.spread_lemma`.
-/

public section

namespace Papers.arxiv_2507_18629

open BooleanFunction
open scoped Finset

/-! ### Tao's Spread Lemma -/

section SpreadLemma
variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def weightSupp (q : Finset α → ℝ) : Finset (Finset α) :=
  Finset.univ.filter fun U ↦ q U ≠ 0

private noncomputable def canonMin (q : Finset α → ℝ) (Z : Finset α) : Finset α :=
  let cand := (weightSupp q).filter (· ⊆ Z)
  if h : cand.Nonempty then (Finset.exists_min_image cand Finset.card h).choose else ∅

private lemma canonMin_spec {q : Finset α → ℝ} {Z : Finset α}
    (h : ((weightSupp q).filter (· ⊆ Z)).Nonempty) :
    canonMin q Z ∈ weightSupp q ∧ canonMin q Z ⊆ Z ∧
      ∀ S' ∈ weightSupp q, S' ⊆ Z → #(canonMin q Z) ≤ #S' := by
  simp only [canonMin, h, ↓reduceDIte]
  have hsp :=
    (Finset.exists_min_image ((weightSupp q).filter (· ⊆ Z)) Finset.card h).choose_spec
  obtain ⟨hmem, hsub⟩ := Finset.mem_filter.mp hsp.1
  exact ⟨hmem, hsub, fun S' hS' hS'Z ↦ hsp.2 S' (Finset.mem_filter.mpr ⟨hS', hS'Z⟩)⟩

private noncomputable def stepChoice (q : Finset α → ℝ) (X W : Finset α) : Finset α :=
  let cand := (weightSupp q).filter (· ⊆ W ∪ X)
  if h : cand.Nonempty then
    (Finset.exists_min_image cand (fun S' ↦ #S' + #(S' \ W)) h).choose
  else ∅

private noncomputable def stepFrag (q : Finset α → ℝ) (X W : Finset α) : Finset α :=
  if X ∈ weightSupp q then stepChoice q X W \ W else ∅

private lemma stepChoice_and_stepFrag_props {q : Finset α → ℝ} {X : Finset α}
    (hX : X ∈ weightSupp q) (W : Finset α) :
    stepChoice q X W ∈ weightSupp q ∧ stepFrag q X W = stepChoice q X W \ W ∧
    stepFrag q X W ⊆ X ∧ Disjoint W (stepFrag q X W) ∧
    stepChoice q X W ⊆ W ∪ stepFrag q X W ∧
    stepFrag q X W ⊆ canonMin q (W ∪ stepFrag q X W) ∧
    #(canonMin q (W ∪ stepFrag q X W)) ≤ 2 * #X := by
  let cand := (weightSupp q).filter (· ⊆ W ∪ X)
  have hcand_ne : cand.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hX, Finset.subset_union_right⟩⟩
  have hch_eq : stepChoice q X W =
      (Finset.exists_min_image cand (fun S' ↦ #S' + #(S' \ W)) hcand_ne).choose := by
    simp only [stepChoice, cand, hcand_ne, ↓reduceDIte]
  have hsp := (Finset.exists_min_image cand (fun S' ↦ #S' + #(S' \ W)) hcand_ne).choose_spec
  rw [← hch_eq] at hsp
  obtain ⟨hS₁_supp, hS₁_sub⟩ := Finset.mem_filter.mp hsp.1
  have hfrag_eq : stepFrag q X W = stepChoice q X W \ W := by simp [stepFrag, hX]
  have hfrag_sub_X : stepFrag q X W ⊆ X := fun x hx ↦ by
    rw [hfrag_eq] at hx
    exact (Finset.mem_union.mp (hS₁_sub (Finset.mem_sdiff.mp hx).1)).resolve_left
      (Finset.mem_sdiff.mp hx).2
  have hdisj : Disjoint W (stepFrag q X W) := hfrag_eq ▸ Finset.disjoint_sdiff
  have hS₁_sub_Z : stepChoice q X W ⊆ W ∪ stepFrag q X W := fun x hx ↦ by
    rw [hfrag_eq]
    by_cases hxW : x ∈ W
    · exact Finset.mem_union_left _ hxW
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)
  set Z := W ∪ stepFrag q X W
  obtain ⟨hC_supp, hC_sub_Z, hC_min⟩ :=
    canonMin_spec ⟨stepChoice q X W, Finset.mem_filter.mpr ⟨hS₁_supp, hS₁_sub_Z⟩⟩
  have hC_le_S₁ : #(canonMin q Z) ≤ #(stepChoice q X W) := hC_min _ hS₁_supp hS₁_sub_Z
  have hC_sdiff_sub : canonMin q Z \ W ⊆ stepFrag q X W := fun x hx ↦
    (Finset.mem_union.mp (hC_sub_Z (Finset.mem_sdiff.mp hx).1)).resolve_left
      (Finset.mem_sdiff.mp hx).2
  have hS₁_min_C := hsp.2 (canonMin q Z) (Finset.mem_filter.mpr
    ⟨hC_supp, hC_sub_Z.trans (Finset.union_subset_union_right hfrag_sub_X)⟩)
  have hfrag_eq_Csdiff : canonMin q Z \ W = stepFrag q X W :=
    Finset.eq_of_subset_of_card_le hC_sdiff_sub (by rw [hfrag_eq]; omega)
  have hS₁_min_X := hsp.2 X (Finset.mem_filter.mpr ⟨hX, Finset.subset_union_right⟩)
  have hXW_le : #(X \ W) ≤ #X := Finset.card_le_card Finset.sdiff_subset
  exact ⟨hS₁_supp, hfrag_eq, hfrag_sub_X, hdisj, hS₁_sub_Z,
    hfrag_eq_Csdiff ▸ Finset.sdiff_subset, by omega⟩

private noncomputable def qCond (q : Finset α → ℝ) (W T : Finset α) : ℝ :=
  ∑ X : Finset α, if stepFrag q X W = T then q X else 0

private lemma qCond_nonneg {q : Finset α → ℝ} (hq : ∀ U, 0 ≤ q U) (W T : Finset α) :
    0 ≤ qCond q W T :=
  Finset.sum_nonneg fun X _ ↦ by split_ifs; exacts [hq X, le_rfl]

private lemma sum_qCond {q : Finset α → ℝ} (hq_sum : ∑ U, q U = 1) (W : Finset α) :
    ∑ T : Finset α, qCond q W T = 1 := by
  dsimp only [qCond]; rw [Finset.sum_comm]; simp [hq_sum]

private lemma qCond_spread {r : ℝ} {q : Finset α → ℝ} (hq : ∀ U, 0 ≤ q U)
    (hq_sp : ∀ S : Finset α, (∑ U ∈ Finset.univ.filter (S ⊆ ·), q U) ≤ r⁻¹ ^ #S)
    (W S : Finset α) :
    (∑ T ∈ Finset.univ.filter (S ⊆ ·), qCond q W T) ≤ r⁻¹ ^ #S := by
  dsimp only [qCond]; rw [Finset.sum_comm]
  refine (?_ : _ ≤ ∑ X ∈ Finset.univ.filter (S ⊆ ·), q X).trans (hq_sp S)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_eq_single (stepFrag q X W)
    (fun T _ hne ↦ by simp [hne.symm]) (fun habs ↦ absurd (Finset.mem_univ _) habs)]
  simp only [↓reduceIte]
  by_cases hq0 : q X = 0
  · simp [hq0]
  · have hX : X ∈ weightSupp q := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hq0⟩
    have hsub := (stepChoice_and_stepFrag_props hX W).2.2.1
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hsub) h2
    · exact hq X
    · exact le_rfl

private lemma sub_le_mul_log_sub_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * (Real.log a - Real.log b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    rw [Real.log_div hb.ne' ha_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    rw [show a * (b / a - 1) = b - a by field_simp] at hmul
    linarith

private lemma pBiasedWeight_sdiff_mul_inv_pow_le {r δ : ℝ} (hr : 0 < r)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {Z T : Finset α} (hTZ : T ⊆ Z) :
    pBiasedWeight δ (Z \ T) * r⁻¹ ^ #T ≤ pBiasedWeight δ Z * (r * δ)⁻¹ ^ #T := by
  have hunion : (Z \ T) ∪ T = Z := Finset.sdiff_union_of_subset hTZ
  have hcardZ : #Z = #(Z \ T) + #T := by
    nth_rw 1 [← hunion]; exact Finset.card_union_of_disjoint Finset.sdiff_disjoint
  have hle_univ : #Z ≤ Fintype.card α := Finset.card_le_univ Z
  have hsub : Fintype.card α - #(Z \ T) = (Fintype.card α - #Z) + #T := by omega
  have hrinv : r⁻¹ ^ #T = δ ^ #T * (r * δ)⁻¹ ^ #T := by
    rw [← mul_pow, mul_inv, ← mul_assoc, mul_comm δ r⁻¹, mul_assoc,
      mul_inv_cancel₀ hδ.1.ne', mul_one]
  rw [show pBiasedWeight δ (Z \ T) * r⁻¹ ^ #T =
      pBiasedWeight δ Z * (1 - δ) ^ #T * (r * δ)⁻¹ ^ #T by
    rw [pBiasedWeight_def, pBiasedWeight_def, hsub, hcardZ, hrinv, pow_add, pow_add]; ring]
  have hpow : (1 - δ) ^ #T ≤ 1 := pow_le_one₀ (by linarith [hδ.2]) (by linarith [hδ.1])
  have hw_nonneg : 0 ≤ pBiasedWeight δ Z := pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2.le⟩ Z
  have hrd_nonneg : 0 ≤ (r * δ)⁻¹ ^ #T := pow_nonneg (inv_nonneg.mpr (mul_pos hr hδ.1).le) #T
  calc pBiasedWeight δ Z * (1 - δ) ^ #T * (r * δ)⁻¹ ^ #T
      ≤ pBiasedWeight δ Z * 1 * (r * δ)⁻¹ ^ #T := by gcongr
    _ = pBiasedWeight δ Z * (r * δ)⁻¹ ^ #T := by ring

private noncomputable def stepJoint (q : Finset α → ℝ) (δ : ℝ) (Z T : Finset α) : ℝ :=
  ∑ X : Finset α, ∑ W : Finset α,
    if W ∪ stepFrag q X W = Z ∧ stepFrag q X W = T then q X * pBiasedWeight δ W else 0

private noncomputable def stepMarg (q : Finset α → ℝ) (δ : ℝ) (Z : Finset α) : ℝ :=
  ∑ T : Finset α, stepJoint q δ Z T

private lemma stepJoint_props {r δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {q : Finset α → ℝ} (hq : ∀ U, 0 ≤ q U)
    (hq_sp : ∀ S : Finset α, (∑ U ∈ Finset.univ.filter (S ⊆ ·), q U) ≤ r⁻¹ ^ #S)
    (Z T : Finset α) :
    0 ≤ stepJoint q δ Z T ∧ (stepJoint q δ Z T ≠ 0 → T ⊆ Z ∧ T ⊆ canonMin q Z) ∧
    stepJoint q δ Z T ≤ pBiasedWeight δ (Z \ T) * r⁻¹ ^ #T := by
  have hw : ∀ W : Finset α, 0 ≤ pBiasedWeight δ W :=
    fun W ↦ pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2.le⟩ W
  refine ⟨Finset.sum_nonneg fun X _ ↦ Finset.sum_nonneg fun W _ ↦ by
    split_ifs; exacts [mul_nonneg (hq X) (hw W), le_rfl], fun hne ↦ ?_, ?_⟩
  · obtain ⟨X, -, hXne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨W, -, hWne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hXne
    by_cases hZT : W ∪ stepFrag q X W = Z ∧ stepFrag q X W = T
    · rcases hZT with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at hWne
      have hXsupp : X ∈ weightSupp q := Finset.mem_filter.mpr
        ⟨Finset.mem_univ X, fun h0 ↦ hWne (by simp [h0])⟩
      exact ⟨Finset.subset_union_right, (stepChoice_and_stepFrag_props hXsupp W).2.2.2.2.2.1⟩
    · simp [hZT] at hWne
  · have hterm : ∀ X : Finset α,
        (∑ W : Finset α,
          if W ∪ stepFrag q X W = Z ∧ stepFrag q X W = T then q X * pBiasedWeight δ W else 0) ≤
        if T ⊆ X then q X * pBiasedWeight δ (Z \ T) else 0 := fun X ↦ by
      by_cases hq0 : q X = 0
      · simp [hq0]
      · have hXsupp : X ∈ weightSupp q := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hq0⟩
        rw [Finset.sum_eq_single (Z \ T)]
        · split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (h1.2 ▸ (stepChoice_and_stepFrag_props hXsupp (Z \ T)).2.2.1) h2
          · exact mul_nonneg (hq X) (hw (Z \ T))
          · exact le_rfl
        · intro W _ hWne; split_ifs with h1
          · have hdisj := h1.2 ▸ (stepChoice_and_stepFrag_props hXsupp W).2.2.2.1
            exact absurd (by rw [← h1.1, h1.2, Finset.union_sdiff_cancel_right hdisj]) hWne
          · rfl
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    calc stepJoint q δ Z T
        ≤ ∑ X : Finset α, if T ⊆ X then q X * pBiasedWeight δ (Z \ T) else 0 :=
          Finset.sum_le_sum fun X _ ↦ hterm X
      _ = (∑ X ∈ Finset.univ.filter (T ⊆ ·), q X) * pBiasedWeight δ (Z \ T) := by
          rw [Finset.sum_filter, Finset.sum_mul]
          exact Finset.sum_congr rfl fun X _ ↦ by split_ifs <;> ring
      _ ≤ pBiasedWeight δ (Z \ T) * r⁻¹ ^ #T :=
          (mul_le_mul_of_nonneg_right (hq_sp T) (hw (Z \ T))).trans_eq (mul_comm _ _)

private lemma sum_stepJoint_fst (q : Finset α → ℝ) (δ : ℝ) (T : Finset α) :
    ∑ Z : Finset α, stepJoint q δ Z T =
      ∑ W : Finset α, pBiasedWeight δ W * qCond q W T := by
  dsimp only [stepJoint, qCond]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun W X ↦ pBiasedWeight δ W * if stepFrag q X W = T then q X else 0)]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Finset.sum_eq_single (W ∪ stepFrag q X W)
    (fun Z _ hne ↦ by simp [hne.symm]) (fun habs ↦ absurd (Finset.mem_univ _) habs)]
  simp only [true_and]; split_ifs <;> ring

private lemma sum_stepMarg {q : Finset α → ℝ} (hq_sum : ∑ U, q U = 1) (δ : ℝ) :
    ∑ Z : Finset α, stepMarg q δ Z = 1 := by
  dsimp only [stepMarg]
  rw [Finset.sum_comm]; simp_rw [sum_stepJoint_fst]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_qCond hq_sum, mul_one]
  exact sum_pBiasedWeight_eq_one (X := α) δ

private lemma sum_stepMarg_canonMin_le {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {q : Finset α → ℝ} (hq : ∀ U, 0 ≤ q U) :
    ∑ Z : Finset α, stepMarg q δ Z * (#(canonMin q Z) : ℝ) ≤
      2 * ∑ X : Finset α, q X * (#X : ℝ) := by
  have hw_nonneg : ∀ W : Finset α, 0 ≤ pBiasedWeight δ W :=
    fun W ↦ pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2.le⟩ W
  have h1 : ∑ Z : Finset α, stepMarg q δ Z * (#(canonMin q Z) : ℝ) =
      ∑ X : Finset α, ∑ W : Finset α,
        q X * pBiasedWeight δ W * (#(canonMin q (W ∪ stepFrag q X W)) : ℝ) := by
    dsimp only [stepMarg, stepJoint]; simp_rw [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext Z; rw [Finset.sum_comm]; arg 2; ext X; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Finset.sum_eq_single (W ∪ stepFrag q X W)
      (fun Z _ hne ↦ by simp [hne.symm]) (fun habs ↦ absurd (Finset.mem_univ _) habs),
      Finset.sum_eq_single (stepFrag q X W)
        (fun T _ hne ↦ by simp [hne.symm]) (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    simp
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  by_cases hq0 : q X = 0
  · simp [hq0]
  · have hXsupp : X ∈ weightSupp q := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hq0⟩
    have hpt : ∀ W : Finset α,
        q X * pBiasedWeight δ W * (#(canonMin q (W ∪ stepFrag q X W)) : ℝ) ≤
          q X * pBiasedWeight δ W * (2 * (#X : ℝ)) := fun W ↦ by
      have hc : (#(canonMin q (W ∪ stepFrag q X W)) : ℝ) ≤ 2 * (#X : ℝ) := by
        exact_mod_cast (stepChoice_and_stepFrag_props hXsupp W).2.2.2.2.2.2
      exact mul_le_mul_of_nonneg_left hc (mul_nonneg (hq X) (hw_nonneg W))
    calc ∑ W : Finset α, q X * pBiasedWeight δ W * (#(canonMin q (W ∪ stepFrag q X W)) : ℝ)
        ≤ ∑ W : Finset α, q X * pBiasedWeight δ W * (2 * (#X : ℝ)) :=
          Finset.sum_le_sum fun W _ ↦ hpt W
      _ = q X * (∑ W : Finset α, pBiasedWeight δ W) * (2 * (#X : ℝ)) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * (q X * (#X : ℝ)) := by rw [sum_pBiasedWeight_eq_one (X := α) δ]; ring

private lemma stepJoint_cond_gibbs_le {r δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {q : Finset α → ℝ} (hq : ∀ U, 0 ≤ q U)
    (hq_sp : ∀ S : Finset α, (∑ U ∈ Finset.univ.filter (S ⊆ ·), q U) ≤ r⁻¹ ^ #S)
    (Z : Finset α) :
    ∑ T : Finset α, stepJoint q δ Z T *
        (Real.log (stepMarg q δ Z) - Real.log (stepJoint q δ Z T)) ≤
      stepMarg q δ Z * (#(canonMin q Z) : ℝ) * Real.log 2 := by
  have hj_nonneg : ∀ T, 0 ≤ stepJoint q δ Z T :=
    fun T ↦ (stepJoint_props hδ hq hq_sp Z T).1
  have hm_nonneg : 0 ≤ stepMarg q δ Z := Finset.sum_nonneg fun T _ ↦ hj_nonneg T
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · have hall0 : ∀ T : Finset α, stepJoint q δ Z T = 0 := fun T ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun U _ ↦ hj_nonneg U).mp hm0.symm T (Finset.mem_univ T)
    simp [← hm0, hall0]
  · let P := (canonMin q Z).powerset
    have hsupp_P : ∀ T : Finset α, T ∉ P → stepJoint q δ Z T = 0 := fun T hnotP ↦ by
      by_contra hne
      exact hnotP (Finset.mem_powerset.mpr ((stepJoint_props hδ hq hq_sp Z T).2.1 hne).2)
    have hsum_P : ∑ T ∈ P, stepJoint q δ Z T = stepMarg q δ Z :=
      Finset.sum_subset (Finset.subset_univ P) fun T _ hnotP ↦ hsupp_P T hnotP
    have hlhs_P : (∑ T : Finset α, stepJoint q δ Z T *
          (Real.log (stepMarg q δ Z) - Real.log (stepJoint q δ Z T))) =
        ∑ T ∈ P, stepJoint q δ Z T *
          (Real.log (stepMarg q δ Z) - Real.log (stepJoint q δ Z T)) :=
      (Finset.sum_subset (Finset.subset_univ P) fun T _ hnotP ↦ by
        rw [hsupp_P T hnotP, zero_mul]).symm
    rw [hlhs_P]
    set M : ℝ := (2 : ℝ) ^ #(canonMin q Z)
    have hM_pos : 0 < M := by positivity
    set u : ℝ := stepMarg q δ Z / M
    have hu_pos : 0 < u := div_pos hm_pos hM_pos
    have hlog_u :
        Real.log u = Real.log (stepMarg q δ Z) - (#(canonMin q Z) : ℝ) * Real.log 2 := by
      dsimp only [u, M]; rw [Real.log_div hm_pos.ne' hM_pos.ne', Real.log_pow]
    have hsum_u : ∑ _T ∈ P, u = stepMarg q δ Z := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel₀ (stepMarg q δ Z) hM_pos.ne'
    have hsum_ineq := Finset.sum_le_sum (s := P) fun T _ ↦
      (show stepJoint q δ Z T * (Real.log (stepMarg q δ Z) - Real.log (stepJoint q δ Z T)) -
          stepJoint q δ Z T * ((#(canonMin q Z) : ℝ) * Real.log 2) ≤ u - stepJoint q δ Z T by
        have hkl := sub_le_mul_log_sub_log (hj_nonneg T) hu_pos
        rw [hlog_u] at hkl; linarith)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_P, Finset.sum_sub_distrib,
      hsum_u, hsum_P, sub_self] at hsum_ineq
    linarith

private lemma one_step_expected_card_le {r δ : ℝ} (hr : 0 < r)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hrδ : 1 < r * δ)
    {q : Finset α → ℝ} (hq : ∀ U, 0 ≤ q U) (hq_sum : ∑ U, q U = 1)
    (hq_sp : ∀ S : Finset α, (∑ U ∈ Finset.univ.filter (S ⊆ ·), q U) ≤ r⁻¹ ^ #S) :
    ∑ W : Finset α, pBiasedWeight δ W * (∑ T : Finset α, qCond q W T * (#T : ℝ)) ≤
      (2 / Real.logb 2 (r * δ)) * (∑ X : Finset α, q X * (#X : ℝ)) := by
  have hj_nonneg : ∀ Z T, 0 ≤ stepJoint q δ Z T :=
    fun Z T ↦ (stepJoint_props hδ hq hq_sp Z T).1
  have hm_nonneg : ∀ Z, 0 ≤ stepMarg q δ Z := fun Z ↦ Finset.sum_nonneg fun T _ ↦ hj_nonneg Z T
  have hKL_nonneg : 0 ≤ ∑ Z : Finset α,
      stepMarg q δ Z * (Real.log (stepMarg q δ Z) - Real.log (pBiasedWeight δ Z)) := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset α))) fun Z _ ↦
      sub_le_mul_log_sub_log (hm_nonneg Z) (pBiasedWeight_pos hδ Z)
    rw [Finset.sum_sub_distrib, sum_stepMarg hq_sum δ,
      sum_pBiasedWeight_eq_one (X := α) δ, sub_self] at hsum
    exact hsum
  have hpt_joint : ∀ Z T : Finset α,
      stepJoint q δ Z T * ((#T : ℝ) * Real.log (r * δ) +
        (Real.log (stepMarg q δ Z) - Real.log (pBiasedWeight δ Z))) ≤
      stepJoint q δ Z T *
        (Real.log (stepMarg q δ Z) - Real.log (stepJoint q δ Z T)) := fun Z T ↦ by
    rcases eq_or_lt_of_le (hj_nonneg Z T) with hj0 | hj_pos
    · simp [← hj0]
    · have hprops := stepJoint_props hδ hq hq_sp Z T
      have hbound : stepJoint q δ Z T ≤ pBiasedWeight δ Z * (r * δ)⁻¹ ^ #T :=
        hprops.2.2.trans (pBiasedWeight_sdiff_mul_inv_pow_le hr hδ (hprops.2.1 hj_pos.ne').1)
      have hwZ_pos : 0 < pBiasedWeight δ Z := pBiasedWeight_pos hδ Z
      have hrd_inv_pos : 0 < (r * δ)⁻¹ ^ #T := pow_pos (inv_pos.mpr (mul_pos hr hδ.1)) #T
      have hlog := Real.log_le_log hj_pos hbound
      rw [Real.log_mul hwZ_pos.ne' hrd_inv_pos.ne', Real.log_pow, Real.log_inv] at hlog
      exact mul_le_mul_of_nonneg_left (by linarith) hj_pos.le
  have hexp_eq :
      ∑ Z : Finset α, ∑ T : Finset α, stepJoint q δ Z T * ((#T : ℝ) * Real.log (r * δ)) =
      Real.log (r * δ) *
        (∑ W : Finset α, pBiasedWeight δ W * (∑ T : Finset α, qCond q W T * (#T : ℝ))) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_stepJoint_fst]
    calc ∑ T : Finset α, (∑ W : Finset α, pBiasedWeight δ W * qCond q W T) *
          ((#T : ℝ) * Real.log (r * δ))
        = Real.log (r * δ) * ∑ T : Finset α,
            ∑ W : Finset α, pBiasedWeight δ W * (qCond q W T * (#T : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun W _ ↦ by ring
      _ = Real.log (r * δ) *
            (∑ W : Finset α, pBiasedWeight δ W * (∑ T : Finset α, qCond q W T * (#T : ℝ))) := by
          congr 1; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  have hkl_split : ∑ Z : Finset α, ∑ T : Finset α, stepJoint q δ Z T *
        ((#T : ℝ) * Real.log (r * δ) +
          (Real.log (stepMarg q δ Z) - Real.log (pBiasedWeight δ Z))) =
      Real.log (r * δ) *
        (∑ W : Finset α, pBiasedWeight δ W * (∑ T : Finset α, qCond q W T * (#T : ℝ))) +
      ∑ Z : Finset α,
        stepMarg q δ Z * (Real.log (stepMarg q δ Z) - Real.log (pBiasedWeight δ Z)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rw [hexp_eq]; rfl
  have hgibbs_sum : ∑ Z : Finset α, ∑ T : Finset α,
      stepJoint q δ Z T * (Real.log (stepMarg q δ Z) - Real.log (stepJoint q δ Z T)) ≤
      (2 * Real.log 2) * (∑ X : Finset α, q X * (#X : ℝ)) :=
    calc ∑ Z : Finset α, ∑ T : Finset α,
          stepJoint q δ Z T * (Real.log (stepMarg q δ Z) - Real.log (stepJoint q δ Z T))
        ≤ ∑ Z : Finset α, stepMarg q δ Z * (#(canonMin q Z) : ℝ) * Real.log 2 :=
          Finset.sum_le_sum fun Z _ ↦ stepJoint_cond_gibbs_le hδ hq hq_sp Z
      _ = (∑ Z : Finset α, stepMarg q δ Z * (#(canonMin q Z) : ℝ)) * Real.log 2 :=
          (Finset.sum_mul ..).symm
      _ ≤ (2 * ∑ X : Finset α, q X * (#X : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (sum_stepMarg_canonMin_le hδ hq) (Real.log_pos one_lt_two).le
      _ = (2 * Real.log 2) * (∑ X : Finset α, q X * (#X : ℝ)) := by ring
  have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset α))) fun Z _ ↦
    Finset.sum_le_sum (s := (Finset.univ : Finset (Finset α))) fun T _ ↦ hpt_joint Z T
  have hmain_mul : Real.log (r * δ) *
      (∑ W : Finset α, pBiasedWeight δ W * (∑ T : Finset α, qCond q W T * (#T : ℝ))) ≤
      (2 * Real.log 2) * (∑ X : Finset α, q X * (#X : ℝ)) := by linarith
  rw [show 2 / Real.logb 2 (r * δ) = 2 * Real.log 2 / Real.log (r * δ) by
    rw [Real.logb, div_div_eq_mul_div], div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos hrδ)]
  linarith

private lemma one_sub_pBiasedMeasure_one_sub_pow_le_of_spread_weight
    {r δ : ℝ} (hr : 0 < r) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hrδ : 1 < r * δ) :
    ∀ (β : ℕ) {q : Finset α → ℝ},
      (∀ U, 0 ≤ q U) → (∑ U, q U = 1) →
      (∀ S : Finset α, (∑ U ∈ Finset.univ.filter (S ⊆ ·), q U) ≤ r⁻¹ ^ #S) →
      1 - pBiasedMeasure (1 - (1 - δ) ^ β) {U : Finset α | ∃ X, q X ≠ 0 ∧ X ⊆ U} ≤
        (2 / Real.logb 2 (r * δ)) ^ β * (∑ X : Finset α, q X * (#X : ℝ))
  | 0, q, hq, hq_sum, _ => by
    classical
    simp only [pow_zero, sub_self, one_mul, pBiasedMeasure_zero]
    by_cases hemp : (∅ : Finset α) ∈ {U : Finset α | ∃ X, q X ≠ 0 ∧ X ⊆ U}
    · simp only [hemp, ↓reduceIte, sub_self]
      exact Finset.sum_nonneg fun X _ ↦ mul_nonneg (hq X) (Nat.cast_nonneg _)
    · simp only [hemp, ↓reduceIte, sub_zero, ← hq_sum]
      refine Finset.sum_le_sum fun X _ ↦ ?_
      by_cases hX : X = ∅
      · subst hX
        have hq0 : q ∅ = 0 := by
          by_contra hne; exact hemp ⟨∅, hne, subset_rfl⟩
        simp [hq0]
      · have hcard : (1 : ℝ) ≤ (#X : ℝ) := by
          exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr hX).card_pos
        simpa using mul_le_mul_of_nonneg_left hcard (hq X)
  | β + 1, q, hq, hq_sum, hq_sp => by
    set ℰ : Set (Finset α) := {U : Finset α | ∃ X, q X ≠ 0 ∧ X ⊆ U}
    set pβ : ℝ := 1 - (1 - δ) ^ β
    have hpβ_Icc : pβ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith [hδ.2]) (by linarith [hδ.1])),
        sub_le_self 1 (pow_nonneg (by linarith [hδ.2]) β)⟩
    have hw_nonneg : ∀ W : Finset α, 0 ≤ pBiasedWeight δ W :=
      fun W ↦ pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2.le⟩ W
    have hstepW : ∀ W : Finset α,
        1 - pBiasedMeasure pβ {A : Finset α | W ∪ A ∈ ℰ} ≤
          (2 / Real.logb 2 (r * δ)) ^ β * (∑ T : Finset α, qCond q W T * (#T : ℝ)) := fun W ↦ by
      have hih := one_sub_pBiasedMeasure_one_sub_pow_le_of_spread_weight hr hδ hrδ β
        (qCond_nonneg hq W) (sum_qCond hq_sum W) (qCond_spread hq hq_sp W)
      have hsub : {A : Finset α | ∃ T, qCond q W T ≠ 0 ∧ T ⊆ A} ⊆
          {A : Finset α | W ∪ A ∈ ℰ} := fun A ⟨T, hTne, hTA⟩ ↦ by
        obtain ⟨X, -, hXne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hTne
        by_cases hfragT : stepFrag q X W = T
        · simp only [hfragT, ↓reduceIte] at hXne
          have hXsupp : X ∈ weightSupp q := Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXne⟩
          obtain ⟨hS_supp, -, -, -, hS_sub, -, -⟩ := stepChoice_and_stepFrag_props hXsupp W
          rw [hfragT] at hS_sub
          exact ⟨stepChoice q X W, (Finset.mem_filter.mp hS_supp).2,
            hS_sub.trans (Finset.union_subset_union_right hTA)⟩
        · simp [hfragT] at hXne
      have hmono := pBiasedMeasure_mono hpβ_Icc hsub
      linarith
    have hlhs_eq : 1 - pBiasedMeasure (1 - (1 - δ) ^ (β + 1)) ℰ =
        ∑ W : Finset α, pBiasedWeight δ W *
          (1 - pBiasedMeasure pβ {A : Finset α | W ∪ A ∈ ℰ}) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_pBiasedWeight_eq_one (X := α) δ]
      rw [← pBiasedMeasure_union_coupling δ pβ ℰ]
      congr 2; dsimp only [pβ]; rw [pow_succ]; ring
    calc 1 - pBiasedMeasure (1 - (1 - δ) ^ (β + 1)) ℰ
        = ∑ W : Finset α, pBiasedWeight δ W *
            (1 - pBiasedMeasure pβ {A : Finset α | W ∪ A ∈ ℰ}) := hlhs_eq
      _ ≤ ∑ W : Finset α, pBiasedWeight δ W *
            ((2 / Real.logb 2 (r * δ)) ^ β * (∑ T : Finset α, qCond q W T * (#T : ℝ))) :=
          Finset.sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left (hstepW W) (hw_nonneg W)
      _ = (2 / Real.logb 2 (r * δ)) ^ β *
            (∑ W : Finset α, pBiasedWeight δ W * (∑ T : Finset α, qCond q W T * (#T : ℝ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ ↦ by ring
      _ ≤ (2 / Real.logb 2 (r * δ)) ^ β *
            ((2 / Real.logb 2 (r * δ)) * (∑ X : Finset α, q X * (#X : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_step_expected_card_le hr hδ hrδ hq hq_sum hq_sp)
            (pow_nonneg (div_nonneg zero_le_two (Real.logb_pos one_lt_two hrδ).le) β)
      _ = (2 / Real.logb 2 (r * δ)) ^ (β + 1) * (∑ X : Finset α, q X * (#X : ℝ)) := by
          rw [pow_succ]; ring

private lemma one_sub_pow_le_nat_mul_of_Icc {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (β : ℕ) :
    1 - (1 - δ) ^ β ≤ (β : ℝ) * δ := by
  induction β with
  | zero => simp
  | succ β ih =>
    have hpow : (1 - δ) ^ β ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hδ.2) (by linarith [hδ.1])
    push_cast; rw [pow_succ]; nlinarith [hδ.1]

/-- **Tao's Spread Lemma**: for any `r`-spread family `𝒜` of subsets of size at most `k` on a
finite ground type, if `0 < δ`, `(β : ℝ) * δ ≤ 1`, and `1 < r * δ`, then a `(β * δ)`-biased
random subset `W` contains at least one member of `𝒜` with probability at least
`1 - k * (2 / log₂(r * δ)) ^ β`. -/
theorem spread_lemma {k β : ℕ} {r δ : ℝ} {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.IsRSpread r) (hk : ∀ F ∈ 𝒜, #F ≤ k)
    (hδ : 0 < δ) (hβδ : (β : ℝ) * δ ≤ 1) (hrδ : 1 < r * δ) :
    1 - (k : ℝ) * (2 / Real.logb 2 (r * δ)) ^ β ≤
      pBiasedMeasure ((β : ℝ) * δ) {W : Finset α | ∃ F ∈ 𝒜, F ⊆ W} := by
  classical
  set ℱ : Set (Finset α) := {W : Finset α | ∃ F ∈ 𝒜, F ⊆ W}
  obtain ⟨hr, h𝒜_ne, h𝒜_sp⟩ := Finset.isRSpread_iff.mp h𝒜
  have hlogb_pos : 0 < Real.logb 2 (r * δ) := Real.logb_pos one_lt_two hrδ
  have hterm_nonneg : 0 ≤ (k : ℝ) * (2 / Real.logb 2 (r * δ)) ^ β := by positivity
  have hβδ_Icc : (β : ℝ) * δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hβδ⟩
  rcases β.eq_zero_or_pos with rfl | hβ_pos
  · by_cases hemp : (∅ : Finset α) ∈ 𝒜
    · rw [show ℱ = Set.univ from Set.eq_univ_of_forall fun W ↦ ⟨∅, hemp, Finset.empty_subset W⟩,
        pBiasedMeasure_univ]; linarith
    · obtain ⟨F₀, hF₀⟩ := h𝒜_ne
      have hk_pos : 1 ≤ k := (Finset.nonempty_iff_ne_empty.mpr
        (fun hEq ↦ hemp (hEq ▸ hF₀))).card_pos.trans_le (hk F₀ hF₀)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hm_nonneg := pBiasedMeasure_nonneg hβδ_Icc ℱ
      simp only [pow_zero, mul_one]; linarith
  · rcases eq_or_lt_of_le hβδ with hβδ_eq | hβδ_lt
    · obtain ⟨F₀, hF₀⟩ := h𝒜_ne
      have huniv_mem : Finset.univ ∈ ℱ := ⟨F₀, hF₀, Finset.subset_univ F₀⟩
      simp only [hβδ_eq, pBiasedMeasure_one, huniv_mem, ↓reduceIte]; linarith
    · have hβ_ge1 : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ_pos
      have hδ_lt1 : δ < 1 := by nlinarith
      let q₀ : Finset α → ℝ := fun X ↦ if X ∈ 𝒜 then (#𝒜 : ℝ)⁻¹ else 0
      have h𝒜_pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr h𝒜_ne.card_pos
      have hq₀_nonneg : ∀ U, 0 ≤ q₀ U := fun U ↦ by
        dsimp only [q₀]; split_ifs; exacts [inv_nonneg.mpr h𝒜_pos.le, le_rfl]
      have hq₀_sum : ∑ U : Finset α, q₀ U = 1 := by
        dsimp only [q₀]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h𝒜_pos.ne']
      have hq₀_sp : ∀ S : Finset α,
          (∑ U ∈ Finset.univ.filter (S ⊆ ·), q₀ U) ≤ r⁻¹ ^ #S := fun S ↦ by
        dsimp only [q₀]
        rw [← Finset.sum_filter, show (Finset.univ.filter (S ⊆ ·)).filter (· ∈ 𝒜) = 𝒜.starAt S by
          ext U; simp [and_comm], Finset.sum_const, nsmul_eq_mul]
        exact (div_le_iff₀ h𝒜_pos).mpr (h𝒜_sp S)
      have hℰ_eq : {U : Finset α | ∃ X, q₀ X ≠ 0 ∧ X ⊆ U} = ℱ := by
        ext U; simp only [Set.mem_ofPred_eq, ℱ, q₀]
        refine ⟨fun ⟨X, hXne, hXU⟩ ↦ ?_,
          fun ⟨F, hF, hFU⟩ ↦ ⟨F, by simp [hF, h𝒜_pos.ne'], hFU⟩⟩
        by_cases hX𝒜 : X ∈ 𝒜
        · exact ⟨X, hX𝒜, hXU⟩
        · simp [hX𝒜] at hXne
      have hq₀_card : ∑ X : Finset α, q₀ X * (#X : ℝ) ≤ (k : ℝ) :=
        calc ∑ X : Finset α, q₀ X * (#X : ℝ)
            ≤ ∑ X : Finset α, q₀ X * (k : ℝ) := Finset.sum_le_sum fun X _ ↦ by
              by_cases hX : X ∈ 𝒜
              · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk X hX) (hq₀_nonneg X)
              · simp [q₀, hX]
          _ = (k : ℝ) := by rw [← Finset.sum_mul, hq₀_sum, one_mul]
      have hiter := one_sub_pBiasedMeasure_one_sub_pow_le_of_spread_weight hr ⟨hδ, hδ_lt1⟩ hrδ β
        hq₀_nonneg hq₀_sum hq₀_sp
      rw [hℰ_eq] at hiter
      have hmul := mul_le_mul_of_nonneg_left hq₀_card
        (pow_nonneg (div_nonneg zero_le_two hlogb_pos.le) β)
      have hiter' : 1 - (k : ℝ) * (2 / Real.logb 2 (r * δ)) ^ β ≤
          pBiasedMeasure (1 - (1 - δ) ^ β) ℱ := by linarith
      have hp_Icc : 1 - (1 - δ) ^ β ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith [hδ_lt1]) (by linarith [hδ])),
          sub_le_self 1 (pow_nonneg (by linarith [hδ_lt1]) β)⟩
      exact hiter'.trans (monotoneOn_pBiasedMeasure (ℱ := ℱ)
        (fun _ _ hsub ⟨F, hF, hFW⟩ ↦ ⟨F, hF, hFW.trans hsub⟩) hp_Icc hβδ_Icc
        (one_sub_pow_le_nat_mul_of_Icc ⟨hδ.le, hδ_lt1.le⟩ β))

end SpreadLemma

end Papers.arxiv_2507_18629
