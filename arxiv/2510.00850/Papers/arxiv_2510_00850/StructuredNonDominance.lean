module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Khalid, Bradley Sturt, "Assortment
   Optimization and the Sample Average Approximation", arXiv:2510.00850 (v1),
   https://arxiv.org/abs/2510.00850v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00850.ParetoStructure

/-!
# Mutual Non-Dominance of Pareto-Structured Chain Cuts

This module formalizes Cases 1–5 of Appendix F of Hassaan Khalid and Bradley Sturt, *Assortment
Optimization and the Sample Average Approximation* (`arXiv:2510.00850v1`), under standard Lean
axioms, proving that no feasible Pareto-structured chain cut dominates another feasible
Pareto-structured chain cut:

1. **Case 1** (`δ (Fin.last _) < δ' (Fin.last _)`): evaluating at the no-purchase assortment
   yields `chainDualObj r σk x δ < chainDualObj r σk x δ'` (`prop_case1`).
2. **Cases 2 and 3** (`δ' (Fin.last _) = δ (Fin.last _)`): simplified objective expansion under
   `PropForward` (`chainDualObj_of_propForward`), non-dominance when `δ'` is smaller at the second
   coordinate (`prop_case2`), tail equality vs. strict increment drop (`tail_eq_or_exists_diff_lt`),
   and non-dominance when `δ'` is at least `δ` at the second coordinate (`prop_case3`).
3. **Case 4** (`δ' (Fin.last _) < δ (Fin.last _)` and `δ' (thresholdIdx r σk δ) < δ' (Fin.last _)`):
   threshold revenue bounds (`case4_threshold_rev_bounds`), interior threshold placement
   (`case4_threshold_mem_interior`), and non-dominance (`prop_case4`).
4. **Case 5** (`δ' (Fin.last _) < δ (Fin.last _)` and `δ' (thresholdIdx r σk δ) = δ' (Fin.last _)`):
   constant-tail chain bounds (`case5_tail_chain_bounds`), interior threshold placement
   (`case5_threshold_mem_interior`), tail objective collapse to `r (prefProduct σk ℓ*)`
   (`case5_tail_sum_eq_rev`), two-regime non-dominance (`prop_case5`), and the combined five-case
   mutual non-dominance theorem (`not_dominatesChainCut_of_isParetoStructured`).

## Main declarations

* `Papers.arxiv_2510_00850.prop_case1`.
* `Papers.arxiv_2510_00850.chainDualObj_of_propForward`,
  `Papers.arxiv_2510_00850.prop_case2`,
  `Papers.arxiv_2510_00850.tail_eq_or_exists_diff_lt`,
  `Papers.arxiv_2510_00850.prop_case3`.
* `Papers.arxiv_2510_00850.case4_threshold_rev_bounds`,
  `Papers.arxiv_2510_00850.case4_threshold_mem_interior`,
  `Papers.arxiv_2510_00850.prop_case4`.
* `Papers.arxiv_2510_00850.case5_tail_chain_bounds`,
  `Papers.arxiv_2510_00850.case5_threshold_mem_interior`,
  `Papers.arxiv_2510_00850.case5_tail_sum_eq_rev`,
  `Papers.arxiv_2510_00850.prop_case5`,
  `Papers.arxiv_2510_00850.not_dominatesChainCut_of_isParetoStructured`.

## Source correspondence

* `\label{appx:sufficient:case1}`, `\label{prop:case1}`: `prop_case1`.
* `\label{appx:sufficient:case2andcase3}`, `\label{prop:case3}`:
  `chainDualObj_of_propForward`, `prop_case2`, `tail_eq_or_exists_diff_lt`, `prop_case3`.
* `\label{appx:sufficient:case4}`, `\label{prop:case4}`:
  `case4_threshold_rev_bounds`, `case4_threshold_mem_interior`, `prop_case4`.
* `\label{appx:sufficient:case5}`,
  `\label{appx:thm:sufficient}`:
  `case5_tail_chain_bounds`, `case5_threshold_mem_interior`, `case5_tail_sum_eq_rev`,
  `prop_case5`, `not_dominatesChainCut_of_isParetoStructured`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_00850

open Finset

/-! ### 1. Private Assortment-Construction and Telescoping Helpers -/

private def prefIndicator {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (S : Finset (Fin (numPreferred σk))) : Fin (N + 1) → ℝ :=
  assortmentIndicator (insert (Fin.last N) (S.image fun ℓ ↦ prefProduct σk ℓ.castSucc))

private lemma prefIndicator_mem_binaryAssortment {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (S : Finset (Fin (numPreferred σk))) :
    prefIndicator σk S ∈ BinaryAssortment N :=
  assortmentIndicator_mem_binaryAssortment_iff.mpr (mem_insert_self _ _)

private lemma prefIndicator_mem_relaxedAssortment {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (S : Finset (Fin (numPreferred σk))) :
    prefIndicator σk S ∈ RelaxedAssortment N :=
  binaryAssortment_subset_relaxedAssortment N (prefIndicator_mem_binaryAssortment σk S)

private lemma prefIndicator_prefProduct_castSucc {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (S : Finset (Fin (numPreferred σk))) (ℓ : Fin (numPreferred σk)) :
    prefIndicator σk S (prefProduct σk ℓ.castSucc) = if ℓ ∈ S then 1 else 0 := by
  simp only [prefIndicator, assortmentIndicator_apply, mem_insert, prefProduct_castSucc_ne_last,
    false_or, mem_image]
  have hinj : Function.Injective (fun m : Fin (numPreferred σk) ↦ prefProduct σk m.castSucc) :=
    (prefProduct_injective σk).comp (Fin.castSucc_injective _)
  have hmem : (∃ m ∈ S, prefProduct σk m.castSucc = prefProduct σk ℓ.castSucc) ↔ ℓ ∈ S :=
    ⟨fun ⟨m, hm, heq⟩ ↦ hinj heq ▸ hm, fun hℓ ↦ ⟨ℓ, hℓ, rfl⟩⟩
  by_cases hℓ : ℓ ∈ S <;> simp [hmem, hℓ]

private lemma chainDualObj_prefIndicator {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (S : Finset (Fin (numPreferred σk)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    chainDualObj r σk (prefIndicator σk S) δ =
      δ (Fin.last (numPreferred σk)) +
        ∑ ℓ ∈ S,
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) := by
  rw [chainDualObj_def]
  congr 1
  have hrew :
      ∑ ℓ : Fin (numPreferred σk),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
            prefIndicator σk S (prefProduct σk ℓ.castSucc) =
        ∑ ℓ : Fin (numPreferred σk),
          if ℓ ∈ S then
            max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)
          else 0 := by
    refine sum_congr rfl fun ℓ _ ↦ ?_
    rw [prefIndicator_prefProduct_castSucc]
    split_ifs <;> ring
  rw [hrew, ← sum_filter]
  have hfilt : univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ ∈ S) = S := by
    ext ℓ
    simp
  rw [hfilt]

private lemma not_dominatesChainCut_of_lt {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N)
    (hlt : chainDualObj r σk x δ < chainDualObj r σk x δ') :
    ¬ DominatesChainCut r σk δ' δ := by
  intro hdom
  exact not_le_of_gt hlt ((dominatesChainCut_iff.mp hdom).1 x hx)

private lemma sum_Ico_nat_sub (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (g (k + 1) - g k) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [← insert_Ico_right_eq_Ico_add_one hm, sum_insert right_notMem_Ico, ih]
    ring

private lemma sum_filter_Ico_sub_eq {L : ℕ} (f : Fin (L + 1) → ℝ)
    {a b : Fin (L + 1)} (hab : a ≤ b) :
    ∑ ℓ ∈ univ.filter (fun ℓ : Fin L ↦ a ≤ ℓ.castSucc ∧ ℓ.castSucc < b),
        (f ℓ.succ - f ℓ.castSucc) =
      f b - f a := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < L + 1 then f ⟨k, hk⟩ else 0
  have hbij :
      ∑ ℓ ∈ univ.filter (fun ℓ : Fin L ↦ a ≤ ℓ.castSucc ∧ ℓ.castSucc < b),
          (f ℓ.succ - f ℓ.castSucc) =
        ∑ k ∈ Ico a.val b.val, (g (k + 1) - g k) := by
    refine sum_bij (fun ℓ _ ↦ ℓ.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
    · intro ℓ hℓ
      have hmem := (mem_filter.mp hℓ).2
      exact mem_Ico.mpr ⟨Fin.le_def.mp hmem.1, Fin.lt_def.mp hmem.2⟩
    · intro k hk
      have hk_mem := mem_Ico.mp hk
      have hkL : k < L := Nat.lt_of_lt_of_le hk_mem.2 (Nat.le_of_lt_succ b.isLt)
      refine ⟨⟨k, hkL⟩, mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr hk_mem.1,
        Fin.lt_def.mpr hk_mem.2⟩, rfl⟩
    · intro ℓ _
      have h1 : ℓ.val + 1 < L + 1 := Nat.succ_lt_succ ℓ.isLt
      have h0 : ℓ.val < L + 1 := Nat.lt_succ_of_lt ℓ.isLt
      simp only [g, h1, h0, ↓reduceDIte]
      rfl
  rw [hbij, sum_Ico_nat_sub g (Fin.le_def.mp hab)]
  simp only [g, b.isLt, a.isLt, ↓reduceDIte, Fin.eta]

/-! ### 2. Case 1: Strict Inequality at the Terminal Coordinate -/

/-- If `δ (Fin.last (numPreferred σk)) < δ' (Fin.last (numPreferred σk))`, then `δ'` does not
dominate `δ`. -/
theorem prop_case1 {N : ℕ} (r : Fin (N + 1) → ℝ) {σk : Equiv.Perm (Fin (N + 1))}
    {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hlast : δ (Fin.last (numPreferred σk)) < δ' (Fin.last (numPreferred σk))) :
    ¬ DominatesChainCut r σk δ' δ := by
  refine not_dominatesChainCut_of_lt (prefIndicator_mem_relaxedAssortment σk ∅) ?_
  rw [chainDualObj_prefIndicator, chainDualObj_prefIndicator, sum_empty, sum_empty, add_zero,
    add_zero]
  exact hlast

/-! ### 3. Cases 2 and 3: Equal Terminal Coordinates -/

/-- When `1 ≤ numPreferred σk` and `PropForward r σk δHat` holds, the first summand of
`chainDualObj r σk x δHat` simplifies to
`(r (prefProduct σk 0) - δHat ⟨1, Nat.succ_lt_succ hLk⟩) * x (prefProduct σk 0)`. -/
theorem chainDualObj_of_propForward {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δHat : Fin (numPreferred σk + 1) → ℝ} (hfwd : PropForward r σk δHat)
    (x : Fin (N + 1) → ℝ) :
    chainDualObj r σk x δHat =
      δHat (Fin.last (numPreferred σk)) +
        (r (prefProduct σk 0) - δHat ⟨1, Nat.succ_lt_succ hLk⟩) * x (prefProduct σk 0) +
        ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ 0 < ℓ.val),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δHat ℓ.castSucc) -
            (δHat ℓ.succ - δHat ℓ.castSucc)) * x (prefProduct σk ℓ.castSucc) := by
  let idx0 : Fin (numPreferred σk) := ⟨0, hLk⟩
  have huniv :
      (univ : Finset (Fin (numPreferred σk))) =
        insert idx0 (univ.filter fun ℓ : Fin (numPreferred σk) ↦ 0 < ℓ.val) := by
    ext ℓ
    simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff]
    rcases Nat.eq_zero_or_pos ℓ.val with h0 | hpos
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr hpos
  have hnot : idx0 ∉ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ 0 < ℓ.val) := by
    simp [idx0]
  have hcast0 : idx0.castSucc = 0 := Fin.ext rfl
  have hsucc0 : idx0.succ = ⟨1, Nat.succ_lt_succ hLk⟩ := Fin.ext rfl
  have hmax : max 0 (r (prefProduct σk 0) - δHat 0) = r (prefProduct σk 0) - δHat 0 :=
    max_eq_right (sub_nonneg.mpr (propForward_iff.mp hfwd))
  have hsum :
      ∑ ℓ : Fin (numPreferred σk),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δHat ℓ.castSucc) -
            (δHat ℓ.succ - δHat ℓ.castSucc)) * x (prefProduct σk ℓ.castSucc) =
        (r (prefProduct σk 0) - δHat ⟨1, Nat.succ_lt_succ hLk⟩) * x (prefProduct σk 0) +
          ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ 0 < ℓ.val),
            (max 0 (r (prefProduct σk ℓ.castSucc) - δHat ℓ.castSucc) -
              (δHat ℓ.succ - δHat ℓ.castSucc)) * x (prefProduct σk ℓ.castSucc) := by
    conv_lhs => rw [huniv]
    rw [sum_insert hnot, hcast0, hsucc0, hmax]
    ring
  rw [chainDualObj_def, hsum, ← add_assoc]

/-- If `1 ≤ numPreferred σk`, both `δ` and `δ'` satisfy `PropForward`, their terminal coordinates
coincide, and `δ' ⟨1, Nat.succ_lt_succ hLk⟩ < δ ⟨1, Nat.succ_lt_succ hLk⟩`, then `δ'` does not
dominate `δ`. -/
theorem prop_case2 {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    (hLk : 1 ≤ numPreferred σk) {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hfwd : PropForward r σk δ) (hfwd' : PropForward r σk δ')
    (hlast : δ' (Fin.last (numPreferred σk)) = δ (Fin.last (numPreferred σk)))
    (h2 : δ' ⟨1, Nat.succ_lt_succ hLk⟩ < δ ⟨1, Nat.succ_lt_succ hLk⟩) :
    ¬ DominatesChainCut r σk δ' δ := by
  let idx0 : Fin (numPreferred σk) := ⟨0, hLk⟩
  let x := prefIndicator σk {idx0}
  refine not_dominatesChainCut_of_lt (prefIndicator_mem_relaxedAssortment σk {idx0}) ?_
  have hx0 : x (prefProduct σk 0) = 1 := by
    have h0 : (0 : Fin (numPreferred σk + 1)) = idx0.castSucc := Fin.ext rfl
    rw [h0]
    simp [x, prefIndicator_prefProduct_castSucc]
  have htail_zero : ∀ d : Fin (numPreferred σk + 1) → ℝ,
      ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ 0 < ℓ.val),
        (max 0 (r (prefProduct σk ℓ.castSucc) - d ℓ.castSucc) - (d ℓ.succ - d ℓ.castSucc)) *
          x (prefProduct σk ℓ.castSucc) = 0 := fun d ↦ by
    refine sum_eq_zero fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ idx0 := fun h ↦ by
      have hpos := (mem_filter.mp hℓ).2
      rw [h] at hpos
      exact lt_irrefl 0 hpos
    simp [x, prefIndicator_prefProduct_castSucc, hne]
  rw [chainDualObj_of_propForward hLk hfwd x, chainDualObj_of_propForward hLk hfwd' x,
    hx0, htail_zero δ, htail_zero δ']
  linarith

/-- If `1 ≤ numPreferred σk`, `δ' (Fin.last (numPreferred σk)) = δ (Fin.last (numPreferred σk))`,
and `δ ⟨1, Nat.succ_lt_succ hLk⟩ ≤ δ' ⟨1, Nat.succ_lt_succ hLk⟩`, then either `δ` and `δ'` agree at
every positive index or `δ' ℓ.succ - δ' ℓ.castSucc < δ ℓ.succ - δ ℓ.castSucc` at some positive
index `ℓ : Fin (numPreferred σk)`. -/
theorem tail_eq_or_exists_diff_lt {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))}
    (hLk : 1 ≤ numPreferred σk) {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hlast : δ' (Fin.last (numPreferred σk)) = δ (Fin.last (numPreferred σk)))
    (h2 : δ ⟨1, Nat.succ_lt_succ hLk⟩ ≤ δ' ⟨1, Nat.succ_lt_succ hLk⟩) :
    (∀ ℓ : Fin (numPreferred σk + 1), 0 < ℓ.val → δ ℓ = δ' ℓ) ∨
      ∃ ℓ : Fin (numPreferred σk),
        0 < ℓ.val ∧ δ' ℓ.succ - δ' ℓ.castSucc < δ ℓ.succ - δ ℓ.castSucc := by
  refine or_iff_not_imp_right.mpr fun hno ↦ ?_
  push Not at hno
  let a : Fin (numPreferred σk + 1) := ⟨1, Nat.succ_lt_succ hLk⟩
  let b : Fin (numPreferred σk + 1) := Fin.last (numPreferred σk)
  let S₁ : Finset (Fin (numPreferred σk)) := univ.filter fun ℓ ↦ 0 < ℓ.val
  have hS₁_eq :
      S₁ = univ.filter (fun ℓ : Fin (numPreferred σk) ↦ a ≤ ℓ.castSucc ∧ ℓ.castSucc < b) := by
    ext ℓ
    simp only [S₁, a, b, mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_castSucc,
      Fin.castSucc_lt_last, and_true]
    omega
  have hab : a ≤ b := Fin.le_last a
  have htel_δ : ∑ ℓ ∈ S₁, (δ ℓ.succ - δ ℓ.castSucc) = δ b - δ a := by
    rw [hS₁_eq]
    exact sum_filter_Ico_sub_eq δ hab
  have htel_δ' : ∑ ℓ ∈ S₁, (δ' ℓ.succ - δ' ℓ.castSucc) = δ' b - δ' a := by
    rw [hS₁_eq]
    exact sum_filter_Ico_sub_eq δ' hab
  have hnonneg : ∀ ℓ ∈ S₁, 0 ≤ (δ' ℓ.succ - δ' ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc) :=
    fun ℓ hℓ ↦ sub_nonneg.mpr (hno ℓ (mem_filter.mp hℓ).2)
  have hsum_nonpos :
      ∑ ℓ ∈ S₁, ((δ' ℓ.succ - δ' ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) ≤ 0 := by
    rw [sum_sub_distrib, htel_δ', htel_δ]
    have hb_eq : δ' b = δ b := hlast
    have ha_le : δ a ≤ δ' a := h2
    linarith
  have hsum_zero :
      ∑ ℓ ∈ S₁, ((δ' ℓ.succ - δ' ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) = 0 :=
    le_antisymm hsum_nonpos (sum_nonneg hnonneg)
  have hdiff_eq : ∀ ℓ ∈ S₁, δ' ℓ.succ - δ' ℓ.castSucc = δ ℓ.succ - δ ℓ.castSucc := fun ℓ hℓ ↦
    sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero ℓ hℓ)
  have ha_eq : δ a = δ' a := by
    have h1 := hsum_zero
    rw [sum_sub_distrib, htel_δ', htel_δ] at h1
    have hb_eq : δ' b = δ b := hlast
    linarith
  have hnat : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmL : m < numPreferred σk + 1),
      δ ⟨m, hmL⟩ = δ' ⟨m, hmL⟩ := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro hmL
      exact ha_eq
    | succ k hk ih =>
      intro hk1L
      have hkL : k < numPreferred σk := Nat.lt_of_succ_lt_succ hk1L
      let ℓk : Fin (numPreferred σk) := ⟨k, hkL⟩
      have hmem : ℓk ∈ S₁ := mem_filter.mpr ⟨mem_univ _, Nat.lt_of_lt_of_le zero_lt_one hk⟩
      have hd := hdiff_eq ℓk hmem
      have hih : δ ℓk.castSucc = δ' ℓk.castSucc := ih (Nat.lt_succ_of_lt hkL)
      have hsucc : ℓk.succ = ⟨k + 1, hk1L⟩ := Fin.ext rfl
      rw [← hsucc]
      linarith
  intro ℓ hpos
  exact hnat ℓ.val (Nat.succ_le_of_lt hpos) ℓ.isLt

/-- If `1 ≤ numPreferred σk`, `δ' ∈ ChainDualFeasible r σk`, `δ` satisfies `PropForward` and
`PropGap`, `δ'` satisfies `PropForward`, their terminal coordinates coincide, and
`δ ⟨1, Nat.succ_lt_succ hLk⟩ ≤ δ' ⟨1, Nat.succ_lt_succ hLk⟩`, then `δ'` does not dominate `δ`. -/
theorem prop_case3 {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    (hLk : 1 ≤ numPreferred σk) {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hδ' : δ' ∈ ChainDualFeasible r σk) (hfwd : PropForward r σk δ) (hgap : PropGap r σk δ)
    (hfwd' : PropForward r σk δ')
    (hlast : δ' (Fin.last (numPreferred σk)) = δ (Fin.last (numPreferred σk)))
    (h2 : δ ⟨1, Nat.succ_lt_succ hLk⟩ ≤ δ' ⟨1, Nat.succ_lt_succ hLk⟩) :
    ¬ DominatesChainCut r σk δ' δ := by
  rcases tail_eq_or_exists_diff_lt hLk hlast h2 with htail | ⟨ℓStar, hpos, hdiff⟩
  · intro hdom
    obtain ⟨xBar, _, hlt⟩ := (dominatesChainCut_iff.mp hdom).2
    have heq : chainDualObj r σk xBar δ = chainDualObj r σk xBar δ' := by
      rw [chainDualObj_of_propForward hLk hfwd xBar, chainDualObj_of_propForward hLk hfwd' xBar,
        hlast, htail ⟨1, Nat.succ_lt_succ hLk⟩ one_pos]
      congr 1
      refine sum_congr rfl fun ℓ hℓ ↦ ?_
      have hp : 0 < ℓ.val := (mem_filter.mp hℓ).2
      rw [htail ℓ.castSucc hp, htail ℓ.succ (Nat.succ_pos _)]
    exact lt_irrefl _ (heq ▸ hlt)
  · refine not_dominatesChainCut_of_lt (prefIndicator_mem_relaxedAssortment σk {ℓStar}) ?_
    have hmono' : Monotone δ' := (mem_chainDualFeasible_iff.mp hδ').2.1
    have hnonneg' : 0 ≤ δ' ℓStar.succ - δ' ℓStar.castSucc :=
      sub_nonneg.mpr (hmono' (Fin.castSucc_le_succ ℓStar))
    have hne_δ : δ ℓStar.castSucc ≠ δ ℓStar.succ := by linarith
    have hrev_le : r (prefProduct σk ℓStar.castSucc) ≤ δ ℓStar.castSucc := by
      by_contra! hlt_rev
      exact hne_δ (propGap_iff.mp hgap ℓStar hpos hlt_rev)
    have hobj_δ :
        chainDualObj r σk (prefIndicator σk {ℓStar}) δ =
          δ (Fin.last (numPreferred σk)) - (δ ℓStar.succ - δ ℓStar.castSucc) := by
      rw [chainDualObj_prefIndicator, sum_singleton, max_eq_left (sub_nonpos.mpr hrev_le)]
      ring
    have hobj_δ' :
        δ (Fin.last (numPreferred σk)) - (δ' ℓStar.succ - δ' ℓStar.castSucc) ≤
          chainDualObj r σk (prefIndicator σk {ℓStar}) δ' := by
      rw [chainDualObj_prefIndicator, sum_singleton, hlast]
      have h0 : 0 ≤ max 0 (r (prefProduct σk ℓStar.castSucc) - δ' ℓStar.castSucc) :=
        le_max_left _ _
      linarith
    linarith

/-! ### 4. Case 4: Smaller Terminal Coordinate with Strict Gap at Threshold -/

/-- Under `δ, δ' ∈ ChainDualFeasible r σk`, `PropReverse r σk δ`, and
`δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))`, the threshold index
`ℓ* = thresholdIdx r σk δ` satisfies `δ' ℓ* < δ ℓ* ≤ r (prefProduct σk ℓ*)`. -/
theorem case4_threshold_rev_bounds {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (hδ' : δ' ∈ ChainDualFeasible r σk)
    (hrev : PropReverse r σk δ)
    (hlast : δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))) :
    δ' (thresholdIdx r σk δ) < δ (thresholdIdx r σk δ) ∧
      δ (thresholdIdx r σk δ) ≤ r (prefProduct σk (thresholdIdx r σk δ)) := by
  have hle' : δ' (thresholdIdx r σk δ) ≤ δ' (Fin.last (numPreferred σk)) :=
    (mem_chainDualFeasible_iff.mp hδ').2.1 (Fin.le_last _)
  have heq : δ (thresholdIdx r σk δ) = δ (Fin.last (numPreferred σk)) :=
    propReverse_iff.mp hrev (thresholdIdx r σk δ) le_rfl
  exact ⟨by linarith, thresholdIdx_le_prefRev r σk hδ⟩

/-- Under `IsAssortmentRevenue r`, `δ, δ' ∈ ChainDualFeasible r σk`, `PropNotSpecial r σk δ`,
`PropReverse r σk δ`, and `δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))`, the
threshold index `thresholdIdx r σk δ` lies strictly between `0` and `numPreferred σk`. -/
theorem case4_threshold_mem_interior {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (hδ : δ ∈ ChainDualFeasible r σk)
    (hδ' : δ' ∈ ChainDualFeasible r σk) (hnot : PropNotSpecial r σk δ)
    (hrev : PropReverse r σk δ)
    (hlast : δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))) :
    0 < (thresholdIdx r σk δ).val ∧ (thresholdIdx r σk δ).val < numPreferred σk := by
  have hpos_idx : 0 < (thresholdIdx r σk δ).val := Fin.lt_def.mp (propNotSpecial_iff.mp hnot)
  obtain ⟨hlt_δ, hle_r⟩ := case4_threshold_rev_bounds hδ hδ' hrev hlast
  have hnonneg' : 0 ≤ δ' (thresholdIdx r σk δ) := ChainDualFeasible.nonneg hδ' _
  have hne_last : thresholdIdx r σk δ ≠ Fin.last (numPreferred σk) := by
    intro heq
    rw [heq, prefProduct_last, hr.last_eq_zero] at hle_r
    have hnonneg_last : 0 ≤ δ' (Fin.last (numPreferred σk)) := heq ▸ hnonneg'
    have hlt_last : δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk)) :=
      heq ▸ hlt_δ
    linarith
  have hlt_last : thresholdIdx r σk δ < Fin.last (numPreferred σk) :=
    lt_of_le_of_ne (Fin.le_last _) hne_last
  exact ⟨hpos_idx, Fin.lt_def.mp hlt_last⟩

/-- If `δ, δ' ∈ ChainDualFeasible r σk` both satisfy `IsParetoStructured`,
`δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))`, and
`δ' (thresholdIdx r σk δ) < δ' (Fin.last (numPreferred σk))`, then `δ'` does not dominate `δ`. -/
theorem prop_case4 {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ δ' : Fin (numPreferred σk + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (hδ : δ ∈ ChainDualFeasible r σk) (hδ' : δ' ∈ ChainDualFeasible r σk)
    (hS : IsParetoStructured r σk δ) (hS' : IsParetoStructured r σk δ')
    (hlast : δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk)))
    (hT : δ' (thresholdIdx r σk δ) < δ' (Fin.last (numPreferred σk))) :
    ¬ DominatesChainCut r σk δ' δ := by
  obtain ⟨hnot, _, _, hrev⟩ := isParetoStructured_iff.mp hS
  obtain ⟨_, _, hgap', _⟩ := isParetoStructured_iff.mp hS'
  obtain ⟨hlt_δ, hle_r⟩ := case4_threshold_rev_bounds hδ hδ' hrev hlast
  obtain ⟨hpos_val, hlt_val⟩ := case4_threshold_mem_interior hr hδ hδ' hnot hrev hlast
  let ℓ₀ : Fin (numPreferred σk) := ⟨(thresholdIdx r σk δ).val, hlt_val⟩
  have hcast : ℓ₀.castSucc = thresholdIdx r σk δ := Fin.ext rfl
  refine not_dominatesChainCut_of_lt (prefIndicator_mem_relaxedAssortment σk {ℓ₀}) ?_
  have hlt_r' : δ' ℓ₀.castSucc < r (prefProduct σk ℓ₀.castSucc) := by
    rw [hcast]
    exact hlt_δ.trans_le hle_r
  have hsucc_eq' : δ' ℓ₀.castSucc = δ' ℓ₀.succ :=
    propGap_iff.mp hgap' ℓ₀ hpos_val hlt_r'
  have hobj_δ' :
      chainDualObj r σk (prefIndicator σk {ℓ₀}) δ' =
        δ' (Fin.last (numPreferred σk)) +
          r (prefProduct σk (thresholdIdx r σk δ)) - δ' (thresholdIdx r σk δ) := by
    rw [chainDualObj_prefIndicator, sum_singleton, max_eq_right (sub_nonneg.mpr hlt_r'.le),
      ← hsucc_eq', hcast]
    ring
  have hδ_cast : δ ℓ₀.castSucc = δ (Fin.last (numPreferred σk)) :=
    propReverse_iff.mp hrev ℓ₀.castSucc (hcast ▸ le_rfl)
  have hδ_succ : δ ℓ₀.succ = δ (Fin.last (numPreferred σk)) :=
    propReverse_iff.mp hrev ℓ₀.succ (hcast ▸ Fin.castSucc_le_succ ℓ₀)
  have hle_r_cast : δ ℓ₀.castSucc ≤ r (prefProduct σk ℓ₀.castSucc) := hcast ▸ hle_r
  have hobj_δ :
      chainDualObj r σk (prefIndicator σk {ℓ₀}) δ =
        r (prefProduct σk (thresholdIdx r σk δ)) := by
    rw [chainDualObj_prefIndicator, sum_singleton, max_eq_right (sub_nonneg.mpr hle_r_cast),
      hδ_cast, hδ_succ, hcast]
    ring
  rw [hobj_δ, hobj_δ']
  linarith

/-! ### 5. Case 5: Smaller Terminal Coordinate with Flat Tail at Threshold -/

/-- Under `δ, δ' ∈ ChainDualFeasible r σk`, `PropReverse r σk δ`,
`δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))`, and
`δ' (thresholdIdx r σk δ) = δ' (Fin.last (numPreferred σk))`, both `δ'` and `δ` are constant from
`thresholdIdx r σk δ` through `Fin.last (numPreferred σk)`, with
`δ' (thresholdIdx r σk δ) < δ (thresholdIdx r σk δ) ≤ r (prefProduct σk (thresholdIdx r σk δ))`. -/
theorem case5_tail_chain_bounds {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (hδ' : δ' ∈ ChainDualFeasible r σk)
    (hrev : PropReverse r σk δ)
    (hlast : δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk)))
    (hT : δ' (thresholdIdx r σk δ) = δ' (Fin.last (numPreferred σk))) :
    (∀ ℓ : Fin (numPreferred σk + 1),
        thresholdIdx r σk δ ≤ ℓ → δ' ℓ = δ' (Fin.last (numPreferred σk))) ∧
      (∀ ℓ : Fin (numPreferred σk + 1),
        thresholdIdx r σk δ ≤ ℓ → δ ℓ = δ (Fin.last (numPreferred σk))) ∧
      δ' (thresholdIdx r σk δ) < δ (thresholdIdx r σk δ) ∧
      δ (thresholdIdx r σk δ) ≤ r (prefProduct σk (thresholdIdx r σk δ)) := by
  have hmono' : Monotone δ' := (mem_chainDualFeasible_iff.mp hδ').2.1
  have hflat' : ∀ ℓ : Fin (numPreferred σk + 1),
      thresholdIdx r σk δ ≤ ℓ → δ' ℓ = δ' (Fin.last (numPreferred σk)) := fun ℓ hle ↦
    le_antisymm (hmono' (Fin.le_last ℓ)) (hT ▸ hmono' hle)
  have hflat : ∀ ℓ : Fin (numPreferred σk + 1),
      thresholdIdx r σk δ ≤ ℓ → δ ℓ = δ (Fin.last (numPreferred σk)) :=
    propReverse_iff.mp hrev
  have hlt : δ' (thresholdIdx r σk δ) < δ (thresholdIdx r σk δ) := by
    rw [hT, hflat _ le_rfl]
    exact hlast
  exact ⟨hflat', hflat, hlt, thresholdIdx_le_prefRev r σk hδ⟩

/-- Under `IsAssortmentRevenue r`, `δ, δ' ∈ ChainDualFeasible r σk`, `PropNotSpecial r σk δ`, and
`δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))`, the threshold index
`thresholdIdx r σk δ` lies strictly between `0` and `numPreferred σk`. -/
theorem case5_threshold_mem_interior {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (hδ : δ ∈ ChainDualFeasible r σk)
    (hδ' : δ' ∈ ChainDualFeasible r σk) (hnot : PropNotSpecial r σk δ)
    (hlast : δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))) :
    0 < (thresholdIdx r σk δ).val ∧ (thresholdIdx r σk δ).val < numPreferred σk := by
  have hpos_last : 0 < δ (Fin.last (numPreferred σk)) :=
    (ChainDualFeasible.nonneg hδ' _).trans_lt hlast
  exact ⟨Fin.lt_def.mp (propNotSpecial_iff.mp hnot),
    Fin.lt_def.mp (thresholdIdx_lt_last_of_pos hr σk hδ hpos_last)⟩

/-- Under `IsAssortmentRevenue r`, `δ, δ' ∈ ChainDualFeasible r σk`, `PropReverse r σk δ`,
`δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))`, and
`δ' (thresholdIdx r σk δ) = δ' (Fin.last (numPreferred σk))`, for every vector
`x : Fin (N + 1) → ℝ` with `x (prefProduct σk (thresholdIdx r σk δ)) = 1` and
`x (prefProduct σk ℓ.castSucc) = 0` for all `thresholdIdx r σk δ < ℓ.castSucc`, the tail portion
of `chainDualObj` from `thresholdIdx r σk δ` onward equals
`r (prefProduct σk (thresholdIdx r σk δ))` for both `δ` and `δ'`. -/
theorem case5_tail_sum_eq_rev {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (hδ : δ ∈ ChainDualFeasible r σk)
    (hδ' : δ' ∈ ChainDualFeasible r σk) (hrev : PropReverse r σk δ)
    (hlast : δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk)))
    (hT : δ' (thresholdIdx r σk δ) = δ' (Fin.last (numPreferred σk)))
    {x : Fin (N + 1) → ℝ} (hx_eq : x (prefProduct σk (thresholdIdx r σk δ)) = 1)
    (hx_zero : ∀ ℓ : Fin (numPreferred σk),
      thresholdIdx r σk δ < ℓ.castSucc → x (prefProduct σk ℓ.castSucc) = 0) :
    (δ (Fin.last (numPreferred σk)) +
        ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ thresholdIdx r σk δ ≤ ℓ.castSucc),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc) =
      r (prefProduct σk (thresholdIdx r σk δ))) ∧
      (δ' (Fin.last (numPreferred σk)) +
          ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ thresholdIdx r σk δ ≤ ℓ.castSucc),
            (max 0 (r (prefProduct σk ℓ.castSucc) - δ' ℓ.castSucc) -
              (δ' ℓ.succ - δ' ℓ.castSucc)) * x (prefProduct σk ℓ.castSucc) =
        r (prefProduct σk (thresholdIdx r σk δ))) := by
  obtain ⟨hflat', hflat, hlt_δ, hle_r⟩ := case5_tail_chain_bounds hδ hδ' hrev hlast hT
  have hpos_last : 0 < δ (Fin.last (numPreferred σk)) :=
    (ChainDualFeasible.nonneg hδ' _).trans_lt hlast
  have hlt_last : (thresholdIdx r σk δ).val < numPreferred σk :=
    Fin.lt_def.mp (thresholdIdx_lt_last_of_pos hr σk hδ hpos_last)
  let ℓ₀ : Fin (numPreferred σk) := ⟨(thresholdIdx r σk δ).val, hlt_last⟩
  have hcast : ℓ₀.castSucc = thresholdIdx r σk δ := Fin.ext rfl
  have hmem₀ : ℓ₀ ∈ univ.filter
      (fun ℓ : Fin (numPreferred σk) ↦ thresholdIdx r σk δ ≤ ℓ.castSucc) :=
    mem_filter.mpr ⟨mem_univ _, hcast ▸ le_rfl⟩
  have heval : ∀ (d : Fin (numPreferred σk + 1) → ℝ)
      (hfl : ∀ ℓ : Fin (numPreferred σk + 1),
        thresholdIdx r σk δ ≤ ℓ → d ℓ = d (Fin.last (numPreferred σk)))
      (hd_le : d (thresholdIdx r σk δ) ≤ r (prefProduct σk (thresholdIdx r σk δ))),
      d (Fin.last (numPreferred σk)) +
        ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ thresholdIdx r σk δ ≤ ℓ.castSucc),
          (max 0 (r (prefProduct σk ℓ.castSucc) - d ℓ.castSucc) - (d ℓ.succ - d ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc) =
      r (prefProduct σk (thresholdIdx r σk δ)) := by
    intro d hfl hd_le
    rw [sum_eq_single ℓ₀]
    · have hd0 : d ℓ₀.castSucc = d (Fin.last (numPreferred σk)) := hfl _ (hcast ▸ le_rfl)
      have hd1 : d ℓ₀.succ = d (Fin.last (numPreferred σk)) :=
        hfl _ (hcast ▸ Fin.castSucc_le_succ ℓ₀)
      have hd_cast_le : d ℓ₀.castSucc ≤ r (prefProduct σk ℓ₀.castSucc) := hcast ▸ hd_le
      rw [max_eq_right (sub_nonneg.mpr hd_cast_le), hd0, hd1, hcast, hx_eq]
      ring
    · intro ℓ hℓ hne
      have hle_ℓ : thresholdIdx r σk δ ≤ ℓ.castSucc := (mem_filter.mp hℓ).2
      have hne_cast : thresholdIdx r σk δ ≠ ℓ.castSucc := fun heq ↦
        hne (Fin.castSucc_injective _ (heq.symm.trans hcast.symm))
      rw [hx_zero ℓ (lt_of_le_of_ne hle_ℓ hne_cast), mul_zero]
    · intro hnot
      exact absurd hmem₀ hnot
  exact ⟨heval δ hflat hle_r, heval δ' hflat' (hlt_δ.le.trans hle_r)⟩

private lemma case5_obj_insert_threshold {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (hδ : δ ∈ ChainDualFeasible r σk)
    (hδ' : δ' ∈ ChainDualFeasible r σk) (hrev : PropReverse r σk δ)
    (hlast : δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk)))
    (hT : δ' (thresholdIdx r σk δ) = δ' (Fin.last (numPreferred σk)))
    (hlt_val : (thresholdIdx r σk δ).val < numPreferred σk)
    {A : Finset (Fin (numPreferred σk))}
    (hA : ∀ ℓ ∈ A, ℓ.castSucc < thresholdIdx r σk δ) :
    let ℓ₀ : Fin (numPreferred σk) := ⟨(thresholdIdx r σk δ).val, hlt_val⟩
    (chainDualObj r σk (prefIndicator σk (insert ℓ₀ A)) δ =
      r (prefProduct σk (thresholdIdx r σk δ)) +
        ∑ ℓ ∈ A,
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc))) ∧
      (chainDualObj r σk (prefIndicator σk (insert ℓ₀ A)) δ' =
        r (prefProduct σk (thresholdIdx r σk δ)) +
          ∑ ℓ ∈ A,
            (max 0 (r (prefProduct σk ℓ.castSucc) - δ' ℓ.castSucc) -
              (δ' ℓ.succ - δ' ℓ.castSucc))) := by
  intro ℓ₀
  have hcast₀ : ℓ₀.castSucc = thresholdIdx r σk δ := Fin.ext rfl
  let x := prefIndicator σk (insert ℓ₀ A)
  have hx_eq : x (prefProduct σk (thresholdIdx r σk δ)) = 1 := by
    rw [← hcast₀]
    simp [x, prefIndicator_prefProduct_castSucc]
  have hx_zero : ∀ ℓ : Fin (numPreferred σk),
      thresholdIdx r σk δ < ℓ.castSucc → x (prefProduct σk ℓ.castSucc) = 0 := by
    intro ℓ hgt
    have hne₀ : ℓ ≠ ℓ₀ := fun h ↦ by
      rw [h, hcast₀] at hgt
      exact lt_irrefl _ hgt
    have hnotA : ℓ ∉ A := fun hmem ↦ not_lt_of_ge hgt.le (hA ℓ hmem)
    simp [x, prefIndicator_prefProduct_castSucc, hne₀, hnotA]
  obtain ⟨htail_δ, htail_δ'⟩ := case5_tail_sum_eq_rev hr hδ hδ' hrev hlast hT hx_eq hx_zero
  have hsplit : ∀ d : Fin (numPreferred σk + 1) → ℝ,
      chainDualObj r σk x d =
        (d (Fin.last (numPreferred σk)) +
            ∑ ℓ ∈ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ thresholdIdx r σk δ ≤ ℓ.castSucc),
              (max 0 (r (prefProduct σk ℓ.castSucc) - d ℓ.castSucc) - (d ℓ.succ - d ℓ.castSucc)) *
                x (prefProduct σk ℓ.castSucc)) +
          ∑ ℓ ∈ A,
            (max 0 (r (prefProduct σk ℓ.castSucc) - d ℓ.castSucc) - (d ℓ.succ - d ℓ.castSucc)) := by
    intro d
    rw [chainDualObj_def, add_assoc]
    congr 1
    have hpart := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (numPreferred σk))))
      (p := fun ℓ : Fin (numPreferred σk) ↦ thresholdIdx r σk δ ≤ ℓ.castSucc)
      (f := fun ℓ : Fin (numPreferred σk) ↦
        (max 0 (r (prefProduct σk ℓ.castSucc) - d ℓ.castSucc) - (d ℓ.succ - d ℓ.castSucc)) *
          x (prefProduct σk ℓ.castSucc))
    have hnot_filt :
        univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ¬ thresholdIdx r σk δ ≤ ℓ.castSucc) =
          univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.castSucc < thresholdIdx r σk δ) := by
      ext ℓ
      simp
    rw [hnot_filt] at hpart
    rw [← hpart]
    congr 1
    have hsub :
        A ⊆ univ.filter (fun ℓ : Fin (numPreferred σk) ↦ ℓ.castSucc < thresholdIdx r σk δ) :=
      fun ℓ hℓ ↦ mem_filter.mpr ⟨mem_univ _, hA ℓ hℓ⟩
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun ℓ hℓ ↦ ?_
      have hmem_ins : ℓ ∈ insert ℓ₀ A := mem_insert_of_mem hℓ
      simp [x, prefIndicator_prefProduct_castSucc, hmem_ins]
    · intro ℓ hℓ hnotA
      have hlt_ℓ : ℓ.castSucc < thresholdIdx r σk δ := (mem_filter.mp hℓ).2
      have hne₀ : ℓ ≠ ℓ₀ := fun h ↦ by
        rw [h, hcast₀] at hlt_ℓ
        exact lt_irrefl _ hlt_ℓ
      simp [x, prefIndicator_prefProduct_castSucc, hne₀, hnotA]
  exact ⟨by rw [hsplit δ, htail_δ], by rw [hsplit δ', htail_δ']⟩

/-- If `1 ≤ numPreferred σk`, `δ, δ' ∈ ChainDualFeasible r σk` both satisfy `IsParetoStructured`,
`δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk))`, and
`δ' (thresholdIdx r σk δ) = δ' (Fin.last (numPreferred σk))`, then `δ'` does not dominate `δ`. -/
theorem prop_case5 {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    (hr : IsAssortmentRevenue r) (hLk : 1 ≤ numPreferred σk)
    {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (hδ' : δ' ∈ ChainDualFeasible r σk)
    (hS : IsParetoStructured r σk δ) (hS' : IsParetoStructured r σk δ')
    (hlast : δ' (Fin.last (numPreferred σk)) < δ (Fin.last (numPreferred σk)))
    (hT : δ' (thresholdIdx r σk δ) = δ' (Fin.last (numPreferred σk))) :
    ¬ DominatesChainCut r σk δ' δ := by
  classical
  obtain ⟨hnot, hfwd, hgap, hrev⟩ := isParetoStructured_iff.mp hS
  obtain ⟨_, hfwd', _, _⟩ := isParetoStructured_iff.mp hS'
  obtain ⟨_, _, hlt_δ, _⟩ := case5_tail_chain_bounds hδ hδ' hrev hlast hT
  obtain ⟨hpos_val, hlt_val⟩ := case5_threshold_mem_interior hr hδ hδ' hnot hlast
  let ℓ₀ : Fin (numPreferred σk) := ⟨(thresholdIdx r σk δ).val, hlt_val⟩
  let idx0 : Fin (numPreferred σk) := ⟨0, hLk⟩
  let idx1 : Fin (numPreferred σk + 1) := ⟨1, Nat.succ_lt_succ hLk⟩
  rcases lt_or_ge (δ' idx1) (δ idx1) with h2_lt | h2_ge
  · -- Part 1: δ'₂ < δ₂
    refine not_dominatesChainCut_of_lt
      (prefIndicator_mem_relaxedAssortment σk (insert ℓ₀ {idx0})) ?_
    have hA : ∀ ℓ ∈ ({idx0} : Finset (Fin (numPreferred σk))),
        ℓ.castSucc < thresholdIdx r σk δ := by
      intro ℓ hℓ
      rw [mem_singleton.mp hℓ]
      exact Fin.lt_def.mpr hpos_val
    obtain ⟨hobj_δ, hobj_δ'⟩ :=
      case5_obj_insert_threshold hr hδ hδ' hrev hlast hT hlt_val hA
    have hc0 : idx0.castSucc = 0 := Fin.ext rfl
    have hs0 : idx0.succ = idx1 := Fin.ext rfl
    rw [hobj_δ, hobj_δ', sum_singleton, sum_singleton, hc0, hs0,
      max_eq_right (sub_nonneg.mpr (propForward_iff.mp hfwd)),
      max_eq_right (sub_nonneg.mpr (propForward_iff.mp hfwd'))]
    linarith
  · -- Part 2: δ₂ ≤ δ'₂
    let Mset : Finset (Fin (numPreferred σk)) :=
      univ.filter fun ℓ ↦ idx1 ≤ ℓ.castSucc ∧ ℓ.castSucc < thresholdIdx r σk δ
    let Lset : Finset (Fin (numPreferred σk)) :=
      Mset.filter fun ℓ ↦ δ ℓ.castSucc < δ ℓ.succ
    refine not_dominatesChainCut_of_lt
      (prefIndicator_mem_relaxedAssortment σk (insert ℓ₀ Lset)) ?_
    have hA : ∀ ℓ ∈ Lset, ℓ.castSucc < thresholdIdx r σk δ :=
      fun ℓ hℓ ↦ ((mem_filter.mp (mem_filter.mp hℓ).1).2).2
    obtain ⟨hobj_δ, hobj_δ'⟩ :=
      case5_obj_insert_threshold hr hδ hδ' hrev hlast hT hlt_val hA
    have hidx1_le : idx1 ≤ thresholdIdx r σk δ := Fin.le_def.mpr hpos_val
    have hmono' : Monotone δ' := (mem_chainDualFeasible_iff.mp hδ').2.1
    have hmono : Monotone δ := (mem_chainDualFeasible_iff.mp hδ).2.1
    have hL_sub_M : Lset ⊆ Mset := filter_subset _ _
    have hsum_L_le_M' :
        ∑ ℓ ∈ Lset, (δ' ℓ.succ - δ' ℓ.castSucc) ≤ ∑ ℓ ∈ Mset, (δ' ℓ.succ - δ' ℓ.castSucc) :=
      sum_le_sum_of_subset_of_nonneg hL_sub_M fun ℓ _ _ ↦
        sub_nonneg.mpr (hmono' (Fin.castSucc_le_succ ℓ))
    have htel_M' :
        ∑ ℓ ∈ Mset, (δ' ℓ.succ - δ' ℓ.castSucc) = δ' (thresholdIdx r σk δ) - δ' idx1 :=
      sum_filter_Ico_sub_eq δ' hidx1_le
    have hpref_δ'_ge :
        -(δ' (thresholdIdx r σk δ) - δ' idx1) ≤
          ∑ ℓ ∈ Lset,
            (max 0 (r (prefProduct σk ℓ.castSucc) - δ' ℓ.castSucc) -
              (δ' ℓ.succ - δ' ℓ.castSucc)) := by
      have h1 : -(∑ ℓ ∈ Lset, (δ' ℓ.succ - δ' ℓ.castSucc)) ≤
          ∑ ℓ ∈ Lset,
            (max 0 (r (prefProduct σk ℓ.castSucc) - δ' ℓ.castSucc) -
              (δ' ℓ.succ - δ' ℓ.castSucc)) := by
        rw [← sum_neg_distrib]
        refine sum_le_sum fun ℓ _ ↦ ?_
        have h0 : 0 ≤ max 0 (r (prefProduct σk ℓ.castSucc) - δ' ℓ.castSucc) := le_max_left _ _
        linarith
      linarith
    have hpref_δ_eq :
        ∑ ℓ ∈ Lset,
            (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) -
              (δ ℓ.succ - δ ℓ.castSucc)) =
          -(δ (thresholdIdx r σk δ) - δ idx1) := by
      have hmax0 :
          ∑ ℓ ∈ Lset,
              (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) -
                (δ ℓ.succ - δ ℓ.castSucc)) =
            -(∑ ℓ ∈ Lset, (δ ℓ.succ - δ ℓ.castSucc)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun ℓ hℓ ↦ ?_
        have hM := (mem_filter.mp hℓ).1
        have hlt_step : δ ℓ.castSucc < δ ℓ.succ := (mem_filter.mp hℓ).2
        have hpos_ℓ : 0 < ℓ.val :=
          Nat.lt_of_lt_of_le zero_lt_one (Fin.le_def.mp ((mem_filter.mp hM).2).1)
        have hrev_le : r (prefProduct σk ℓ.castSucc) ≤ δ ℓ.castSucc := by
          by_contra! hlt_rev
          exact hlt_step.ne (propGap_iff.mp hgap ℓ hpos_ℓ hlt_rev)
        rw [max_eq_left (sub_nonpos.mpr hrev_le)]
        ring
      have hL_eq_M :
          ∑ ℓ ∈ Lset, (δ ℓ.succ - δ ℓ.castSucc) = ∑ ℓ ∈ Mset, (δ ℓ.succ - δ ℓ.castSucc) := by
        refine sum_subset hL_sub_M fun ℓ hM hnotL ↦ ?_
        have hle_step : δ ℓ.castSucc ≤ δ ℓ.succ := hmono (Fin.castSucc_le_succ ℓ)
        have hnot_lt : ¬ δ ℓ.castSucc < δ ℓ.succ := fun hlt_step ↦
          hnotL (mem_filter.mpr ⟨hM, hlt_step⟩)
        have heq_step : δ ℓ.castSucc = δ ℓ.succ := le_antisymm hle_step (le_of_not_gt hnot_lt)
        linarith
      have htel_M :
          ∑ ℓ ∈ Mset, (δ ℓ.succ - δ ℓ.castSucc) = δ (thresholdIdx r σk δ) - δ idx1 :=
        sum_filter_Ico_sub_eq δ hidx1_le
      rw [hmax0, hL_eq_M, htel_M]
    rw [hobj_δ, hobj_δ', hpref_δ_eq]
    linarith

/-! ### 6. Combined Five-Case Mutual Non-Dominance Theorem -/

/-- Under `IsAssortmentRevenue r` and `1 ≤ numPreferred σk`, if both `δ` and `δ'` lie in
`ChainDualFeasible r σk` and satisfy `IsParetoStructured r σk`, then `δ'` does not dominate `δ`. -/
theorem not_dominatesChainCut_of_isParetoStructured {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} (hr : IsAssortmentRevenue r) (hLk : 1 ≤ numPreferred σk)
    {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (hδ' : δ' ∈ ChainDualFeasible r σk)
    (hS : IsParetoStructured r σk δ) (hS' : IsParetoStructured r σk δ') :
    ¬ DominatesChainCut r σk δ' δ := by
  rcases lt_trichotomy (δ' (Fin.last (numPreferred σk))) (δ (Fin.last (numPreferred σk))) with
    hlast_lt | hlast_eq | hlast_gt
  · have hle_T : δ' (thresholdIdx r σk δ) ≤ δ' (Fin.last (numPreferred σk)) :=
      (mem_chainDualFeasible_iff.mp hδ').2.1 (Fin.le_last _)
    rcases lt_or_eq_of_le hle_T with hT_lt | hT_eq
    · exact prop_case4 hr hδ hδ' hS hS' hlast_lt hT_lt
    · exact prop_case5 hr hLk hδ hδ' hS hS' hlast_lt hT_eq
  · obtain ⟨_, hfwd, hgap, _⟩ := isParetoStructured_iff.mp hS
    obtain ⟨_, hfwd', _, _⟩ := isParetoStructured_iff.mp hS'
    rcases lt_or_ge (δ' ⟨1, Nat.succ_lt_succ hLk⟩) (δ ⟨1, Nat.succ_lt_succ hLk⟩) with h2_lt | h2_ge
    · exact prop_case2 hLk hfwd hfwd' hlast_eq h2_lt
    · exact prop_case3 hLk hδ' hfwd hgap hfwd' hlast_eq h2_ge
  · exact prop_case1 r hlast_gt

end Papers.arxiv_2510_00850
