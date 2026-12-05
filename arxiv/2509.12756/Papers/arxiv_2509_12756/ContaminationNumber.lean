module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, Mohammed L. Nadji, "The
   Power Contamination Problem on Grids Revisited: Optimality, Combinatorics, and Links to
   Integer Sequences", arXiv:2509.12756, https://arxiv.org/abs/2509.12756. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12756.Structural

/-!
# Section 4: Exact Value of the Power Contamination Number

This module formalizes Section 4 (`\label{sec:value}`, `main.tex:2155-3046`) of El-Mehdi Mehiri and
Mohammed L. Nadji, *"The Power Contamination Problem on Grids Revisited: Optimality,
Combinatorics, and Links to Integer Sequences"* (`arXiv:2509.12756`), under standard Lean axioms.

## Main declarations

- **General lower bound and odd-column canonical structure**:
  `half_add_one_le_card_of_contaminating`, `half_add_one_le_powerContamNumber`,
  `canonical_odd_columns_of_card_eq`.
- **Alternating zig-zag cardinality and constructive upper bounds**:
  `altZigZagWithCornerFinset`, `card_altZigZagWithCornerFinset`, `ncard_altZigZagWithCorner`,
  `isPowerContaminatingSet_altZigZagWithCorner_one`,
  `isPowerContaminatingSet_altZigZagWithCorner_two_even`,
  `isPowerContaminatingSet_altZigZagWithCorner`.
- **Path-grids $G(1, m)$ and disproof of Conjecture 1 on $G(4, 5)$**:
  `powerContamNumber_one_eq`, `powerContamNumber_one_one`, `powerContamNumber_one_two`,
  `powerContamNumber_one_three`, `powerContamNumber_one_four`, `powerContamNumber_one_add_four`,
  `powerContamNumber_one_rec`, `powerContamNumber_four_five`, `ainoucheBouroubiFormula_four_five`,
  `ainoucheBouroubiConjecture_false`.
- **Two-row odd-width grids $G(2, 2k + 1)$, Corollary 2 counterexample and repair, and Theorem 1**:
  `powerContamNumber_two_odd`, `powerContamNumber_two_three`,
  `not_corollary_upper_bound_two_three`, `powerContamNumber_le_half_add_one_of_three_le`,
  `powerContamNumber_le_half_add_one`, `powerContamNumber_eq`, `canonical_odd_columns`.
- **Column-step and subgrid-shift recurrences**:
  `powerContamNumber_col_step_int`, `powerContamNumber_subgrid_shift`.

## Source correspondence

- Subsection 4.1 counterexample to Conjecture 1 (`main.tex:2161-2529`):
  `powerContamNumber_four_five`, `ainoucheBouroubiFormula_four_five`,
  `ainoucheBouroubiConjecture_false`.
- Proposition 2 (`\label{prop:path-contamination-number}`, `main.tex:2536-2579`):
  `powerContamNumber_one_one`, `powerContamNumber_one_two`, `powerContamNumber_one_three`,
  `powerContamNumber_one_four`, `powerContamNumber_one_rec`, `powerContamNumber_one_add_four`,
  `powerContamNumber_one_eq`.
- Proposition 3 (`\label{prop:alternate-zigzag}`, `main.tex:2596-2602`):
  `isPowerContaminatingSet_altZigZagWithCorner` (and two-row even-width companion
  `isPowerContaminatingSet_altZigZagWithCorner_two_even`, `main.tex:2935-2937`).
- Corollary 2 (`\label{corollary_upper_bound}`, `main.tex:2809-2821`):
  counterexample `not_corollary_upper_bound_two_three` on $G(2, 3)$ and repaired bounds
  `powerContamNumber_le_half_add_one_of_three_le` and `powerContamNumber_le_half_add_one`.
- Proposition 4 (`\label{proposition_lower_bound}`, `main.tex:2824-2873`):
  `half_add_one_le_powerContamNumber`.
- Lemma 5 (`\label{lem:canonical-odd-columns}`, `main.tex:2875-2894`):
  `canonical_odd_columns_of_card_eq`, `canonical_odd_columns`.
- Theorem 1 (`\label{theo:main}`, `main.tex:2920-2958`):
  `powerContamNumber_eq`.
- Corollary 3 (`\label{rec_2}`, `main.tex:2973-2981`):
  `powerContamNumber_col_step_int`.
- Corollary 4 (`main.tex:2985-3007`):
  `powerContamNumber_subgrid_shift`.

## Formalization and boundary notes

- **Corollary 2 (`\label{corollary_upper_bound}`, `main.tex:2809-2814`)**: states
  $\gamma_c(G(n, m)) \le \lfloor m / 2 \rfloor + 1$ for all $m \ge n \ge 1$ by invoking
  Proposition 3 (which requires $m \ge n \ge 3$). On $G(2, 3)$ ($m = 3 \ge n = 2 \ge 1$),
  $\gamma_c(G(2, 3)) = 3 > 2 = \lfloor 3 / 2 \rfloor + 1$
  (`not_corollary_upper_bound_two_three`), consistent with Theorem 1. Both the $m \ge n \ge 3$
  bound (`powerContamNumber_le_half_add_one_of_three_le`) and the sharp general upper bound for
  $m \ge n \ge 1$ with $\neg(n = 2 \wedge \mathrm{Odd}\,m)$ (`powerContamNumber_le_half_add_one`)
  are formalized.
- **Boundary note on Proposition 2** (`\label{prop:path-contamination-number}`,
  `main.tex:2539-2545`): the subtracted recurrence $\gamma_c(G(1, m)) = \gamma_c(G(1, m - 4)) + 2$
  requires $m - 4 \ge 1$ ($m \ge 5$) so that $G(1, m - 4)$ is a nonempty path-grid, matching the
  proof at `main.tex:2568` which checks $m = 1, 2, 3, 4$ directly and applies the recurrence for
  $m \ge 5$. We formalize `powerContamNumber_one_eq` ($m \ge 1$), `powerContamNumber_one_four`
  ($\gamma_c(G(1, 4)) = 3$), `powerContamNumber_one_rec` ($m \ge 5$), and
  `powerContamNumber_one_add_four` ($m \ge 1$).
-/

public section

namespace Papers.arxiv_2509_12756

open Combinatorics.Grid

/-! ### 1. General Lower Bound and Canonical Odd-Column Lemma (Proposition 4 and Lemma 5) -/

private lemma card_ge_of_boundary_and_no_two_missing {m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin m))
    (h0 : ⟨0, hm⟩ ∈ A) (hlast : ⟨m - 1, by omega⟩ ∈ A)
    (hadj : ∀ (j : ℕ) (hj : j + 1 < m), ⟨j, by omega⟩ ∈ A ∨ ⟨j + 1, hj⟩ ∈ A) :
    m / 2 + 1 ≤ A.card := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk1 : 1 ≤ k := by omega
    let f : Fin (k + 1) → Fin (k + k) := fun t ↦
      if ht0 : t.val = 0 then ⟨0, hm⟩
      else if htk : t.val = k then ⟨k + k - 1, by omega⟩
      else if ⟨2 * t.val - 1, by omega⟩ ∈ A then ⟨2 * t.val - 1, by omega⟩
      else ⟨2 * t.val, by omega⟩
    have hf_mem : ∀ t : Fin (k + 1), f t ∈ A := by
      intro t
      dsimp only [f]
      split_ifs with ht0 htk hmem
      · exact h0
      · exact hlast
      · exact hmem
      · have hor := hadj (2 * t.val - 1) (by omega)
        have h1 : (⟨2 * t.val - 1, by omega⟩ : Fin (k + k)) ∉ A := hmem
        rcases hor with hc | hc
        · exact False.elim (h1 hc)
        · convert hc using 1; exact Fin.ext (by simp; omega)
    have hf_bounds : ∀ t : Fin (k + 1),
        (t.val = 0 → (f t).val = 0) ∧
        (0 < t.val → t.val < k → 2 * t.val - 1 ≤ (f t).val ∧ (f t).val ≤ 2 * t.val) ∧
        (t.val = k → (f t).val = k + k - 1) := by
      intro t
      have ht := t.isLt
      dsimp only [f]
      split_ifs with ht0 htk hmem
      · exact ⟨fun _ ↦ rfl, fun h _ ↦ by omega, fun h ↦ by omega⟩
      · exact ⟨fun h ↦ False.elim (ht0 h), fun _ h ↦ by omega, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ False.elim (ht0 h), fun _ _ ↦ ⟨le_rfl, by dsimp only; omega⟩,
          fun h ↦ False.elim (htk h)⟩
      · exact ⟨fun h ↦ False.elim (ht0 h), fun _ _ ↦ ⟨by dsimp only; omega, le_rfl⟩,
          fun h ↦ False.elim (htk h)⟩
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ heq
      have hv : (f t₁).val = (f t₂).val := congrArg Fin.val heq
      have b1 := hf_bounds t₁; have b2 := hf_bounds t₂
      have ht1 := t₁.isLt; have ht2 := t₂.isLt
      apply Fin.ext
      by_cases h10 : t₁.val = 0 <;> by_cases h20 : t₂.val = 0 <;>
        by_cases h1k : t₁.val = k <;> by_cases h2k : t₂.val = k <;> omega
    have hsub : Finset.univ.image f ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact hf_mem t
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · let f : Fin (k + 1) → Fin (2 * k + 1) := fun t ↦
      if htk : t.val < k then
        if ⟨2 * t.val, by omega⟩ ∈ A then ⟨2 * t.val, by omega⟩
        else ⟨2 * t.val + 1, by omega⟩
      else ⟨2 * k, by omega⟩
    have hf_mem : ∀ t : Fin (k + 1), f t ∈ A := by
      intro t
      dsimp only [f]
      split_ifs with htk hmem
      · exact hmem
      · exact (hadj (2 * t.val) (by omega)).resolve_left hmem
      · convert hlast using 1
        exact Fin.ext (by simp)
    have hf_bounds : ∀ t : Fin (k + 1),
        2 * t.val ≤ (f t).val ∧ (f t).val ≤ 2 * t.val + 1 := by
      intro t
      have ht := t.isLt
      dsimp only [f]
      split_ifs with htk hmem
      · exact ⟨le_rfl, by dsimp only; omega⟩
      · exact ⟨by dsimp only; omega, le_rfl⟩
      · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ heq
      have hv : (f t₁).val = (f t₂).val := congrArg Fin.val heq
      have b1 := hf_bounds t₁; have b2 := hf_bounds t₂
      exact Fin.ext (by omega)
    have hsub : Finset.univ.image f ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact hf_mem t
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-- Every power contaminating `Finset` on a nonempty $n \times m$ grid has cardinality at least
$\lfloor m / 2 \rfloor + 1$. -/
theorem half_add_one_le_card_of_contaminating {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Finset (Fin n × Fin m)} (hS : IsPowerContaminatingFinset S) :
    m / 2 + 1 ≤ S.card := by
  have hS_set : IsPowerContaminatingSet (S : Set (Fin n × Fin m)) :=
    (isPowerContaminatingFinset_iff_coe S).mp hS
  have hbnd := (boundary_nonempty_of_isPowerContaminatingSet hn hm hS_set).2
  let A : Finset (Fin m) := S.image Prod.snd
  have hmemA : ∀ j : Fin m, j ∈ A ↔ IsNonemptyCol (S : Set (Fin n × Fin m)) j := by
    intro j
    simp only [A, Finset.mem_image, isNonemptyCol_iff, Finset.mem_coe, Prod.exists, exists_eq_right]
  have h0 : ⟨0, hm⟩ ∈ A := (hmemA _).mpr (hbnd ⟨0, hm⟩ (isBoundaryCol_iff.mpr (Or.inl rfl)))
  have hlast : ⟨m - 1, by omega⟩ ∈ A :=
    (hmemA _).mpr (hbnd ⟨m - 1, by omega⟩ (isBoundaryCol_iff.mpr (Or.inr (by simp; omega))))
  have hadj : ∀ (j : ℕ) (hj : j + 1 < m), ⟨j, by omega⟩ ∈ A ∨ ⟨j + 1, hj⟩ ∈ A := by
    intro j hj
    by_contra hboth
    push Not at hboth
    rw [hmemA, not_isNonemptyCol_iff] at hboth
    have hclean2 : IsCleanCol (S : Set (Fin n × Fin m)) ⟨j + 1, hj⟩ := by
      rw [← not_isNonemptyCol_iff, ← hmemA]; exact hboth.2
    exact not_contaminating_of_consecutive_clean_cols hn hj hboth.1 hclean2 hS_set
  exact (card_ge_of_boundary_and_no_two_missing hm A h0 hlast hadj).trans Finset.card_image_le

/-- For all integers $m \ge n \ge 1$, the power contamination number satisfies the lower bound
$\gamma_c(G(n, m)) \ge \lfloor m / 2 \rfloor + 1$. -/
theorem half_add_one_le_powerContamNumber {n m : ℕ} (hn : 1 ≤ n) (hmn : n ≤ m) :
    m / 2 + 1 ≤ powerContamNumber n m := by
  obtain ⟨S, hS, hcard⟩ := exists_isPowerContaminatingFinset_card_eq n m
  rw [← hcard]
  exact half_add_one_le_card_of_contaminating hn (by omega) hS

/-- On an odd-width grid $G(n, 2k + 1)$ ($n \ge 1$), any power contaminating `Finset` $S$ of
cardinality $k + 1$ contains a unique cell in each 1-indexed odd column (`Even j.val`) and no cell
in any 1-indexed even column (`Odd j.val`), hence is supported on the odd columns. -/
theorem canonical_odd_columns_of_card_eq {n k : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n × Fin (2 * k + 1))} (hS : IsPowerContaminatingFinset S)
    (hcard : S.card = k + 1) :
    (∀ t : Fin (k + 1), ∃! i : Fin n, (i, ⟨2 * t.val, by omega⟩) ∈ S) ∧
      (∀ (t : Fin k) (i : Fin n), (i, ⟨2 * t.val + 1, by omega⟩) ∉ S) ∧
      IsSupportedOnOddCols (S : Set (Fin n × Fin (2 * k + 1))) := by
  have hS_set : IsPowerContaminatingSet (S : Set (Fin n × Fin (2 * k + 1))) :=
    (isPowerContaminatingFinset_iff_coe S).mp hS
  have hbnd := (boundary_nonempty_of_isPowerContaminatingSet hn (by omega) hS_set).2
  let A : Finset (Fin (2 * k + 1)) := S.image Prod.snd
  have hmemA : ∀ j : Fin (2 * k + 1),
      j ∈ A ↔ IsNonemptyCol (S : Set (Fin n × Fin (2 * k + 1))) j := by
    intro j
    simp only [A, Finset.mem_image, isNonemptyCol_iff, Finset.mem_coe, Prod.exists, exists_eq_right]
  have h0 : ⟨0, by omega⟩ ∈ A :=
    (hmemA _).mpr (hbnd ⟨0, by omega⟩ (isBoundaryCol_iff.mpr (Or.inl rfl)))
  have hlast : ⟨2 * k, by omega⟩ ∈ A :=
    (hmemA _).mpr (hbnd ⟨2 * k, by omega⟩ (isBoundaryCol_iff.mpr (Or.inr (by simp))))
  have hadj : ∀ (j : ℕ) (hj : j + 1 < 2 * k + 1), ⟨j, by omega⟩ ∈ A ∨ ⟨j + 1, hj⟩ ∈ A := by
    intro j hj
    by_contra hboth
    push Not at hboth
    have hc1 : IsCleanCol (S : Set (Fin n × Fin (2 * k + 1))) ⟨j, by omega⟩ := by
      rw [← not_isNonemptyCol_iff, ← hmemA]; exact hboth.1
    have hc2 : IsCleanCol (S : Set (Fin n × Fin (2 * k + 1))) ⟨j + 1, hj⟩ := by
      rw [← not_isNonemptyCol_iff, ← hmemA]; exact hboth.2
    exact not_contaminating_of_consecutive_clean_cols hn hj hc1 hc2 hS_set
  let f : Fin (k + 1) → Fin (2 * k + 1) := fun t ↦
    if htk : t.val < k then
      if ⟨2 * t.val, by omega⟩ ∈ A then ⟨2 * t.val, by omega⟩
      else ⟨2 * t.val + 1, by omega⟩
    else ⟨2 * k, by omega⟩
  have hf_mem : ∀ t : Fin (k + 1), f t ∈ A := by
    intro t
    dsimp only [f]
    split_ifs with htk hmem
    · exact hmem
    · exact (hadj (2 * t.val) (by omega)).resolve_left hmem
    · exact hlast
  have hf_bounds : ∀ t : Fin (k + 1),
      2 * t.val ≤ (f t).val ∧ (f t).val ≤ 2 * t.val + 1 := by
    intro t
    have ht := t.isLt
    dsimp only [f]
    split_ifs with htk hmem
    · exact ⟨le_rfl, by dsimp only; omega⟩
    · exact ⟨by dsimp only; omega, le_rfl⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ heq
    have hv : (f t₁).val = (f t₂).val := congrArg Fin.val heq
    have b1 := hf_bounds t₁; have b2 := hf_bounds t₂
    exact Fin.ext (by omega)
  have himg_sub : Finset.univ.image f ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hf_mem t
  have hcard_img : (Finset.univ.image f).card = k + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hA_le : A.card ≤ k + 1 := Finset.card_image_le.trans (le_of_eq hcard)
  have hA_eq : Finset.univ.image f = A :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hA_card : A.card = k + 1 := by rw [← hA_eq, hcard_img]
  have heven_not_odd : ∀ (t : ℕ) (ht : t < k),
      ⟨2 * t, by omega⟩ ∈ A → ⟨2 * t + 1, by omega⟩ ∉ A := by
    intro t ht h2t h2t1
    rw [← hA_eq, Finset.mem_image] at h2t1
    rcases h2t1 with ⟨s, _, hs⟩
    have hs_val : (f s).val = 2 * t + 1 := congrArg Fin.val hs
    have hbs := hf_bounds s
    have hs_eq : s.val = t := by omega
    have hs_fin : s = ⟨t, by omega⟩ := Fin.ext hs_eq
    rw [hs_fin] at hs_val
    dsimp only [f] at hs_val
    split_ifs at hs_val
    dsimp only at hs_val
    omega
  have hall_even : ∀ (t : ℕ) (ht : t ≤ k), ⟨2 * t, by omega⟩ ∈ A := by
    intro t
    induction t with
    | zero => intro _; exact h0
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hnot := heven_not_odd t (by omega) hprev
      exact (hadj (2 * t + 1) (by omega)).resolve_left hnot
  have hall_odd : ∀ (t : Fin k) (i : Fin n), (i, ⟨2 * t.val + 1, by omega⟩) ∉ S := by
    intro t i hiS
    have hmem : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * k + 1)) ∈ A :=
      Finset.mem_image.mpr ⟨(i, ⟨2 * t.val + 1, by omega⟩), hiS, rfl⟩
    exact heven_not_odd t.val t.isLt (hall_even t.val (by omega)) hmem
  have hunique : ∀ t : Fin (k + 1), ∃! i : Fin n, (i, ⟨2 * t.val, by omega⟩) ∈ S := by
    intro t
    have hcol : IsNonemptyCol (S : Set (Fin n × Fin (2 * k + 1))) ⟨2 * t.val, by omega⟩ :=
      (hmemA _).mp (hall_even t.val (by omega))
    rcases isNonemptyCol_iff.mp hcol with ⟨i₀, hi₀⟩
    refine ⟨i₀, hi₀, fun i₁ hi₁ ↦ ?_⟩
    by_contra hne
    let S' := S.erase (i₁, ⟨2 * t.val, by omega⟩)
    have hsubA : A ⊆ S'.image Prod.snd := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨⟨r, c'⟩, hrc, rfl⟩
      refine Finset.mem_image.mpr ?_
      by_cases heq : (r, c') = (i₁, ⟨2 * t.val, by omega⟩)
      · obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        refine ⟨(i₀, ⟨2 * t.val, by omega⟩), Finset.mem_erase.mpr ⟨?_, hi₀⟩, rfl⟩
        exact fun h ↦ hne (Prod.mk.inj h).1.symm
      · exact ⟨(r, c'), Finset.mem_erase.mpr ⟨heq, hrc⟩, rfl⟩
    have hle1 : A.card ≤ (S'.image Prod.snd).card := Finset.card_le_card hsubA
    have hle2 : (S'.image Prod.snd).card ≤ S'.card := Finset.card_image_le
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hi₁, hcard]; rfl
    omega
  refine ⟨hunique, hall_odd, ?_⟩
  rw [isSupportedOnOddCols_iff]
  rintro ⟨i, j⟩ hij
  rcases Nat.even_or_odd j.val with hev | ⟨t, ht⟩
  · exact hev
  · exfalso
    have hjlt := j.isLt
    have hj_eq : j = ⟨2 * t + 1, by omega⟩ := Fin.ext ht
    rw [hj_eq] at hij
    exact hall_odd ⟨t, by omega⟩ i hij

/-! ### 2. Cardinality and Propagation of `altZigZagWithCorner` (Propositions 2 and 3) -/

/-- Computable `Finset` realization of `altZigZagWithCorner n m hn hm`. -/
def altZigZagWithCornerFinset (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Finset (Fin n × Fin m) :=
  Insert.insert (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩)
    ((Finset.univ : Finset (Fin (m / 2))).map
      ⟨fun t ↦ (zigZagRow n hn (2 * t.val), ⟨2 * t.val, by have := t.isLt; omega⟩),
        fun t₁ t₂ h ↦ Fin.ext (by
          have := Fin.mk.inj (Prod.mk.inj h).2
          omega)⟩)

@[simp, grind =]
lemma coe_altZigZagWithCornerFinset (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (altZigZagWithCornerFinset n m hn hm : Set (Fin n × Fin m)) =
      altZigZagWithCorner n m hn hm := by
  ext ⟨i, j⟩
  simp only [altZigZagWithCornerFinset, Finset.coe_insert, Finset.coe_map, Finset.coe_univ,
    Set.mem_insert_iff, Set.image_univ, Set.mem_range, mem_altZigZagWithCorner]
  rw [or_comm]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨t, heq⟩
    have hi : zigZagRow n hn (2 * t.val) = i := congrArg Prod.fst heq
    have hj : (⟨2 * t.val, by have := t.isLt; omega⟩ : Fin m) = j := congrArg Prod.snd heq
    have hj_val : j.val = 2 * t.val := (congrArg Fin.val hj).symm
    have ht_lt := t.isLt
    exact ⟨by rw [← hi, hj_val], ⟨t.val, by omega⟩, by omega⟩
  · rintro ⟨rfl, ⟨t, hjt⟩, hjlt⟩
    have hjt2 : 2 * t = j.val := by omega
    refine ⟨⟨t, by omega⟩, Prod.ext ?_ ?_⟩
    · exact congrArg (zigZagRow n hn) hjt2
    · exact Fin.ext hjt2

/-- The configuration `altZigZagWithCornerFinset n m hn hm` has exact cardinality
$\lfloor m / 2 \rfloor + 1$. -/
theorem card_altZigZagWithCornerFinset {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (altZigZagWithCornerFinset n m hn hm).card = m / 2 + 1 := by
  dsimp [altZigZagWithCornerFinset]
  rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Nat.add_comm]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  rintro ⟨t, heq⟩
  have hj : 2 * t.val = m - 1 := congrArg (fun p ↦ p.2.val) heq
  have ht_lt := t.isLt
  omega

/-- The set `altZigZagWithCorner n m hn hm` has exact `Set.ncard` equal to
$\lfloor m / 2 \rfloor + 1$. -/
theorem ncard_altZigZagWithCorner {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (altZigZagWithCorner n m hn hm).ncard = m / 2 + 1 := by
  rw [← coe_altZigZagWithCornerFinset, Set.ncard_coe_finset, card_altZigZagWithCornerFinset]

private lemma mem_closure_horiz_mid {n m : ℕ} {S : Set (Fin n × Fin m)} (r : Fin n) {j : ℕ}
    (hj : j + 2 < m) (hL : (r, ⟨j, by omega⟩) ∈ powerContamClosure n m S)
    (hR : (r, ⟨j + 2, hj⟩) ∈ powerContamClosure n m S) :
    (r, ⟨j + 1, by omega⟩) ∈ powerContamClosure n m S := by
  refine mem_powerContamClosure_of_rulePair hL hR ?_
  rw [isPowerContamRulePair_def]
  exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, by simp, rfl, by simp; omega⟩

/-- On a path-grid $G(1, m)$ ($m \ge 1$), `altZigZagWithCorner 1 m` contaminates the entire grid. -/
theorem isPowerContaminatingSet_altZigZagWithCorner_one {m : ℕ} (hm : 1 ≤ m) :
    IsPowerContaminatingSet (altZigZagWithCorner 1 m le_rfl hm) := by
  let S := altZigZagWithCorner 1 m le_rfl hm
  have heven : ∀ (j : ℕ) (hj : j < m), Even j → (0, ⟨j, hj⟩) ∈ powerContamClosure 1 m S := by
    intro j hj hev
    refine subset_powerContamClosure S ?_
    rw [mem_altZigZagWithCorner]
    by_cases hj1 : j + 1 < m
    · exact Or.inl ⟨Fin.ext (by simp), hev, hj1⟩
    · refine Or.inr (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp; omega)))
  rw [isPowerContaminatingSet_iff_forall]
  rintro ⟨i, j⟩
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  subst hi
  rcases Nat.even_or_odd j.val with hev | ⟨t, ht⟩
  · exact heven j.val j.isLt hev
  · by_cases hlast : j.val + 1 = m
    · refine subset_powerContamClosure S ?_
      rw [mem_altZigZagWithCorner]
      exact Or.inr (Prod.ext rfl (Fin.ext (by simp; omega)))
    · have hjlt := j.isLt
      have hmid := mem_closure_horiz_mid (S := S) 0 (j := 2 * t) (by omega)
        (heven (2 * t) (by omega) ⟨t, by ring⟩)
        (heven (2 * t + 2) (by omega) ⟨t + 1, by ring⟩)
      convert hmid using 2
      exact Fin.ext ht

private lemma zigZagRowVal_parity {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    zigZagRowVal n j % 2 = j % 2 := by
  induction j with
  | zero => rw [zigZagRowVal_zero]
  | succ j ih =>
    have hstep := zigZagRowVal_step_natAbs hn j
    omega

private lemma zigZagRowVal_two_even_col (t : ℕ) : zigZagRowVal 2 (2 * t) = 0 := by
  have hlt := zigZagRowVal_lt (by omega : 1 ≤ 2) (2 * t)
  have hpar := zigZagRowVal_parity (by omega : 2 ≤ 2) (2 * t)
  omega

private lemma zigZagRowVal_even_lt_oddPart {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    zigZagRowVal n (2 * t) < if Odd n then n else n - 1 := by
  have hlt := zigZagRowVal_lt (by omega : 1 ≤ n) (2 * t)
  have hpar := zigZagRowVal_parity (by omega : 2 ≤ n) (2 * t)
  split_ifs with hodd
  · exact hlt
  · rw [Nat.not_odd_iff_even] at hodd
    rcases hodd with ⟨k, rfl⟩
    omega

/-- On a two-row grid $G(2, m)$ of even width $m \ge 2$, `altZigZagWithCorner 2 m` contaminates the
entire grid. -/
theorem isPowerContaminatingSet_altZigZagWithCorner_two_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    IsPowerContaminatingSet (altZigZagWithCorner 2 m (by omega) (by omega)) := by
  rcases heven with ⟨k', hm_k'⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 2 := ⟨k' - 1, by omega⟩
  let S := altZigZagWithCorner 2 (2 * k + 2) (by omega) (by omega)
  have hrow0 : ∀ (t : ℕ) (ht : t ≤ k),
      (0, ⟨2 * t, by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S := by
    intro t ht
    refine subset_powerContamClosure S ?_
    rw [mem_altZigZagWithCorner]
    refine Or.inl ⟨Fin.ext ?_, ⟨t, by ring⟩, by simp; omega⟩
    simp [zigZagRowVal_two_even_col]
  have hcorner : (1, ⟨2 * k + 1, by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S := by
    refine subset_powerContamClosure S ?_
    rw [mem_altZigZagWithCorner]
    exact Or.inr (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
  have hblock : rectBlock 2 (2 * k + 2) 0 1 (2 * k) (2 * k + 1) ⊆
      powerContamClosure 2 (2 * k + 2) S := by
    refine rectBlock_two_by_two_subset_closure 0 (2 * k) (by omega) (by omega) (Or.inl ⟨?_, ?_⟩)
    · convert hrow0 k le_rfl; simp
    · convert hcorner; simp
  have hcol2k1 : ∀ i : Fin 2, (i, ⟨2 * k + 1, by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S :=
    fun i ↦ hblock (mem_rectBlock.mpr ⟨by dsimp only; omega,
      by dsimp only; have := i.isLt; omega, by dsimp only; omega, by dsimp only; omega⟩)
  have hcol2k : ∀ i : Fin 2, (i, ⟨2 * k, by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S :=
    fun i ↦ hblock (mem_rectBlock.mpr ⟨by dsimp only; omega,
      by dsimp only; have := i.isLt; omega, by dsimp only; omega, by dsimp only; omega⟩)
  have hleft : ∀ (d : ℕ) (hd : d ≤ k),
      (∀ i : Fin 2, (i, ⟨2 * (k - d), by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S) ∧
        ∀ (hpos : 0 < d) (i : Fin 2),
          (i, ⟨2 * (k - d) + 1, by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨by simpa using hcol2k, fun hpos ↦ by omega⟩
    | succ d ih =>
      intro hd
      have hprev := (ih (by omega)).1
      let s := k - (d + 1)
      have hs_eq : k - d = s + 1 := by omega
      have hprev' : ∀ i : Fin 2,
          (i, ⟨2 * s + 2, by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S := by
        intro i; convert hprev i using 2; exact Fin.ext (by simp; omega)
      have hmid : (0, ⟨2 * s + 1, by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S :=
        mem_closure_horiz_mid 0 (by omega) (hrow0 s (by omega)) (hprev' 0)
      have hoddCol : ∀ i : Fin 2,
          (i, ⟨2 * s + 1, by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S :=
        col_subset_closure_of_next_col_full (j := 2 * s + 1) (by omega) hprev' ⟨0, hmid⟩
      have hevenCol : ∀ i : Fin 2,
          (i, ⟨2 * s, by omega⟩) ∈ powerContamClosure 2 (2 * k + 2) S :=
        col_subset_closure_of_next_col_full (j := 2 * s) (by omega) hoddCol
          ⟨0, hrow0 s (by omega)⟩
      exact ⟨hevenCol, fun _ ↦ hoddCol⟩
  rw [isPowerContaminatingSet_iff_forall]
  rintro ⟨i, j⟩
  have hj := j.isLt
  by_cases hjlast : j.val = 2 * k + 1
  · convert hcol2k1 i using 2; exact Fin.ext hjlast
  · rcases Nat.even_or_odd j.val with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht_le : t ≤ k := by omega
      have hc := (hleft (k - t) (by omega)).1 i
      convert hc using 2; exact Fin.ext (by simp; omega)
    · have ht_lt : t < k := by omega
      have hc := (hleft (k - t) (by omega)).2 (by omega) i
      convert hc using 2; exact Fin.ext (by simp; omega)

private lemma isPowerContaminatingSet_evenDiagOddSquare (r : ℕ) (hr : 1 ≤ r) :
    IsPowerContaminatingSet
      ({ u : Fin (2 * r + 1) × Fin (2 * r + 1) | u.1 = u.2 ∧ Even u.1.val }) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  induction k with
  | zero =>
    refine IsPowerContaminatingSet.mono isPowerContaminatingSet_diag_three_by_three ?_
    rintro u (rfl | rfl)
    · exact ⟨rfl, ⟨0, rfl⟩⟩
    · exact ⟨rfl, ⟨1, rfl⟩⟩
  | succ k ih =>
    let N := 2 * (k + 2) + 1
    let N₀ := 2 * (k + 1) + 1
    let D : Set (Fin N × Fin N) := { u | u.1 = u.2 ∧ Even u.1.val }
    have hsub : N₀ ≤ N := by omega
    have htopLeft : rectBlock N N 0 (2 * k + 2) 0 (2 * k + 2) ⊆ powerContamClosure N N D := by
      have hr0 : 0 + N₀ ≤ N := by omega
      have hrange : rectBlock N N 0 (2 * k + 2) 0 (2 * k + 2) ⊆
          Set.range (gridSubgridEmbed 0 0 hr0 hr0) := by
        intro u hu
        rw [mem_rectBlock] at hu
        refine ⟨(⟨u.1.val, by omega⟩, ⟨u.2.val, by omega⟩), ?_⟩
        ext <;> simp
      refine hrange.trans (range_subgridEmbed_subset_powerContamClosure 0 0 hr0 hr0
        (ih (by omega)) ?_)
      rintro _ ⟨⟨x, y⟩, ⟨hxy, hev⟩, rfl⟩
      dsimp only at hxy hev
      subst hxy
      exact subset_powerContamClosure D ⟨Fin.ext (by simp), by simpa using hev⟩
    have hbotRight : rectBlock N N (2 * k + 2) (2 * k + 4) (2 * k + 2) (2 * k + 4) ⊆
        powerContamClosure N N D := by
      refine rectBlock_three_by_three_subset_closure (2 * k + 2) (2 * k + 2) (by omega) (by omega)
        (Or.inl ⟨?_, ?_⟩)
      · exact subset_powerContamClosure D ⟨rfl, ⟨k + 1, by simp; ring⟩⟩
      · exact subset_powerContamClosure D ⟨rfl, ⟨k + 2, by simp; ring⟩⟩
    have hcolMid : ∀ i : Fin N, (i, ⟨2 * k + 2, by omega⟩) ∈ powerContamClosure N N D := by
      intro i
      by_cases hi : i.val ≤ 2 * k + 2
      · exact htopLeft (mem_rectBlock.mpr ⟨by dsimp only; omega, hi,
          by dsimp only; omega, by dsimp only; omega⟩)
      · exact hbotRight (mem_rectBlock.mpr ⟨by dsimp only; omega,
          by dsimp only; have := i.isLt; omega, by dsimp only; omega, by dsimp only; omega⟩)
    have hleftCols : ∀ (d : ℕ) (hd : d ≤ 2 * k + 2) (i : Fin N),
        (i, ⟨2 * k + 2 - d, by omega⟩) ∈ powerContamClosure N N D := by
      intro d
      induction d with
      | zero => intro _ i; simpa using hcolMid i
      | succ d ihd =>
        intro hd i
        let c := 2 * k + 2 - (d + 1)
        have hprev : ∀ x : Fin N, (x, ⟨c + 1, by omega⟩) ∈ powerContamClosure N N D := by
          intro x; convert ihd (by omega) x using 2; exact Fin.ext (by simp; omega)
        have hcell : (0, ⟨c, by omega⟩) ∈ powerContamClosure N N D :=
          htopLeft (mem_rectBlock.mpr ⟨by simp, by simp, by simp, by dsimp only; omega⟩)
        exact col_subset_closure_of_next_col_full (j := c) (by omega) hprev ⟨0, hcell⟩ i
    have hcolNext : ∀ i : Fin N, (i, ⟨2 * k + 3, by omega⟩) ∈ powerContamClosure N N D := by
      refine col_subset_closure_of_prev_col_full (j := 2 * k + 2) (by omega) hcolMid
        ⟨⟨2 * k + 4, by omega⟩, ?_⟩
      exact hbotRight (mem_rectBlock.mpr ⟨by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega⟩)
    have hcolLast : ∀ i : Fin N, (i, ⟨2 * k + 4, by omega⟩) ∈ powerContamClosure N N D := by
      refine col_subset_closure_of_prev_col_full (j := 2 * k + 3) (by omega) hcolNext
        ⟨⟨2 * k + 4, by omega⟩, ?_⟩
      exact hbotRight (mem_rectBlock.mpr ⟨by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega⟩)
    rw [isPowerContaminatingSet_iff_forall]
    rintro ⟨i, j⟩
    have hj := j.isLt
    by_cases hjle : j.val ≤ 2 * k + 2
    · convert hleftCols (2 * k + 2 - j.val) (by omega) i using 2
      exact Fin.ext (by simp; omega)
    · by_cases hj3 : j.val = 2 * k + 3
      · convert hcolNext i using 2; exact Fin.ext hj3
      · convert hcolLast i using 2; exact Fin.ext (by simp; omega)

/-- For all integers $m \ge n \ge 3$, the alternating zig-zag configuration with bottom-right
corner `altZigZagWithCorner n m` contaminates the entire $n \times m$ grid. -/
theorem isPowerContaminatingSet_altZigZagWithCorner {n m : ℕ} (hn : 3 ≤ n) (hmn : n ≤ m) :
    IsPowerContaminatingSet (altZigZagWithCorner n m (by omega) (by omega)) := by
  let S := altZigZagWithCorner n m (by omega) (by omega)
  by_cases hOddSq : m = n ∧ Odd n
  · rcases hOddSq with ⟨rfl, k, hk⟩
    have hk1 : 1 ≤ k := by omega
    subst hk
    refine IsPowerContaminatingSet.mono (isPowerContaminatingSet_evenDiagOddSquare k hk1) ?_
    rintro ⟨i, j⟩ ⟨hij, t, ht⟩
    dsimp only at hij ht
    subst hij
    rw [mem_altZigZagWithCorner]
    by_cases hij1 : i.val + 1 < 2 * k + 1
    · refine Or.inl ⟨Fin.ext ?_, ⟨t, ht⟩, hij1⟩
      simp [zigZagRowVal_of_lt (by omega : 1 ≤ 2 * k + 1) i.isLt]
    · have hilt := i.isLt
      exact Or.inr (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
  · let n' := if Odd n then n else n - 1
    have hn'_odd : Odd n' := by
      dsimp [n']
      split_ifs with hodd
      · exact hodd
      · rw [Nat.not_odd_iff_even] at hodd
        rcases hodd with ⟨k, rfl⟩
        exact ⟨k - 1, by omega⟩
    have hn'_bounds : 3 ≤ n' ∧ n' ≤ n := by
      dsimp [n']
      split_ifs with hodd
      · omega
      · rw [Nat.not_odd_iff_even] at hodd
        rcases hodd with ⟨k, rfl⟩
        omega
    rcases hn'_odd with ⟨r, hr_eq⟩
    have hr1 : 1 ≤ r := by omega
    have h2r1_lt_m : 2 * r + 1 < m := by
      dsimp [n'] at hr_eq
      split_ifs at hr_eq with hodd
      · have hne : m ≠ n := fun hm_eq ↦ hOddSq ⟨hm_eq, hodd⟩
        omega
      · omega
    let S_top : Set (Fin n' × Fin m) :=
      { u | Even u.2.val ∧ u.2.val + 1 < m ∧ u.1.val = zigZagRowVal n u.2.val }
    have hr_emb : 0 + n' ≤ n := by omega
    have hc_emb : 0 + m ≤ m := by omega
    have hsub_top : gridSubgridEmbed (n := n) (m := m) (n' := n') (m' := m)
        0 0 hr_emb hc_emb '' S_top ⊆ powerContamClosure n m S := by
      rintro _ ⟨⟨i, j⟩, ⟨hev, hjlt, hi_eq⟩, rfl⟩
      dsimp only at hev hjlt hi_eq
      refine subset_powerContamClosure S ?_
      rw [mem_altZigZagWithCorner]
      refine Or.inl ⟨Fin.ext ?_, ?_, ?_⟩
      · simp [hi_eq]
      · simpa using hev
      · simpa using hjlt
    have hsq_top : rectBlock n' m 0 (n' - 1) 0 (n' - 1) ⊆ powerContamClosure n' m S_top := by
      have hr_sub : 0 + (2 * r + 1) ≤ n' := by omega
      have hc_sub : 0 + (2 * r + 1) ≤ m := by omega
      have hrange : rectBlock n' m 0 (n' - 1) 0 (n' - 1) ⊆
          Set.range (gridSubgridEmbed 0 0 hr_sub hc_sub) := by
        intro u hu
        rw [mem_rectBlock] at hu
        refine ⟨(⟨u.1.val, by omega⟩, ⟨u.2.val, by omega⟩), ?_⟩
        ext <;> simp
      refine hrange.trans (range_subgridEmbed_subset_powerContamClosure 0 0 hr_sub hc_sub
        (isPowerContaminatingSet_evenDiagOddSquare r hr1) ?_)
      rintro _ ⟨⟨i, j⟩, ⟨hij, hev⟩, rfl⟩
      dsimp only at hij hev
      subst hij
      refine subset_powerContamClosure S_top ⟨by simpa using hev, ?_, ?_⟩
      · simp; omega
      · simp only [gridSubgridEmbed_fst, gridSubgridEmbed_snd, Nat.zero_add]
        exact (zigZagRowVal_of_lt (by omega : 1 ≤ n) (by have := i.isLt; omega)).symm
    let K := 2 * ((m - 2) / 2)
    have hK_lt : K + 1 < m := by omega
    have hr_le : r ≤ (m - 2) / 2 := by omega
    have hcols_top : ∀ (t : ℕ) (ht : t ≤ (m - 2) / 2),
        (∀ i : Fin n', (i, ⟨2 * t, by omega⟩) ∈ powerContamClosure n' m S_top) ∧
          ∀ (_ : 0 < t) (i : Fin n'),
            (i, ⟨2 * t - 1, by omega⟩) ∈ powerContamClosure n' m S_top := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨fun i ↦ hsq_top (mem_rectBlock.mpr ⟨by simp,
          by dsimp only; have := i.isLt; omega, by simp, by simp⟩), fun h0 ↦ by omega⟩
      | succ t iht =>
        intro ht
        by_cases htle : t + 1 ≤ r
        · refine ⟨fun i ↦ hsq_top (mem_rectBlock.mpr ⟨by simp,
            by dsimp only; have := i.isLt; omega, by simp, by dsimp only; omega⟩),
            fun _ i ↦ hsq_top (mem_rectBlock.mpr ⟨by simp,
            by dsimp only; have := i.isLt; omega, by simp, by dsimp only; omega⟩)⟩
        · have hprev := (iht (by omega)).1
          have hrow_lt : zigZagRowVal n (2 * (t + 1)) < n' := by
            have := zigZagRowVal_even_lt_oddPart hn (t + 1)
            simpa [n'] using this
          let r_next : Fin n' := ⟨zigZagRowVal n (2 * (t + 1)), hrow_lt⟩
          have hmem_next : (r_next, ⟨2 * t + 2, by omega⟩) ∈ powerContamClosure n' m S_top :=
            subset_powerContamClosure S_top ⟨⟨t + 1, by ring⟩, by dsimp only; omega, rfl⟩
          have hmid : (r_next, ⟨2 * t + 1, by omega⟩) ∈ powerContamClosure n' m S_top :=
            mem_closure_horiz_mid r_next (by omega) (hprev r_next) hmem_next
          have hoddC : ∀ i : Fin n',
              (i, ⟨2 * t + 1, by omega⟩) ∈ powerContamClosure n' m S_top :=
            col_subset_closure_of_prev_col_full (j := 2 * t) (by omega) hprev ⟨r_next, hmid⟩
          have hevenC : ∀ i : Fin n',
              (i, ⟨2 * (t + 1), by omega⟩) ∈ powerContamClosure n' m S_top := by
            have hc := col_subset_closure_of_prev_col_full (j := 2 * t + 1) (by omega) hoddC
              ⟨r_next, hmem_next⟩
            intro i; convert hc i using 2
          exact ⟨hevenC, fun _ i ↦ by
            convert hoddC i using 2
            exact Fin.ext (by dsimp only; omega)⟩
    have hrect_n'K : ∀ (i : ℕ) (j : ℕ) (hi : i < n') (hj : j ≤ K),
        (⟨i, by omega⟩, ⟨j, by omega⟩) ∈ powerContamClosure n m S := by
      intro i j hi hj
      have hu_top : (⟨i, hi⟩, ⟨j, by omega⟩) ∈ powerContamClosure n' m S_top := by
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · convert (hcols_top t (by omega)).1 ⟨i, hi⟩ using 2
          exact Fin.ext (by dsimp only; omega)
        · convert (hcols_top (t + 1) (by omega)).2 (by omega) ⟨i, hi⟩ using 2
          exact Fin.ext (by dsimp only; omega)
      have himg := image_powerContamClosure_subgridEmbed_subset 0 0 hr_emb hc_emb S_top
        ⟨(⟨i, hi⟩, ⟨j, by omega⟩), hu_top, rfl⟩
      have hmon := (powerContamClosure n m).monotone hsub_top himg
      rw [(powerContamClosure n m).idempotent] at hmon
      convert hmon using 1
      ext <;> simp
    have hcorner : (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩) ∈ powerContamClosure n m S := by
      refine subset_powerContamClosure S ?_
      rw [mem_altZigZagWithCorner]
      exact Or.inr rfl
    by_cases hodd_n : Odd n
    · have hn'_eq : n' = n := by dsimp [n']; split_ifs; rfl
      have hcolK : ∀ i : Fin n, (i, ⟨K, by omega⟩) ∈ powerContamClosure n m S :=
        fun i ↦ hrect_n'K i.val K (by have := i.isLt; omega) le_rfl
      rcases Nat.even_or_odd m with hev_m | hodd_m
      · have hK_eq : K = m - 2 := by rcases hev_m with ⟨q, rfl⟩; dsimp [K]; omega
        have hcolM2 : ∀ i : Fin n, (i, ⟨m - 2, by omega⟩) ∈ powerContamClosure n m S := by
          intro i; convert hcolK i using 2; exact Fin.ext (by simp [hK_eq])
        have hcolM1 : ∀ i : Fin n, (i, ⟨m - 1, by omega⟩) ∈ powerContamClosure n m S := by
          have hc := col_subset_closure_of_prev_col_full (j := m - 2) (by omega) hcolM2
            ⟨⟨n - 1, by omega⟩, by convert hcorner using 2; exact Fin.ext (by dsimp only; omega)⟩
          intro i; convert hc i using 2; exact Fin.ext (by dsimp only; omega)
        rw [isPowerContaminatingSet_iff_forall]
        rintro ⟨i, j⟩
        by_cases hjlast : j.val = m - 1
        · convert hcolM1 i using 2; exact Fin.ext hjlast
        · exact hrect_n'K i.val j.val (by have := i.isLt; omega)
            (by have := j.isLt; omega)
      · have hK_eq : K = m - 3 := by rcases hodd_m with ⟨q, rfl⟩; dsimp [K]; omega
        have hcolM3 : ∀ i : Fin n, (i, ⟨m - 3, by omega⟩) ∈ powerContamClosure n m S := by
          intro i; convert hcolK i using 2; exact Fin.ext (by simp [hK_eq])
        have hmid : (⟨n - 1, by omega⟩, ⟨m - 2, by omega⟩) ∈ powerContamClosure n m S := by
          have hL : (⟨n - 1, by omega⟩, ⟨m - 3, by omega⟩) ∈ powerContamClosure n m S :=
            hcolM3 ⟨n - 1, by omega⟩
          have hR : (⟨n - 1, by omega⟩, ⟨m - 3 + 2, by omega⟩) ∈ powerContamClosure n m S := by
            convert hcorner using 2; exact Fin.ext (by dsimp only; omega)
          have hm_step := mem_closure_horiz_mid (S := S) ⟨n - 1, by omega⟩ (j := m - 3)
            (by omega) hL hR
          convert hm_step using 2
          exact Fin.ext (by dsimp only; omega)
        have hcolM2 : ∀ i : Fin n, (i, ⟨m - 2, by omega⟩) ∈ powerContamClosure n m S := by
          have hc := col_subset_closure_of_prev_col_full (j := m - 3) (by omega) hcolM3
            ⟨⟨n - 1, by omega⟩, by convert hmid using 2; exact Fin.ext (by dsimp only; omega)⟩
          intro i; convert hc i using 2; exact Fin.ext (by dsimp only; omega)
        have hcolM1 : ∀ i : Fin n, (i, ⟨m - 1, by omega⟩) ∈ powerContamClosure n m S := by
          have hc := col_subset_closure_of_prev_col_full (j := m - 2) (by omega) hcolM2
            ⟨⟨n - 1, by omega⟩, by convert hcorner using 2; exact Fin.ext (by dsimp only; omega)⟩
          intro i; convert hc i using 2; exact Fin.ext (by dsimp only; omega)
        rw [isPowerContaminatingSet_iff_forall]
        rintro ⟨i, j⟩
        have hj := j.isLt
        by_cases hj1 : j.val = m - 1
        · convert hcolM1 i using 2; exact Fin.ext hj1
        · by_cases hj2 : j.val = m - 2
          · convert hcolM2 i using 2; exact Fin.ext hj2
          · exact hrect_n'K i.val j.val (by have := i.isLt; omega) (by omega)
    · have hn'_eq : n' = n - 1 := by dsimp [n']; split_ifs; rfl
      have hn4 : 4 ≤ n := by
        rw [Nat.not_odd_iff_even] at hodd_n
        rcases hodd_n with ⟨q, rfl⟩; omega
      rcases Nat.even_or_odd m with hev_m | hodd_m
      · have hK_eq : K = m - 2 := by rcases hev_m with ⟨q, rfl⟩; dsimp [K]; omega
        have hblk : rectBlock n m (n - 2) (n - 2 + 1) (m - 2) (m - 2 + 1) ⊆
            powerContamClosure n m S := by
          refine rectBlock_two_by_two_subset_closure (n - 2) (m - 2) (by omega) (by omega)
            (Or.inl ⟨hrect_n'K (n - 2) (m - 2) (by omega) (by omega), ?_⟩)
          convert hcorner using 1; ext <;> dsimp only <;> omega
        have hcolM2 : ∀ i : Fin n, (i, ⟨m - 2, by omega⟩) ∈ powerContamClosure n m S := by
          intro i
          by_cases hi : i.val < n - 1
          · exact hrect_n'K i.val (m - 2) (by omega) (by omega)
          · exact hblk (mem_rectBlock.mpr ⟨by dsimp only; have := i.isLt; omega,
              by dsimp only; have := i.isLt; omega,
              by dsimp only; omega, by dsimp only; omega⟩)
        have hleftCols : ∀ (d : ℕ) (hd : d ≤ m - 2) (i : Fin n),
            (i, ⟨m - 2 - d, by omega⟩) ∈ powerContamClosure n m S := by
          intro d
          induction d with
          | zero => intro _ i; simpa using hcolM2 i
          | succ d ihd =>
            intro hd i
            let c := m - 2 - (d + 1)
            have hprev : ∀ x : Fin n, (x, ⟨c + 1, by omega⟩) ∈ powerContamClosure n m S := by
              intro x; convert ihd (by omega) x using 2; exact Fin.ext (by dsimp only; omega)
            have hcell : (⟨0, by omega⟩, ⟨c, by omega⟩) ∈ powerContamClosure n m S :=
              hrect_n'K 0 c (by omega) (by omega)
            exact col_subset_closure_of_next_col_full (j := c) (by omega) hprev ⟨_, hcell⟩ i
        have hcolM1 : ∀ i : Fin n, (i, ⟨m - 1, by omega⟩) ∈ powerContamClosure n m S := by
          have hc := col_subset_closure_of_prev_col_full (j := m - 2) (by omega) hcolM2
            ⟨⟨n - 1, by omega⟩, by convert hcorner using 2; exact Fin.ext (by dsimp only; omega)⟩
          intro i; convert hc i using 2; exact Fin.ext (by dsimp only; omega)
        rw [isPowerContaminatingSet_iff_forall]
        rintro ⟨i, j⟩
        have hj := j.isLt
        by_cases hj1 : j.val = m - 1
        · convert hcolM1 i using 2; exact Fin.ext hj1
        · convert hleftCols (m - 2 - j.val) (by omega) i using 2
          exact Fin.ext (by dsimp only; omega)
      · have hK_eq : K = m - 3 := by rcases hodd_m with ⟨q, rfl⟩; dsimp [K]; omega
        have hm5 : 5 ≤ m := by rcases hodd_m with ⟨q, rfl⟩; omega
        have hblk : rectBlock n m (n - 3) (n - 3 + 2) (m - 3) (m - 3 + 2) ⊆
            powerContamClosure n m S := by
          refine rectBlock_three_by_three_subset_closure (n - 3) (m - 3) (by omega) (by omega)
            (Or.inl ⟨hrect_n'K (n - 3) (m - 3) (by omega) (by omega), ?_⟩)
          convert hcorner using 1; ext <;> dsimp only <;> omega
        have hcolM3 : ∀ i : Fin n, (i, ⟨m - 3, by omega⟩) ∈ powerContamClosure n m S := by
          intro i
          by_cases hi : i.val < n - 1
          · exact hrect_n'K i.val (m - 3) (by omega) (by omega)
          · exact hblk (mem_rectBlock.mpr ⟨by dsimp only; have := i.isLt; omega,
              by dsimp only; have := i.isLt; omega,
              by dsimp only; omega, by dsimp only; omega⟩)
        have hleftCols : ∀ (d : ℕ) (hd : d ≤ m - 3) (i : Fin n),
            (i, ⟨m - 3 - d, by omega⟩) ∈ powerContamClosure n m S := by
          intro d
          induction d with
          | zero => intro _ i; simpa using hcolM3 i
          | succ d ihd =>
            intro hd i
            let c := m - 3 - (d + 1)
            have hprev : ∀ x : Fin n, (x, ⟨c + 1, by omega⟩) ∈ powerContamClosure n m S := by
              intro x; convert ihd (by omega) x using 2; exact Fin.ext (by dsimp only; omega)
            have hcell : (⟨0, by omega⟩, ⟨c, by omega⟩) ∈ powerContamClosure n m S :=
              hrect_n'K 0 c (by omega) (by omega)
            exact col_subset_closure_of_next_col_full (j := c) (by omega) hprev ⟨_, hcell⟩ i
        have hcolM2 : ∀ i : Fin n, (i, ⟨m - 2, by omega⟩) ∈ powerContamClosure n m S := by
          have hcell : (⟨n - 1, by omega⟩, ⟨m - 3 + 1, by omega⟩) ∈ powerContamClosure n m S :=
            hblk (mem_rectBlock.mpr ⟨by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, by dsimp only; omega⟩)
          have hc := col_subset_closure_of_prev_col_full (j := m - 3) (by omega) hcolM3
            ⟨⟨n - 1, by omega⟩, hcell⟩
          intro i; convert hc i using 2; exact Fin.ext (by dsimp only; omega)
        have hcolM1 : ∀ i : Fin n, (i, ⟨m - 1, by omega⟩) ∈ powerContamClosure n m S := by
          have hc := col_subset_closure_of_prev_col_full (j := m - 2) (by omega) hcolM2
            ⟨⟨n - 1, by omega⟩, by convert hcorner using 2; exact Fin.ext (by dsimp only; omega)⟩
          intro i; convert hc i using 2; exact Fin.ext (by dsimp only; omega)
        rw [isPowerContaminatingSet_iff_forall]
        rintro ⟨i, j⟩
        have hj := j.isLt
        by_cases hj1 : j.val = m - 1
        · convert hcolM1 i using 2; exact Fin.ext hj1
        · by_cases hj2 : j.val = m - 2
          · convert hcolM2 i using 2; exact Fin.ext hj2
          · convert hleftCols (m - 3 - j.val) (by omega) i using 2
            exact Fin.ext (by dsimp only; omega)

/-! ### 3. Path-Grids $G(1, m)$ and Counterexample to Conjecture 1 (Subsection 4.1 & Prop 2) -/

/-- Exact power contamination number of the path-grid $G(1, m)$ for all $m \ge 1$:
$\gamma_c(G(1, m)) = \lfloor m / 2 \rfloor + 1$. -/
theorem powerContamNumber_one_eq {m : ℕ} (hm : 1 ≤ m) :
    powerContamNumber 1 m = m / 2 + 1 := by
  refine le_antisymm ?_ (half_add_one_le_powerContamNumber le_rfl hm)
  rw [← ncard_altZigZagWithCorner le_rfl hm]
  exact powerContamNumber_le_ncard_of_isPowerContaminatingSet
    (isPowerContaminatingSet_altZigZagWithCorner_one hm)

/-- Initial value $\gamma_c(G(1, 1)) = 1$. -/
theorem powerContamNumber_one_one : powerContamNumber 1 1 = 1 :=
  powerContamNumber_one_eq le_rfl

/-- Initial value $\gamma_c(G(1, 2)) = 2$. -/
theorem powerContamNumber_one_two : powerContamNumber 1 2 = 2 :=
  powerContamNumber_one_eq (by omega)

/-- Initial value $\gamma_c(G(1, 3)) = 2$. -/
theorem powerContamNumber_one_three : powerContamNumber 1 3 = 2 :=
  powerContamNumber_one_eq (by omega)

/-- Initial value $\gamma_c(G(1, 4)) = 3$. -/
theorem powerContamNumber_one_four : powerContamNumber 1 4 = 3 :=
  powerContamNumber_one_eq (by omega)

/-- Forward step-4 recurrence for path-grids: $\gamma_c(G(1, m + 4)) = \gamma_c(G(1, m)) + 2$
for all $m \ge 1$. -/
theorem powerContamNumber_one_add_four {m : ℕ} (hm : 1 ≤ m) :
    powerContamNumber 1 (m + 4) = powerContamNumber 1 m + 2 := by
  rw [powerContamNumber_one_eq (by omega), powerContamNumber_one_eq hm]
  omega

/-- Subtracted step-4 recurrence for path-grids: $\gamma_c(G(1, m)) = \gamma_c(G(1, m - 4)) + 2$
for all $m \ge 5$ (so $m - 4 \ge 1$ defines a nonempty path-grid). -/
theorem powerContamNumber_one_rec {m : ℕ} (hm : 5 ≤ m) :
    powerContamNumber 1 m = powerContamNumber 1 (m - 4) + 2 := by
  rw [powerContamNumber_one_eq (by omega), powerContamNumber_one_eq (by omega)]
  omega

/-- For $m \ge n \ge 3$, $\gamma_c(G(n, m)) \le \lfloor m / 2 \rfloor + 1$. -/
theorem powerContamNumber_le_half_add_one_of_three_le {n m : ℕ} (hn : 3 ≤ n) (hmn : n ≤ m) :
    powerContamNumber n m ≤ m / 2 + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  rw [← ncard_altZigZagWithCorner hn1 hm1]
  exact powerContamNumber_le_ncard_of_isPowerContaminatingSet
    (isPowerContaminatingSet_altZigZagWithCorner hn hmn)

/-- Sharp general upper bound: for all $m \ge n \ge 1$ with $\neg(n = 2 \wedge \mathrm{Odd}\,m)$,
$\gamma_c(G(n, m)) \le \lfloor m / 2 \rfloor + 1$. -/
theorem powerContamNumber_le_half_add_one {n m : ℕ} (hn : 1 ≤ n) (hmn : n ≤ m)
    (hnot : ¬ (n = 2 ∧ Odd m)) :
    powerContamNumber n m ≤ m / 2 + 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    exact le_of_eq (powerContamNumber_one_eq hmn)
  · by_cases hn2 : n = 2
    · subst hn2
      have hev : Even m := Nat.not_odd_iff_even.mp (fun ho ↦ hnot ⟨rfl, ho⟩)
      rw [← ncard_altZigZagWithCorner (by omega : 1 ≤ 2) (by omega : 1 ≤ m)]
      exact powerContamNumber_le_ncard_of_isPowerContaminatingSet
        (isPowerContaminatingSet_altZigZagWithCorner_two_even hmn hev)
    · exact powerContamNumber_le_half_add_one_of_three_le (by omega) hmn

/-- The $4 \times 5$ grid has power contamination number $\gamma_c(G(4, 5)) = 3$. -/
theorem powerContamNumber_four_five : powerContamNumber 4 5 = 3 :=
  le_antisymm (powerContamNumber_le_half_add_one_of_three_le (n := 4) (m := 5)
      (by decide) (by decide))
    (half_add_one_le_powerContamNumber (n := 4) (m := 5) (by decide) (by decide))

/-- The Ainouche–Bouroubi formula predicts $4$ on $G(4, 5)$. -/
theorem ainoucheBouroubiFormula_four_five : ainoucheBouroubiFormula 4 5 = 4 := by
  rw [ainoucheBouroubiFormula_def]
  decide

/-- Counterexample disproving the Ainouche–Bouroubi conjecture on $G(4, 5)$:
$\gamma_c(G(4, 5)) = 3 \ne 4$. -/
theorem ainoucheBouroubiConjecture_false :
    powerContamNumber 4 5 ≠ ainoucheBouroubiFormula 4 5 := by
  rw [powerContamNumber_four_five, ainoucheBouroubiFormula_four_five]
  decide

/-! ### 4. Two-Row Odd Grids $G(2, 2k + 1)$, Corollary 2 Counterexample, and Theorem 1 -/

private lemma not_contaminating_two_odd_of_card_le (k : ℕ)
    {S : Finset (Fin 2 × Fin (2 * k + 1))} (hcard : S.card ≤ k + 1) :
    ¬ IsPowerContaminatingFinset S := by
  intro hS
  have hge := half_add_one_le_card_of_contaminating (by omega) (by omega) hS
  have heq_card : S.card = k + 1 := by omega
  obtain ⟨huniq, hodd_empty, hsupp⟩ := canonical_odd_columns_of_card_eq (by omega) hS heq_card
  let w : Fin (k + 1) → Fin 2 := fun t ↦ (huniq t).choose
  have hw_mem : ∀ t : Fin (k + 1), (w t, ⟨2 * t.val, by omega⟩) ∈ S :=
    fun t ↦ (huniq t).choose_spec.1
  have hw_uniq : ∀ (t : Fin (k + 1)) (i : Fin 2),
      (i, ⟨2 * t.val, by omega⟩) ∈ S → i = w t :=
    fun t i hi ↦ (huniq t).choose_spec.2 i hi
  let B : Set (Fin 2 × Fin (2 * k + 1)) :=
    { u | (∃ t : Fin (k + 1), u = (w t, ⟨2 * t.val, by omega⟩)) ∨
        ∃ t : Fin k, w ⟨t.val, by omega⟩ = w ⟨t.val + 1, by omega⟩ ∧
          u = (w ⟨t.val + 1, by omega⟩, ⟨2 * t.val + 1, by omega⟩) }
  have hS_sub_B : (S : Set (Fin 2 × Fin (2 * k + 1))) ⊆ B := by
    rintro ⟨i, j⟩ hij
    have hev : Even j.val := isSupportedOnOddCols_iff.mp hsupp (i, j) hij
    rcases hev with ⟨t, ht⟩
    have hjlt := j.isLt
    let t_fin : Fin (k + 1) := ⟨t, by omega⟩
    have hj_eq : j = ⟨2 * t_fin.val, by omega⟩ := Fin.ext (by dsimp [t_fin]; omega)
    rw [hj_eq] at hij
    have hi_eq := hw_uniq t_fin i hij
    exact Or.inl ⟨t_fin, Prod.ext hi_eq hj_eq⟩
  have hB_adj_same : ∀ {u₁ u₂ : Fin 2 × Fin (2 * k + 1)},
      u₁ ∈ B → u₂ ∈ B → ((u₁.2 : ℤ) - u₂.2).natAbs = 1 → u₁.1 = u₂.1 := by
    have step : ∀ {a b : Fin 2 × Fin (2 * k + 1)}, a ∈ B → b ∈ B →
        a.2.val + 1 = b.2.val → a.1 = b.1 := by
      rintro a b (⟨t₁, rfl⟩ | ⟨t₁, hwt₁, rfl⟩) (⟨t₂, rfl⟩ | ⟨t₂, hwt₂, rfl⟩) hstep
      · dsimp only at hstep; omega
      · dsimp only at hstep ⊢
        have ht : t₁ = ⟨t₂.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ht]
        exact hwt₂
      · dsimp only at hstep ⊢
        have ht : t₂ = ⟨t₁.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ht]
      · dsimp only at hstep; omega
    intro u₁ u₂ h₁ h₂ hadj
    by_cases hle : u₁.2.val ≤ u₂.2.val
    · exact step h₁ h₂ (by omega)
    · exact (step h₂ h₁ (by omega)).symm
  have hB_closed : IsPowerContamClosed B := by
    rw [isPowerContamClosed_def]
    have rule_closed : ∀ {u a b : Fin 2 × Fin (2 * k + 1)},
        a ∈ B → b ∈ B → IsPowerContamRulePair u a b → u ∈ B := by
      intro u a b ha hb hr
      have hu1 := u.1.isLt; have ha1 := a.1.isLt; have hb1 := b.1.isLt
      have hu2 := u.2.isLt; have ha2 := a.2.isLt; have hb2 := b.2.isLt
      rw [isPowerContamRulePair_def] at hr
      rcases hr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
          ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · omega
      · omega
      · omega
      · have hu1_a : u.1 = a.1 := Fin.ext (by omega)
        have hu1_b : u.1 = b.1 := Fin.ext (by omega)
        rcases Nat.even_or_odd u.2.val with ⟨t, ht⟩ | ⟨t, ht⟩
        · have ht_pos : 1 ≤ t := by omega
          rcases ha with ⟨ta, hta⟩ | ⟨ta, _, hta⟩
          · have : 2 * ta.val = u.2.val - 1 := by
              have := congrArg (fun p ↦ p.2.val) hta; dsimp only at this; omega
            omega
          · obtain ⟨ha_r, ha_c⟩ := Prod.mk.inj hta
            have ha_c_val : a.2.val = 2 * ta.val + 1 := congrArg Fin.val ha_c
            have hta_eq : ta.val + 1 = t := by omega
            refine Or.inl ⟨⟨t, by omega⟩, Prod.ext ?_ (Fin.ext (by dsimp only; omega))⟩
            rw [hu1_a, ha_r]
            congr 1
            exact Fin.ext (by dsimp only; omega)
        · have ht_lt : t < k := by omega
          have ha_row : u.1 = w ⟨t, by omega⟩ := by
            rcases ha with ⟨ta, hta⟩ | ⟨ta, _, hta⟩
            · obtain ⟨ha_r, ha_c⟩ := Prod.mk.inj hta
              have ha_c_val : a.2.val = 2 * ta.val := congrArg Fin.val ha_c
              have hta_eq : ta = ⟨t, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hu1_a, ha_r, hta_eq]
            · have := congrArg (fun p ↦ p.2.val) hta; dsimp only at this; omega
          have hb_row : u.1 = w ⟨t + 1, by omega⟩ := by
            rcases hb with ⟨tb, htb⟩ | ⟨tb, _, htb⟩
            · obtain ⟨hb_r, hb_c⟩ := Prod.mk.inj htb
              have hb_c_val : b.2.val = 2 * tb.val := congrArg Fin.val hb_c
              have htb_eq : tb = ⟨t + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hu1_b, hb_r, htb_eq]
            · have := congrArg (fun p ↦ p.2.val) htb; dsimp only at this; omega
          exact Or.inr ⟨⟨t, ht_lt⟩, ha_row.symm.trans hb_row,
            Prod.ext hb_row (Fin.ext (by dsimp only; omega))⟩
      · exfalso
        have hsame := hB_adj_same ha hb (by omega)
        have : a.1.val = b.1.val := congrArg Fin.val hsame
        omega
      · exfalso
        have hsame := hB_adj_same ha hb (by omega)
        have : a.1.val = b.1.val := congrArg Fin.val hsame
        omega
      · exfalso
        have hsame := hB_adj_same ha hb (by omega)
        have : a.1.val = b.1.val := congrArg Fin.val hsame
        omega
      · exfalso
        have hsame := hB_adj_same ha hb (by omega)
        have : a.1.val = b.1.val := congrArg Fin.val hsame
        omega
    intro u v w' hv hw' hth
    rcases isPowerThreatenedBy_iff_rulePair.mp hth with hr | hr
    · exact rule_closed hv hw' hr
    · exact rule_closed hw' hv hr
  have hcl_sub : powerContamClosure 2 (2 * k + 1) (S : Set (Fin 2 × Fin (2 * k + 1))) ⊆ B :=
    powerContamClosure_minimal hS_sub_B hB_closed
  have hS_univ := isPowerContaminatingSet_iff_forall.mp
    ((isPowerContaminatingFinset_iff_coe S).mp hS)
  have h0B : (0, ⟨0, by omega⟩) ∈ B := hcl_sub (hS_univ _)
  have h1B : (1, ⟨0, by omega⟩) ∈ B := hcl_sub (hS_univ _)
  have hcol0 : ∀ i : Fin 2, (i, ⟨0, by omega⟩) ∈ B → i = w ⟨0, by omega⟩ := by
    rintro i (⟨t, ht⟩ | ⟨t, _, ht⟩)
    · obtain ⟨hr, hc⟩ := Prod.mk.inj ht
      have hc_val : 0 = 2 * t.val := Fin.mk.inj hc
      have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hr, ht0]
    · have := congrArg (fun p ↦ p.2.val) ht; dsimp only at this; omega
  have h01 : (0 : Fin 2) = 1 := (hcol0 0 h0B).trans (hcol0 1 h1B).symm
  exact absurd (congrArg Fin.val h01) (by decide)

/-- Exact power contamination number of two-row odd-width grids:
$\gamma_c(G(2, 2k + 1)) = k + 2$ for every $k \ge 0$. -/
theorem powerContamNumber_two_odd (k : ℕ) :
    powerContamNumber 2 (2 * k + 1) = k + 2 := by
  let W : Finset (Fin 2 × Fin (2 * k + 1)) :=
    Insert.insert (1, ⟨2 * k, by omega⟩)
      ((Finset.univ : Finset (Fin (k + 1))).map
        ⟨fun t ↦ (0, ⟨2 * t.val, by have := t.isLt; omega⟩),
          fun t₁ t₂ h ↦ Fin.ext (by
            have := Fin.mk.inj (Prod.mk.inj h).2
            omega)⟩)
  have hW_card : W.card = k + 2 := by
    dsimp [W]
    rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [Finset.mem_map]
    rintro ⟨t, _, ht⟩
    have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst ht
    exact absurd h01 (by decide)
  have hW_cont : IsPowerContaminatingFinset W := by
    rw [isPowerContaminatingFinset_iff_coe]
    have hrow0 : ∀ (t : ℕ) (ht : t ≤ k),
        (0, ⟨2 * t, by omega⟩) ∈ powerContamClosure 2 (2 * k + 1) (W : Set _) := by
      intro t ht
      refine subset_powerContamClosure _ ?_
      rw [Finset.mem_coe]
      exact Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩)
    have hcorner : (1, ⟨2 * k, by omega⟩) ∈ powerContamClosure 2 (2 * k + 1) (W : Set _) := by
      refine subset_powerContamClosure _ ?_
      rw [Finset.mem_coe]
      exact Finset.mem_insert_self _ _
    have hcol2k : ∀ i : Fin 2,
        (i, ⟨2 * k, by omega⟩) ∈ powerContamClosure 2 (2 * k + 1) (W : Set _) := by
      intro i
      have hi := i.isLt
      by_cases hi0 : i.val = 0
      · convert hrow0 k le_rfl; exact Fin.ext hi0
      · convert hcorner; exact Fin.ext (by simp; omega)
    have hleft : ∀ (d : ℕ) (hd : d ≤ k),
        (∀ i : Fin 2,
          (i, ⟨2 * (k - d), by omega⟩) ∈ powerContamClosure 2 (2 * k + 1) (W : Set _)) ∧
          ∀ (_ : 0 < d) (i : Fin 2),
            (i, ⟨2 * (k - d) + 1, by omega⟩) ∈ powerContamClosure 2 (2 * k + 1) (W : Set _) := by
      intro d
      induction d with
      | zero => intro _; exact ⟨by simpa using hcol2k, fun h0 ↦ by omega⟩
      | succ d ih =>
        intro hd
        let s := k - (d + 1)
        have hprev : ∀ i : Fin 2,
            (i, ⟨2 * s + 2, by omega⟩) ∈ powerContamClosure 2 (2 * k + 1) (W : Set _) := by
          intro i; convert (ih (by omega)).1 i using 2; exact Fin.ext (by simp; omega)
        have hmid : (0, ⟨2 * s + 1, by omega⟩) ∈ powerContamClosure 2 (2 * k + 1) (W : Set _) :=
          mem_closure_horiz_mid 0 (by omega) (hrow0 s (by omega)) (hprev 0)
        have hoddC : ∀ i : Fin 2,
            (i, ⟨2 * s + 1, by omega⟩) ∈ powerContamClosure 2 (2 * k + 1) (W : Set _) :=
          col_subset_closure_of_next_col_full (j := 2 * s + 1) (by omega) hprev ⟨0, hmid⟩
        have hevenC : ∀ i : Fin 2,
            (i, ⟨2 * s, by omega⟩) ∈ powerContamClosure 2 (2 * k + 1) (W : Set _) :=
          col_subset_closure_of_next_col_full (j := 2 * s) (by omega) hoddC
            ⟨0, hrow0 s (by omega)⟩
        exact ⟨hevenC, fun _ ↦ hoddC⟩
    rw [isPowerContaminatingSet_iff_forall]
    rintro ⟨i, j⟩
    have hj := j.isLt
    rcases Nat.even_or_odd j.val with ⟨t, ht⟩ | ⟨t, ht⟩
    · convert (hleft (k - t) (by omega)).1 i using 2; exact Fin.ext (by simp; omega)
    · convert (hleft (k - t) (by omega)).2 (by omega) i using 2; exact Fin.ext (by simp; omega)
  rw [powerContamNumber_eq_iff]
  refine ⟨⟨W, hW_cont, hW_card⟩, fun S hS ↦ ?_⟩
  by_contra hlt
  exact not_contaminating_two_odd_of_card_le k (by omega) hS

/-- Exact value $\gamma_c(G(2, 3)) = 3$. -/
theorem powerContamNumber_two_three : powerContamNumber 2 3 = 3 :=
  powerContamNumber_two_odd 1

/-- Counterexample on $G(2, 3)$ ($m = 3 \ge n = 2 \ge 1$) showing that the inequality
$\gamma_c(G(n, m)) \le \lfloor m / 2 \rfloor + 1$ fails when $n = 2$ and $m$ is odd. -/
theorem not_corollary_upper_bound_two_three : ¬ (powerContamNumber 2 3 ≤ 3 / 2 + 1) := by
  rw [powerContamNumber_two_three]
  omega

/-- Exact formula for the power contamination number of every grid $G(n, m)$ with $m \ge n \ge 1$:
$\gamma_c(G(n, m)) = \lceil m / 2 \rceil + 1$ if $n = 2$ and $m$ is odd, and
$\lfloor m / 2 \rfloor + 1$ otherwise. -/
theorem powerContamNumber_eq {n m : ℕ} (hn : 1 ≤ n) (hmn : n ≤ m) :
    powerContamNumber n m = if n = 2 ∧ Odd m then (m + 1) / 2 + 1 else m / 2 + 1 := by
  split_ifs with h2odd
  · rcases h2odd with ⟨rfl, k, rfl⟩
    rw [powerContamNumber_two_odd]
    omega
  · exact le_antisymm (powerContamNumber_le_half_add_one hn hmn h2odd)
      (half_add_one_le_powerContamNumber hn hmn)

/-- For $3 \le n \le 2k + 1$, every optimal power contaminating `Finset` $S$ of $G(n, 2k + 1)$
contains a unique cell in each 1-indexed odd column, contains no cell in any 1-indexed even column,
and is supported on the odd columns. -/
theorem canonical_odd_columns {n k : ℕ} (hn : 3 ≤ n) (hmn : n ≤ 2 * k + 1)
    {S : Finset (Fin n × Fin (2 * k + 1))} (hS : IsOptimalPowerContamFinset S) :
    (∀ t : Fin (k + 1), ∃! i : Fin n, (i, ⟨2 * t.val, by omega⟩) ∈ S) ∧
      (∀ (t : Fin k) (i : Fin n), (i, ⟨2 * t.val + 1, by omega⟩) ∉ S) ∧
      IsSupportedOnOddCols (S : Set (Fin n × Fin (2 * k + 1))) := by
  rcases (isOptimalPowerContamFinset_def S).mp hS with ⟨hcont, hcard⟩
  have hnum : powerContamNumber n (2 * k + 1) = k + 1 := by
    rw [powerContamNumber_eq (by omega) hmn]
    split_ifs with h2 <;> omega
  exact canonical_odd_columns_of_card_eq (by omega) hcont (hcard.trans hnum)

/-! ### 5. Column-Step and Subgrid-Shift Recurrences (Corollaries 3 and 4) -/

/-- Column-step recurrence: for all integers $m > n \ge 3$,
$\gamma_c(G(n, m)) = \gamma_c(G(n, m - 1)) + (1 + (-1)^m) / 2$. -/
theorem powerContamNumber_col_step_int {n m : ℕ} (hn : 3 ≤ n) (hmn : n < m) :
    (powerContamNumber n m : ℤ) = powerContamNumber n (m - 1) + (1 + (-1 : ℤ) ^ m) / 2 := by
  have h1 : powerContamNumber n m = m / 2 + 1 := by
    rw [powerContamNumber_eq (by omega) (by omega)]
    split_ifs with h2 <;> omega
  have h2 : powerContamNumber n (m - 1) = (m - 1) / 2 + 1 := by
    rw [powerContamNumber_eq (by omega) (by omega)]
    split_ifs with h2 <;> omega
  rw [h1, h2]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (-1 : ℤ) ^ (k + k) = 1 := Even.neg_one_pow ⟨k, rfl⟩
    rw [hpow]
    omega
  · have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    rw [hpow]
    omega

/-- Subgrid-shift formula: for all integers $m \ge n \ge 3$, $p \le n - 3$, and $q \le m - 3$ with
$n - p \le m - q$, $\gamma_c(G(n, m))$ equals $\gamma_c(G(n - p, m - q)) + \lceil q / 2 \rceil$
when $m$ is even and $q$ is odd, and $\gamma_c(G(n - p, m - q)) + \lfloor q / 2 \rfloor$
otherwise. -/
theorem powerContamNumber_subgrid_shift {n m p q : ℕ} (hn : 3 ≤ n) (hmn : n ≤ m)
    (hp : p ≤ n - 3) (hq : q ≤ m - 3) (hsub : n - p ≤ m - q) :
    powerContamNumber n m =
      if Even m ∧ Odd q then powerContamNumber (n - p) (m - q) + (q + 1) / 2
      else powerContamNumber (n - p) (m - q) + q / 2 := by
  have h1 : powerContamNumber n m = m / 2 + 1 := by
    rw [powerContamNumber_eq (by omega) hmn]
    split_ifs with hc <;> omega
  have h2 : powerContamNumber (n - p) (m - q) = (m - q) / 2 + 1 := by
    rw [powerContamNumber_eq (by omega) hsub]
    split_ifs with hc <;> omega
  rw [h1, h2]
  split_ifs with hpar
  · rcases hpar with ⟨⟨km, rfl⟩, ⟨kq, rfl⟩⟩
    omega
  · rcases Nat.even_or_odd m with ⟨km, rfl⟩ | ⟨km, rfl⟩ <;>
      rcases Nat.even_or_odd q with ⟨kq, rfl⟩ | ⟨kq, rfl⟩
    · omega
    · exfalso; exact hpar ⟨⟨km, rfl⟩, ⟨kq, rfl⟩⟩
    · omega
    · omega

end Papers.arxiv_2509_12756
