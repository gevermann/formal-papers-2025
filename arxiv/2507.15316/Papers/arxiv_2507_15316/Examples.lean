module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "A Myhill-Nerode Type
   Characterization of 2detLIN Languages", arXiv:2507.15316, https://arxiv.org/abs/2507.15316,
   DOI: https://doi.org/10.4204/EPTCS.422.6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15316.KRatedLinear

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Worked Examples (Examples 1, 2, 5) and Non-Vacuity Witnesses

This module formalizes Examples 1, 2, and 5 from Benedek Nagy,
*A Myhill-Nerode Type Characterization of 2detLIN Languages* (`arXiv:2507.15316`,
DOI `10.4204/EPTCS.422.6`), together with non-regularity, proper-containment, and
non-degenerate joint-hypothesis witnesses (Examples 3 and 4 live in `ExamplesRated.lean`):

- **Example 1 (`main.tex:311-316`)**: `a* b*` over `Bool` with `Ω₁` (incomplete,
  crossing-free BC) and `Ω₂` (3-class BC that is incomplete and contains a crossing pair).
- **Example 2 (`main.tex:541-571`)**: palindromes over `Fin 3`, the exact 5-state complete
  deterministic linear automaton `palindromeAutomaton`, its five Algorithm 1 classes `C₀..C₄`,
  its `1`-rated linear grammar, non-regularity, proper containment `REG ⊂ 2detLIN`, and
  infinite left-only BC index (`main.tex:740-742`).
- **Example 5 (`main.tex:644-665`)**: `{a^n b^n c^n}` over `Fin 3` is not in `2detLIN`
  (`anbncn_not_is2detLIN`).
- **Joint non-vacuity witness**: `thm_MN2_of_headConsistent_bc_nonvacuous` exhibits a
  non-regular `2detLIN` language (`palindromeLang`) satisfying all hypotheses of
  `thm_MN2_of_headConsistent_bc`.
-/

public section

namespace Papers.arxiv_2507_15316

/-! ### Private List Helpers -/

private theorem replicate_fin3_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : List.replicate a₁ (0 : Fin 3) ++ List.replicate b₁ 1 ++ List.replicate c₁ 2 =
      List.replicate a₂ 0 ++ List.replicate b₂ 1 ++ List.replicate c₂ 2) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h0 := congrArg (List.count (0 : Fin 3)) h
  have h1 := congrArg (List.count (1 : Fin 3)) h
  have h2 := congrArg (List.count (2 : Fin 3)) h
  simp only [List.count_append, List.count_replicate] at h0 h1 h2
  have hb01 : ((1 : Fin 3) == 0) = false := by decide
  have hb02 : ((2 : Fin 3) == 0) = false := by decide
  have hb10 : ((0 : Fin 3) == 1) = false := by decide
  have hb12 : ((2 : Fin 3) == 1) = false := by decide
  have hb20 : ((0 : Fin 3) == 2) = false := by decide
  have hb21 : ((1 : Fin 3) == 2) = false := by decide
  simp only [beq_self_eq_true, hb01, hb02, hb10, hb12, hb20, hb21, ↓reduceIte,
    Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

private theorem traceSteps_strip_middle {Q T : Type*} {A : LinearAutomaton Q T}
    {q₁ q₂ : Q} {w₁ w₂ u v : List T} (h : A.TraceSteps q₁ w₁ q₂ w₂ u v) :
    A.TraceSteps q₁ (u ++ v) q₂ [] u v := by
  induction h with
  | refl q _ => exact LinearAutomaton.TraceSteps.refl q []
  | leftStep ha _ ih => exact LinearAutomaton.TraceSteps.leftStep ha ih
  | rightStep ha _ ih =>
    simpa [List.append_assoc] using LinearAutomaton.TraceSteps.rightStep ha ih

/-! ### Example 1 (`main.tex:311-316`): `a* b*` -/

/-- The regular language `a* b*` over `Bool` (`false` = `a`, `true` = `b`, `main.tex:312`). -/
def aStarBStar : Language Bool :=
  { w | ∃ i j : ℕ, w = List.replicate i false ++ List.replicate j true }

/-- The 1-class border classification `Ω₁` of Example 1 (`main.tex:312`). -/
def example1Omega1 : Set (Set (Presu Bool)) :=
  { { p | ∃ i : ℕ, p = (List.replicate i false, []) } }

/-- Class `C₁ = { (a^i, b^j) }` of `Ω₂` in Example 1 (`main.tex:314`). -/
def example1C1 : Set (Presu Bool) :=
  { p | (∃ i : ℕ, p.1 = List.replicate i false) ∧ (∃ j : ℕ, p.2 = List.replicate j true) }

/-- Class `C₂ = { (a^i b^{j+1}, b^k) }` of `Ω₂` in Example 1 (`main.tex:314`). -/
def example1C2 : Set (Presu Bool) :=
  { p | (∃ i j : ℕ, p.1 = List.replicate i false ++ List.replicate (j + 1) true) ∧
      (∃ k : ℕ, p.2 = List.replicate k true) }

/-- Class `C₃ = { (a^i, a^{j+1} b^k) }` of `Ω₂` in Example 1 (`main.tex:314`). -/
def example1C3 : Set (Presu Bool) :=
  { p | (∃ i : ℕ, p.1 = List.replicate i false) ∧
      (∃ j k : ℕ, p.2 = List.replicate (j + 1) false ++ List.replicate k true) }

/-- The 3-class border classification `Ω₂ = {C₁, C₂, C₃}` of Example 1 (`main.tex:314`). -/
def example1Omega2 : Set (Set (Presu Bool)) :=
  {example1C1, example1C2, example1C3}

private theorem mem_aStarBStar_iff_no_true_before_false (w : List Bool) :
    w ∈ aStarBStar ↔ ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
      i < j → w[i] = true → w[j] = true := by
  constructor
  · rintro ⟨a, b, rfl⟩ i j hi hj hij hti
    simp only [List.length_append, List.length_replicate] at hi hj
    have hge : a ≤ i := by
      by_contra hlt
      have : (List.replicate a false ++ List.replicate b true)[i] = false := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [hti] at this
      exact Bool.noConfusion this
    rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  · intro h
    induction w with
    | nil => exact ⟨0, 0, rfl⟩
    | cons x xs ih =>
      cases x with
      | false =>
        obtain ⟨a, b, hxs⟩ := ih (fun i j hi hj hij hti ↦ by
          have := h (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) hti
          simpa using this)
        exact ⟨a + 1, b, by simp [hxs, List.replicate_succ]⟩
      | true =>
        refine ⟨0, xs.length + 1, ?_⟩
        apply List.ext_getElem
        · simp
        · intro k hk₁ hk₂
          simp only [List.replicate_zero, List.nil_append, List.getElem_replicate]
          cases k with
          | zero => rfl
          | succ k' => exact h 0 (k' + 1) (by simp) hk₁ (Nat.zero_lt_succ _) rfl

private theorem false_rep_append_mem_aStarBStar (i : ℕ) (w : List Bool) :
    List.replicate i false ++ w ∈ aStarBStar ↔ w ∈ aStarBStar := by
  rw [mem_aStarBStar_iff_no_true_before_false, mem_aStarBStar_iff_no_true_before_false]
  constructor
  · intro h p q hp hq hpq htp
    have := h (i + p) (i + q) (by simp; omega) (by simp; omega) (by omega) (by
      rw [List.getElem_append_right (by simp)]
      simpa using htp)
    rw [List.getElem_append_right (by simp)] at this
    simpa using this
  · intro h p q hp hq hpq htp
    simp only [List.length_append, List.length_replicate] at hp hq
    have hpi : i ≤ p := by
      by_contra hlt
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at htp
      exact Bool.noConfusion htp
    have hqi : i ≤ q := by omega
    rw [List.getElem_append_right (by simp; omega)] at htp
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate] at htp ⊢
    exact h (p - i) (q - i) (by omega) (by omega) (by omega) htp

private theorem append_true_rep_mem_aStarBStar (w : List Bool) (j : ℕ) :
    w ++ List.replicate j true ∈ aStarBStar ↔ w ∈ aStarBStar := by
  rw [mem_aStarBStar_iff_no_true_before_false, mem_aStarBStar_iff_no_true_before_false]
  constructor
  · intro h p q hp hq hpq htp
    have := h p q (by simp; omega) (by simp; omega) hpq (by
      rw [List.getElem_append_left hp]; exact htp)
    rwa [List.getElem_append_left hq] at this
  · intro h p q hp hq hpq htp
    simp only [List.length_append, List.length_replicate] at hp hq
    by_cases hqw : q < w.length
    · rw [List.getElem_append_left (by omega)] at htp
      rw [List.getElem_append_left hqw]
      exact h p q (by omega) hqw hpq htp
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]

private theorem twoSidedQuotient_example1C1 {p : Presu Bool} (hp : p ∈ example1C1) :
    twoSidedQuotient aStarBStar p = aStarBStar := by
  rcases hp with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  ext w
  rw [mem_twoSidedQuotient, hi, hj, List.append_assoc,
    false_rep_append_mem_aStarBStar, append_true_rep_mem_aStarBStar]

private theorem twoSidedQuotient_example1C2 {p : Presu Bool} (hp : p ∈ example1C2) :
    twoSidedQuotient aStarBStar p = { w | ∃ k : ℕ, w = List.replicate k true } := by
  rcases hp with ⟨⟨i, j, hi⟩, ⟨k, hk⟩⟩
  ext w
  rw [mem_twoSidedQuotient, hi, hk]
  have h1 : (List.replicate i false ++ List.replicate (j + 1) true) ++ w ++
      List.replicate k true ∈ aStarBStar ↔
      List.replicate (j + 1) true ++ w ∈ aStarBStar := by
    rw [List.append_assoc, List.append_assoc, false_rep_append_mem_aStarBStar,
      ← List.append_assoc, append_true_rep_mem_aStarBStar]
  rw [h1]
  constructor
  · intro hmem
    rw [mem_aStarBStar_iff_no_true_before_false] at hmem
    refine ⟨w.length, List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_⟩
    rw [List.getElem_replicate]
    have h0 : (List.replicate (j + 1) true ++ w)[0]'(by simp) = true := by
      rw [List.getElem_append_left (by simp), List.getElem_replicate]
    have := hmem 0 (j + 1 + idx) (by simp) (by simp; omega) (by omega) h0
    rw [List.getElem_append_right (by simp)] at this
    simpa using this
  · rintro ⟨m, rfl⟩
    exact ⟨0, j + 1 + m, by simp [List.replicate_add]⟩

private theorem twoSidedQuotient_example1C3 {p : Presu Bool} (hp : p ∈ example1C3) :
    twoSidedQuotient aStarBStar p = { w | ∃ k : ℕ, w = List.replicate k false } := by
  rcases hp with ⟨⟨i, hi⟩, ⟨j, k, hk⟩⟩
  ext w
  rw [mem_twoSidedQuotient, hi, hk]
  have h1 : List.replicate i false ++ w ++ (List.replicate (j + 1) false ++ List.replicate k true) ∈
      aStarBStar ↔ w ++ List.replicate (j + 1) false ∈ aStarBStar := by
    rw [List.append_assoc, false_rep_append_mem_aStarBStar, ← List.append_assoc,
      append_true_rep_mem_aStarBStar]
  rw [h1]
  constructor
  · intro hmem
    rw [mem_aStarBStar_iff_no_true_before_false] at hmem
    refine ⟨w.length, List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_⟩
    rw [List.getElem_replicate]
    cases hw : w[idx] with
    | false => rfl
    | true =>
      have := hmem idx w.length (by simp; omega) (by simp) h1 (by
        rw [List.getElem_append_left h1]; exact hw)
      simp [List.getElem_append_right le_rfl] at this
  · rintro ⟨m, rfl⟩
    exact ⟨m + (j + 1), 0, by simp [List.replicate_add]⟩

/-- **Example 1a (`main.tex:312`)**: `Ω₁` is a crossing-free BC for `a* b*` that is not
complete (witnessed by `aaab`). -/
theorem example1_omega1_spec :
    IsBC aStarBStar example1Omega1 ∧
    ¬ IsCompleteBC example1Omega1 ∧
    ¬ HasCrossingPair example1Omega1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isBC_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro C rfl
      exact ⟨([], []), 0, rfl⟩
    · rintro C rfl _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
      rw [presuEquiv_iff]
      intro w
      simp only [List.append_nil, false_rep_append_mem_aStarBStar]
    · rintro C₁ rfl C₂ rfl hne
      exact False.elim (hne rfl)
  · intro hcomp
    obtain ⟨⟨u, v⟩, ⟨hmem, hcat⟩, _⟩ := (isCompleteBC_iff.mp hcomp) [false, false, false, true]
    obtain ⟨C, rfl, i, heq⟩ := mem_bcPresus_iff.mp hmem
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp only [List.append_nil] at hcat
    have htrue : true ∈ List.replicate i false :=
      hcat.symm ▸ (by decide : true ∈ [false, false, false, true])
    simp at htrue
  · rw [hasCrossingPair_iff]
    rintro ⟨p₁, hp₁, _, _, _, hv⟩
    obtain ⟨C, rfl, i, rfl⟩ := mem_bcPresus_iff.mp hp₁
    have hlt := isProperSuffix_length_lt hv
    simp at hlt

/-- **Example 1b (`main.tex:314-315`)**: `Ω₂ = {C₁, C₂, C₃}` is a BC for `a* b*` that is
not complete (witnessed by `ab` having both `(a, b) ∈ C₁` and `(ab, λ) ∈ C₂`) and contains
a crossing pair (`(aaa, b) ∈ C₁` and `(a, abb) ∈ C₃`). -/
theorem example1_omega2_spec :
    IsBC aStarBStar example1Omega2 ∧
    ¬ IsCompleteBC example1Omega2 ∧
    HasCrossingPair example1Omega2 := by
  have h12 : ¬ PresuEquiv aStarBStar ([], []) ([true], []) := by
    intro h
    have := (presuEquiv_iff.mp h) [false]
    have hL : [false] ∈ aStarBStar := ⟨1, 0, rfl⟩
    have hR : [true, false] ∈ aStarBStar := this.mp (by simpa using hL)
    rw [mem_aStarBStar_iff_no_true_before_false] at hR
    exact Bool.noConfusion (hR 0 1 (by decide) (by decide) (by decide) rfl)
  have h13 : ¬ PresuEquiv aStarBStar ([], []) ([], [false]) := by
    intro h
    have := (presuEquiv_iff.mp h) [true]
    have hL : [true] ∈ aStarBStar := ⟨0, 1, rfl⟩
    have hR : [true, false] ∈ aStarBStar := this.mp (by simpa using hL)
    rw [mem_aStarBStar_iff_no_true_before_false] at hR
    exact Bool.noConfusion (hR 0 1 (by decide) (by decide) (by decide) rfl)
  have h23 : ¬ PresuEquiv aStarBStar ([true], []) ([], [false]) := by
    intro h
    have := (presuEquiv_iff.mp h) [true]
    have hL : [true, true] ∈ aStarBStar := ⟨0, 2, rfl⟩
    have hR : [true, false] ∈ aStarBStar := this.mp (by simpa using hL)
    rw [mem_aStarBStar_iff_no_true_before_false] at hR
    exact Bool.noConfusion (hR 0 1 (by decide) (by decide) (by decide) rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [isBC_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases hC with rfl | rfl | rfl
      · exact ⟨([], []), ⟨0, rfl⟩, ⟨0, rfl⟩⟩
      · exact ⟨([true], []), ⟨0, 0, rfl⟩, ⟨0, rfl⟩⟩
      · exact ⟨([], [false]), ⟨0, rfl⟩, ⟨0, 0, rfl⟩⟩
    · intro C hC p₁ hp₁ p₂ hp₂
      rw [presuEquiv_iff_twoSidedQuotient_eq]
      rcases hC with rfl | rfl | rfl
      · rw [twoSidedQuotient_example1C1 hp₁, twoSidedQuotient_example1C1 hp₂]
      · rw [twoSidedQuotient_example1C2 hp₁, twoSidedQuotient_example1C2 hp₂]
      · rw [twoSidedQuotient_example1C3 hp₁, twoSidedQuotient_example1C3 hp₂]
    · intro C₁ hC₁ C₂ hC₂ hne p₁ hp₁ p₂ hp₂ heq
      rw [presuEquiv_iff_twoSidedQuotient_eq] at heq
      rcases hC₁ with rfl | rfl | rfl <;> rcases hC₂ with rfl | rfl | rfl
      · exact hne rfl
      · apply h12; rw [presuEquiv_iff_twoSidedQuotient_eq]
        rw [twoSidedQuotient_example1C1 ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩,
          twoSidedQuotient_example1C2 ⟨⟨0, 0, rfl⟩, ⟨0, rfl⟩⟩]
        rwa [twoSidedQuotient_example1C1 hp₁, twoSidedQuotient_example1C2 hp₂] at heq
      · apply h13; rw [presuEquiv_iff_twoSidedQuotient_eq]
        rw [twoSidedQuotient_example1C1 ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩,
          twoSidedQuotient_example1C3 ⟨⟨0, rfl⟩, ⟨0, 0, rfl⟩⟩]
        rwa [twoSidedQuotient_example1C1 hp₁, twoSidedQuotient_example1C3 hp₂] at heq
      · apply h12; rw [presuEquiv_iff_twoSidedQuotient_eq]
        rw [twoSidedQuotient_example1C1 ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩,
          twoSidedQuotient_example1C2 ⟨⟨0, 0, rfl⟩, ⟨0, rfl⟩⟩]
        rw [twoSidedQuotient_example1C2 hp₁, twoSidedQuotient_example1C1 hp₂] at heq
        exact heq.symm
      · exact hne rfl
      · apply h23; rw [presuEquiv_iff_twoSidedQuotient_eq]
        rw [twoSidedQuotient_example1C2 ⟨⟨0, 0, rfl⟩, ⟨0, rfl⟩⟩,
          twoSidedQuotient_example1C3 ⟨⟨0, rfl⟩, ⟨0, 0, rfl⟩⟩]
        rwa [twoSidedQuotient_example1C2 hp₁, twoSidedQuotient_example1C3 hp₂] at heq
      · apply h13; rw [presuEquiv_iff_twoSidedQuotient_eq]
        rw [twoSidedQuotient_example1C1 ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩,
          twoSidedQuotient_example1C3 ⟨⟨0, rfl⟩, ⟨0, 0, rfl⟩⟩]
        rw [twoSidedQuotient_example1C3 hp₁, twoSidedQuotient_example1C1 hp₂] at heq
        exact heq.symm
      · apply h23; rw [presuEquiv_iff_twoSidedQuotient_eq]
        rw [twoSidedQuotient_example1C2 ⟨⟨0, 0, rfl⟩, ⟨0, rfl⟩⟩,
          twoSidedQuotient_example1C3 ⟨⟨0, rfl⟩, ⟨0, 0, rfl⟩⟩]
        rw [twoSidedQuotient_example1C3 hp₁, twoSidedQuotient_example1C2 hp₂] at heq
        exact heq.symm
      · exact hne rfl
  · intro hcomp
    obtain ⟨_, _, huniq⟩ := (isCompleteBC_iff.mp hcomp) [false, true]
    have h1 : ([false], [true]) ∈ bcPresus example1Omega2 :=
      mem_bcPresus_iff.mpr ⟨example1C1, Or.inl rfl, ⟨1, rfl⟩, ⟨1, rfl⟩⟩
    have h2 : ([false, true], []) ∈ bcPresus example1Omega2 :=
      mem_bcPresus_iff.mpr ⟨example1C2, Or.inr (Or.inl rfl), ⟨1, 0, rfl⟩, ⟨0, rfl⟩⟩
    have heq := (huniq ([false], [true]) ⟨h1, rfl⟩).trans (huniq ([false, true], []) ⟨h2, rfl⟩).symm
    exact List.cons_ne_nil true [] (Prod.mk.inj heq).2
  · rw [hasCrossingPair_iff]
    refine ⟨([false], [false, true, true]),
      mem_bcPresus_iff.mpr ⟨example1C3, Or.inr (Or.inr rfl), ⟨1, rfl⟩, ⟨0, 2, rfl⟩⟩,
      ([false, false, false], [true]),
      mem_bcPresus_iff.mpr ⟨example1C1, Or.inl rfl, ⟨3, rfl⟩, ⟨1, rfl⟩⟩, ?_, ?_⟩
    · exact isProperPrefix_iff.mpr ⟨[false, false], by decide, rfl⟩
    · exact isProperSuffix_iff.mpr ⟨[false, true], by decide, rfl⟩

/-! ### Example 2 (`main.tex:541-571`): Palindromes over `{a, b, c}` -/

/-- The language of palindromes over any alphabet `T` (`main.tex:542`). -/
def palindromeLang {T : Type*} : Language T :=
  { w | w = w.reverse }

/-- The 5-state complete deterministic linear automaton for palindromes over `Fin 3`
(`0 = a`, `1 = b`, `2 = c`, `main.tex:544-553`). -/
def palindromeAutomaton : LinearAutomaton (Fin 5) (Fin 3) :=
  LinearAutomaton.ofHeadStep
    (fun q ↦ if q = 0 ∨ q = 4 then Head.left else Head.right)
    (fun q a ↦
      match q.val, a.val with
      | 0, 0 => 1
      | 0, 1 => 2
      | 0, _ => 3
      | 1, 0 => 0
      | 2, 1 => 0
      | 3, 2 => 0
      | _, _ => 4)
    0
    { q | q ≠ 4 }

/-- The five equivalence classes `C₀..C₄` of Example 2 (`main.tex:558-566`). -/
def palClass : Fin 5 → Set (Presu (Fin 3))
  | ⟨0, _⟩ => { p | p.2 = p.1.reverse }
  | ⟨1, _⟩ => { p | ∃ u : List (Fin 3), p = (u ++ [0], u.reverse) }
  | ⟨2, _⟩ => { p | ∃ u : List (Fin 3), p = (u ++ [1], u.reverse) }
  | ⟨3, _⟩ => { p | ∃ u : List (Fin 3), p = (u ++ [2], u.reverse) }
  | ⟨4, _⟩ => { p | ∃ (u v : List (Fin 3)) (e f : Fin 3),
      e ≠ f ∧ p = (u ++ [e] ++ v, f :: u.reverse) }

private theorem palindromeAutomaton_trace_of_palClass (q : Fin 5) (p : Presu (Fin 3))
    (hp : p ∈ palClass q) : p ∈ algo1Class palindromeAutomaton q := by
  have h0 : ∀ u : List (Fin 3), (u, u.reverse) ∈ algo1Class palindromeAutomaton 0 := by
    have hstep0 : ∀ (u' : List (Fin 3)),
        (u', u'.reverse) ∈ algo1Class palindromeAutomaton 0 →
        ∀ c : Fin 3, (u' ++ [c], c :: u'.reverse) ∈ algo1Class palindromeAutomaton 0 := by
      intro u' hu' c
      have ht := (mem_algo1Class_iff palindromeAutomaton 0 (u', u'.reverse)).mp hu'
      have ht1 := ht.insert_middle [c, c]
      fin_cases c
      · have hs1 : (1 : Fin 5) ∈ palindromeAutomaton.stepLeft 0 0 := by
          simp [palindromeAutomaton]
        have hs2 : (0 : Fin 5) ∈ palindromeAutomaton.stepRight 1 0 := by
          simp [palindromeAutomaton]
        have hstep : palindromeAutomaton.TraceSteps 0 [0, 0] 0 [] [0] [0] :=
          LinearAutomaton.TraceSteps.leftStep hs1
            (LinearAutomaton.TraceSteps.rightStep (w₁ := []) hs2
              (LinearAutomaton.TraceSteps.refl 0 []))
        rw [mem_algo1Class_iff]
        simpa [List.append_assoc] using ht1.trans hstep
      · have hs1 : (2 : Fin 5) ∈ palindromeAutomaton.stepLeft 0 1 := by
          simp [palindromeAutomaton]
        have hs2 : (0 : Fin 5) ∈ palindromeAutomaton.stepRight 2 1 := by
          simp [palindromeAutomaton]
        have hstep : palindromeAutomaton.TraceSteps 0 [1, 1] 0 [] [1] [1] :=
          LinearAutomaton.TraceSteps.leftStep hs1
            (LinearAutomaton.TraceSteps.rightStep (w₁ := []) hs2
              (LinearAutomaton.TraceSteps.refl 0 []))
        rw [mem_algo1Class_iff]
        simpa [List.append_assoc] using ht1.trans hstep
      · have hs1 : (3 : Fin 5) ∈ palindromeAutomaton.stepLeft 0 2 := by
          simp [palindromeAutomaton]
        have hs2 : (0 : Fin 5) ∈ palindromeAutomaton.stepRight 3 2 := by
          simp [palindromeAutomaton]
        have hstep : palindromeAutomaton.TraceSteps 0 [2, 2] 0 [] [2] [2] :=
          LinearAutomaton.TraceSteps.leftStep hs1
            (LinearAutomaton.TraceSteps.rightStep (w₁ := []) hs2
              (LinearAutomaton.TraceSteps.refl 0 []))
        rw [mem_algo1Class_iff]
        simpa [List.append_assoc] using ht1.trans hstep
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      rw [mem_algo1Class_iff]
      exact LinearAutomaton.TraceSteps.refl 0 []
    | append_singleton u' c ihu' =>
      simpa [List.reverse_append] using hstep0 u' ihu' c
  have hstepL0 : ∀ (u : List (Fin 3)) (e : Fin 3),
      (u ++ [e], u.reverse) ∈ algo1Class palindromeAutomaton
        (match e.val with | 0 => 1 | 1 => 2 | _ => 3) := by
    intro u e
    have ht :=
      ((mem_algo1Class_iff palindromeAutomaton 0 (u, u.reverse)).mp (h0 u)).insert_middle [e]
    fin_cases e
    · have hs : (1 : Fin 5) ∈ palindromeAutomaton.stepLeft 0 0 := by
        simp [palindromeAutomaton]
      rw [mem_algo1Class_iff]
      simpa [List.append_assoc] using ht.trans
        (LinearAutomaton.TraceSteps.leftStep hs (LinearAutomaton.TraceSteps.refl 1 []))
    · have hs : (2 : Fin 5) ∈ palindromeAutomaton.stepLeft 0 1 := by
        simp [palindromeAutomaton]
      rw [mem_algo1Class_iff]
      simpa [List.append_assoc] using ht.trans
        (LinearAutomaton.TraceSteps.leftStep hs (LinearAutomaton.TraceSteps.refl 2 []))
    · have hs : (3 : Fin 5) ∈ palindromeAutomaton.stepLeft 0 2 := by
        simp [palindromeAutomaton]
      rw [mem_algo1Class_iff]
      simpa [List.append_assoc] using ht.trans
        (LinearAutomaton.TraceSteps.leftStep hs (LinearAutomaton.TraceSteps.refl 3 []))
  fin_cases q
  · rcases p with ⟨u, v⟩
    change v = u.reverse at hp
    subst hp
    exact h0 u
  · rcases hp with ⟨u, rfl⟩
    exact hstepL0 u 0
  · rcases hp with ⟨u, rfl⟩
    exact hstepL0 u 1
  · rcases hp with ⟨u, rfl⟩
    exact hstepL0 u 2
  · rcases hp with ⟨u, v, e, f, hef, rfl⟩
    have h4_base : (u ++ [e], f :: u.reverse) ∈ algo1Class palindromeAutomaton 4 := by
      have ht := ((mem_algo1Class_iff _ _ _).mp (hstepL0 u e)).insert_middle [f]
      have hs : (4 : Fin 5) ∈ palindromeAutomaton.stepRight
          (match e.val with | 0 => 1 | 1 => 2 | _ => 3) f := by
        fin_cases e <;> fin_cases f <;> simp_all [palindromeAutomaton]
      rw [mem_algo1Class_iff]
      simpa [List.append_assoc] using ht.trans
        (LinearAutomaton.TraceSteps.rightStep (w₁ := []) hs (LinearAutomaton.TraceSteps.refl 4 []))
    induction v using List.reverseRecOn with
    | nil => simpa using h4_base
    | append_singleton v' a ih =>
      have ht := ((mem_algo1Class_iff _ _ _).mp ih).insert_middle [a]
      have hs : (4 : Fin 5) ∈ palindromeAutomaton.stepLeft 4 a := by
        fin_cases a <;> simp [palindromeAutomaton]
      rw [mem_algo1Class_iff]
      simpa [List.append_assoc] using ht.trans
        (LinearAutomaton.TraceSteps.leftStep hs (LinearAutomaton.TraceSteps.refl 4 []))

private theorem palClass_of_algo1Class (q : Fin 5) (p : Presu (Fin 3))
    (hp : p ∈ algo1Class palindromeAutomaton q) : p ∈ palClass q := by
  have hmem : p ∈ algo1Level palindromeAutomaton (p.1.length + p.2.length) q :=
    (mem_algo1Level_iff _ _ _ _).mpr ⟨rfl, (mem_algo1Class_iff _ _ _).mp hp⟩
  suffices ∀ (k : ℕ) (s : Fin 5) (p : Presu (Fin 3)),
      p ∈ algo1Level palindromeAutomaton k s → p ∈ palClass s from
    this (p.1.length + p.2.length) q p hmem
  intro k
  induction k with
  | zero =>
    intro s p hp0
    rcases (mem_algo1Level_zero_iff palindromeAutomaton s p).mp hp0 with ⟨rfl, rfl⟩
    rfl
  | succ k ih =>
    intro s p hpk
    rcases (mem_algo1Level_succ_iff palindromeAutomaton k s p).mp hpk with
      ⟨si, u', v', a, hp', hstep, rfl⟩ | ⟨si, u', v', a, hp', hstep, rfl⟩
    · have hsi := ih si (u', v') hp'
      fin_cases si
      · fin_cases a <;>
          (simp only [palindromeAutomaton, LinearAutomaton.ofHeadStep_stepLeft, Fin.isValue]
            at hstep
           subst hstep)
        · exact ⟨u', by simp [show v' = u'.reverse from hsi]⟩
        · exact ⟨u', by simp [show v' = u'.reverse from hsi]⟩
        · exact ⟨u', by simp [show v' = u'.reverse from hsi]⟩
      · simp [palindromeAutomaton] at hstep
      · simp [palindromeAutomaton] at hstep
      · simp [palindromeAutomaton] at hstep
      · fin_cases a <;>
          (simp only [palindromeAutomaton, LinearAutomaton.ofHeadStep_stepLeft, Fin.isValue]
            at hstep
           subst hstep)
        · rcases hsi with ⟨u₀, v₀, e, f, hef, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨u₀, v₀ ++ [0], e, f, hef, by simp [List.append_assoc]⟩
        · rcases hsi with ⟨u₀, v₀, e, f, hef, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨u₀, v₀ ++ [1], e, f, hef, by simp [List.append_assoc]⟩
        · rcases hsi with ⟨u₀, v₀, e, f, hef, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨u₀, v₀ ++ [2], e, f, hef, by simp [List.append_assoc]⟩
    · have hsi := ih si (u', v') hp'
      fin_cases si
      · simp [palindromeAutomaton] at hstep
      · fin_cases a <;>
          (simp only [palindromeAutomaton, LinearAutomaton.ofHeadStep_stepRight, Fin.isValue]
            at hstep
           subst hstep)
        · rcases hsi with ⟨u₀, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          change 0 :: u₀.reverse = (u₀ ++ [0]).reverse
          simp
        · rcases hsi with ⟨u₀, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨u₀, [], 0, 1, by decide, by simp⟩
        · rcases hsi with ⟨u₀, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨u₀, [], 0, 2, by decide, by simp⟩
      · fin_cases a <;>
          (simp only [palindromeAutomaton, LinearAutomaton.ofHeadStep_stepRight, Fin.isValue]
            at hstep
           subst hstep)
        · rcases hsi with ⟨u₀, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨u₀, [], 1, 0, by decide, by simp⟩
        · rcases hsi with ⟨u₀, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          change 1 :: u₀.reverse = (u₀ ++ [1]).reverse
          simp
        · rcases hsi with ⟨u₀, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨u₀, [], 1, 2, by decide, by simp⟩
      · fin_cases a <;>
          (simp only [palindromeAutomaton, LinearAutomaton.ofHeadStep_stepRight, Fin.isValue]
            at hstep
           subst hstep)
        · rcases hsi with ⟨u₀, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨u₀, [], 2, 0, by decide, by simp⟩
        · rcases hsi with ⟨u₀, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨u₀, [], 2, 1, by decide, by simp⟩
        · rcases hsi with ⟨u₀, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          change 2 :: u₀.reverse = (u₀ ++ [2]).reverse
          simp
      · simp [palindromeAutomaton] at hstep

/-- **Example 2 (`main.tex:541-571`)**: `palindromeAutomaton` is complete, one-head
deterministic, all-states-reachable, accepts `palindromeLang` over `Fin 3`, and Algorithm 1
produces the exact five equivalence classes `C₀..C₄`. -/
theorem palindromeAutomaton_spec :
    palindromeAutomaton.IsCompleteOneHead ∧
    palindromeAutomaton.AllStatesReachable ∧
    palindromeAutomaton.language = palindromeLang ∧
    (∀ q : Fin 5, algo1Class palindromeAutomaton q = palClass q) := by
  have hcomp : palindromeAutomaton.IsCompleteOneHead :=
    LinearAutomaton.isCompleteOneHead_ofHeadStep _ _ _ _
  have hcls : ∀ q : Fin 5, algo1Class palindromeAutomaton q = palClass q := fun q ↦
    Set.ext fun p ↦ ⟨palClass_of_algo1Class q p, palindromeAutomaton_trace_of_palClass q p⟩
  have hreach : palindromeAutomaton.AllStatesReachable := by
    rw [LinearAutomaton.allStatesReachable_iff]
    intro q
    have hne : (palClass q).Nonempty := by
      fin_cases q
      · exact ⟨([], []), rfl⟩
      · exact ⟨([0], []), [], rfl⟩
      · exact ⟨([1], []), [], rfl⟩
      · exact ⟨([2], []), [], rfl⟩
      · exact ⟨([0], [1]), [], [], 0, 1, by decide, rfl⟩
    obtain ⟨⟨u, v⟩, hp⟩ := hne
    rw [← hcls q, mem_algo1Class_iff] at hp
    exact ⟨u ++ v, hp.toSteps⟩
  have hlang : palindromeAutomaton.language = palindromeLang := by
    ext w
    rw [LinearAutomaton.mem_language_iff]
    constructor
    · rintro ⟨q, hqacc, hsteps⟩
      obtain ⟨u, v, ht⟩ := palindromeAutomaton.exists_traceSteps_of_steps hsteps
      have hcat : w = u ++ v := ht.word_eq_of_nil
      have hp : (u, v) ∈ palClass q := by
        rw [← hcls q, mem_algo1Class_iff]
        simpa [hcat] using ht
      fin_cases q
      · change v = u.reverse at hp
        subst hcat hp
        change u ++ u.reverse = (u ++ u.reverse).reverse
        simp
      · rcases hp with ⟨u₀, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        subst hcat
        change u₀ ++ [0] ++ u₀.reverse = (u₀ ++ [0] ++ u₀.reverse).reverse
        simp [List.append_assoc]
      · rcases hp with ⟨u₀, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        subst hcat
        change u₀ ++ [1] ++ u₀.reverse = (u₀ ++ [1] ++ u₀.reverse).reverse
        simp [List.append_assoc]
      · rcases hp with ⟨u₀, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        subst hcat
        change u₀ ++ [2] ++ u₀.reverse = (u₀ ++ [2] ++ u₀.reverse).reverse
        simp [List.append_assoc]
      · exact False.elim (hqacc rfl)
    · intro hpal
      obtain ⟨⟨q, u, v⟩, ht⟩ := (hcomp.existsUnique_traceFrom palindromeAutomaton.start w).exists
      refine ⟨q, ?_, ht.toSteps⟩
      have hcat : w = u ++ v := ht.word_eq_of_nil
      have hp : (u, v) ∈ palClass q := by
        rw [← hcls q, mem_algo1Class_iff]
        simpa [hcat] using ht
      intro hq4
      rw [hq4] at hp
      rcases hp with ⟨u₀, v₀, e, f, hef, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hw : u₀ ++ [e] ++ v₀ ++ (f :: u₀.reverse) =
          (u₀ ++ [e] ++ v₀ ++ (f :: u₀.reverse)).reverse := hcat ▸ hpal
      simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
        List.append_assoc] at hw
      have hdrop := congrArg (List.drop u₀.length) hw
      simp only [List.drop_left] at hdrop
      exact hef (List.cons.inj hdrop).1
  exact ⟨hcomp, hreach, hlang, hcls⟩

/-- Palindromes over `Fin 3` are `1`-rated linear (`main.tex:540`), belong to `2detLIN`,
and are not regular (`main.tex:537,740-742`), demonstrating proper containment
`REG ⊂ 2detLIN` and an infinite-index left-only BC. -/
theorem palindromeLang_is1Rated_is2detLIN_not_regular :
    IsKRatedLinear 1 1 (palindromeLang (T := Fin 3)) ∧
    Is2detLIN (palindromeLang (T := Fin 3)) ∧
    ¬ (palindromeLang (T := Fin 3)).IsRegular ∧
    ¬ (leftOnlyBC (palindromeLang (T := Fin 3))).Finite := by
  classical
  let g : ContextFreeGrammar (Fin 3) :=
    { NT := Unit
      initial := ()
      rules :=
        { ⟨(), []⟩,
          ⟨(), [Symbol.terminal 0]⟩,
          ⟨(), [Symbol.terminal 1]⟩,
          ⟨(), [Symbol.terminal 2]⟩,
          ⟨(), [Symbol.terminal 0, Symbol.nonterminal (), Symbol.terminal 0]⟩,
          ⟨(), [Symbol.terminal 1, Symbol.nonterminal (), Symbol.terminal 1]⟩,
          ⟨(), [Symbol.terminal 2, Symbol.nonterminal (), Symbol.terminal 2]⟩ } }
  have hg_rated : IsRatedLinearGrammar 1 1 g := by
    rw [isRatedLinearGrammar_iff]
    refine ⟨by decide, fun r hr ↦ ?_⟩
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨[], rfl⟩
    · exact Or.inl ⟨[0], rfl⟩
    · exact Or.inl ⟨[1], rfl⟩
    · exact Or.inl ⟨[2], rfl⟩
    · exact Or.inr ⟨[0], [0], (), rfl, rfl, rfl⟩
    · exact Or.inr ⟨[1], [1], (), rfl, rfl, rfl⟩
    · exact Or.inr ⟨[2], [2], (), rfl, rfl, rfl⟩
  have hg_lang : g.language = palindromeLang := by
    ext w
    rw [mem_language_iff_exists_linDerives hg_rated.isLinearGrammar]
    constructor
    · rintro ⟨r, hd⟩
      generalize hA : g.initial = A at hd
      clear hA
      induction hd with
      | @term _ w₀ hr =>
        simp only [g, Finset.mem_insert, Finset.mem_singleton, ContextFreeRule.mk.injEq,
          true_and] at hr
        rcases hr with h | h | h | h | h | h | h
        · have : w₀ = [] := List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) h
          subst this; rfl
        · have : w₀ = [0] := List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) h
          subst this; rfl
        · have : w₀ = [1] := List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) h
          subst this; rfl
        · have : w₀ = [2] := List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) h
          subst this; rfl
        · have hmem : Symbol.nonterminal () ∈ w₀.map Symbol.terminal := by rw [h]; simp
          simp at hmem
        · have hmem : Symbol.nonterminal () ∈ w₀.map Symbol.terminal := by rw [h]; simp
          simp at hmem
        · have hmem : Symbol.nonterminal () ∈ w₀.map Symbol.terminal := by rw [h]; simp
          simp at hmem
      | @step r' _ B u mid v hr _ ih =>
        cases B
        have hstep_pal : ∀ (c : Fin 3),
            u.map Symbol.terminal ++ [Symbol.nonterminal ()] ++ v.map Symbol.terminal =
              [Symbol.terminal c, Symbol.nonterminal (), Symbol.terminal c] →
            u ++ mid ++ v ∈ palindromeLang := by
          intro c h
          have hu1 : u = [c] := by
            cases u with
            | nil => simp at h
            | cons a u' =>
              cases u' with
              | nil =>
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                  List.cons.injEq, Symbol.terminal.injEq] at h
                rw [h.1]
              | cons b u'' =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
                cases h.2.1
          subst hu1
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
            List.cons.injEq, true_and] at h
          have hv1 : v = [c] := List.map_injective_iff.mpr (fun _ _ ↦ Symbol.terminal.inj) h
          subst hv1
          change [c] ++ mid ++ [c] = ([c] ++ mid ++ [c]).reverse
          have hmid : mid = mid.reverse := ih
          simp [← hmid]
        simp only [g, Finset.mem_insert, Finset.mem_singleton, ContextFreeRule.mk.injEq,
          true_and] at hr
        rcases hr with h | h | h | h | h | h | h
        · have hlen := congrArg List.length h; simp at hlen
        · have hmem : Symbol.nonterminal () ∈ [Symbol.terminal (0 : Fin 3)] := by rw [← h]; simp
          simp at hmem
        · have hmem : Symbol.nonterminal () ∈ [Symbol.terminal (1 : Fin 3)] := by rw [← h]; simp
          simp at hmem
        · have hmem : Symbol.nonterminal () ∈ [Symbol.terminal (2 : Fin 3)] := by rw [← h]; simp
          simp at hmem
        · exact hstep_pal 0 h
        · exact hstep_pal 1 h
        · exact hstep_pal 2 h
    · intro hpal
      induction hlen : w.length using Nat.strong_induction_on generalizing w with
      | ind len ih =>
        cases w with
        | nil => exact ⟨0, LinDerives.term (by simp [g])⟩
        | cons a w₁ =>
          cases w₁ with
          | nil =>
            fin_cases a <;> exact ⟨0, LinDerives.term (by simp [g])⟩
          | cons b w₂ =>
            have hne : b :: w₂ ≠ [] := List.cons_ne_nil _ _
            have hsplit : (b :: w₂).dropLast ++ [(b :: w₂).getLast hne] = b :: w₂ :=
              List.dropLast_append_getLast hne
            set mid := (b :: w₂).dropLast
            set c := (b :: w₂).getLast hne
            have hcat : a :: (mid ++ [c]) = a :: b :: w₂ := congrArg (List.cons a) hsplit
            have hpal' : a :: (mid ++ [c]) = (a :: (mid ++ [c])).reverse := hcat ▸ hpal
            rw [List.reverse_cons, List.reverse_append, List.reverse_singleton,
              List.singleton_append, List.cons_append] at hpal'
            rcases List.cons.inj hpal' with ⟨hac, hmid_rev⟩
            have hmid_rev' : mid ++ [a] = mid.reverse ++ [a] := by
              simpa [List.append_assoc, hac] using hmid_rev
            have hmid_pal : mid ∈ palindromeLang := List.append_cancel_right hmid_rev'
            have hmid_lt : mid.length < len := by
              have := congrArg List.length hsplit
              simp only [List.length_append, List.length_cons] at this
              simp only [List.length_cons] at hlen
              omega
            obtain ⟨r, hr⟩ := ih mid.length hmid_lt mid hmid_pal rfl
            have hrule : ⟨(), [a].map Symbol.terminal ++ [Symbol.nonterminal ()] ++
                [c].map Symbol.terminal⟩ ∈ g.rules := by
              rw [← hac]
              fin_cases a <;> simp [g]
            exact ⟨r + 1, by simpa [← hcat, List.append_assoc] using LinDerives.step hrule hr⟩
  have h1rated : IsKRatedLinear 1 1 (palindromeLang (T := Fin 3)) :=
    isKRatedLinear_iff.mpr ⟨by decide, 1, 1, g, rfl, hg_rated, hg_lang⟩
  have h2det : Is2detLIN (palindromeLang (T := Fin 3)) :=
    LinearAutomaton.is2detLIN_iff_completeOneHead.mpr
      ⟨Fin 5, inferInstance, palindromeAutomaton, palindromeAutomaton_spec.1,
        palindromeAutomaton_spec.2.2.1⟩
  have hnotreg : ¬ (palindromeLang (T := Fin 3)).IsRegular := by
    intro hreg
    have hfin : (Set.range (palindromeLang (T := Fin 3)).leftQuotient).Finite :=
      Language.isRegular_iff_finite_range_leftQuotient.mp hreg
    have hinj : Function.Injective (fun n : ℕ ↦
        (palindromeLang (T := Fin 3)).leftQuotient (List.replicate n (0 : Fin 3) ++ [1])) := by
      intro i j hij
      have hmem := congrArg (List.replicate i (0 : Fin 3) ∈ ·) hij
      simp only [Language.mem_leftQuotient] at hmem
      have hi : (List.replicate i (0 : Fin 3) ++ [1]) ++ List.replicate i 0 ∈ palindromeLang := by
        change (List.replicate i (0 : Fin 3) ++ [1]) ++ List.replicate i 0 =
          ((List.replicate i (0 : Fin 3) ++ [1]) ++ List.replicate i 0).reverse
        simp [List.append_assoc]
      have hj : (List.replicate j (0 : Fin 3) ++ [1]) ++ List.replicate i 0 ∈ palindromeLang :=
        hmem.mp hi
      have hj' : (List.replicate j (0 : Fin 3) ++ [1]) ++ List.replicate i 0 =
          ((List.replicate j (0 : Fin 3) ++ [1]) ++ List.replicate i 0).reverse := hj
      have hrev : List.replicate j (0 : Fin 3) ++ [1] ++ List.replicate i 0 =
          List.replicate i 0 ++ [1] ++ List.replicate j 0 := by
        simpa [List.reverse_append, List.append_assoc] using hj'
      have hidx_opt := congrArg (fun l ↦ l[min i j]?) hrev
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmin : min i j = i := Nat.min_eq_left hlt.le
        rw [hmin] at hidx_opt
        have hL : (List.replicate j (0 : Fin 3) ++ [1] ++ List.replicate i 0)[i]? = some 0 := by
          rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
            List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
        have hR : (List.replicate i (0 : Fin 3) ++ [1] ++ List.replicate j 0)[i]? = some 1 := by
          rw [List.append_assoc, List.getElem?_append_right (by simp),
            List.length_replicate, Nat.sub_self]
          rfl
        rw [hL, hR] at hidx_opt
        exact absurd (Option.some.inj hidx_opt) (by decide)
      · have hmin : min i j = j := Nat.min_eq_right hgt.le
        rw [hmin] at hidx_opt
        have hL : (List.replicate j (0 : Fin 3) ++ [1] ++ List.replicate i 0)[j]? = some 1 := by
          rw [List.append_assoc, List.getElem?_append_right (by simp),
            List.length_replicate, Nat.sub_self]
          rfl
        have hR : (List.replicate i (0 : Fin 3) ++ [1] ++ List.replicate j 0)[j]? = some 0 := by
          rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
            List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
        rw [hL, hR] at hidx_opt
        exact absurd (Option.some.inj hidx_opt) (by decide)
    have hinf : (Set.range (fun n : ℕ ↦
        (palindromeLang (T := Fin 3)).leftQuotient (List.replicate n 0 ++ [1]))).Infinite :=
      Set.infinite_range_of_injective hinj
    have hsub : Set.range (fun n : ℕ ↦
        (palindromeLang (T := Fin 3)).leftQuotient (List.replicate n 0 ++ [1])) ⊆
        Set.range (palindromeLang (T := Fin 3)).leftQuotient := by
      rintro _ ⟨n, rfl⟩
      exact ⟨List.replicate n 0 ++ [1], rfl⟩
    exact hinf (hfin.subset hsub)
  exact ⟨h1rated, h2det, hnotreg, (leftOnlyBC_infinite_of_not_isRegular hnotreg).2.2.2⟩

/-! ### Example 5 (`main.tex:644-665`): `{a^n b^n c^n} ∉ 2detLIN` -/

/-- The non-context-free language `{a^n b^n c^n | n ∈ ℕ}` over `Fin 3` (`0 = a`, `1 = b`,
`2 = c`, `main.tex:645`). -/
def anbncnLang : Language (Fin 3) :=
  { w | ∃ n : ℕ, w = List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 2 }

/-- Distinct presus `(a^m, c^k)` and `(a^j, c^ℓ)` are never equivalent with respect to
`{a^n b^n c^n}` (`main.tex:651-661`). -/
theorem anbncn_not_presuEquiv {m k j l : ℕ} (hne : (m, k) ≠ (j, l)) :
    ¬ PresuEquiv anbncnLang (List.replicate m 0, List.replicate k 2)
      (List.replicate j 0, List.replicate l 2) := by
  intro heq
  let M := max m k
  let w : List (Fin 3) :=
    List.replicate (M - m) 0 ++ List.replicate M 1 ++ List.replicate (M - k) 2
  have h1 : List.replicate m 0 ++ w ++ List.replicate k 2 ∈ anbncnLang := by
    refine ⟨M, ?_⟩
    have hm : m + (M - m) = M := by omega
    have hk : (M - k) + k = M := by omega
    dsimp only [w]
    rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add, hm,
      List.append_assoc, List.append_assoc, ← List.replicate_add, hk, ← List.append_assoc]
  have h2 : List.replicate j 0 ++ w ++ List.replicate l 2 ∈ anbncnLang :=
    (presuEquiv_iff.mp heq w).mp h1
  obtain ⟨r, hr⟩ := h2
  have hcat : List.replicate j 0 ++ w ++ List.replicate l 2 =
      List.replicate (j + (M - m)) 0 ++ List.replicate M 1 ++ List.replicate ((M - k) + l) 2 := by
    dsimp only [w]
    rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add,
      List.append_assoc, List.append_assoc, ← List.replicate_add, ← List.append_assoc]
  obtain ⟨hr0, hr1, hr2⟩ := replicate_fin3_inj (hcat.symm.trans hr)
  apply hne
  exact Prod.ext (by omega) (by omega)

/-- **Example 5 (`main.tex:644-665`)**: `{a^n b^n c^n}` does not belong to `2detLIN`. -/
theorem anbncn_not_is2detLIN : ¬ Is2detLIN anbncnLang := by
  intro h2det
  obtain ⟨Q, hfinQ, A, hcomp, hlang⟩ := LinearAutomaton.is2detLIN_iff_completeOneHead.mp h2det
  let i := Fintype.card Q
  let w : List (Fin 3) :=
    List.replicate (2 * i) 0 ++ List.replicate (2 * i) 1 ++ List.replicate (2 * i) 2
  have htrace : ∀ (t : ℕ), t ≤ 2 * i →
      ∃ (q : Q) (m k : ℕ), m + k = t ∧
        A.TraceSteps A.start w q
          (List.replicate (2 * i - m) 0 ++ List.replicate (2 * i) 1 ++
            List.replicate (2 * i - k) 2)
          (List.replicate m 0) (List.replicate k 2) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨A.start, 0, 0, rfl, by simpa [w] using LinearAutomaton.TraceSteps.refl A.start w⟩
    | succ t ih =>
      intro ht
      obtain ⟨q, m, k, hmk, htr⟩ := ih (by omega)
      have hm_lt : m < 2 * i := by omega
      have hk_lt : k < 2 * i := by omega
      rcases ((LinearAutomaton.isCompleteOneHead_iff A).mp hcomp) q with ⟨_, hR⟩ | ⟨_, hL⟩
      · obtain ⟨q', hq', _⟩ := hR 2
        refine ⟨q', m, k + 1, by omega, ?_⟩
        have hrem : List.replicate (2 * i - m) (0 : Fin 3) ++ List.replicate (2 * i) 1 ++
            List.replicate (2 * i - k) 2 =
            (List.replicate (2 * i - m) 0 ++ List.replicate (2 * i) 1 ++
              List.replicate (2 * i - (k + 1)) 2) ++ [2] := by
          have hk' : 2 * i - k = (2 * i - (k + 1)) + 1 := by omega
          rw [hk', List.replicate_succ']
          simp [List.append_assoc]
        have hstep := LinearAutomaton.TraceSteps.rightStep hq'
          (LinearAutomaton.TraceSteps.refl q' (List.replicate (2 * i - m) 0 ++
            List.replicate (2 * i) 1 ++ List.replicate (2 * i - (k + 1)) 2))
        have htr' := htr.trans (hrem.symm ▸ hstep)
        simpa [List.replicate_succ] using htr'
      · obtain ⟨q', hq', _⟩ := hL 0
        refine ⟨q', m + 1, k, by omega, ?_⟩
        have hrem : List.replicate (2 * i - m) (0 : Fin 3) ++ List.replicate (2 * i) 1 ++
            List.replicate (2 * i - k) 2 =
            0 :: (List.replicate (2 * i - (m + 1)) 0 ++ List.replicate (2 * i) 1 ++
              List.replicate (2 * i - k) 2) := by
          have hm' : 2 * i - m = (2 * i - (m + 1)) + 1 := by omega
          rw [hm', List.replicate_succ]
          simp [List.cons_append]
        have hstep := LinearAutomaton.TraceSteps.leftStep hq'
          (LinearAutomaton.TraceSteps.refl q' (List.replicate (2 * i - (m + 1)) 0 ++
            List.replicate (2 * i) 1 ++ List.replicate (2 * i - k) 2))
        have htr' := htr.trans (hrem.symm ▸ hstep)
        simpa [List.replicate_succ'] using htr'
  let qAt : Fin (2 * i + 1) → Q := fun t ↦ (htrace t.val (by omega)).choose
  have hinj : Function.Injective qAt := by
    intro t₁ t₂ hqeq
    by_contra hne
    have hs₁ := (htrace t₁.val (by omega)).choose_spec
    have hs₂ := (htrace t₂.val (by omega)).choose_spec
    obtain ⟨m₁, k₁, hmk₁, htr₁⟩ := hs₁
    obtain ⟨m₂, k₂, hmk₂, htr₂⟩ := hs₂
    have hneq_pair : (m₁, k₁) ≠ (m₂, k₂) := by
      intro hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact hne (Fin.ext (by omega))
    have hpeq : PresuEquiv anbncnLang (List.replicate m₁ 0, List.replicate k₁ 2)
        (List.replicate m₂ 0, List.replicate k₂ 2) := by
      rw [presuEquiv_iff_twoSidedQuotient_eq, ← hlang]
      have h1 := hcomp.isStepDeterministic.twoSidedQuotient_eq_acceptsFrom
        (traceSteps_strip_middle htr₁)
      have h2 := hcomp.isStepDeterministic.twoSidedQuotient_eq_acceptsFrom
        (traceSteps_strip_middle htr₂)
      rw [h1, h2]
      exact congrArg A.acceptsFrom hqeq
    exact anbncn_not_presuEquiv hneq_pair hpeq
  have hle : 2 * i + 1 ≤ Fintype.card Q := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective qAt hinj
  omega

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate joint-hypothesis witness for `thm_MN2_of_headConsistent_bc` using the
non-regular `2detLIN` language `palindromeLang` over `Fin 3` and its 5-class BC. -/
theorem thm_MN2_of_headConsistent_bc_nonvacuous :
    ∃ (L : Language (Fin 3)) (Ω : Set (Set (Presu (Fin 3)))),
      ¬ L.IsRegular ∧ IsBC L Ω ∧ IsCompleteBC Ω ∧ ¬ HasCrossingPair Ω ∧
      Ω.Finite ∧ IsHeadConsistentBC Ω ∧ Ω.ncard = 5 := by
  have hcomp := palindromeAutomaton_spec.1
  have hlang := palindromeAutomaton_spec.2.2.1
  have hcls := palindromeAutomaton_spec.2.2.2
  obtain ⟨hpBC, hcompBC, _, hfinP⟩ := claim1_algo1 hcomp
  have hncBC := claim2_algo1_no_crossing hcomp
  have hacc_ne : ∀ q₁ q₂ : Fin 5, q₁ ≠ q₂ →
      palindromeAutomaton.acceptsFrom q₁ ≠ palindromeAutomaton.acceptsFrom q₂ := by
    intro q₁ q₂ hne heq
    let palTest : Fin 5 → List (Fin 3) → Bool
      | ⟨0, _⟩, w => w == w.reverse
      | ⟨1, _⟩, w => ([0] ++ w) == ([0] ++ w).reverse
      | ⟨2, _⟩, w => ([1] ++ w) == ([1] ++ w).reverse
      | ⟨3, _⟩, w => ([2] ++ w) == ([2] ++ w).reverse
      | ⟨4, _⟩, _ => false
    have htest : ∀ (q : Fin 5) (w : List (Fin 3)),
        w ∈ palindromeAutomaton.acceptsFrom q ↔ palTest q w = true := by
      intro q w
      have hp : (match q.val with
          | 0 => ([], [])
          | 1 => ([0], [])
          | 2 => ([1], [])
          | 3 => ([2], [])
          | _ => ([0], [1])) ∈ algo1Class palindromeAutomaton q := by
        rw [hcls q]
        fin_cases q
        · rfl
        · exact ⟨[], rfl⟩
        · exact ⟨[], rfl⟩
        · exact ⟨[], rfl⟩
        · exact ⟨[], [], 0, 1, by decide, rfl⟩
      have ht := (mem_algo1Class_iff palindromeAutomaton q _).mp hp
      have hq := hcomp.isStepDeterministic.twoSidedQuotient_eq_acceptsFrom ht
      have hmem := congrArg (w ∈ ·) hq
      rw [hlang, mem_twoSidedQuotient] at hmem
      rw [← hmem]
      fin_cases q
      · dsimp only [palTest]; simp only [List.nil_append, List.append_nil, beq_iff_eq]; rfl
      · dsimp only [palTest]; simp only [List.append_nil, beq_iff_eq]; rfl
      · dsimp only [palTest]; simp only [List.append_nil, beq_iff_eq]; rfl
      · dsimp only [palTest]; simp only [List.append_nil, beq_iff_eq]; rfl
      · dsimp only [palTest]
        simp only [Bool.false_eq_true, iff_false]
        intro hpal
        have hrev : (([0] ++ w ++ [1]) : List (Fin 3)) = ([0] ++ w ++ [1]).reverse := hpal
        rw [List.append_assoc, List.singleton_append, List.reverse_cons, List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.cons_append] at hrev
        have h01 : (0 : Fin 3) = 1 := (List.cons.inj hrev).1
        exact absurd h01 (by decide)
    have hcheck : ∀ w : List (Fin 3), palTest q₁ w = palTest q₂ w := by
      intro w
      have hiff : (palTest q₁ w = true) ↔ (palTest q₂ w = true) := by
        rw [← htest q₁ w, ← htest q₂ w, heq]
      cases h1 : palTest q₁ w <;> cases h2 : palTest q₂ w <;> simp_all
    have h0 := hcheck []
    have h1 := hcheck [0]
    have h2 := hcheck [1]
    have h3 := hcheck [2]
    fin_cases q₁ <;> fin_cases q₂ <;> first | exact hne rfl | (revert h0 h1 h2 h3; decide)
  have hBC : IsBC palindromeLang (algo1PseudoBC palindromeAutomaton) := by
    rw [isBC_iff]
    obtain ⟨hne, _, hsame⟩ := isPseudoBC_iff.mp (hlang ▸ hpBC)
    refine ⟨hne, hsame, ?_⟩
    intro C₁ hC₁ C₂ hC₂ hCne p₁ hp₁ p₂ hp₂ heq
    obtain ⟨q₁, rfl, _⟩ := (mem_algo1PseudoBC_iff _ _).mp hC₁
    obtain ⟨q₂, rfl, _⟩ := (mem_algo1PseudoBC_iff _ _).mp hC₂
    have hqne : q₁ ≠ q₂ := fun h ↦ hCne (congrArg _ h)
    have ht₁ := (mem_algo1Class_iff _ _ _).mp hp₁
    have ht₂ := (mem_algo1Class_iff _ _ _).mp hp₂
    rw [presuEquiv_iff_twoSidedQuotient_eq, ← hlang,
      hcomp.isStepDeterministic.twoSidedQuotient_eq_acceptsFrom ht₁,
      hcomp.isStepDeterministic.twoSidedQuotient_eq_acceptsFrom ht₂] at heq
    exact hacc_ne q₁ q₂ hqne heq
  have hstep_dir : ∀ (q : Fin 5) (p : Presu (Fin 3)),
      p ∈ algo1Class palindromeAutomaton q →
      (IsLeftStepping (algo1PseudoBC palindromeAutomaton) p ↔ q = 0 ∨ q = 4) := by
    intro q p hp
    have ht := (mem_algo1Class_iff _ _ _).mp hp
    rw [isLeftStepping_iff]
    constructor
    · intro hL
      by_contra hnot
      have hR : ∃ q', q' ∈ palindromeAutomaton.stepRight q 0 := by
        fin_cases q
        · exact False.elim (hnot (Or.inl rfl))
        · exact ⟨0, by simp [palindromeAutomaton]⟩
        · exact ⟨4, by simp [palindromeAutomaton]⟩
        · exact ⟨4, by simp [palindromeAutomaton]⟩
        · exact False.elim (hnot (Or.inr rfl))
      obtain ⟨q', hq'⟩ := hR
      have hRmem : (p.1, 0 :: p.2) ∈ bcPresus (algo1PseudoBC palindromeAutomaton) := by
        refine mem_bcPresus_iff.mpr ⟨algo1Class palindromeAutomaton q',
          (mem_algo1PseudoBC_iff _ _).mpr ⟨q', rfl, ⟨(p.1, 0 :: p.2), ?_⟩⟩, ?_⟩
        all_goals
          rw [mem_algo1Class_iff]
          simpa [List.append_assoc] using (ht.insert_middle [0]).trans
            (LinearAutomaton.TraceSteps.rightStep hq' (LinearAutomaton.TraceSteps.refl q' []))
      exact not_both_step_presu hcompBC p.1 p.2 0 (hL 0) hRmem
    · intro hq a
      rcases ((LinearAutomaton.isCompleteOneHead_iff palindromeAutomaton).mp hcomp) q with
        ⟨hL0, _⟩ | ⟨_, hL⟩
      · exfalso
        have hLne : palindromeAutomaton.stepLeft q a ≠ ∅ := by
          rcases hq with rfl | rfl <;> simp [palindromeAutomaton]
        exact hLne (hL0 a)
      · obtain ⟨q', hq', _⟩ := hL a
        refine mem_bcPresus_iff.mpr ⟨algo1Class palindromeAutomaton q',
          (mem_algo1PseudoBC_iff _ _).mpr ⟨q', rfl, ⟨(p.1 ++ [a], p.2), ?_⟩⟩, ?_⟩
        all_goals
          rw [mem_algo1Class_iff]
          simpa [List.append_assoc] using (ht.insert_middle [a]).trans
            (LinearAutomaton.TraceSteps.leftStep hq' (LinearAutomaton.TraceSteps.refl q' []))
  have hHC : IsHeadConsistentBC (algo1PseudoBC palindromeAutomaton) := by
    rw [isHeadConsistentBC_iff]
    refine ⟨?_, ?_⟩
    · intro C hC p₁ hp₁ p₂ hp₂ hL₁ _ a
      obtain ⟨q, rfl, _⟩ := (mem_algo1PseudoBC_iff _ _).mp hC
      have hq : q = 0 ∨ q = 4 := (hstep_dir q p₁ hp₁).mp hL₁
      have hLstep : ∃ q', q' ∈ palindromeAutomaton.stepLeft q a := by
        rcases ((LinearAutomaton.isCompleteOneHead_iff palindromeAutomaton).mp hcomp) q with
          ⟨hL0, _⟩ | ⟨_, hL⟩
        · exfalso
          have hLne : palindromeAutomaton.stepLeft q a ≠ ∅ := by
            rcases hq with rfl | rfl <;> simp [palindromeAutomaton]
          exact hLne (hL0 a)
        · exact (hL a).exists
      obtain ⟨q', hq'⟩ := hLstep
      have h1 : (p₁.1 ++ [a], p₁.2) ∈ algo1Class palindromeAutomaton q' := by
        rw [mem_algo1Class_iff]
        simpa [List.append_assoc] using
          ((mem_algo1Class_iff _ _ _).mp hp₁ |>.insert_middle [a]).trans
            (LinearAutomaton.TraceSteps.leftStep hq' (LinearAutomaton.TraceSteps.refl q' []))
      have h2 : (p₂.1 ++ [a], p₂.2) ∈ algo1Class palindromeAutomaton q' := by
        rw [mem_algo1Class_iff]
        simpa [List.append_assoc] using
          ((mem_algo1Class_iff _ _ _).mp hp₂ |>.insert_middle [a]).trans
            (LinearAutomaton.TraceSteps.leftStep hq' (LinearAutomaton.TraceSteps.refl q' []))
      rw [hstep_dir q' _ h1, hstep_dir q' _ h2]
    · intro C hC p₁ hp₁ p₂ hp₂ hR₁ _ a
      obtain ⟨q, rfl, _⟩ := (mem_algo1PseudoBC_iff _ _).mp hC
      have hnotL : ¬ (q = 0 ∨ q = 4) := fun hq ↦ by
        have hL₁ := (hstep_dir q p₁ hp₁).mpr hq
        exact not_both_step_presu hcompBC p₁.1 p₁.2 a
          ((isLeftStepping_iff _ _).mp hL₁ a) ((isRightStepping_iff _ _).mp hR₁ a)
      have hRstep : ∃ q', q' ∈ palindromeAutomaton.stepRight q a := by
        rcases ((LinearAutomaton.isCompleteOneHead_iff palindromeAutomaton).mp hcomp) q with
          ⟨_, hR⟩ | ⟨hR0, _⟩
        · exact (hR a).exists
        · exfalso
          have hRne : palindromeAutomaton.stepRight q a ≠ ∅ := by
            simpa [palindromeAutomaton] using not_or.mp hnotL
          exact hRne (hR0 a)
      obtain ⟨q', hq'⟩ := hRstep
      have h1 : (p₁.1, a :: p₁.2) ∈ algo1Class palindromeAutomaton q' := by
        rw [mem_algo1Class_iff]
        simpa [List.append_assoc] using
          ((mem_algo1Class_iff _ _ _).mp hp₁ |>.insert_middle [a]).trans
            (LinearAutomaton.TraceSteps.rightStep hq' (LinearAutomaton.TraceSteps.refl q' []))
      have h2 : (p₂.1, a :: p₂.2) ∈ algo1Class palindromeAutomaton q' := by
        rw [mem_algo1Class_iff]
        simpa [List.append_assoc] using
          ((mem_algo1Class_iff _ _ _).mp hp₂ |>.insert_middle [a]).trans
            (LinearAutomaton.TraceSteps.rightStep hq' (LinearAutomaton.TraceSteps.refl q' []))
      rw [hstep_dir q' _ h1, hstep_dir q' _ h2]
  have hcard : (algo1PseudoBC palindromeAutomaton).ncard = 5 := by
    have hrange :
        algo1PseudoBC palindromeAutomaton = Set.range (algo1Class palindromeAutomaton) := by
      ext C
      rw [mem_algo1PseudoBC_iff, Set.mem_range]
      constructor
      · rintro ⟨q, rfl, _⟩; exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩
        refine ⟨q, rfl, ?_⟩
        obtain ⟨w, hw⟩ :=
          (LinearAutomaton.allStatesReachable_iff palindromeAutomaton).mp
            palindromeAutomaton_spec.2.1 q
        obtain ⟨u, v, ht⟩ := palindromeAutomaton.exists_traceSteps_of_steps hw
        exact ⟨(u, v), (mem_algo1Class_iff _ _ _).mpr (by simpa [ht.word_eq_of_nil] using ht)⟩
    have hinj : Function.Injective (algo1Class palindromeAutomaton) := by
      intro q₁ q₂ heq
      by_contra hne
      obtain ⟨w, hw⟩ :=
        (LinearAutomaton.allStatesReachable_iff palindromeAutomaton).mp
          palindromeAutomaton_spec.2.1 q₁
      obtain ⟨u, v, ht⟩ := palindromeAutomaton.exists_traceSteps_of_steps hw
      have h1 : (u, v) ∈ algo1Class palindromeAutomaton q₁ :=
        (mem_algo1Class_iff _ _ _).mpr (by simpa [ht.word_eq_of_nil] using ht)
      have h2 : (u, v) ∈ algo1Class palindromeAutomaton q₂ := heq ▸ h1
      have ht2 := (mem_algo1Class_iff _ _ _).mp h2
      have hqeq := (hcomp.isStepDeterministic.twoSidedQuotient_eq_acceptsFrom ht).symm.trans
        (hcomp.isStepDeterministic.twoSidedQuotient_eq_acceptsFrom ht2)
      exact hacc_ne q₁ q₂ hne hqeq
    rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨palindromeLang, algo1PseudoBC palindromeAutomaton,
    palindromeLang_is1Rated_is2detLIN_not_regular.2.2.1, hBC, hcompBC, hncBC,
    (hfinP (Finite.of_fintype _)).1, hHC, hcard⟩

end Papers.arxiv_2507_15316

end
