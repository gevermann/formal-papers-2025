module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathijs van Noort, Femke Ongenae, Pieter
   Bonte, "On Syntactical Simplification of Temporal Operators in Negation-free MTL",
   arXiv:2509.10146, https://arxiv.org/abs/2509.10146. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10146.Defs

import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Temporal Operator Rewritings in Negation-Free Bounded MTL and MITL

Formalization of Section 3 (`Rewriting operators`) of Mathijs van Noort, Femke Ongenae, and Pieter
Bonte, *On Syntactical Simplification of Temporal Operators in Negation-free MTL*
(`arXiv:2509.10146`, `main.tex`).

## Main definitions

* `Papers.arxiv_2509_10146.leftHalfInterval`, `rightHalfInterval`, `spanPlusInterval`: the
  interval subscripts appearing in Theorems 3 and 4 (`main.tex:420-434, 500-510`).
* `Papers.arxiv_2509_10146.Formula.boxPlusNonSingletonRhs` and `boxMinusNonSingletonRhs`: the
  verbatim right-hand side expressions of Theorems 3 and 4.
* `Papers.arxiv_2509_10146.Formula.boxPlusBMITL` and `boxMinusBMITL`: strictly non-negative,
  non-singleton (Bounded MITL) rewritings of `⊞_I A` and `⊟_I A` for every `0 ≤ I.fst < I.snd`.

## Main results

* `Papers.arxiv_2509_10146.Formula.prop_diamond_since_until`: Proposition 1
  (`prop:diamond_si_ui`, `main.tex:266-268`), `◇⁺_I A ≡ ⊤ U_I A` and `◇⁻_I A ≡ ⊤ S_I A`.
* `Papers.arxiv_2509_10146.Formula.thm_alwaysAfter_singleton`: Theorem 1 (`th:AlwaysAfter2`,
  `main.tex:276-285`), singleton-interval rewriting of `⊞_I A`.
* `Papers.arxiv_2509_10146.Formula.thm_alwaysBefore_singleton`: Theorem 2 (`th:AlwaysBefore2`,
  `main.tex:314-321`), singleton-interval rewriting of `⊟_I A`.
* `Papers.arxiv_2509_10146.Formula.thm_alwaysAfter_nonSingleton`: Theorem 3 (`th:AlwaysAfter`,
  `main.tex:420-434`), non-singleton rewriting of `⊞_I A`.
* `Papers.arxiv_2509_10146.Formula.thm_alwaysBefore_nonSingleton`: Theorem 4 (`th:AlwaysBefore`,
  `main.tex:500-510`), non-singleton rewriting of `⊟_I A`.
* `Papers.arxiv_2509_10146.Formula.boxPlusNonSingletonRhs_isBMTL_iff`,
  `boxMinusNonSingletonRhs_isBMTL_iff`, `thm_alwaysAfter_nonneg_counterexample`, and
  `thm_alwaysBefore_nonneg_counterexample`: exact characterization and counterexample (`I = [0, 2]`)
  showing that the literal outer interval `[(3 i₁ - i₂) / 2, i₁]` in Theorems 3 and 4 is
  non-negative iff `i₂ ≤ 3 i₁`.
* `Papers.arxiv_2509_10146.Formula.boxPlusBMITL_equiv` and `boxMinusBMITL_equiv`: repaired
  strictly non-negative, non-singleton rewritings valid for every Bounded MITL interval
  `0 ≤ i₁ < i₂`.
-/

public section

namespace Papers.arxiv_2509_10146

/-! ### Interval Constructions for Theorems 3 and 4 -/

/-- Left outer interval `[(3 i₁ - i₂) / 2, i₁]` appearing in Theorems 3 and 4
(`main.tex:428, 506`). -/
@[expose] def leftHalfInterval (I : NonemptyInterval ℚ) : NonemptyInterval ℚ :=
  mkInterval ((3 * I.fst - I.snd) / 2) I.fst (by linarith [I.fst_le_snd])

/-- Right outer interval `[i₂, (3 i₂ - i₁) / 2]` appearing in Theorems 3 and 4
(`main.tex:431, 508`). -/
@[expose] def rightHalfInterval (I : NonemptyInterval ℚ) : NonemptyInterval ℚ :=
  mkInterval I.snd ((3 * I.snd - I.fst) / 2) (by linarith [I.fst_le_snd])

/-- Stretched span interval `[i₂ - i₁, i₂ - i₁ + δ]` appearing in Theorems 3 and 4
(`main.tex:428, 431, 506, 508`). -/
@[expose] def spanPlusInterval (I : NonemptyInterval ℚ) (δ : ℚ) (hδ : 0 ≤ δ) :
    NonemptyInterval ℚ :=
  mkInterval (I.snd - I.fst) (I.snd - I.fst + δ) (by linarith)

/-- Lower endpoint of `leftHalfInterval I`. -/
@[simp] theorem leftHalfInterval_fst (I : NonemptyInterval ℚ) :
    (leftHalfInterval I).fst = (3 * I.fst - I.snd) / 2 := rfl

/-- Upper endpoint of `leftHalfInterval I`. -/
@[simp] theorem leftHalfInterval_snd (I : NonemptyInterval ℚ) :
    (leftHalfInterval I).snd = I.fst := rfl

/-- Lower endpoint of `rightHalfInterval I`. -/
@[simp] theorem rightHalfInterval_fst (I : NonemptyInterval ℚ) :
    (rightHalfInterval I).fst = I.snd := rfl

/-- Upper endpoint of `rightHalfInterval I`. -/
@[simp] theorem rightHalfInterval_snd (I : NonemptyInterval ℚ) :
    (rightHalfInterval I).snd = (3 * I.snd - I.fst) / 2 := rfl

/-- Lower endpoint of `spanPlusInterval I δ hδ`. -/
@[simp] theorem spanPlusInterval_fst (I : NonemptyInterval ℚ) (δ : ℚ) (hδ : 0 ≤ δ) :
    (spanPlusInterval I δ hδ).fst = I.snd - I.fst := rfl

/-- Upper endpoint of `spanPlusInterval I δ hδ`. -/
@[simp] theorem spanPlusInterval_snd (I : NonemptyInterval ℚ) (δ : ℚ) (hδ : 0 ≤ δ) :
    (spanPlusInterval I δ hδ).snd = I.snd - I.fst + δ := rfl

/-- `leftHalfInterval I` is non-negative iff `I.snd ≤ 3 * I.fst`. -/
theorem isNonnegInterval_leftHalfInterval_iff (I : NonemptyInterval ℚ) :
    IsNonnegInterval (leftHalfInterval I) ↔ I.snd ≤ 3 * I.fst := by
  rw [isNonnegInterval_iff, leftHalfInterval_fst]
  constructor <;> intro h <;> linarith

/-- `leftHalfInterval I` is non-singleton iff `I` is non-singleton. -/
theorem isNonSingletonInterval_leftHalfInterval_iff (I : NonemptyInterval ℚ) :
    IsNonSingletonInterval (leftHalfInterval I) ↔ IsNonSingletonInterval I := by
  rw [isNonSingletonInterval_iff, isNonSingletonInterval_iff, leftHalfInterval_fst,
    leftHalfInterval_snd]
  constructor <;> intro h <;> linarith

/-- `rightHalfInterval I` is always non-negative when `I` is non-negative. -/
theorem isNonnegInterval_rightHalfInterval {I : NonemptyInterval ℚ} (hI : IsNonnegInterval I) :
    IsNonnegInterval (rightHalfInterval I) :=
  (isNonnegInterval_iff _).mpr hI.snd_nonneg

/-- `rightHalfInterval I` is non-singleton iff `I` is non-singleton. -/
theorem isNonSingletonInterval_rightHalfInterval_iff (I : NonemptyInterval ℚ) :
    IsNonSingletonInterval (rightHalfInterval I) ↔ IsNonSingletonInterval I := by
  rw [isNonSingletonInterval_iff, isNonSingletonInterval_iff, rightHalfInterval_fst,
    rightHalfInterval_snd]
  constructor <;> intro h <;> linarith

/-- `spanPlusInterval I δ hδ` is always non-negative. -/
theorem isNonnegInterval_spanPlusInterval (I : NonemptyInterval ℚ) (δ : ℚ) (hδ : 0 ≤ δ) :
    IsNonnegInterval (spanPlusInterval I δ hδ) := by
  rw [isNonnegInterval_iff, spanPlusInterval_fst]
  linarith [I.fst_le_snd]

/-- `spanPlusInterval I δ hδ` is non-singleton iff `0 < δ`. -/
theorem isNonSingletonInterval_spanPlusInterval_iff (I : NonemptyInterval ℚ) (δ : ℚ) (hδ : 0 ≤ δ) :
    IsNonSingletonInterval (spanPlusInterval I δ hδ) ↔ 0 < δ := by
  rw [isNonSingletonInterval_iff, spanPlusInterval_fst, spanPlusInterval_snd]
  constructor <;> intro h <;> linarith

namespace Formula

variable {P : Type*}

/-! ### Proposition 1 (`prop:diamond_si_ui`, `main.tex:266-268`) -/

/-- First half of Proposition 1 (`prop:diamond_si_ui`, `main.tex:267`): `◇⁺_I A ≡ ⊤ U_I A`. -/
theorem diamondPlus_equiv_top_until (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondPlus I A).Equiv (Formula.until I top A) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_diamondPlus_iff, Model.satisfies_until_iff]
  constructor
  · rintro ⟨t', ht', hsat⟩
    exact ⟨t', ht', hsat, fun _ _ ↦ Model.satisfies_top M _⟩
  · rintro ⟨t', ht', hsat, -⟩
    exact ⟨t', ht', hsat⟩

/-- Second half of Proposition 1 (`prop:diamond_si_ui`, `main.tex:267`): `◇⁻_I A ≡ ⊤ S_I A`. -/
theorem diamondMinus_equiv_top_since (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondMinus I A).Equiv (since I top A) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_diamondMinus_iff, Model.satisfies_since_iff]
  constructor
  · rintro ⟨t', ht', hsat⟩
    exact ⟨t', ht', hsat, fun _ _ ↦ Model.satisfies_top M _⟩
  · rintro ⟨t', ht', hsat, -⟩
    exact ⟨t', ht', hsat⟩

/-- **Proposition 1** (`prop:diamond_si_ui`, `main.tex:266-268`): for any bounded rational interval
`I` and formula `A`, `◇⁺_I A ≡ ⊤ U_I A` and `◇⁻_I A ≡ ⊤ S_I A`. -/
theorem prop_diamond_since_until (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondPlus I A).Equiv (Formula.until I top A) ∧
      (diamondMinus I A).Equiv (since I top A) :=
  ⟨diamondPlus_equiv_top_until I A, diamondMinus_equiv_top_since I A⟩

/-! ### Theorem 1 (`th:AlwaysAfter2`, `main.tex:276-285`) -/

/-- First equivalence of Theorem 1 (`th:AlwaysAfter2`, `main.tex:280`):
`⊞_{[i₁, i₂]} A ≡ ◇⁺_{[i₁, i₁]} (A U_{[i₂ - i₁, i₂ - i₁]} ⊤)`. -/
theorem boxPlus_equiv_diamondPlus_until (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxPlus I A).Equiv
      (diamondPlus (NonemptyInterval.pure I.fst)
        (Formula.until (NonemptyInterval.pure (I.snd - I.fst)) A top)) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_boxPlus_iff, Model.satisfies_diamondPlus_iff]
  constructor
  · intro h
    refine ⟨t + I.fst, ?_, ?_⟩
    · simp only [NonemptyInterval.mem_def, NonemptyInterval.pure]
      constructor <;> linarith
    · rw [Model.satisfies_until_iff]
      refine ⟨t + I.snd, ?_, Model.satisfies_top M _, ?_⟩
      · simp only [NonemptyInterval.mem_def, NonemptyInterval.pure]
        constructor <;> linarith
      · intro t'' ht''
        apply h t''
        rw [NonemptyInterval.mem_def]
        constructor <;> linarith [ht''.1, ht''.2]
  · rintro ⟨t', ht', huntil⟩ t'' ht''
    rw [Model.satisfies_until_iff] at huntil
    rcases huntil with ⟨t₂, ht₂, -, hall⟩
    simp only [NonemptyInterval.mem_def, NonemptyInterval.pure] at ht' ht₂
    rw [NonemptyInterval.mem_def] at ht''
    apply hall t''
    constructor <;> linarith [ht'.1, ht'.2, ht₂.1, ht₂.2, ht''.1, ht''.2]

/-- Second equivalence of Theorem 1 (`th:AlwaysAfter2`, `main.tex:282`):
`◇⁺_{[i₁, i₁]} (A U_{[i₂ - i₁, i₂ - i₁]} ⊤) ≡ ⊤ U_{[i₁, i₁]} (A U_{[i₂ - i₁, i₂ - i₁]} ⊤)`. -/
theorem diamondPlus_until_equiv_top_until_until (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondPlus (NonemptyInterval.pure I.fst)
      (Formula.until (NonemptyInterval.pure (I.snd - I.fst)) A top)).Equiv
      (Formula.until (NonemptyInterval.pure I.fst) top
        (Formula.until (NonemptyInterval.pure (I.snd - I.fst)) A top)) :=
  diamondPlus_equiv_top_until _ _

/-- Combined equivalence from Theorem 1 (`th:AlwaysAfter2`, `main.tex:280-282`):
`⊞_{[i₁, i₂]} A ≡ ⊤ U_{[i₁, i₁]} (A U_{[i₂ - i₁, i₂ - i₁]} ⊤)`. -/
theorem boxPlus_equiv_top_until_until (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxPlus I A).Equiv
      (Formula.until (NonemptyInterval.pure I.fst) top
        (Formula.until (NonemptyInterval.pure (I.snd - I.fst)) A top)) :=
  (boxPlus_equiv_diamondPlus_until I A).trans (diamondPlus_until_equiv_top_until_until I A)

/-- **Theorem 1** (`th:AlwaysAfter2`, `main.tex:276-285`):
`⊞_I A ≡ ◇⁺_{[i₁, i₁]} (A U_{[i₂ - i₁, i₂ - i₁]} ⊤) ≡ ⊤ U_{[i₁, i₁]} (A U_{[i₂ - i₁, i₂ - i₁]} ⊤)`.
-/
theorem thm_alwaysAfter_singleton (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxPlus I A).Equiv
      (diamondPlus (NonemptyInterval.pure I.fst)
        (Formula.until (NonemptyInterval.pure (I.snd - I.fst)) A top)) ∧
    (diamondPlus (NonemptyInterval.pure I.fst)
      (Formula.until (NonemptyInterval.pure (I.snd - I.fst)) A top)).Equiv
      (Formula.until (NonemptyInterval.pure I.fst) top
        (Formula.until (NonemptyInterval.pure (I.snd - I.fst)) A top)) :=
  ⟨boxPlus_equiv_diamondPlus_until I A, diamondPlus_until_equiv_top_until_until I A⟩

/-- Both rewritten expressions in Theorem 1 remain in BMTL whenever `I` is non-negative and `A` is
in BMTL. -/
theorem thm_alwaysAfter_singleton_isBMTL {I : NonemptyInterval ℚ} (hI : IsNonnegInterval I)
    {A : Formula P} (hA : A.IsBMTL) :
    (diamondPlus (NonemptyInterval.pure I.fst)
      (Formula.until (NonemptyInterval.pure (I.snd - I.fst)) A top)).IsBMTL ∧
    (Formula.until (NonemptyInterval.pure I.fst) top
      (Formula.until (NonemptyInterval.pure (I.snd - I.fst)) A top)).IsBMTL := by
  have hfst : IsNonnegInterval (NonemptyInterval.pure I.fst) :=
    isNonnegInterval_pure_iff.mpr ((isNonnegInterval_iff I).mp hI)
  have hdiff : IsNonnegInterval (NonemptyInterval.pure (I.snd - I.fst)) :=
    isNonnegInterval_pure_iff.mpr (sub_nonneg.mpr I.fst_le_snd)
  refine ⟨?_, ?_⟩
  · rw [isBMTL_diamondPlus_iff, isBMTL_until_iff]
    exact ⟨hfst, hdiff, hA, isBMTL_top⟩
  · rw [isBMTL_until_iff, isBMTL_until_iff]
    exact ⟨hfst, isBMTL_top, hdiff, hA, isBMTL_top⟩

/-! ### Theorem 2 (`th:AlwaysBefore2`, `main.tex:314-321`) -/

/-- First equivalence of Theorem 2 (`th:AlwaysBefore2`, `main.tex:317`):
`⊟_{[i₁, i₂]} A ≡ ◇⁻_{[i₁, i₁]} (A S_{[i₂ - i₁, i₂ - i₁]} ⊤)`. -/
theorem boxMinus_equiv_diamondMinus_since (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxMinus I A).Equiv
      (diamondMinus (NonemptyInterval.pure I.fst)
        (since (NonemptyInterval.pure (I.snd - I.fst)) A top)) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_boxMinus_iff, Model.satisfies_diamondMinus_iff]
  constructor
  · intro h
    refine ⟨t - I.fst, ?_, ?_⟩
    · simp only [NonemptyInterval.mem_def, NonemptyInterval.pure]
      constructor <;> linarith
    · rw [Model.satisfies_since_iff]
      refine ⟨t - I.snd, ?_, Model.satisfies_top M _, ?_⟩
      · simp only [NonemptyInterval.mem_def, NonemptyInterval.pure]
        constructor <;> linarith
      · intro t'' ht''
        apply h t''
        rw [NonemptyInterval.mem_def]
        constructor <;> linarith [ht''.1, ht''.2]
  · rintro ⟨t', ht', hsince⟩ t'' ht''
    rw [Model.satisfies_since_iff] at hsince
    rcases hsince with ⟨t₂, ht₂, -, hall⟩
    simp only [NonemptyInterval.mem_def, NonemptyInterval.pure] at ht' ht₂
    rw [NonemptyInterval.mem_def] at ht''
    apply hall t''
    constructor <;> linarith [ht'.1, ht'.2, ht₂.1, ht₂.2, ht''.1, ht''.2]

/-- Second equivalence of Theorem 2 (`th:AlwaysBefore2`, `main.tex:319`):
`◇⁻_{[i₁, i₁]} (A S_{[i₂ - i₁, i₂ - i₁]} ⊤) ≡ ⊤ S_{[i₁, i₁]} (A S_{[i₂ - i₁, i₂ - i₁]} ⊤)`. -/
theorem diamondMinus_since_equiv_top_since_since (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondMinus (NonemptyInterval.pure I.fst)
      (since (NonemptyInterval.pure (I.snd - I.fst)) A top)).Equiv
      (since (NonemptyInterval.pure I.fst) top
        (since (NonemptyInterval.pure (I.snd - I.fst)) A top)) :=
  diamondMinus_equiv_top_since _ _

/-- Combined equivalence from Theorem 2 (`th:AlwaysBefore2`, `main.tex:317-319`):
`⊟_{[i₁, i₂]} A ≡ ⊤ S_{[i₁, i₁]} (A S_{[i₂ - i₁, i₂ - i₁]} ⊤)`. -/
theorem boxMinus_equiv_top_since_since (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxMinus I A).Equiv
      (since (NonemptyInterval.pure I.fst) top
        (since (NonemptyInterval.pure (I.snd - I.fst)) A top)) :=
  (boxMinus_equiv_diamondMinus_since I A).trans (diamondMinus_since_equiv_top_since_since I A)

/-- **Theorem 2** (`th:AlwaysBefore2`, `main.tex:314-321`):
`⊟_I A ≡ ◇⁻_{[i₁, i₁]} (A S_{[i₂ - i₁, i₂ - i₁]} ⊤) ≡ ⊤ S_{[i₁, i₁]} (A S_{[i₂ - i₁, i₂ - i₁]} ⊤)`.
-/
theorem thm_alwaysBefore_singleton (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxMinus I A).Equiv
      (diamondMinus (NonemptyInterval.pure I.fst)
        (since (NonemptyInterval.pure (I.snd - I.fst)) A top)) ∧
    (diamondMinus (NonemptyInterval.pure I.fst)
      (since (NonemptyInterval.pure (I.snd - I.fst)) A top)).Equiv
      (since (NonemptyInterval.pure I.fst) top
        (since (NonemptyInterval.pure (I.snd - I.fst)) A top)) :=
  ⟨boxMinus_equiv_diamondMinus_since I A, diamondMinus_since_equiv_top_since_since I A⟩

/-- Both rewritten expressions in Theorem 2 remain in BMTL whenever `I` is non-negative and `A` is
in BMTL. -/
theorem thm_alwaysBefore_singleton_isBMTL {I : NonemptyInterval ℚ} (hI : IsNonnegInterval I)
    {A : Formula P} (hA : A.IsBMTL) :
    (diamondMinus (NonemptyInterval.pure I.fst)
      (since (NonemptyInterval.pure (I.snd - I.fst)) A top)).IsBMTL ∧
    (since (NonemptyInterval.pure I.fst) top
      (since (NonemptyInterval.pure (I.snd - I.fst)) A top)).IsBMTL := by
  have hfst : IsNonnegInterval (NonemptyInterval.pure I.fst) :=
    isNonnegInterval_pure_iff.mpr ((isNonnegInterval_iff I).mp hI)
  have hdiff : IsNonnegInterval (NonemptyInterval.pure (I.snd - I.fst)) :=
    isNonnegInterval_pure_iff.mpr (sub_nonneg.mpr I.fst_le_snd)
  refine ⟨?_, ?_⟩
  · rw [isBMTL_diamondMinus_iff, isBMTL_since_iff]
    exact ⟨hfst, hdiff, hA, isBMTL_top⟩
  · rw [isBMTL_since_iff, isBMTL_since_iff]
    exact ⟨hfst, isBMTL_top, hdiff, hA, isBMTL_top⟩

/-! ### Theorem 3 (`th:AlwaysAfter`, `main.tex:420-434`) -/

/-- The verbatim right-hand side of Theorem 3 (`th:AlwaysAfter`, `main.tex:428-431`):
`◇⁺_{[(3 i₁ - i₂)/2, i₁]} (A U_{[i₂ - i₁, i₂ - i₁ + κ]} ⊤) ∧`
`◇⁺_{[i₂, (3 i₂ - i₁)/2]} (A S_{[i₂ - i₁, i₂ - i₁ + λ]} ⊤)`. -/
@[expose] def boxPlusNonSingletonRhs (I : NonemptyInterval ℚ) (κ l : ℚ) (hκ : 0 ≤ κ) (hl : 0 ≤ l)
    (A : Formula P) : Formula P :=
  and
    (diamondPlus (leftHalfInterval I) (Formula.until (spanPlusInterval I κ hκ) A top))
    (diamondPlus (rightHalfInterval I) (since (spanPlusInterval I l hl) A top))

/-- **Theorem 3** (`th:AlwaysAfter`, `main.tex:420-434`):
for every closed rational interval `I = [i₁, i₂]`, positive `κ, λ`, and formula `A`,
`⊞_I A ≡ ◇⁺_{[(3 i₁ - i₂)/2, i₁]} (A U_{[i₂ - i₁, i₂ - i₁ + κ]} ⊤) ∧`
`◇⁺_{[i₂, (3 i₂ - i₁)/2]} (A S_{[i₂ - i₁, i₂ - i₁ + λ]} ⊤)`. -/
theorem thm_alwaysAfter_nonSingleton (I : NonemptyInterval ℚ) (κ l : ℚ)
    (hκ : 0 < κ) (hl : 0 < l) (A : Formula P) :
    (boxPlus I A).Equiv (boxPlusNonSingletonRhs I κ l hκ.le hl.le A) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_boxPlus_iff, boxPlusNonSingletonRhs, Model.satisfies_and_iff,
    Model.satisfies_diamondPlus_iff, Model.satisfies_diamondPlus_iff]
  constructor
  · intro h
    constructor
    · -- First conjunct: witness `t⁻ = t + I.fst` and `t₂ = t + I.snd`.
      refine ⟨t + I.fst, ?_, ?_⟩
      · rw [NonemptyInterval.mem_def, leftHalfInterval_fst, leftHalfInterval_snd]
        constructor <;> linarith [I.fst_le_snd]
      · rw [Model.satisfies_until_iff]
        refine ⟨t + I.snd, ?_, Model.satisfies_top M _, ?_⟩
        · rw [NonemptyInterval.mem_def, spanPlusInterval_fst, spanPlusInterval_snd]
          constructor <;> linarith
        · intro u hu
          apply h u
          rw [NonemptyInterval.mem_def]
          constructor <;> linarith [hu.1, hu.2]
    · -- Second conjunct: witness `t⁺ = t + I.snd` and `t₁ = t + I.fst`.
      refine ⟨t + I.snd, ?_, ?_⟩
      · rw [NonemptyInterval.mem_def, rightHalfInterval_fst, rightHalfInterval_snd]
        constructor <;> linarith [I.fst_le_snd]
      · rw [Model.satisfies_since_iff]
        refine ⟨t + I.fst, ?_, Model.satisfies_top M _, ?_⟩
        · rw [NonemptyInterval.mem_def, spanPlusInterval_fst, spanPlusInterval_snd]
          constructor <;> linarith
        · intro u hu
          apply h u
          rw [NonemptyInterval.mem_def]
          constructor <;> linarith [hu.1, hu.2]
  · rintro ⟨⟨tMinus, htMinus, huntil⟩, ⟨tPlus, htPlus, hsince⟩⟩ u hu
    rw [Model.satisfies_until_iff] at huntil
    rw [Model.satisfies_since_iff] at hsince
    rcases huntil with ⟨t₂, ht₂, -, hall₁⟩
    rcases hsince with ⟨t₁, ht₁, -, hall₂⟩
    rw [NonemptyInterval.mem_def, leftHalfInterval_fst, leftHalfInterval_snd] at htMinus
    rw [NonemptyInterval.mem_def, rightHalfInterval_fst, rightHalfInterval_snd] at htPlus
    rw [NonemptyInterval.mem_def, spanPlusInterval_fst, spanPlusInterval_snd] at ht₂ ht₁
    rw [NonemptyInterval.mem_def] at hu
    rcases le_total u (t + (I.fst + I.snd) / 2) with hle | hge
    · -- First half `[t + i₁, t + (i₁ + i₂)/2]` is covered by `[tMinus, t₂]`.
      apply hall₁ u
      constructor <;> linarith
    · -- Second half `[t + (i₁ + i₂)/2, t + i₂]` is covered by `[t₁, tPlus]`.
      apply hall₂ u
      constructor <;> linarith

/-! ### Theorem 4 (`th:AlwaysBefore`, `main.tex:500-510`) -/

/-- The verbatim right-hand side of Theorem 4 (`th:AlwaysBefore`, `main.tex:506-508`):
`◇⁻_{[(3 i₁ - i₂)/2, i₁]} (A S_{[i₂ - i₁, i₂ - i₁ + λ]} ⊤) ∧`
`◇⁻_{[i₂, (3 i₂ - i₁)/2]} (A U_{[i₂ - i₁, i₂ - i₁ + κ]} ⊤)`. -/
@[expose] def boxMinusNonSingletonRhs (I : NonemptyInterval ℚ) (κ l : ℚ) (hκ : 0 ≤ κ) (hl : 0 ≤ l)
    (A : Formula P) : Formula P :=
  and
    (diamondMinus (leftHalfInterval I) (since (spanPlusInterval I l hl) A top))
    (diamondMinus (rightHalfInterval I) (Formula.until (spanPlusInterval I κ hκ) A top))

/-- **Theorem 4** (`th:AlwaysBefore`, `main.tex:500-510`):
for every closed rational interval `I = [i₁, i₂]`, positive `κ, λ`, and formula `A`,
`⊟_I A ≡ ◇⁻_{[(3 i₁ - i₂)/2, i₁]} (A S_{[i₂ - i₁, i₂ - i₁ + λ]} ⊤) ∧`
`◇⁻_{[i₂, (3 i₂ - i₁)/2]} (A U_{[i₂ - i₁, i₂ - i₁ + κ]} ⊤)`. -/
theorem thm_alwaysBefore_nonSingleton (I : NonemptyInterval ℚ) (κ l : ℚ)
    (hκ : 0 < κ) (hl : 0 < l) (A : Formula P) :
    (boxMinus I A).Equiv (boxMinusNonSingletonRhs I κ l hκ.le hl.le A) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_boxMinus_iff, boxMinusNonSingletonRhs, Model.satisfies_and_iff,
    Model.satisfies_diamondMinus_iff, Model.satisfies_diamondMinus_iff]
  constructor
  · intro h
    constructor
    · -- First conjunct: witness `t⁺ = t - I.fst` and `t₁ = t - I.snd`.
      refine ⟨t - I.fst, ?_, ?_⟩
      · rw [NonemptyInterval.mem_def, leftHalfInterval_fst, leftHalfInterval_snd]
        constructor <;> linarith [I.fst_le_snd]
      · rw [Model.satisfies_since_iff]
        refine ⟨t - I.snd, ?_, Model.satisfies_top M _, ?_⟩
        · rw [NonemptyInterval.mem_def, spanPlusInterval_fst, spanPlusInterval_snd]
          constructor <;> linarith
        · intro u hu
          apply h u
          rw [NonemptyInterval.mem_def]
          constructor <;> linarith [hu.1, hu.2]
    · -- Second conjunct: witness `t⁻ = t - I.snd` and `t₂ = t - I.fst`.
      refine ⟨t - I.snd, ?_, ?_⟩
      · rw [NonemptyInterval.mem_def, rightHalfInterval_fst, rightHalfInterval_snd]
        constructor <;> linarith [I.fst_le_snd]
      · rw [Model.satisfies_until_iff]
        refine ⟨t - I.fst, ?_, Model.satisfies_top M _, ?_⟩
        · rw [NonemptyInterval.mem_def, spanPlusInterval_fst, spanPlusInterval_snd]
          constructor <;> linarith
        · intro u hu
          apply h u
          rw [NonemptyInterval.mem_def]
          constructor <;> linarith [hu.1, hu.2]
  · rintro ⟨⟨tPlus, htPlus, hsince⟩, ⟨tMinus, htMinus, huntil⟩⟩ u hu
    rw [Model.satisfies_since_iff] at hsince
    rw [Model.satisfies_until_iff] at huntil
    rcases hsince with ⟨t₁, ht₁, -, hall₁⟩
    rcases huntil with ⟨t₂, ht₂, -, hall₂⟩
    rw [NonemptyInterval.mem_def, leftHalfInterval_fst, leftHalfInterval_snd] at htPlus
    rw [NonemptyInterval.mem_def, rightHalfInterval_fst, rightHalfInterval_snd] at htMinus
    rw [NonemptyInterval.mem_def, spanPlusInterval_fst, spanPlusInterval_snd] at ht₁ ht₂
    rw [NonemptyInterval.mem_def] at hu
    rcases le_total u (t - (I.fst + I.snd) / 2) with hle | hge
    · -- Earlier half `[t - i₂, t - (i₁ + i₂)/2]` is covered by `[tMinus, t₂]`.
      apply hall₂ u
      constructor <;> linarith
    · -- Later half `[t - (i₁ + i₂)/2, t - i₁]` is covered by `[t₁, tPlus]`.
      apply hall₁ u
      constructor <;> linarith

/-! ### BMTL / BMITL Well-Formedness Characterization and Counterexamples for Theorems 3 and 4 -/

/-- Exact BMTL well-formedness condition for Theorem 3's right-hand side: assuming `I` is
non-negative and `A` is in BMTL, every interval subscript in `boxPlusNonSingletonRhs` is
non-negative iff `I.snd ≤ 3 * I.fst`. -/
theorem boxPlusNonSingletonRhs_isBMTL_iff {I : NonemptyInterval ℚ} (hI : IsNonnegInterval I)
    {κ l : ℚ} (hκ : 0 ≤ κ) (hl : 0 ≤ l) {A : Formula P} (hA : A.IsBMTL) :
    (boxPlusNonSingletonRhs I κ l hκ hl A).IsBMTL ↔ I.snd ≤ 3 * I.fst := by
  rw [boxPlusNonSingletonRhs, isBMTL_and_iff, isBMTL_diamondPlus_iff, isBMTL_diamondPlus_iff,
    isBMTL_until_iff, isBMTL_since_iff, isNonnegInterval_leftHalfInterval_iff]
  have h1 := isNonnegInterval_spanPlusInterval I κ hκ
  have h2 := isNonnegInterval_rightHalfInterval hI
  have h3 := isNonnegInterval_spanPlusInterval I l hl
  exact ⟨fun h ↦ h.1.1, fun hle ↦ ⟨⟨hle, h1, hA, isBMTL_top⟩, ⟨h2, h3, hA, isBMTL_top⟩⟩⟩

/-- Exact BMTL well-formedness condition for Theorem 4's right-hand side: assuming `I` is
non-negative and `A` is in BMTL, every interval subscript in `boxMinusNonSingletonRhs` is
non-negative iff `I.snd ≤ 3 * I.fst`. -/
theorem boxMinusNonSingletonRhs_isBMTL_iff {I : NonemptyInterval ℚ} (hI : IsNonnegInterval I)
    {κ l : ℚ} (hκ : 0 ≤ κ) (hl : 0 ≤ l) {A : Formula P} (hA : A.IsBMTL) :
    (boxMinusNonSingletonRhs I κ l hκ hl A).IsBMTL ↔ I.snd ≤ 3 * I.fst := by
  rw [boxMinusNonSingletonRhs, isBMTL_and_iff, isBMTL_diamondMinus_iff, isBMTL_diamondMinus_iff,
    isBMTL_since_iff, isBMTL_until_iff, isNonnegInterval_leftHalfInterval_iff]
  have h1 := isNonnegInterval_spanPlusInterval I l hl
  have h2 := isNonnegInterval_rightHalfInterval hI
  have h3 := isNonnegInterval_spanPlusInterval I κ hκ
  exact ⟨fun h ↦ h.1.1, fun hle ↦ ⟨⟨hle, h1, hA, isBMTL_top⟩, ⟨h2, h3, hA, isBMTL_top⟩⟩⟩

/-- Exact Bounded MITL well-formedness condition for Theorem 3's right-hand side: for non-negative
`I`, positive `κ, l`, and Bounded MITL `A`, `boxPlusNonSingletonRhs` is a Bounded MITL formula iff
`I` is non-singleton and `I.snd ≤ 3 * I.fst`. -/
theorem boxPlusNonSingletonRhs_isBMITL_iff {I : NonemptyInterval ℚ} (hI : IsNonnegInterval I)
    {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l) {A : Formula P} (hA : A.IsBMITL) :
    (boxPlusNonSingletonRhs I κ l hκ.le hl.le A).IsBMITL ↔
      IsNonSingletonInterval I ∧ I.snd ≤ 3 * I.fst := by
  rw [boxPlusNonSingletonRhs, isBMITL_and_iff, isBMITL_diamondPlus_iff, isBMITL_diamondPlus_iff,
    isBMITL_until_iff, isBMITL_since_iff, isNonnegInterval_leftHalfInterval_iff,
    isNonSingletonInterval_leftHalfInterval_iff, isNonSingletonInterval_rightHalfInterval_iff]
  have h1 := isNonnegInterval_spanPlusInterval I κ hκ.le
  have h1ns := (isNonSingletonInterval_spanPlusInterval_iff I κ hκ.le).mpr hκ
  have h2 := isNonnegInterval_rightHalfInterval hI
  have h3 := isNonnegInterval_spanPlusInterval I l hl.le
  have h3ns := (isNonSingletonInterval_spanPlusInterval_iff I l hl.le).mpr hl
  constructor
  · intro h
    exact ⟨h.1.2.1, h.1.1⟩
  · rintro ⟨hns, hle⟩
    exact ⟨⟨hle, hns, h1, h1ns, hA, isBMITL_top⟩, ⟨h2, hns, h3, h3ns, hA, isBMITL_top⟩⟩

/-- Exact Bounded MITL well-formedness condition for Theorem 4's right-hand side: for non-negative
`I`, positive `κ, l`, and Bounded MITL `A`, `boxMinusNonSingletonRhs` is a Bounded MITL formula iff
`I` is non-singleton and `I.snd ≤ 3 * I.fst`. -/
theorem boxMinusNonSingletonRhs_isBMITL_iff {I : NonemptyInterval ℚ} (hI : IsNonnegInterval I)
    {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l) {A : Formula P} (hA : A.IsBMITL) :
    (boxMinusNonSingletonRhs I κ l hκ.le hl.le A).IsBMITL ↔
      IsNonSingletonInterval I ∧ I.snd ≤ 3 * I.fst := by
  rw [boxMinusNonSingletonRhs, isBMITL_and_iff, isBMITL_diamondMinus_iff, isBMITL_diamondMinus_iff,
    isBMITL_since_iff, isBMITL_until_iff, isNonnegInterval_leftHalfInterval_iff,
    isNonSingletonInterval_leftHalfInterval_iff, isNonSingletonInterval_rightHalfInterval_iff]
  have h1 := isNonnegInterval_spanPlusInterval I l hl.le
  have h1ns := (isNonSingletonInterval_spanPlusInterval_iff I l hl.le).mpr hl
  have h2 := isNonnegInterval_rightHalfInterval hI
  have h3 := isNonnegInterval_spanPlusInterval I κ hκ.le
  have h3ns := (isNonSingletonInterval_spanPlusInterval_iff I κ hκ.le).mpr hκ
  constructor
  · intro h
    exact ⟨h.1.2.1, h.1.1⟩
  · rintro ⟨hns, hle⟩
    exact ⟨⟨hle, hns, h1, h1ns, hA, isBMITL_top⟩, ⟨h2, hns, h3, h3ns, hA, isBMITL_top⟩⟩

/-- Structural preservation of `IsBoxFree` and `IsNegFree` for `boxPlusNonSingletonRhs`. -/
theorem boxPlusNonSingletonRhs_isBoxFree {I : NonemptyInterval ℚ} {κ l : ℚ}
    (hκ : 0 ≤ κ) (hl : 0 ≤ l) {A : Formula P} (hA : A.IsBoxFree) :
    (boxPlusNonSingletonRhs I κ l hκ hl A).IsBoxFree := by
  rw [boxPlusNonSingletonRhs, isBoxFree_and_iff, isBoxFree_diamondPlus_iff,
    isBoxFree_diamondPlus_iff, isBoxFree_until_iff, isBoxFree_since_iff]
  exact ⟨⟨hA, isBoxFree_top⟩, ⟨hA, isBoxFree_top⟩⟩

/-- Structural preservation of `IsNegFree` for `boxPlusNonSingletonRhs`. -/
theorem boxPlusNonSingletonRhs_isNegFree {I : NonemptyInterval ℚ} {κ l : ℚ}
    (hκ : 0 ≤ κ) (hl : 0 ≤ l) {A : Formula P} (hA : A.IsNegFree) :
    (boxPlusNonSingletonRhs I κ l hκ hl A).IsNegFree := by
  rw [boxPlusNonSingletonRhs, isNegFree_and_iff, isNegFree_diamondPlus_iff,
    isNegFree_diamondPlus_iff, isNegFree_until_iff, isNegFree_since_iff]
  exact ⟨⟨hA, isNegFree_top⟩, ⟨hA, isNegFree_top⟩⟩

/-- Structural preservation of `IsBoxFree` for `boxMinusNonSingletonRhs`. -/
theorem boxMinusNonSingletonRhs_isBoxFree {I : NonemptyInterval ℚ} {κ l : ℚ}
    (hκ : 0 ≤ κ) (hl : 0 ≤ l) {A : Formula P} (hA : A.IsBoxFree) :
    (boxMinusNonSingletonRhs I κ l hκ hl A).IsBoxFree := by
  rw [boxMinusNonSingletonRhs, isBoxFree_and_iff, isBoxFree_diamondMinus_iff,
    isBoxFree_diamondMinus_iff, isBoxFree_since_iff, isBoxFree_until_iff]
  exact ⟨⟨hA, isBoxFree_top⟩, ⟨hA, isBoxFree_top⟩⟩

/-- Structural preservation of `IsNegFree` for `boxMinusNonSingletonRhs`. -/
theorem boxMinusNonSingletonRhs_isNegFree {I : NonemptyInterval ℚ} {κ l : ℚ}
    (hκ : 0 ≤ κ) (hl : 0 ≤ l) {A : Formula P} (hA : A.IsNegFree) :
    (boxMinusNonSingletonRhs I κ l hκ hl A).IsNegFree := by
  rw [boxMinusNonSingletonRhs, isNegFree_and_iff, isNegFree_diamondMinus_iff,
    isNegFree_diamondMinus_iff, isNegFree_since_iff, isNegFree_until_iff]
  exact ⟨⟨hA, isNegFree_top⟩, ⟨hA, isNegFree_top⟩⟩

/-- Counterexample showing that Theorem 3's literal expression leaves Definition 2's non-negative
interval syntax (`IsBMTL`) when `i₂ > 3 i₁`: for the valid Bounded MITL interval `I = [0, 2]` and
`κ = λ = 1`, the outer interval `[(3 i₁ - i₂) / 2, i₁] = [-1, 0]` has a negative lower endpoint. -/
theorem thm_alwaysAfter_nonneg_counterexample :
    ∃ (I : NonemptyInterval ℚ) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) (A : Formula (Fin 2)),
      IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL ∧
        (leftHalfInterval I).fst < 0 ∧
        ¬ (boxPlusNonSingletonRhs I κ l hκ.le hl.le A).IsBMTL := by
  refine ⟨mkInterval 0 2 (by norm_num), 1, 1, by norm_num, by norm_num, atom 0, ?_, ?_,
    isBMITL_atom 0, ?_, ?_⟩
  · rw [isNonnegInterval_mkInterval_iff]
  · rw [isNonSingletonInterval_mkInterval_iff]
    norm_num
  · rw [leftHalfInterval_fst, mkInterval_fst, mkInterval_snd]
    norm_num
  · rw [boxPlusNonSingletonRhs_isBMTL_iff (by rw [isNonnegInterval_mkInterval_iff])
      _ _ (isBMTL_atom 0)]
    simp only [mkInterval_fst, mkInterval_snd]
    norm_num

/-- Counterexample showing that Theorem 4's literal expression leaves Definition 2's non-negative
interval syntax (`IsBMTL`) when `i₂ > 3 i₁`: for `I = [0, 2]` and `κ = λ = 1`, the outer interval
`[(3 i₁ - i₂) / 2, i₁] = [-1, 0]` has a negative lower endpoint. -/
theorem thm_alwaysBefore_nonneg_counterexample :
    ∃ (I : NonemptyInterval ℚ) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) (A : Formula (Fin 2)),
      IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL ∧
        (leftHalfInterval I).fst < 0 ∧
        ¬ (boxMinusNonSingletonRhs I κ l hκ.le hl.le A).IsBMTL := by
  refine ⟨mkInterval 0 2 (by norm_num), 1, 1, by norm_num, by norm_num, atom 0, ?_, ?_,
    isBMITL_atom 0, ?_, ?_⟩
  · rw [isNonnegInterval_mkInterval_iff]
  · rw [isNonSingletonInterval_mkInterval_iff]
    norm_num
  · rw [leftHalfInterval_fst, mkInterval_fst, mkInterval_snd]
    norm_num
  · rw [boxMinusNonSingletonRhs_isBMTL_iff (by rw [isNonnegInterval_mkInterval_iff])
      _ _ (isBMTL_atom 0)]
    simp only [mkInterval_fst, mkInterval_snd]
    norm_num

/-! ### Repaired Strictly Non-Negative, Non-Singleton (Bounded MITL) Rewritings -/

/-- Flipping a future diamond over a non-positive interval `[-b, 0]` into a past diamond over
`[0, b]`. -/
theorem diamondPlus_neg_zero_equiv_diamondMinus {b : ℚ} (hb : 0 ≤ b) (A : Formula P) :
    (diamondPlus (mkInterval (-b) 0 (by linarith)) A).Equiv
      (diamondMinus (mkInterval 0 b hb) A) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_diamondPlus_iff, Model.satisfies_diamondMinus_iff]
  refine exists_congr fun t' ↦ and_congr_left fun _ ↦ ?_
  rw [mem_mkInterval_iff, mem_mkInterval_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Flipping a past diamond over a non-positive interval `[-b, 0]` into a future diamond over
`[0, b]`. -/
theorem diamondMinus_neg_zero_equiv_diamondPlus {b : ℚ} (hb : 0 ≤ b) (A : Formula P) :
    (diamondMinus (mkInterval (-b) 0 (by linarith)) A).Equiv
      (diamondPlus (mkInterval 0 b hb) A) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_diamondMinus_iff, Model.satisfies_diamondPlus_iff]
  refine exists_congr fun t' ↦ and_congr_left fun _ ↦ ?_
  rw [mem_mkInterval_iff, mem_mkInterval_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Strictly non-negative Bounded MITL rewriting of `⊞_{[0, b]} A` for `b > 0`:
`◇⁻_{[0, b/2]} (A U_{[b, b + κ]} ⊤) ∧ ◇⁺_{[b, 3b/2]} (A S_{[b, b + λ]} ⊤)`. -/
def boxPlusZeroBMITL (b : ℚ) (hb : 0 < b) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    (A : Formula P) : Formula P :=
  and
    (diamondMinus (mkInterval 0 (b / 2) (by linarith))
      (Formula.until (mkInterval b (b + κ) (by linarith)) A top))
    (diamondPlus (mkInterval b (3 * b / 2) (by linarith))
      (since (mkInterval b (b + l) (by linarith)) A top))

/-- Semantic equivalence for `boxPlusZeroBMITL`. -/
theorem boxPlusZeroBMITL_equiv {b : ℚ} (hb : 0 < b) {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l)
    (A : Formula P) :
    (boxPlus (mkInterval 0 b hb.le) A).Equiv (boxPlusZeroBMITL b hb κ l hκ hl A) := by
  have h1 := thm_alwaysAfter_nonSingleton (mkInterval 0 b hb.le) κ l hκ hl A
  refine h1.trans ?_
  rw [boxPlusNonSingletonRhs, boxPlusZeroBMITL]
  apply Equiv.and
  · have hleft : leftHalfInterval (mkInterval 0 b hb.le) =
        mkInterval (-(b / 2)) 0 (by linarith) := by
      ext
      · simp [leftHalfInterval]; linarith
      · simp [leftHalfInterval]
    have hspan : spanPlusInterval (mkInterval 0 b hb.le) κ hκ.le =
        mkInterval b (b + κ) (by linarith) := by
      ext <;> simp [spanPlusInterval]
    rw [hleft, hspan]
    exact diamondPlus_neg_zero_equiv_diamondMinus (by linarith) _
  · have hright : rightHalfInterval (mkInterval 0 b hb.le) =
        mkInterval b (3 * b / 2) (by linarith) := by
      ext <;> simp [rightHalfInterval]
    have hspan : spanPlusInterval (mkInterval 0 b hb.le) l hl.le =
        mkInterval b (b + l) (by linarith) := by
      ext <;> simp [spanPlusInterval]
    rw [hright, hspan]
    exact Equiv.refl _

/-- `boxPlusZeroBMITL` preserves `IsBMITL`. -/
theorem boxPlusZeroBMITL_isBMITL {b : ℚ} (hb : 0 < b) {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBMITL) :
    (boxPlusZeroBMITL b hb κ l hκ hl A).IsBMITL := by
  rw [boxPlusZeroBMITL, isBMITL_and_iff, isBMITL_diamondMinus_iff, isBMITL_diamondPlus_iff,
    isBMITL_until_iff, isBMITL_since_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, hA, isBMITL_top⟩, ⟨?_, ?_, ?_, ?_, hA, isBMITL_top⟩⟩ <;>
    simp only [isNonnegInterval_mkInterval_iff, isNonSingletonInterval_mkInterval_iff] <;>
    linarith

/-- `boxPlusZeroBMITL` is box-free when `A` is box-free. -/
theorem boxPlusZeroBMITL_isBoxFree {b : ℚ} (hb : 0 < b) {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBoxFree) :
    (boxPlusZeroBMITL b hb κ l hκ hl A).IsBoxFree := by
  rw [boxPlusZeroBMITL, isBoxFree_and_iff, isBoxFree_diamondMinus_iff, isBoxFree_diamondPlus_iff,
    isBoxFree_until_iff, isBoxFree_since_iff]
  exact ⟨⟨hA, isBoxFree_top⟩, ⟨hA, isBoxFree_top⟩⟩

/-- `boxPlusZeroBMITL` preserves `IsNegFree`. -/
theorem boxPlusZeroBMITL_isNegFree {b : ℚ} (hb : 0 < b) {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsNegFree) :
    (boxPlusZeroBMITL b hb κ l hκ hl A).IsNegFree := by
  rw [boxPlusZeroBMITL, isNegFree_and_iff, isNegFree_diamondMinus_iff, isNegFree_diamondPlus_iff,
    isNegFree_until_iff, isNegFree_since_iff]
  exact ⟨⟨hA, isNegFree_top⟩, ⟨hA, isNegFree_top⟩⟩

/-- Strictly non-negative Bounded MITL rewriting of `⊟_{[0, b]} A` for `b > 0`:
`◇⁺_{[0, b/2]} (A S_{[b, b + λ]} ⊤) ∧ ◇⁻_{[b, 3b/2]} (A U_{[b, b + κ]} ⊤)`. -/
def boxMinusZeroBMITL (b : ℚ) (hb : 0 < b) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    (A : Formula P) : Formula P :=
  and
    (diamondPlus (mkInterval 0 (b / 2) (by linarith))
      (since (mkInterval b (b + l) (by linarith)) A top))
    (diamondMinus (mkInterval b (3 * b / 2) (by linarith))
      (Formula.until (mkInterval b (b + κ) (by linarith)) A top))

/-- Semantic equivalence for `boxMinusZeroBMITL`. -/
theorem boxMinusZeroBMITL_equiv {b : ℚ} (hb : 0 < b) {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l)
    (A : Formula P) :
    (boxMinus (mkInterval 0 b hb.le) A).Equiv (boxMinusZeroBMITL b hb κ l hκ hl A) := by
  have h1 := thm_alwaysBefore_nonSingleton (mkInterval 0 b hb.le) κ l hκ hl A
  refine h1.trans ?_
  rw [boxMinusNonSingletonRhs, boxMinusZeroBMITL]
  apply Equiv.and
  · have hleft : leftHalfInterval (mkInterval 0 b hb.le) =
        mkInterval (-(b / 2)) 0 (by linarith) := by
      ext
      · simp [leftHalfInterval]; linarith
      · simp [leftHalfInterval]
    have hspan : spanPlusInterval (mkInterval 0 b hb.le) l hl.le =
        mkInterval b (b + l) (by linarith) := by
      ext <;> simp [spanPlusInterval]
    rw [hleft, hspan]
    exact diamondMinus_neg_zero_equiv_diamondPlus (by linarith) _
  · have hright : rightHalfInterval (mkInterval 0 b hb.le) =
        mkInterval b (3 * b / 2) (by linarith) := by
      ext <;> simp [rightHalfInterval]
    have hspan : spanPlusInterval (mkInterval 0 b hb.le) κ hκ.le =
        mkInterval b (b + κ) (by linarith) := by
      ext <;> simp [spanPlusInterval]
    rw [hright, hspan]
    exact Equiv.refl _

/-- `boxMinusZeroBMITL` preserves `IsBMITL`. -/
theorem boxMinusZeroBMITL_isBMITL {b : ℚ} (hb : 0 < b) {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBMITL) :
    (boxMinusZeroBMITL b hb κ l hκ hl A).IsBMITL := by
  rw [boxMinusZeroBMITL, isBMITL_and_iff, isBMITL_diamondPlus_iff, isBMITL_diamondMinus_iff,
    isBMITL_since_iff, isBMITL_until_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, hA, isBMITL_top⟩, ⟨?_, ?_, ?_, ?_, hA, isBMITL_top⟩⟩ <;>
    simp only [isNonnegInterval_mkInterval_iff, isNonSingletonInterval_mkInterval_iff] <;>
    linarith

/-- `boxMinusZeroBMITL` is box-free when `A` is box-free. -/
theorem boxMinusZeroBMITL_isBoxFree {b : ℚ} (hb : 0 < b) {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBoxFree) :
    (boxMinusZeroBMITL b hb κ l hκ hl A).IsBoxFree := by
  rw [boxMinusZeroBMITL, isBoxFree_and_iff, isBoxFree_diamondPlus_iff, isBoxFree_diamondMinus_iff,
    isBoxFree_since_iff, isBoxFree_until_iff]
  exact ⟨⟨hA, isBoxFree_top⟩, ⟨hA, isBoxFree_top⟩⟩

/-- `boxMinusZeroBMITL` preserves `IsNegFree`. -/
theorem boxMinusZeroBMITL_isNegFree {b : ℚ} (hb : 0 < b) {κ l : ℚ} (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsNegFree) :
    (boxMinusZeroBMITL b hb κ l hκ hl A).IsNegFree := by
  rw [boxMinusZeroBMITL, isNegFree_and_iff, isNegFree_diamondPlus_iff, isNegFree_diamondMinus_iff,
    isNegFree_since_iff, isNegFree_until_iff]
  exact ⟨⟨hA, isNegFree_top⟩, ⟨hA, isNegFree_top⟩⟩

/-- Splitting `⊞_{[a, b]} A` at an intermediate point `m ∈ [a, b]`. -/
theorem boxPlus_split_equiv {a m b : ℚ} (ham : a ≤ m) (hmb : m ≤ b) (A : Formula P) :
    (boxPlus (mkInterval a b (le_trans ham hmb)) A).Equiv
      (and (boxPlus (mkInterval a m ham) A) (boxPlus (mkInterval m b hmb) A)) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_and_iff, Model.satisfies_boxPlus_iff, Model.satisfies_boxPlus_iff,
    Model.satisfies_boxPlus_iff]
  constructor
  · intro h
    refine ⟨fun t' ht' ↦ h t' ?_, fun t' ht' ↦ h t' ?_⟩
    · rw [mem_mkInterval_iff] at ht' ⊢
      exact ⟨ht'.1, le_trans ht'.2 hmb⟩
    · rw [mem_mkInterval_iff] at ht' ⊢
      exact ⟨le_trans ham ht'.1, ht'.2⟩
  · rintro ⟨h1, h2⟩ t' ht'
    rw [mem_mkInterval_iff] at ht'
    rcases le_total (t' - t) m with hle | hge
    · exact h1 t' ⟨ht'.1, hle⟩
    · exact h2 t' ⟨hge, ht'.2⟩

/-- Splitting `⊟_{[a, b]} A` at an intermediate point `m ∈ [a, b]`. -/
theorem boxMinus_split_equiv {a m b : ℚ} (ham : a ≤ m) (hmb : m ≤ b) (A : Formula P) :
    (boxMinus (mkInterval a b (le_trans ham hmb)) A).Equiv
      (and (boxMinus (mkInterval a m ham) A) (boxMinus (mkInterval m b hmb) A)) := by
  rw [equiv_iff]
  intro M t
  rw [Model.satisfies_and_iff, Model.satisfies_boxMinus_iff, Model.satisfies_boxMinus_iff,
    Model.satisfies_boxMinus_iff]
  constructor
  · intro h
    refine ⟨fun t' ht' ↦ h t' ?_, fun t' ht' ↦ h t' ?_⟩
    · rw [mem_mkInterval_iff] at ht' ⊢
      exact ⟨ht'.1, le_trans ht'.2 hmb⟩
    · rw [mem_mkInterval_iff] at ht' ⊢
      exact ⟨le_trans ham ht'.1, ht'.2⟩
  · rintro ⟨h1, h2⟩ t' ht'
    rw [mem_mkInterval_iff] at ht'
    rcases le_total (t - t') m with hle | hge
    · exact h1 t' ⟨ht'.1, hle⟩
    · exact h2 t' ⟨hge, ht'.2⟩

private theorem nat_le_three_pow (n : ℕ) : (n : ℚ) ≤ (3 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have hk : (1 : ℚ) ≤ (3 : ℚ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith

private theorem ratio_le_three_pow_ceil {a b : ℚ} (ha : 0 < a) :
    b ≤ (3 : ℚ) ^ Nat.ceil (b / a) * a := by
  have h1 : b / a ≤ (Nat.ceil (b / a) : ℚ) := Nat.le_ceil (b / a)
  have h2 : (Nat.ceil (b / a) : ℚ) ≤ (3 : ℚ) ^ Nat.ceil (b / a) :=
    nat_le_three_pow (Nat.ceil (b / a))
  have h3 : b / a ≤ (3 : ℚ) ^ Nat.ceil (b / a) := le_trans h1 h2
  exact (div_le_iff₀ ha).mp h3

private def boxPlusPosSplit (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) (A : Formula P) :
    (k : ℕ) → (a b : ℚ) → 0 < a → a < b → b ≤ (3 : ℚ) ^ k * a → Formula P
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound =>
      if hle : b ≤ 3 * a then
        boxPlusNonSingletonRhs (mkInterval a b hab.le) κ l hκ.le hl.le A
      else
        and
          (boxPlusNonSingletonRhs (mkInterval a (3 * a) (by linarith)) κ l hκ.le hl.le A)
          (boxPlusPosSplit κ l hκ hl A k (3 * a) b (by linarith) (by linarith) (by
            have hpow : (3 : ℚ) ^ (k + 1) * a = (3 : ℚ) ^ k * (3 * a) := by
              rw [pow_succ]; ring
            linarith))

private theorem boxPlusPosSplit_equiv (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) (A : Formula P) :
    ∀ (k : ℕ) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hbound : b ≤ (3 : ℚ) ^ k * a),
      (boxPlus (mkInterval a b hab.le) A).Equiv
        (boxPlusPosSplit κ l hκ hl A k a b ha hab hbound)
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound => by
      dsimp only [boxPlusPosSplit]
      split_ifs with hle
      · exact thm_alwaysAfter_nonSingleton (mkInterval a b hab.le) κ l hκ hl A
      · have hsplit := boxPlus_split_equiv (a := a) (m := 3 * a) (b := b)
          (by linarith) (by linarith) A
        refine hsplit.trans (Equiv.and ?_ ?_)
        · exact thm_alwaysAfter_nonSingleton (mkInterval a (3 * a) (by linarith)) κ l hκ hl A
        · exact boxPlusPosSplit_equiv κ l hκ hl A k (3 * a) b (by linarith) (by linarith) _

private theorem boxPlusPosSplit_isBMITL (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBMITL) :
    ∀ (k : ℕ) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hbound : b ≤ (3 : ℚ) ^ k * a),
      (boxPlusPosSplit κ l hκ hl A k a b ha hab hbound).IsBMITL
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound => by
      dsimp only [boxPlusPosSplit]
      split_ifs with hle
      · rw [boxPlusNonSingletonRhs_isBMITL_iff
          (by rw [isNonnegInterval_mkInterval_iff]; exact ha.le) hκ hl hA]
        exact ⟨isNonSingletonInterval_mkInterval_iff _ |>.mpr hab, hle⟩
      · rw [isBMITL_and_iff]
        refine ⟨?_, boxPlusPosSplit_isBMITL κ l hκ hl hA k (3 * a) b (by linarith) (by linarith) _⟩
        rw [boxPlusNonSingletonRhs_isBMITL_iff
          (by rw [isNonnegInterval_mkInterval_iff]; exact ha.le) hκ hl hA]
        simp only [isNonSingletonInterval_mkInterval_iff, mkInterval_fst, mkInterval_snd]
        exact ⟨by linarith, le_rfl⟩

private theorem boxPlusPosSplit_isBoxFree (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBoxFree) :
    ∀ (k : ℕ) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hbound : b ≤ (3 : ℚ) ^ k * a),
      (boxPlusPosSplit κ l hκ hl A k a b ha hab hbound).IsBoxFree
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound => by
      dsimp only [boxPlusPosSplit]
      split_ifs with hle
      · exact boxPlusNonSingletonRhs_isBoxFree hκ.le hl.le hA
      · rw [isBoxFree_and_iff]
        exact ⟨boxPlusNonSingletonRhs_isBoxFree hκ.le hl.le hA,
          boxPlusPosSplit_isBoxFree κ l hκ hl hA k (3 * a) b (by linarith) (by linarith) _⟩

private theorem boxPlusPosSplit_isNegFree (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsNegFree) :
    ∀ (k : ℕ) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hbound : b ≤ (3 : ℚ) ^ k * a),
      (boxPlusPosSplit κ l hκ hl A k a b ha hab hbound).IsNegFree
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound => by
      dsimp only [boxPlusPosSplit]
      split_ifs with hle
      · exact boxPlusNonSingletonRhs_isNegFree hκ.le hl.le hA
      · rw [isNegFree_and_iff]
        exact ⟨boxPlusNonSingletonRhs_isNegFree hκ.le hl.le hA,
          boxPlusPosSplit_isNegFree κ l hκ hl hA k (3 * a) b (by linarith) (by linarith) _⟩

private def boxMinusPosSplit (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) (A : Formula P) :
    (k : ℕ) → (a b : ℚ) → 0 < a → a < b → b ≤ (3 : ℚ) ^ k * a → Formula P
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound =>
      if hle : b ≤ 3 * a then
        boxMinusNonSingletonRhs (mkInterval a b hab.le) κ l hκ.le hl.le A
      else
        and
          (boxMinusNonSingletonRhs (mkInterval a (3 * a) (by linarith)) κ l hκ.le hl.le A)
          (boxMinusPosSplit κ l hκ hl A k (3 * a) b (by linarith) (by linarith) (by
            have hpow : (3 : ℚ) ^ (k + 1) * a = (3 : ℚ) ^ k * (3 * a) := by
              rw [pow_succ]; ring
            linarith))

private theorem boxMinusPosSplit_equiv (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) (A : Formula P) :
    ∀ (k : ℕ) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hbound : b ≤ (3 : ℚ) ^ k * a),
      (boxMinus (mkInterval a b hab.le) A).Equiv
        (boxMinusPosSplit κ l hκ hl A k a b ha hab hbound)
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound => by
      dsimp only [boxMinusPosSplit]
      split_ifs with hle
      · exact thm_alwaysBefore_nonSingleton (mkInterval a b hab.le) κ l hκ hl A
      · have hsplit := boxMinus_split_equiv (a := a) (m := 3 * a) (b := b)
          (by linarith) (by linarith) A
        refine hsplit.trans (Equiv.and ?_ ?_)
        · exact thm_alwaysBefore_nonSingleton (mkInterval a (3 * a) (by linarith)) κ l hκ hl A
        · exact boxMinusPosSplit_equiv κ l hκ hl A k (3 * a) b (by linarith) (by linarith) _

private theorem boxMinusPosSplit_isBMITL (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBMITL) :
    ∀ (k : ℕ) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hbound : b ≤ (3 : ℚ) ^ k * a),
      (boxMinusPosSplit κ l hκ hl A k a b ha hab hbound).IsBMITL
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound => by
      dsimp only [boxMinusPosSplit]
      split_ifs with hle
      · rw [boxMinusNonSingletonRhs_isBMITL_iff
          (by rw [isNonnegInterval_mkInterval_iff]; exact ha.le) hκ hl hA]
        exact ⟨isNonSingletonInterval_mkInterval_iff _ |>.mpr hab, hle⟩
      · rw [isBMITL_and_iff]
        refine ⟨?_, boxMinusPosSplit_isBMITL κ l hκ hl hA k (3 * a) b (by linarith) (by linarith) _⟩
        rw [boxMinusNonSingletonRhs_isBMITL_iff
          (by rw [isNonnegInterval_mkInterval_iff]; exact ha.le) hκ hl hA]
        simp only [isNonSingletonInterval_mkInterval_iff, mkInterval_fst, mkInterval_snd]
        exact ⟨by linarith, le_rfl⟩

private theorem boxMinusPosSplit_isBoxFree (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBoxFree) :
    ∀ (k : ℕ) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hbound : b ≤ (3 : ℚ) ^ k * a),
      (boxMinusPosSplit κ l hκ hl A k a b ha hab hbound).IsBoxFree
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound => by
      dsimp only [boxMinusPosSplit]
      split_ifs with hle
      · exact boxMinusNonSingletonRhs_isBoxFree hκ.le hl.le hA
      · rw [isBoxFree_and_iff]
        exact ⟨boxMinusNonSingletonRhs_isBoxFree hκ.le hl.le hA,
          boxMinusPosSplit_isBoxFree κ l hκ hl hA k (3 * a) b (by linarith) (by linarith) _⟩

private theorem boxMinusPosSplit_isNegFree (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsNegFree) :
    ∀ (k : ℕ) (a b : ℚ) (ha : 0 < a) (hab : a < b) (hbound : b ≤ (3 : ℚ) ^ k * a),
      (boxMinusPosSplit κ l hκ hl A k a b ha hab hbound).IsNegFree
  | 0, a, b, _, hab, hbound =>
      False.elim (not_lt.mpr (by simpa using hbound) hab)
  | k + 1, a, b, ha, hab, hbound => by
      dsimp only [boxMinusPosSplit]
      split_ifs with hle
      · exact boxMinusNonSingletonRhs_isNegFree hκ.le hl.le hA
      · rw [isNegFree_and_iff]
        exact ⟨boxMinusNonSingletonRhs_isNegFree hκ.le hl.le hA,
          boxMinusPosSplit_isNegFree κ l hκ hl hA k (3 * a) b (by linarith) (by linarith) _⟩

/-- Strictly non-negative, non-singleton (Bounded MITL) box-free rewriting of `⊞_I A` for every
`I = [i₁, i₂]` with `0 ≤ i₁ < i₂` and positive `κ, l`. -/
def boxPlusBMITL (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    (A : Formula P) : Formula P :=
  if h0 : I.fst = 0 then
    boxPlusZeroBMITL I.snd (by rw [isNonSingletonInterval_iff] at hns; linarith) κ l hκ hl A
  else
    have hpos : 0 < I.fst := lt_of_le_of_ne ((isNonnegInterval_iff I).mp hI) (Ne.symm h0)
    have hlt : I.fst < I.snd := (isNonSingletonInterval_iff I).mp hns
    boxPlusPosSplit κ l hκ hl A (Nat.ceil (I.snd / I.fst)) I.fst I.snd hpos hlt
      (ratio_le_three_pow_ceil hpos)

/-- Semantic equivalence of `boxPlusBMITL` with `boxPlus I A` for every Bounded MITL interval `I`.
-/
theorem boxPlusBMITL_equiv (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) (A : Formula P) :
    (boxPlus I A).Equiv (boxPlusBMITL I hI hns κ l hκ hl A) := by
  dsimp only [boxPlusBMITL]
  split_ifs with h0
  · have hEq : I = mkInterval 0 I.snd (by rw [isNonSingletonInterval_iff] at hns; linarith) := by
      ext <;> simp [h0]
    conv_lhs => rw [hEq]
    exact boxPlusZeroBMITL_equiv (by rw [isNonSingletonInterval_iff] at hns; linarith) hκ hl A
  · have hlt : I.fst < I.snd := (isNonSingletonInterval_iff I).mp hns
    have hEq : I = mkInterval I.fst I.snd hlt.le := by
      ext <;> rfl
    conv_lhs => rw [hEq]
    exact boxPlusPosSplit_equiv κ l hκ hl A _ I.fst I.snd _ hlt _

/-- `boxPlusBMITL` produces a Bounded MITL formula whenever `A` is in Bounded MITL. -/
theorem boxPlusBMITL_isBMITL (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBMITL) :
    (boxPlusBMITL I hI hns κ l hκ hl A).IsBMITL := by
  dsimp only [boxPlusBMITL]
  split_ifs with h0
  · exact boxPlusZeroBMITL_isBMITL _ hκ hl hA
  · exact boxPlusPosSplit_isBMITL κ l hκ hl hA _ I.fst I.snd _
      ((isNonSingletonInterval_iff I).mp hns) _

/-- `boxPlusBMITL` is box-free whenever `A` is box-free. -/
theorem boxPlusBMITL_isBoxFree (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBoxFree) :
    (boxPlusBMITL I hI hns κ l hκ hl A).IsBoxFree := by
  dsimp only [boxPlusBMITL]
  split_ifs with h0
  · exact boxPlusZeroBMITL_isBoxFree _ hκ hl hA
  · exact boxPlusPosSplit_isBoxFree κ l hκ hl hA _ I.fst I.snd _
      ((isNonSingletonInterval_iff I).mp hns) _

/-- `boxPlusBMITL` preserves negation-freeness. -/
theorem boxPlusBMITL_isNegFree (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsNegFree) :
    (boxPlusBMITL I hI hns κ l hκ hl A).IsNegFree := by
  dsimp only [boxPlusBMITL]
  split_ifs with h0
  · exact boxPlusZeroBMITL_isNegFree _ hκ hl hA
  · exact boxPlusPosSplit_isNegFree κ l hκ hl hA _ I.fst I.snd _
      ((isNonSingletonInterval_iff I).mp hns) _

/-- Strictly non-negative, non-singleton (Bounded MITL) box-free rewriting of `⊟_I A` for every
`I = [i₁, i₂]` with `0 ≤ i₁ < i₂` and positive `κ, l`. -/
def boxMinusBMITL (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    (A : Formula P) : Formula P :=
  if h0 : I.fst = 0 then
    boxMinusZeroBMITL I.snd (by rw [isNonSingletonInterval_iff] at hns; linarith) κ l hκ hl A
  else
    have hpos : 0 < I.fst := lt_of_le_of_ne ((isNonnegInterval_iff I).mp hI) (Ne.symm h0)
    have hlt : I.fst < I.snd := (isNonSingletonInterval_iff I).mp hns
    boxMinusPosSplit κ l hκ hl A (Nat.ceil (I.snd / I.fst)) I.fst I.snd hpos hlt
      (ratio_le_three_pow_ceil hpos)

/-- Semantic equivalence of `boxMinusBMITL` with `boxMinus I A` for every Bounded MITL interval `I`.
-/
theorem boxMinusBMITL_equiv (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) (A : Formula P) :
    (boxMinus I A).Equiv (boxMinusBMITL I hI hns κ l hκ hl A) := by
  dsimp only [boxMinusBMITL]
  split_ifs with h0
  · have hEq : I = mkInterval 0 I.snd (by rw [isNonSingletonInterval_iff] at hns; linarith) := by
      ext <;> simp [h0]
    conv_lhs => rw [hEq]
    exact boxMinusZeroBMITL_equiv (by rw [isNonSingletonInterval_iff] at hns; linarith) hκ hl A
  · have hlt : I.fst < I.snd := (isNonSingletonInterval_iff I).mp hns
    have hEq : I = mkInterval I.fst I.snd hlt.le := by
      ext <;> rfl
    conv_lhs => rw [hEq]
    exact boxMinusPosSplit_equiv κ l hκ hl A _ I.fst I.snd _ hlt _

/-- `boxMinusBMITL` produces a Bounded MITL formula whenever `A` is in Bounded MITL. -/
theorem boxMinusBMITL_isBMITL (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBMITL) :
    (boxMinusBMITL I hI hns κ l hκ hl A).IsBMITL := by
  dsimp only [boxMinusBMITL]
  split_ifs with h0
  · exact boxMinusZeroBMITL_isBMITL _ hκ hl hA
  · exact boxMinusPosSplit_isBMITL κ l hκ hl hA _ I.fst I.snd _
      ((isNonSingletonInterval_iff I).mp hns) _

/-- `boxMinusBMITL` is box-free whenever `A` is box-free. -/
theorem boxMinusBMITL_isBoxFree (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsBoxFree) :
    (boxMinusBMITL I hI hns κ l hκ hl A).IsBoxFree := by
  dsimp only [boxMinusBMITL]
  split_ifs with h0
  · exact boxMinusZeroBMITL_isBoxFree _ hκ hl hA
  · exact boxMinusPosSplit_isBoxFree κ l hκ hl hA _ I.fst I.snd _
      ((isNonSingletonInterval_iff I).mp hns) _

/-- `boxMinusBMITL` preserves negation-freeness. -/
theorem boxMinusBMITL_isNegFree (I : NonemptyInterval ℚ) (hI : IsNonnegInterval I)
    (hns : IsNonSingletonInterval I) (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hA : A.IsNegFree) :
    (boxMinusBMITL I hI hns κ l hκ hl A).IsNegFree := by
  dsimp only [boxMinusBMITL]
  split_ifs with h0
  · exact boxMinusZeroBMITL_isNegFree _ hκ hl hA
  · exact boxMinusPosSplit_isNegFree κ l hκ hl hA _ I.fst I.snd _
      ((isNonSingletonInterval_iff I).mp hns) _

end Formula

end Papers.arxiv_2509_10146

end
