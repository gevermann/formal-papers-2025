module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2503_08631.CongruenceRoots
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced
import PaperLib.NumberTheory.BinaryQuadraticForm.Cornacchia.GaussReduction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Definite Binary Quadratic Forms of Discriminant $-8$

This module formalizes Section 4B of Wolfdieter Lang, *On Positive Integer Descartes-Steiner
Curvature Quintuplets* (`arXiv:2503.08631v1`), under standard Lean axioms: positive/negative
definiteness, reduced and half-reduced forms, parallel forms and improper $\mathbf{T}(t)$
equivalence, representative parallel primitive forms (`rpapf`s), right-neighbor chains,
uniqueness of the reduced form $[1, 0, 2]$ ($h(-8) = 1$), the Equation (58) bijection between
proper solutions of $t^2 + 2 k^2 = a$ and roots of $j^2 \equiv -2 \pmod a$, Lemma 19, and
Examples 10–12.

## Main declarations

* `discrim_completing_square`, `eval_pos_of_discrim_neg_of_a_pos`,
  `eval_neg_of_discrim_neg_of_a_neg`, `discrim_neg_sq_sum_two_sq`,
  `IsLangDefReduced`, `langDefReducedForms`, `IsDefHalfReduced`, `defHalfReducedParam`,
  `defHalfReduced_ceil_shift_bounds`:
  definiteness, reduced and half-reduced positive definite forms, upper bound $3 a^2 \le -D$,
  finiteness, and ceiling-shift half-reduction.
* `defParallelForm`, `defImproperMatrix`, `defRpaf`, `defRpafs`, `defRpapfs`,
  `defRightNeighborSL`, `defRightNeighbor`, `defRpaSL`, `defRightNeighborChain`,
  `principalDefForm2`, `primitiveReducedForms_eight`, `eval_principalDefForm2_of_chain`,
  `example_10_parallel_forms`, `example_11_reduction_chains`:
  parallel forms, improper $\mathbf{T}(t)$-equivalence, `rpaf`/`rpapf` families, right-neighbor
  chains, uniqueness of $[1, 0, 2]$ ($h(-8) = 1$), and Examples 10–11.
* `properDefSolutions`, `posProperDefSolutions`, `defSolutionToRoot`,
  `defSolutionToRoot_neg_fst`, `card_properDefSolutions_eq_card_sqCongruenceRoots`,
  `exists_properDef_iff`, `exists_properDef_unrestricted_iff`, `card_properDefSolutions`,
  `properDefSolutions_two`, `card_posProperDefSolutions`, `example_12_proper_solutions_153`:
  Equation (58) bijection, conjugate involution compatibility, Lemma 19 (Parts a and b,
  Equation (59)), and Example 12 ($a = 153$).

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`):

* Section 4B (lines 898–949): `discrim_completing_square`,
  `eval_pos_of_discrim_neg_of_a_pos`, `eval_neg_of_discrim_neg_of_a_neg`,
  `discrim_neg_sq_sum_two_sq`, `IsLangDefReduced`, `langDefReducedForms`, `IsDefHalfReduced`,
  `defHalfReduced_ceil_shift_bounds`, `defParallelForm`, `defImproperMatrix`, `defRpaf`,
  `defRpapfs`, `defRightNeighbor`, `principalDefForm2`, `primitiveReducedForms_eight`,
  `example_10_parallel_forms`, `example_11_reduction_chains`.
* Section 4B, Lemma 19 and Example 12 (lines 951–975):
  `properDefSolutions`, `posProperDefSolutions`, `defSolutionToRoot`,
  `card_properDefSolutions_eq_card_sqCongruenceRoots`, `exists_properDef_iff`,
  `card_properDefSolutions`, `card_posProperDefSolutions`, `example_12_proper_solutions_153`.
-/

public section

namespace Papers.arxiv_2503_08631

open Matrix TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

/-! ### Section 4B: Positive definite binary quadratic forms, reduced & half-reduced forms -/

/-- Completing-the-square identity $4 a F(x, y) = (2 a x + b y)^2 - \mathrm{Disc}(F) y^2$. -/
theorem discrim_completing_square (f : BinaryQuadraticForm ℤ) (x y : ℤ) :
    4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 - f.discrim * y ^ 2 := by
  rw [eval_def, discrim_def, _root_.discrim]; ring

/-- Positive definiteness of a binary quadratic form with $\mathrm{Disc}(f) < 0$ and $a > 0$. -/
theorem eval_pos_of_discrim_neg_of_a_pos {f : BinaryQuadraticForm ℤ}
    (hd : f.discrim < 0) (ha : 0 < f.a) :
    0 < f.c ∧ ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < f.eval x y := by
  have hc : 0 < f.c := by rw [discrim_def, _root_.discrim] at hd; nlinarith [sq_nonneg f.b]
  refine ⟨hc, fun x y hxy ↦ ?_⟩
  have h4 := discrim_completing_square f x y
  by_cases hy : y = 0
  · subst hy; rw [eval_def]
    nlinarith [sq_pos_of_ne_zero (hxy.resolve_right (by decide))]
  · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (2 * f.a * x + f.b * y)]

/-- Negative definiteness of a binary quadratic form with $\mathrm{Disc}(f) < 0$ and $a < 0$. -/
theorem eval_neg_of_discrim_neg_of_a_neg {f : BinaryQuadraticForm ℤ}
    (hd : f.discrim < 0) (ha : f.a < 0) :
    f.c < 0 ∧ ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → f.eval x y < 0 := by
  have hneg_d : (-f).discrim < 0 := by
    rw [discrim_def, _root_.discrim, neg_a, neg_b, neg_c]; rw [discrim_def, _root_.discrim] at hd
    linarith
  have hpos := eval_pos_of_discrim_neg_of_a_pos hneg_d (by rw [neg_a]; linarith)
  rw [neg_c] at hpos
  exact ⟨by linarith [hpos.1], fun x y hxy ↦ by
    have := hpos.2 x y hxy; rw [eval_neg] at this; linarith⟩

/-- Degenerate $\mathrm{Disc}(f) = -q^2$ sum-of-two-squares identity:
$(2 a x + b y)^2 + (q y)^2 = 4 a f(x, y)$. -/
theorem discrim_neg_sq_sum_two_sq {f : BinaryQuadraticForm ℤ} {q : ℤ}
    (hd : f.discrim = -q ^ 2) (x y : ℤ) :
    (2 * f.a * x + f.b * y) ^ 2 + (q * y) ^ 2 = 4 * f.a * f.eval x y := by
  rw [discrim_completing_square, hd]; ring

/-- Lang's reduced positive definite form condition $0 < a$ and $|b| \le a \le c$. -/
def IsLangDefReduced (f : BinaryQuadraticForm ℤ) : Prop :=
  0 < f.a ∧ |f.b| ≤ f.a ∧ f.a ≤ f.c

theorem isLangDefReduced_iff (f : BinaryQuadraticForm ℤ) :
    IsLangDefReduced f ↔ 0 < f.a ∧ |f.b| ≤ f.a ∧ f.a ≤ f.c := by rfl

/-- Every `TauCeti.IsReducedForm` of negative discriminant satisfies `IsLangDefReduced`. -/
theorem IsLangDefReduced.of_isReducedForm {f : BinaryQuadraticForm ℤ}
    (hd : f.discrim < 0) (hr : IsReducedForm f) : IsLangDefReduced f := by
  rw [isLangDefReduced_iff]; rw [isReducedForm_iff] at hr
  have ha : 0 < f.a := by
    by_contra! ha0
    have ha_eq : f.a = 0 := le_antisymm ha0 ((abs_nonneg f.b).trans hr.1)
    have hb_eq : f.b = 0 := abs_eq_zero.mp (le_antisymm (ha_eq ▸ hr.1) (abs_nonneg _))
    rw [discrim_def, _root_.discrim, ha_eq, hb_eq] at hd; norm_num at hd
  exact ⟨ha, hr.1, hr.2.1⟩

/-- Upper bound $3 a^2 \le -\mathrm{Disc}(f)$ and
$a \le \lfloor \sqrt{-\mathrm{Disc}(f) / 3} \rfloor$ for any reduced positive definite form. -/
theorem IsLangDefReduced.three_mul_a_sq_le {f : BinaryQuadraticForm ℤ}
    (hr : IsLangDefReduced f) :
    3 * f.a ^ 2 ≤ -f.discrim ∧ f.a.toNat ≤ ((-f.discrim).toNat / 3).sqrt := by
  obtain ⟨ha, hba, hac⟩ := (isLangDefReduced_iff f).mp hr
  have hb2 : f.b ^ 2 ≤ f.a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
  have h3 : 3 * f.a ^ 2 ≤ -f.discrim := by rw [discrim_def, _root_.discrim]; nlinarith
  refine ⟨h3, Nat.le_sqrt.mpr ?_⟩
  have hnat : 3 * (f.a.toNat * f.a.toNat) ≤ (-f.discrim).toNat := by
    zify; rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg (by nlinarith)]; linarith
  omega

/-- Finite set of all `IsLangDefReduced` forms of discriminant $-D$ ($D > 0$). -/
def langDefReducedForms (D : ℕ) : Finset (BinaryQuadraticForm ℤ) :=
  let B : ℤ := ((D / 3).sqrt : ℤ)
  ((Finset.Icc 1 B ×ˢ (Finset.Icc (-B) B ×ˢ Finset.Icc 1 (D : ℤ))).map
    BinaryQuadraticForm.equivProd.symm.toEmbedding).filter
    (fun f ↦ f.discrim = -(D : ℤ) ∧ 0 < f.a ∧ |f.b| ≤ f.a ∧ f.a ≤ f.c)

theorem langDefReducedForms_def (D : ℕ) :
    langDefReducedForms D =
      let B : ℤ := ((D / 3).sqrt : ℤ)
      ((Finset.Icc 1 B ×ˢ (Finset.Icc (-B) B ×ˢ Finset.Icc 1 (D : ℤ))).map
        BinaryQuadraticForm.equivProd.symm.toEmbedding).filter
        (fun f ↦ f.discrim = -(D : ℤ) ∧ 0 < f.a ∧ |f.b| ≤ f.a ∧ f.a ≤ f.c) := by rfl

@[simp, grind =]
theorem mem_langDefReducedForms {D : ℕ} {f : BinaryQuadraticForm ℤ} :
    f ∈ langDefReducedForms D ↔ f.discrim = -(D : ℤ) ∧ IsLangDefReduced f := by
  rw [langDefReducedForms_def, Finset.mem_filter, ← isLangDefReduced_iff]
  refine and_iff_right_of_imp fun ⟨hd, hr⟩ ↦ ?_
  obtain ⟨h3, hsqrt⟩ := hr.three_mul_a_sq_le
  obtain ⟨ha, hba, hac⟩ := (isLangDefReduced_iff f).mp hr
  rw [Finset.mem_map_equiv]
  simp only [Equiv.symm_symm, equivProd_apply, Finset.mem_product, Finset.mem_Icc]
  have haB : f.a ≤ ((D / 3).sqrt : ℤ) := by
    rw [show (-f.discrim).toNat = D by omega] at hsqrt
    exact (Int.toNat_of_nonneg ha.le) ▸ Int.ofNat_le.mpr hsqrt
  have hb_bounds := abs_le.mp hba
  have hb2 : f.b ^ 2 ≤ f.a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
  have hc_le : f.c ≤ (D : ℤ) := by rw [discrim_def, _root_.discrim] at hd; nlinarith
  exact ⟨⟨by omega, haB⟩, ⟨by omega, by omega⟩, ⟨by omega, hc_le⟩⟩

/-- Half-reduced definite form condition $|b| \le a$. -/
def IsDefHalfReduced (f : BinaryQuadraticForm ℤ) : Prop := |f.b| ≤ f.a

@[simp, grind =]
theorem isDefHalfReduced_iff (f : BinaryQuadraticForm ℤ) :
    IsDefHalfReduced f ↔ |f.b| ≤ f.a := by rfl

/-! ### Parallel forms, improper equivalence, right neighbor forms, and Example 10 -/

/-- Parallel form $F'(t) = [a, -b + 2 a t, c - b t + a t^2]$ improperly equivalent to $f$. -/
def defParallelForm (f : BinaryQuadraticForm ℤ) (t : ℤ) : BinaryQuadraticForm ℤ :=
  ⟨f.a, -f.b + 2 * f.a * t, f.c - f.b * t + f.a * t ^ 2⟩

theorem defParallelForm_def (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    defParallelForm f t = ⟨f.a, -f.b + 2 * f.a * t, f.c - f.b * t + f.a * t ^ 2⟩ := by rfl

@[simp, grind =] theorem defParallelForm_a (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (defParallelForm f t).a = f.a := by rfl
@[simp, grind =] theorem defParallelForm_b (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (defParallelForm f t).b = -f.b + 2 * f.a * t := by rfl
@[simp, grind =] theorem defParallelForm_c (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (defParallelForm f t).c = f.c - f.b * t + f.a * t ^ 2 := by rfl

/-- Improper transformation matrix $\mathbf{T}(t) = \begin{pmatrix} 1 & t \\ 0 & -1 \end{pmatrix}$
of determinant $-1$ realizing `defParallelForm`. -/
def defImproperMatrix (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, t], ![0, -1]]

theorem defImproperMatrix_def (t : ℤ) :
    defImproperMatrix t = Matrix.of ![![1, t], ![0, -1]] := by rfl

@[simp, grind =]
theorem det_defImproperMatrix (t : ℤ) : (defImproperMatrix t).det = -1 := by
  rw [defImproperMatrix_def, Matrix.det_fin_two]; simp

@[simp, grind =]
theorem defImproperMatrix_mul_self (t : ℤ) : defImproperMatrix t * defImproperMatrix t = 1 := by
  ext i j
  rw [defImproperMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem discrim_defParallelForm (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (defParallelForm f t).discrim = f.discrim := by
  rw [defParallelForm_def, discrim_def, discrim_def, _root_.discrim, _root_.discrim]; ring

@[simp, grind =]
theorem eval_defParallelForm (f : BinaryQuadraticForm ℤ) (t x y : ℤ) :
    (defParallelForm f t).eval x y = f.eval (x + t * y) (-y) := by
  rw [defParallelForm_def, eval_mk, eval_def]; ring

/-- Representative parallel form $F(j) = [k, 2 j, (j^2 + D) / k]$ of discriminant $-4 D$. -/
def defRpaf (D : ℤ) (k j : ℕ) : BinaryQuadraticForm ℤ :=
  ⟨(k : ℤ), 2 * (j : ℤ), ((j : ℤ) ^ 2 + D) / (k : ℤ)⟩

theorem defRpaf_def (D : ℤ) (k j : ℕ) :
    defRpaf D k j = ⟨(k : ℤ), 2 * (j : ℤ), ((j : ℤ) ^ 2 + D) / (k : ℤ)⟩ := by rfl

theorem defRpaf_eq (D : ℤ) (k : ℕ) :
    defRpaf D k = fun j ↦ ⟨(k : ℤ), 2 * (j : ℤ), ((j : ℤ) ^ 2 + D) / (k : ℤ)⟩ := by rfl

@[simp, grind =] theorem defRpaf_a (D : ℤ) (k j : ℕ) : (defRpaf D k j).a = k := by rfl
@[simp, grind =] theorem defRpaf_b (D : ℤ) (k j : ℕ) : (defRpaf D k j).b = 2 * j := by rfl
@[simp, grind =] theorem defRpaf_c (D : ℤ) (k j : ℕ) :
    (defRpaf D k j).c = ((j : ℤ) ^ 2 + D) / k := by rfl

theorem discrim_defRpaf {D : ℤ} {k j : ℕ} (hdvd : (k : ℤ) ∣ ((j : ℤ) ^ 2 + D)) :
    (defRpaf D k j).discrim = -4 * D := by
  have hkc := Int.mul_ediv_cancel' hdvd
  rw [defRpaf_def, discrim_def, _root_.discrim]; dsimp only; linear_combination -4 * hkc

/-- Finite set of representative parallel forms (`rpaf`s) for $D$ and $k$. -/
def defRpafs (D : ℤ) (k : ℕ) : Finset (BinaryQuadraticForm ℤ) :=
  ((Finset.range k).filter (fun (j : ℕ) ↦ (k : ℤ) ∣ ((j : ℤ) ^ 2 + D))).image (defRpaf D k)

theorem defRpafs_def (D : ℤ) (k : ℕ) :
    defRpafs D k =
      ((Finset.range k).filter (fun (j : ℕ) ↦ (k : ℤ) ∣ ((j : ℤ) ^ 2 + D))).image
        (defRpaf D k) := by rfl

/-- Finite set of representative parallel primitive forms (`rpapf`s) for $D$ and $k$. -/
def defRpapfs (D : ℤ) (k : ℕ) : Finset (BinaryQuadraticForm ℤ) :=
  ((Finset.range k).filter (fun (j : ℕ) ↦
    (k : ℤ) ∣ ((j : ℤ) ^ 2 + D) ∧ (defRpaf D k j).content = 1)).image (defRpaf D k)

theorem defRpapfs_def (D : ℤ) (k : ℕ) :
    defRpapfs D k =
      ((Finset.range k).filter (fun (j : ℕ) ↦
        (k : ℤ) ∣ ((j : ℤ) ^ 2 + D) ∧ (defRpaf D k j).content = 1)).image (defRpaf D k) := by rfl

@[simp, grind =]
theorem mem_defRpapfs {D : ℤ} {k : ℕ} {f : BinaryQuadraticForm ℤ} :
    f ∈ defRpapfs D k ↔
      ∃ j < k, (k : ℤ) ∣ ((j : ℤ) ^ 2 + D) ∧ (defRpaf D k j).IsPrimitive ∧
        defRpaf D k j = f := by
  rw [defRpapfs_def, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_range, isPrimitive_iff]
  exact ⟨fun ⟨j, ⟨hj, hdvd, hprim⟩, heq⟩ ↦ ⟨j, hj, hdvd, hprim, heq⟩,
    fun ⟨j, hj, hdvd, hprim, heq⟩ ↦ ⟨j, ⟨hj, hdvd, hprim⟩, heq⟩⟩

/-- Every $j \in \mathrm{sqCongruenceRoots}\ (-2)\ a$ automatically yields a primitive
form in `defRpapfs 2 a`, giving a cardinality-preserving image. -/
theorem defRpapfs_two_eq_image {a : ℕ} :
    defRpapfs 2 a = (sqCongruenceRoots (-2) a).image (defRpaf 2 a) ∧
      (defRpapfs 2 a).card = (sqCongruenceRoots (-2) a).card := by
  have heq : defRpapfs 2 a = (sqCongruenceRoots (-2) a).image (defRpaf 2 a) := by
    rw [defRpapfs_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range, mem_sqCongruenceRoots_neg_two]
    exact ⟨fun ⟨hj, hdvd, _⟩ ↦ ⟨hj, hdvd⟩, fun ⟨hj, hdvd⟩ ↦ ⟨hj, hdvd,
      (isPrimitive_iff _).mp (discrim_and_isPrimitive_def_of_mem_sqCongruenceRoots_neg_two
        (mem_sqCongruenceRoots_neg_two.mpr ⟨hj, hdvd⟩)).2⟩⟩
  refine ⟨heq, heq ▸ Finset.card_image_of_injOn fun j₁ _ j₂ _ h ↦ ?_⟩
  have hb := congrArg BinaryQuadraticForm.b h
  simp only [defRpaf_b] at hb; omega

/-- **Example 10** (`DescartesSteiner.tex`, lines 923–934): representative parallel forms for
$(D, k) \in \{(8, 2), (8, 4), (5, 18)\}$. -/
theorem example_10_parallel_forms :
    defRpafs 8 2 = {⟨2, 0, 4⟩} ∧ ¬ (⟨2, 0, 4⟩ : BinaryQuadraticForm ℤ).IsPrimitive ∧
      defRpapfs 8 2 = ∅ ∧ defRpafs 8 4 = {⟨4, 0, 2⟩, ⟨4, 4, 3⟩} ∧
      ¬ (⟨4, 0, 2⟩ : BinaryQuadraticForm ℤ).IsPrimitive ∧ defRpapfs 8 4 = {⟨4, 4, 3⟩} ∧
      ((Finset.range 18).filter (fun (j : ℕ) ↦ (18 : ℤ) ∣ ((j : ℤ) ^ 2 + 5))) = {7, 11} ∧
      defRpapfs 5 18 = {⟨18, 14, 3⟩, ⟨18, 22, 7⟩} := by
  have hf82 : (Finset.range 2).filter (fun (j : ℕ) ↦ ((2 : ℕ) : ℤ) ∣ ((j : ℤ) ^ 2 + 8)) = {0} := by
    decide
  have hfp82 : (Finset.range 2).filter (fun (j : ℕ) ↦
      ((2 : ℕ) : ℤ) ∣ ((j : ℤ) ^ 2 + 8) ∧ (defRpaf 8 2 j).content = 1) = ∅ := by
    simp only [content_def, defRpaf_a, defRpaf_b, defRpaf_c]; decide
  have hf84 :
      (Finset.range 4).filter (fun (j : ℕ) ↦ ((4 : ℕ) : ℤ) ∣ ((j : ℤ) ^ 2 + 8)) = {0, 2} := by
    decide
  have hfp84 : (Finset.range 4).filter (fun (j : ℕ) ↦
      ((4 : ℕ) : ℤ) ∣ ((j : ℤ) ^ 2 + 8) ∧ (defRpaf 8 4 j).content = 1) = {2} := by
    simp only [content_def, defRpaf_a, defRpaf_b, defRpaf_c]; decide
  have hf518 : (Finset.range 18).filter (fun (j : ℕ) ↦ (18 : ℤ) ∣ ((j : ℤ) ^ 2 + 5)) =
      {7, 11} := by decide
  have hfp518 : (Finset.range 18).filter (fun (j : ℕ) ↦
      ((18 : ℕ) : ℤ) ∣ ((j : ℤ) ^ 2 + 5) ∧ (defRpaf 5 18 j).content = 1) = {7, 11} := by
    simp only [content_def, defRpaf_a, defRpaf_b, defRpaf_c]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hf518, ?_⟩
  · rw [defRpafs_def, hf82]; simp [defRpaf_def]
  · rw [isPrimitive_iff, content_def]; decide
  · rw [defRpapfs_def, hfp82, Finset.image_empty]
  · rw [defRpafs_def, hf84]; simp [defRpaf_def]
  · rw [isPrimitive_iff, content_def]; decide
  · rw [defRpapfs_def, hfp84]; simp [defRpaf_def]
  · rw [defRpapfs_def, hfp518]; simp [defRpaf_def]

/-- Right neighbor matrix $\mathbf{R}(t) = \begin{pmatrix} 0 & -1 \\ 1 & t \end{pmatrix}$ in
$\mathrm{SL}_2(\mathbb{Z})$. -/
def defRightNeighborSL (t : ℤ) : SL(2, ℤ) :=
  ⟨Matrix.of ![![0, -1], ![1, t]], by simp [Matrix.det_fin_two]⟩

theorem defRightNeighborSL_def (t : ℤ) :
    defRightNeighborSL t = ⟨Matrix.of ![![0, -1], ![1, t]], by simp [Matrix.det_fin_two]⟩ := by rfl

@[simp, grind =]
theorem coe_defRightNeighborSL (t : ℤ) :
    (defRightNeighborSL t : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, -1], ![1, t]] := by rfl

theorem defImproperMatrix_eq_N_mul_R (t : ℤ) :
    defImproperMatrix t =
      Matrix.of ![![0, 1], ![1, 0]] * (defRightNeighborSL t : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  rw [defImproperMatrix_def, coe_defRightNeighborSL, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Right neighbor form $\widetilde{F}(t) = (\mathbf{R}(t))^{-1} \bullet F$. -/
def defRightNeighbor (f : BinaryQuadraticForm ℤ) (t : ℤ) : BinaryQuadraticForm ℤ :=
  (defRightNeighborSL t)⁻¹ • f

theorem defRightNeighbor_def (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    defRightNeighbor f t = (defRightNeighborSL t)⁻¹ • f := by rfl

theorem defRightNeighbor_eq_mk (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    defRightNeighbor f t = ⟨f.c, -f.b + 2 * f.c * t, f.a - f.b * t + f.c * t ^ 2⟩ := by
  have hinv : (((defRightNeighborSL t)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![t, 1], ![-1, 0]] := by
    ext i j
    rw [SpecialLinearGroup.coe_inv, coe_defRightNeighborSL, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp
  rw [defRightNeighbor_def]
  ext <;> simp [smul_a, smul_b, smul_c, hinv]

@[simp, grind =] theorem defRightNeighbor_a (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (defRightNeighbor f t).a = f.c := by rw [defRightNeighbor_eq_mk]
@[simp, grind =] theorem defRightNeighbor_b (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (defRightNeighbor f t).b = -f.b + 2 * f.c * t := by rw [defRightNeighbor_eq_mk]
@[simp, grind =] theorem defRightNeighbor_c (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (defRightNeighbor f t).c = f.a - f.b * t + f.c * t ^ 2 := by rw [defRightNeighbor_eq_mk]
@[simp, grind =] theorem discrim_defRightNeighbor (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (defRightNeighbor f t).discrim = f.discrim := by rw [defRightNeighbor_def, discrim_smul]
@[simp, grind =] theorem isPrimitive_defRightNeighbor_iff (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (defRightNeighbor f t).IsPrimitive ↔ f.IsPrimitive := by
  rw [defRightNeighbor_def, isPrimitive_smul_iff]

/-- Ceiling shift parameter $t = \lceil (b - c) / (2 c) \rceil$ yielding the unique half-reduced
right neighbor form (`hredrnf`). -/
noncomputable def defHalfReducedParam (f : BinaryQuadraticForm ℤ) : ℤ :=
  ⌈((f.b : ℝ) - f.c) / (2 * f.c)⌉

theorem defHalfReducedParam_def (f : BinaryQuadraticForm ℤ) :
    defHalfReducedParam f = ⌈((f.b : ℝ) - f.c) / (2 * f.c)⌉ := by rfl

/-- For $c > 0$, choosing $t = \lceil (b - c) / (2 c) \rceil$ achieves
$-c \le -b + 2 c t < c$ (hence $|-b + 2 c t| \le c$), making `defRightNeighbor f t` half-reduced. -/
theorem defHalfReduced_ceil_shift_bounds {f : BinaryQuadraticForm ℤ} (hc : 0 < f.c) :
    -f.c ≤ -f.b + 2 * f.c * defHalfReducedParam f ∧
      -f.b + 2 * f.c * defHalfReducedParam f < f.c ∧
      |-f.b + 2 * f.c * defHalfReducedParam f| ≤ f.c ∧
      IsDefHalfReduced (defRightNeighbor f (defHalfReducedParam f)) := by
  have hcR : (0 : ℝ) < 2 * (f.c : ℝ) := by positivity
  have hle : ((f.b : ℝ) - f.c) ≤ (defHalfReducedParam f : ℝ) * (2 * f.c) := by
    rw [defHalfReducedParam_def]
    exact (div_le_iff₀ hcR).mp (Int.le_ceil (((f.b : ℝ) - f.c) / (2 * f.c)))
  have hlt : (defHalfReducedParam f : ℝ) * (2 * f.c) < ((f.b : ℝ) - f.c) + 2 * f.c := by
    have hc1 : (defHalfReducedParam f : ℝ) < ((f.b : ℝ) - f.c) / (2 * f.c) + 1 := by
      rw [defHalfReducedParam_def]
      exact Int.ceil_lt_add_one (((f.b : ℝ) - f.c) / (2 * f.c))
    have hmul := mul_lt_mul_of_pos_right hc1 hcR
    rwa [add_mul, div_mul_cancel₀ _ hcR.ne', one_mul] at hmul
  have h1R : -(f.c : ℝ) ≤ -(f.b : ℝ) + 2 * (f.c : ℝ) * (defHalfReducedParam f : ℝ) := by linarith
  have h2R : -(f.b : ℝ) + 2 * (f.c : ℝ) * (defHalfReducedParam f : ℝ) < (f.c : ℝ) := by linarith
  have h1Z : -f.c ≤ -f.b + 2 * f.c * defHalfReducedParam f := by exact_mod_cast h1R
  have h2Z : -f.b + 2 * f.c * defHalfReducedParam f < f.c := by exact_mod_cast h2R
  have habs : |-f.b + 2 * f.c * defHalfReducedParam f| ≤ f.c := abs_le.mpr ⟨h1Z, h2Z.le⟩
  refine ⟨h1Z, h2Z, habs, ?_⟩
  rw [isDefHalfReduced_iff, defRightNeighbor_a, defRightNeighbor_b]; exact habs

/-! ### Principal definite form $[1, 0, 2]$, class number $h(-8) = 1$, and Example 11 -/

/-- Principal reduced positive definite form $[1, 0, 2] = x^2 + 2 y^2$ of discriminant $-8$. -/
def principalDefForm2 : BinaryQuadraticForm ℤ := ⟨1, 0, 2⟩

theorem principalDefForm2_def : principalDefForm2 = ⟨1, 0, 2⟩ := by rfl
@[simp, grind =] theorem principalDefForm2_a : principalDefForm2.a = 1 := by rfl
@[simp, grind =] theorem principalDefForm2_b : principalDefForm2.b = 0 := by rfl
@[simp, grind =] theorem principalDefForm2_c : principalDefForm2.c = 2 := by rfl

@[simp, grind =] theorem principalDefForm2_eval (t k : ℤ) :
    principalDefForm2.eval t k = t ^ 2 + 2 * k ^ 2 := by rw [principalDefForm2_def, eval_mk]; ring

@[simp, grind =] theorem discrim_principalDefForm2 : principalDefForm2.discrim = -8 := by
  rw [principalDefForm2_def, discrim_def, _root_.discrim]; norm_num

theorem principalDefForm2_eq_principalForm : principalDefForm2 = principalForm (-8) := by
  ext <;> [rw [principalDefForm2_a, principalForm_a];
    (rw [principalDefForm2_b, principalForm_b]; decide);
    (rw [principalDefForm2_c, principalForm_c]; decide)]

private theorem eq_principalDefForm2_of_discrim_neg_eight {f : BinaryQuadraticForm ℤ}
    (hd : f.discrim = -8) (hr : IsLangDefReduced f) : f = principalDefForm2 := by
  have h3 := hr.three_mul_a_sq_le.1
  obtain ⟨ha, hba, hac⟩ := (isLangDefReduced_iff f).mp hr
  have ha1 : f.a = 1 := by nlinarith
  have hb_bounds := abs_le.mp (ha1 ▸ hba)
  rw [discrim_def, _root_.discrim, ha1] at hd
  have hb0 : f.b = 0 := by
    rcases (show f.b = -1 ∨ f.b = 0 ∨ f.b = 1 by omega) with h | h | h <;> (rw [h] at hd; omega)
  have hc2 : f.c = 2 := by rw [hb0] at hd; omega
  ext <;> simp [ha1, hb0, hc2]

/-- Uniqueness of the reduced form $[1, 0, 2]$ for discriminant $-8$ ($h(-8) = 1$). -/
theorem primitiveReducedForms_eight :
    primitiveReducedForms 8 = {principalDefForm2} ∧
      reducedForms 8 = {principalDefForm2} ∧
      langDefReducedForms 8 = {principalDefForm2} := by
  have hr0 : IsReducedForm principalDefForm2 := isReducedForm_iff.mpr (by simp)
  have hlang : langDefReducedForms 8 = {principalDefForm2} := by
    ext f; rw [mem_langDefReducedForms, Finset.mem_singleton]
    exact ⟨fun ⟨hd, hr⟩ ↦ eq_principalDefForm2_of_discrim_neg_eight hd hr,
      fun h ↦ h ▸ ⟨discrim_principalDefForm2, IsLangDefReduced.of_isReducedForm (by simp) hr0⟩⟩
  have hred : reducedForms 8 = {principalDefForm2} := by
    ext f; rw [mem_reducedForms (by decide), Finset.mem_singleton]
    exact ⟨fun ⟨hd, hr⟩ ↦ eq_principalDefForm2_of_discrim_neg_eight hd
        (IsLangDefReduced.of_isReducedForm (by omega) hr),
      fun h ↦ h ▸ ⟨discrim_principalDefForm2, hr0⟩⟩
  have hprim : primitiveReducedForms 8 = {principalDefForm2} := by
    ext f; rw [mem_primitiveReducedForms (by decide), Finset.mem_singleton]
    exact ⟨fun ⟨hd, hr, _⟩ ↦ eq_principalDefForm2_of_discrim_neg_eight hd
        (IsLangDefReduced.of_isReducedForm (by omega) hr),
      fun h ↦ h ▸ ⟨discrim_principalDefForm2, hr0,
        principalDefForm2_eq_principalForm ▸ isPrimitive_principalForm (-8)⟩⟩
  exact ⟨hprim, hred, hlang⟩

/-- Product $\mathbf{Rpa}(\vec{t}) = \mathbf{R}(t_1) \cdots \mathbf{R}(t_L) \in
\mathrm{SL}_2(\mathbb{Z})$ along a list of right-neighbor parameters. -/
def defRpaSL (ts : List ℤ) : SL(2, ℤ) := (ts.map defRightNeighborSL).prod

theorem defRpaSL_def (ts : List ℤ) : defRpaSL ts = (ts.map defRightNeighborSL).prod := by rfl
@[simp, grind =] theorem defRpaSL_nil : defRpaSL [] = 1 := by rw [defRpaSL_def]; simp
@[simp, grind =] theorem defRpaSL_cons (t : ℤ) (ts : List ℤ) :
    defRpaSL (t :: ts) = defRightNeighborSL t * defRpaSL ts := by
  rw [defRpaSL_def, defRpaSL_def]; simp

/-- Chain of right-neighbor transformations applied left-to-right along `ts`. -/
def defRightNeighborChain (f : BinaryQuadraticForm ℤ) (ts : List ℤ) : BinaryQuadraticForm ℤ :=
  ts.foldl defRightNeighbor f

theorem defRightNeighborChain_def (f : BinaryQuadraticForm ℤ) (ts : List ℤ) :
    defRightNeighborChain f ts = ts.foldl defRightNeighbor f := by rfl
@[simp, grind =] theorem defRightNeighborChain_nil (f : BinaryQuadraticForm ℤ) :
    defRightNeighborChain f [] = f := by rfl
@[simp, grind =] theorem defRightNeighborChain_cons (f : BinaryQuadraticForm ℤ) (t : ℤ)
    (ts : List ℤ) : defRightNeighborChain f (t :: ts) =
      defRightNeighborChain (defRightNeighbor f t) ts := by rfl

theorem defRightNeighborChain_eq_smul (f : BinaryQuadraticForm ℤ) (ts : List ℤ) :
    defRightNeighborChain f ts = (defRpaSL ts)⁻¹ • f := by
  induction ts generalizing f with
  | nil => simp
  | cons t ts ih =>
    rw [defRightNeighborChain_cons, ih, defRightNeighbor_def, defRpaSL_cons,
      _root_.mul_inv_rev, mul_smul]

/-- Equation (58) coordinate extraction from a right-neighbor chain reaching $[1, 0, 2]$:
$(t, k) = \mathbf{Rpa}(\vec{t})^{-1} (1, 0)^\top$ satisfies $\gcd(t, k) = 1$ and
$t^2 + 2 k^2 = a$. -/
theorem eval_principalDefForm2_of_chain {a j : ℕ} {ts : List ℤ}
    (hchain : defRightNeighborChain (defRpaf 2 a j) ts = principalDefForm2) :
    let Rinv : SL(2, ℤ) := (defRpaSL ts)⁻¹
    IsCoprime (Rinv 0 0) (Rinv 1 0) ∧ (Rinv 0 0) ^ 2 + 2 * (Rinv 1 0) ^ 2 = (a : ℤ) := by
  dsimp only; set R : SL(2, ℤ) := defRpaSL ts; set Rinv : SL(2, ℤ) := R⁻¹
  have hsmul : R • principalDefForm2 = defRpaf 2 a j := by
    rw [← hchain, defRightNeighborChain_eq_smul, smul_smul, mul_inv_cancel, one_smul]
  have hcoe : (Rinv : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.adjugate R := SpecialLinearGroup.coe_inv R
  have h00 : Rinv 0 0 = R 1 1 := by
    simpa [Matrix.adjugate_fin_two] using congrFun (congrFun hcoe 0) 0
  have h10 : Rinv 1 0 = -R 1 0 := by
    simpa [Matrix.adjugate_fin_two] using congrFun (congrFun hcoe 1) 0
  have hdet := (Matrix.det_fin_two (Rinv : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans Rinv.prop
  refine ⟨⟨Rinv 1 1, -Rinv 0 1, by linear_combination hdet⟩, ?_⟩
  rw [h00, h10, ← principalDefForm2_eval]
  calc principalDefForm2.eval (R 1 1) (-R 1 0)
      = (R • principalDefForm2).eval 1 0 := by rw [eval_smul]; simp
    _ = (a : ℤ) := by rw [hsmul, eval_one_zero, defRpaf_a]

/-- **Example 11** (`DescartesSteiner.tex`, lines 947–949): for $a = 17$, the congruence roots are
$j \in \{7, 10\}$ with `rpapf`s $[17, 14, 3]$ and $[17, 20, 6]$ reducing along $(2, -1)$ and
$(2, 2)$ to $[1, 0, 2]$. -/
theorem example_11_reduction_chains :
    sqCongruenceRoots (-2) 17 = {7, 10} ∧
      defRpapfs 2 17 = {⟨17, 14, 3⟩, ⟨17, 20, 6⟩} ∧
      defRightNeighbor ⟨17, 14, 3⟩ 2 = ⟨3, -2, 1⟩ ∧
      defRightNeighbor ⟨3, -2, 1⟩ (-1) = principalDefForm2 ∧
      defRightNeighborChain (defRpaf 2 17 7) [2, -1] = principalDefForm2 ∧
      defRightNeighbor ⟨17, 20, 6⟩ 2 = ⟨6, 4, 1⟩ ∧
      defRightNeighbor ⟨6, 4, 1⟩ 2 = principalDefForm2 ∧
      defRightNeighborChain (defRpaf 2 17 10) [2, 2] = principalDefForm2 := by
  have hroots : sqCongruenceRoots (-2) 17 = {7, 10} := by rw [sqCongruenceRoots_def]; decide
  refine ⟨hroots, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [defRpapfs_two_eq_image.1, hroots]; simp [defRpaf_def]
  all_goals ext <;> simp [defRightNeighbor_eq_mk, defRpaf_def, principalDefForm2_def]

/-! ### Equation (58) Bijection, Lemma 19, and Example 12 -/

/-- Finite set of proper representations $(t, k) \in \mathbb{Z}^2$ of $t^2 + 2 k^2 = a$ with
$\gcd(t, k) = 1$ and $k > 0$. -/
def properDefSolutions (a : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(a : ℤ)) (a : ℤ)) ×ˢ (Finset.Icc 1 (a : ℤ))).filter
    (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 ^ 2 + 2 * p.2 ^ 2 = (a : ℤ))

theorem properDefSolutions_def (a : ℕ) : properDefSolutions a =
    ((Finset.Icc (-(a : ℤ)) (a : ℤ)) ×ˢ (Finset.Icc 1 (a : ℤ))).filter
      (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ p.1 ^ 2 + 2 * p.2 ^ 2 = (a : ℤ)) := by rfl

@[simp, grind =]
theorem mem_properDefSolutions {a : ℕ} {p : ℤ × ℤ} :
    p ∈ properDefSolutions a ↔
      IsCoprime p.1 p.2 ∧ 0 < p.2 ∧ p.1 ^ 2 + 2 * p.2 ^ 2 = (a : ℤ) := by
  rw [properDefSolutions_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc, Int.isCoprime_iff_gcd_eq_one]
  refine ⟨fun ⟨⟨_, hp2⟩, hcop, heq⟩ ↦ ⟨hcop, by omega, heq⟩, fun ⟨hcop, hp2, heq⟩ ↦ ?_⟩
  have ha_ge : 2 ≤ (a : ℤ) := by nlinarith [sq_nonneg p.1]
  have htabs := abs_le.mp <| by
    simpa [abs_of_nonneg (by positivity : (0 : ℤ) ≤ a)] using
      sq_le_sq.mp (by nlinarith [sq_nonneg p.2] : p.1 ^ 2 ≤ (a : ℤ) ^ 2)
  have hkabs := abs_le.mp <| by
    simpa [abs_of_nonneg (by positivity : (0 : ℤ) ≤ a)] using
      sq_le_sq.mp (by nlinarith [sq_nonneg p.1] : p.2 ^ 2 ≤ (a : ℤ) ^ 2)
  exact ⟨⟨htabs, ⟨by omega, hkabs.2⟩⟩, hcop, heq⟩

/-- Finite set of strictly positive proper representations $(t, k) \in \mathbb{N}^2$ of
$t^2 + 2 k^2 = a$ with $t > 0$, $k > 0$, and $\gcd(t, k) = 1$. -/
def posProperDefSolutions (a : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 a)).filter
    (fun p ↦ p.1.Coprime p.2 ∧ p.1 ^ 2 + 2 * p.2 ^ 2 = a)

theorem posProperDefSolutions_def (a : ℕ) : posProperDefSolutions a =
    ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 a)).filter
      (fun p ↦ p.1.Coprime p.2 ∧ p.1 ^ 2 + 2 * p.2 ^ 2 = a) := by rfl

@[simp, grind =]
theorem mem_posProperDefSolutions {a : ℕ} {p : ℕ × ℕ} :
    p ∈ posProperDefSolutions a ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧ p.1 ^ 2 + 2 * p.2 ^ 2 = a := by
  rw [posProperDefSolutions_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨fun ⟨⟨hp1, hp2⟩, hcop, heq⟩ ↦ ⟨by omega, by omega, hcop, heq⟩,
    fun ⟨hp1, hp2, hcop, heq⟩ ↦ ⟨⟨⟨hp1, by nlinarith [Nat.le_self_pow two_ne_zero p.1]⟩,
      ⟨hp2, by nlinarith [Nat.le_self_pow two_ne_zero p.2]⟩⟩, hcop, heq⟩⟩

/-- Edge case $a = 1$ (Lemma 19a remark, line 959): $t^2 + 2 k^2 = 1$ iff $(t, k) = (\pm 1, 0)$. -/
theorem sq_add_two_mul_sq_eq_one_iff (t k : ℤ) :
    t ^ 2 + 2 * k ^ 2 = 1 ↔ (t = 1 ∨ t = -1) ∧ k = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hk⟩ ↦ by subst hk; rcases ht with rfl | rfl <;> norm_num⟩
  have hk0 : k = 0 := by nlinarith [sq_nonneg t, sq_nonneg k]
  subst hk0; exact ⟨sq_eq_one_iff.mp (by linarith), rfl⟩

@[simp, grind =]
theorem properDefSolutions_one : properDefSolutions 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; have := (sq_add_two_mul_sq_eq_one_iff p.1 p.2).mp (mem_properDefSolutions.mp hp).2.2
  have := (mem_properDefSolutions.mp hp).2.1; omega

/-- Conjugate involution $(t, k) \mapsto (-t, k)$ on `properDefSolutions a`. -/
theorem neg_fst_mem_properDefSolutions {a : ℕ} {t k : ℤ}
    (h : (t, k) ∈ properDefSolutions a) : (-t, k) ∈ properDefSolutions a := by
  rw [mem_properDefSolutions] at h ⊢
  exact ⟨h.1.neg_left, h.2.1, by linear_combination h.2.2⟩

/-- Explicit Equation (58) map sending a proper solution $(t, k)$ of $t^2 + 2 k^2 = a$ to the
unique congruence root $j = (t k^{-1} \bmod a) \in \{0, \dots, a - 1\}$. -/
def defSolutionToRoot (a : ℕ) (t k : ℤ) : ℕ :=
  ((t : ZMod a) * (k : ZMod a)⁻¹).val

theorem defSolutionToRoot_def (a : ℕ) (t k : ℤ) :
    defSolutionToRoot a t k = ((t : ZMod a) * (k : ZMod a)⁻¹).val := by rfl

/-- The sign-flip involution $(t, k) \mapsto (-t, k)$ corresponds under `defSolutionToRoot` to the
conjugate root involution $j \mapsto (a - j) \% a$. -/
theorem defSolutionToRoot_neg_fst {a : ℕ} (ha : 1 ≤ a) (t k : ℤ) :
    defSolutionToRoot a (-t) k = (a - defSolutionToRoot a t k) % a := by
  have : NeZero a := ⟨by omega⟩
  rw [defSolutionToRoot_def, defSolutionToRoot_def, Int.cast_neg, neg_mul]
  set z : ZMod a := (t : ZMod a) * (k : ZMod a)⁻¹
  rcases Nat.eq_zero_or_pos z.val with hz0 | hz_pos
  · have hz : z = 0 := by rw [← ZMod.natCast_zmod_val z, hz0, Nat.cast_zero]
    rw [hz, neg_zero, ZMod.val_zero, Nat.sub_zero, Nat.mod_self]
  · have hlt : a - z.val < a := by omega
    have hcast : ((a - z.val : ℕ) : ZMod a) = -z := by
      rw [Nat.cast_sub (ZMod.val_lt z).le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast_of_lt hlt, Nat.mod_eq_of_lt hlt]

private theorem exists_properDefSolution_of_mem_sqCongruenceRoots {a j : ℕ} (ha : 2 ≤ a)
    (hj : j ∈ sqCongruenceRoots (-2) a) :
    ∃ p ∈ properDefSolutions a, (a : ℤ) ∣ (p.2 * (j : ℤ) - p.1) := by
  set g := defRpaf 2 a j
  obtain ⟨hdisc, hprim⟩ :=
    discrim_and_isPrimitive_def_of_mem_sqCongruenceRoots_neg_two hj
  have hred : g.gaussReduce = principalDefForm2 := by
    have hg_disc : g.discrim = -8 := hdisc
    have hmem : g.gaussReduce ∈ primitiveReducedForms 8 := by
      rw [mem_primitiveReducedForms (by decide)]
      exact ⟨by rw [discrim_gaussReduce, hg_disc]; norm_num,
        isReducedForm_gaussReduce (by rw [defRpaf_a]; positivity) (by rw [hg_disc]; decide),
        (isPrimitive_gaussReduce_iff _).mpr hprim⟩
    rwa [primitiveReducedForms_eight.1, Finset.mem_singleton] at hmem
  set γ : SL(2, ℤ) := g.gaussReduceMatrix⁻¹
  have hγg : γ • principalDefForm2 = g := by rw [← hred, gaussReduce_eq_smul, inv_smul_smul]
  set x₀ : ℤ := γ 1 1; set y₀ : ℤ := -γ 1 0
  have hdet₀ : γ 0 0 * x₀ + γ 0 1 * y₀ = 1 := by
    have hdet := (Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans γ.prop
    linear_combination hdet
  have hcop₀ : IsCoprime x₀ y₀ := ⟨γ 0 0, γ 0 1, by linear_combination hdet₀⟩
  have heval₀ : x₀ ^ 2 + 2 * y₀ ^ 2 = (a : ℤ) := by
    rw [← principalDefForm2_eval]
    calc principalDefForm2.eval x₀ y₀
        = (γ • principalDefForm2).eval 1 0 := by rw [eval_smul]; simp [x₀, y₀]
      _ = (a : ℤ) := by rw [hγg, eval_one_zero, defRpaf_a]
  have hb_eq : -γ 0 1 * x₀ + 2 * γ 0 0 * y₀ = (j : ℤ) := by
    have hb := congrArg BinaryQuadraticForm.b hγg
    rw [smul_b, principalDefForm2_a, principalDefForm2_b, principalDefForm2_c, defRpaf_b] at hb
    dsimp [x₀, y₀] at hb ⊢; linarith
  have hcong₀ : y₀ * (j : ℤ) + x₀ = γ 0 0 * (a : ℤ) := by
    calc y₀ * (j : ℤ) + x₀
        = y₀ * (-γ 0 1 * x₀ + 2 * γ 0 0 * y₀) + x₀ * (γ 0 0 * x₀ + γ 0 1 * y₀) := by
            rw [hb_eq, hdet₀, mul_one]
      _ = γ 0 0 * (x₀ ^ 2 + 2 * y₀ ^ 2) := by ring
      _ = γ 0 0 * (a : ℤ) := by rw [heval₀]
  have hy₀_ne : y₀ ≠ 0 := fun hy0 ↦ by
    rw [hy0] at hcop₀ heval₀
    rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop₀) with h1 | h1 <;>
      (rw [h1] at heval₀; omega)
  rcases lt_or_gt_of_ne hy₀_ne with hy_neg | hy_pos
  · exact ⟨(x₀, -y₀), mem_properDefSolutions.mpr
      ⟨hcop₀.neg_right, by omega, by linear_combination heval₀⟩,
      ⟨-γ 0 0, by linear_combination -hcong₀⟩⟩
  · exact ⟨(-x₀, y₀), mem_properDefSolutions.mpr
      ⟨hcop₀.neg_left, hy_pos, by linear_combination heval₀⟩,
      ⟨γ 0 0, by linear_combination hcong₀⟩⟩

private theorem coprime_snd_of_mem_properDefSolutions {a : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ properDefSolutions a) : Nat.Coprime p.2.toNat a := by
  obtain ⟨hcop, hk_pos, heq⟩ := mem_properDefSolutions.mp hp
  rw [Int.isCoprime_iff_gcd_eq_one] at hcop
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg hk_pos.le, Int.isCoprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
  have hq_k : (q : ℤ) ∣ p.2 :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_left p.2 a)
  have hq_a : (q : ℤ) ∣ (a : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_right p.2 a)
  have hq_t2 : (q : ℤ) ∣ p.1 ^ 2 := by
    rw [show p.1 ^ 2 = (a : ℤ) - 2 * p.2 ^ 2 by linarith]
    exact dvd_sub hq_a (dvd_mul_of_dvd_right (dvd_pow hq_k two_ne_zero) 2)
  have hq_t : (q : ℤ) ∣ p.1 := by
    have : q ∣ p.1.natAbs ^ 2 := Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_sq] using hq_t2)
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hq_prime.dvd_of_dvd_pow this))
  have hq_gcd : q ∣ Int.gcd p.1 p.2 := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hq_t hq_k)
  rw [hcop] at hq_gcd; exact hq_prime.ne_one (Nat.dvd_one.mp hq_gcd)

/-- Equation (58) bijection: `defSolutionToRoot a` maps `properDefSolutions a` bijectively onto
`sqCongruenceRoots (-2) a` (and hence has the same cardinality as `defRpapfs 2 a`) for $a \ge 2$. -/
theorem card_properDefSolutions_eq_card_sqCongruenceRoots {a : ℕ} (ha : 2 ≤ a) :
    (properDefSolutions a).card = (sqCongruenceRoots (-2) a).card ∧
      (properDefSolutions a).card = (defRpapfs 2 a).card := by
  have : NeZero a := ⟨by omega⟩
  have hmul_inv : ∀ p ∈ properDefSolutions a, (p.2 : ZMod a) * (p.2 : ZMod a)⁻¹ = 1 := fun p hp ↦ by
    obtain ⟨_, hk_pos, _⟩ := mem_properDefSolutions.mp hp
    have hcop := coprime_snd_of_mem_properDefSolutions hp
    have hu : IsUnit (p.2 : ZMod a) := by
      rw [← Int.toNat_of_nonneg hk_pos.le, Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime p.2.toNat a).mpr (coprime_snd_of_mem_properDefSolutions hp)
    exact ZMod.mul_inv_of_unit _ hu
  have hcong : ∀ p ∈ properDefSolutions a,
      (a : ℤ) ∣ (p.2 * (defSolutionToRoot a p.1 p.2 : ℤ) - p.1) := fun p hp ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [defSolutionToRoot_def, ZMod.natCast_zmod_val, mul_left_comm, hmul_inv p hp, mul_one,
      sub_self]
  have hcard : (properDefSolutions a).card = (sqCongruenceRoots (-2) a).card := by
    refine Finset.card_bij (fun p _ ↦ defSolutionToRoot a p.1 p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, hk_pos, heq⟩ := mem_properDefSolutions.mp hp
      set j := defSolutionToRoot a p.1 p.2
      obtain ⟨q, hq⟩ := hcong p hp
      rw [mem_sqCongruenceRoots_neg_two]
      refine ⟨ZMod.val_lt _, ?_⟩
      have hk_mul : p.2 ^ 2 * ((j : ℤ) ^ 2 + 2) =
          (a : ℤ) * (1 + 2 * p.1 * q + (a : ℤ) * q ^ 2) := by
        linear_combination (p.2 * (j : ℤ) + p.1 + (a : ℤ) * q) * hq + heq
      have hcop_k2 : IsCoprime (a : ℤ) (p.2 ^ 2) := by
        have hc := Nat.isCoprime_iff_coprime.mpr (coprime_snd_of_mem_properDefSolutions hp)
        exact (Int.toNat_of_nonneg hk_pos.le ▸ hc).symm.pow_right
      exact hcop_k2.dvd_of_dvd_mul_left ⟨_, hk_mul⟩
    · intro p₁ hp₁ p₂ hp₂ heq_j
      set j := defSolutionToRoot a p₁.1 p₁.2
      have hc1 := hcong p₁ hp₁
      have hc2 : (a : ℤ) ∣ (p₂.2 * (j : ℤ) - p₂.1) := heq_j ▸ hcong p₂ hp₂
      obtain ⟨hcop1, hk1, heq1⟩ := mem_properDefSolutions.mp hp₁
      obtain ⟨hcop2, hk2, heq2⟩ := mem_properDefSolutions.mp hp₂
      have hbrah : (p₁.1 * p₂.1 + 2 * p₁.2 * p₂.2) ^ 2 +
          2 * (p₁.1 * p₂.2 - p₂.1 * p₁.2) ^ 2 = (a : ℤ) ^ 2 := by
        linear_combination (p₂.1 ^ 2 + 2 * p₂.2 ^ 2) * heq1 + (a : ℤ) * heq2
      obtain ⟨v, hv⟩ : (a : ℤ) ∣ (p₁.1 * p₂.2 - p₂.1 * p₁.2) := by
        rw [show p₁.1 * p₂.2 - p₂.1 * p₁.2 =
            p₁.2 * (p₂.2 * (j : ℤ) - p₂.1) - p₂.2 * (p₁.2 * (j : ℤ) - p₁.1) by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hc2 _) (dvd_mul_of_dvd_right hc1 _)
      have hv0 : v = 0 := by
        by_contra hv_ne
        have hv2 : 1 ≤ v ^ 2 := sq_pos_of_ne_zero hv_ne
        have : (a : ℤ) ^ 2 ≤ (a : ℤ) ^ 2 * v ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hv2
        rw [hv] at hbrah
        nlinarith [sq_nonneg (p₁.1 * p₂.1 + 2 * p₁.2 * p₂.2),
          show (0 : ℤ) < (a : ℤ) ^ 2 by positivity]
      have hprop : p₁.1 * p₂.2 = p₂.1 * p₁.2 := sub_eq_zero.mp (by rwa [hv0, mul_zero] at hv)
      have hk_eq : p₁.2 = p₂.2 := Int.eq_of_associated_of_nonneg
        (associated_of_dvd_dvd (hcop1.symm.dvd_of_dvd_mul_left ⟨p₂.1, by linarith⟩)
          (hcop2.symm.dvd_of_dvd_mul_left ⟨p₁.1, by linarith⟩)) hk1.le hk2.le
      exact Prod.ext (mul_right_cancel₀ hk1.ne' (by rw [← hk_eq] at hprop; exact hprop)) hk_eq
    · intro j hj
      obtain ⟨p, hp, hc⟩ := exists_properDefSolution_of_mem_sqCongruenceRoots ha hj
      refine ⟨p, hp, ?_⟩
      have hmod0 : ((p.2 * (j : ℤ) - p.1 : ℤ) : ZMod a) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mpr hc
      push_cast at hmod0
      have hj_eq : (j : ZMod a) = (p.1 : ZMod a) * (p.2 : ZMod a)⁻¹ := calc
        (j : ZMod a) = (p.2 : ZMod a) * (j : ZMod a) * (p.2 : ZMod a)⁻¹ := by
              rw [mul_right_comm, hmul_inv p hp, one_mul]
        _ = (p.1 : ZMod a) * (p.2 : ZMod a)⁻¹ := by rw [sub_eq_zero.mp hmod0]
      rw [defSolutionToRoot_def, ← hj_eq,
        ZMod.val_natCast_of_lt (mem_sqCongruenceRoots_neg_two.mp hj).1]
  exact ⟨hcard, hcard.trans defRpapfs_two_eq_image.2.symm⟩

/-- **Lemma 19a**, Equation (59) (`DescartesSteiner.tex`, lines 951–959): for $a \ge 2$, the
positive definite form $t^2 + 2 k^2$ represents $a$ properly with $k > 0$ if and only if
$4 \nmid a$ and every odd prime factor of $a$ is congruent to $1$ or $3$ modulo $8$. -/
theorem exists_properDef_iff {a : ℕ} (ha : 2 ≤ a) :
    (∃ t k : ℤ, IsCoprime t k ∧ 0 < k ∧ t ^ 2 + 2 * k ^ 2 = (a : ℤ)) ↔
      ¬ (4 ∣ a) ∧ ∀ p ∈ a.primeFactors, p ≠ 2 → (p % 8 = 1 ∨ p % 8 = 3) := by
  rw [show (∃ t k : ℤ, IsCoprime t k ∧ 0 < k ∧ t ^ 2 + 2 * k ^ 2 = (a : ℤ)) ↔
      (properDefSolutions a).Nonempty from
    ⟨fun ⟨t, k, hc, hk, heq⟩ ↦ ⟨(t, k), mem_properDefSolutions.mpr ⟨hc, hk, heq⟩⟩,
     fun ⟨⟨t, k⟩, hp⟩ ↦ let ⟨hc, hk, heq⟩ := mem_properDefSolutions.mp hp; ⟨t, k, hc, hk, heq⟩⟩,
    ← Finset.card_pos, (card_properDefSolutions_eq_card_sqCongruenceRoots ha).1,
    Finset.card_pos, sqCongruenceRoots_neg_two_nonempty_iff (by omega)]

/-- Variant of Lemma 19a without the sign condition $k > 0$ ($a \ge 2$). -/
theorem exists_properDef_unrestricted_iff {a : ℕ} (ha : 2 ≤ a) :
    (∃ t k : ℤ, IsCoprime t k ∧ t ^ 2 + 2 * k ^ 2 = (a : ℤ)) ↔
      ¬ (4 ∣ a) ∧ ∀ p ∈ a.primeFactors, p ≠ 2 → (p % 8 = 1 ∨ p % 8 = 3) := by
  rw [← exists_properDef_iff ha]
  refine ⟨fun ⟨t, k, hcop, heq⟩ ↦ ?_, fun ⟨t, k, hcop, _, heq⟩ ↦ ⟨t, k, hcop, heq⟩⟩
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    rw [hk0] at hcop heq
    rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop) with rfl | rfl <;> omega
  rcases lt_or_gt_of_ne hk_ne with hneg | hpos
  · exact ⟨t, -k, hcop.neg_right, by omega, by linear_combination heq⟩
  · exact ⟨t, k, hcop, hpos, heq⟩

/-- **Lemma 19b** (`DescartesSteiner.tex`, lines 960–961): for solvable $a \ge 2$,
$|\mathrm{properDefSolutions}\ a| = 2^{P_1(a) + P_3(a)}$. -/
theorem card_properDefSolutions {a : ℕ} (ha : 2 ≤ a)
    (hsol : (properDefSolutions a).Nonempty) :
    (properDefSolutions a).card =
      2 ^ (primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a) := by
  have hc := (card_properDefSolutions_eq_card_sqCongruenceRoots ha).1; rw [hc]
  exact card_sqCongruenceRoots_neg_two_of_nonempty (by omega)
    (Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr hsol))

/-- Edge case $a = 2$: unique proper solution $(0, 1)$ with $t = 0$, so
`posProperDefSolutions 2 = ∅`. -/
theorem properDefSolutions_two :
    properDefSolutions 2 = {(0, 1)} ∧ posProperDefSolutions 2 = ∅ := by
  simp only [properDefSolutions_def, posProperDefSolutions_def]; decide

/-- For solvable $a \ge 3$, every $(t, k) \in \mathrm{properDefSolutions}\ a$ has $t \ne 0$,
$P_1(a) + P_3(a) \ge 1$, and $|\mathrm{posProperDefSolutions}\ a| = 2^{P_1(a) + P_3(a) - 1}$. -/
theorem card_posProperDefSolutions {a : ℕ} (ha : 3 ≤ a)
    (hsol : (properDefSolutions a).Nonempty) :
    (∀ p ∈ properDefSolutions a, p.1 ≠ 0) ∧
      1 ≤ primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a ∧
      (posProperDefSolutions a).card =
        2 ^ (primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a - 1) := by
  have ht_ne : ∀ p ∈ properDefSolutions a, p.1 ≠ 0 := fun p hp ht0 ↦ by
    obtain ⟨hcop, hk_pos, heq⟩ := mem_properDefSolutions.mp hp; rw [ht0] at hcop heq
    rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with h | h <;> (rw [h] at heq; omega)
  have hP_pos : 1 ≤ primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a := by
    have hc := (card_properDefSolutions_eq_card_sqCongruenceRoots (a := a) (by omega)).1
    obtain ⟨h4, hfac⟩ := (sqCongruenceRoots_neg_two_nonempty_iff (m := a) (by omega)).mp
      (Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr hsol))
    have hodd : ∃ p ∈ a.primeFactors, p ≠ 2 := by
      by_contra! hall2
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      have hp2 : p = 2 := hall2 p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩)
      subst hp2; obtain ⟨b, rfl⟩ := hpa
      obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
      have hq2 : q = 2 :=
        hall2 q (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_right hqb 2, by omega⟩)
      subst hq2; obtain ⟨c, rfl⟩ := hqb; exact h4 ⟨c, by ring⟩
    obtain ⟨p, hp_mem, hp2⟩ := hodd
    have hcnt (r : ℕ) (hr : p % 8 = r) : 0 < primeFactorsMod8Count r a := by
      rw [primeFactorsMod8Count_def, Finset.card_pos]; exact ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hr⟩⟩
    rcases hfac p hp_mem hp2 with h1 | h3
    · exact Nat.le_add_right_of_le (hcnt 1 h1)
    · exact Nat.le_add_left_of_le (hcnt 3 h3)
  refine ⟨ht_ne, hP_pos, ?_⟩
  let Spos : Finset (ℤ × ℤ) := (properDefSolutions a).filter (fun p ↦ 0 < p.1)
  let Sneg : Finset (ℤ × ℤ) := (properDefSolutions a).filter (fun p ↦ p.1 < 0)
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
  have hunion : Spos ∪ Sneg = properDefSolutions a := by
    ext p; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦
      (lt_or_gt_of_ne (ht_ne p hp)).elim (fun hn ↦ Or.inr ⟨hp, hn⟩) (fun hp0 ↦ Or.inl ⟨hp, hp0⟩)⟩
  have hbij_sign : Spos.card = Sneg.card := Finset.card_bij (fun p _ ↦ (-p.1, p.2))
    (fun p hp ↦ by
      simp only [Spos, Sneg, Finset.mem_filter] at hp ⊢
      exact ⟨neg_fst_mem_properDefSolutions hp.1, by linarith [hp.2]⟩)
    (fun _ _ _ _ h ↦ Prod.ext (neg_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun q hq ↦ ⟨(-q.1, q.2), by
      simp only [Spos, Sneg, Finset.mem_filter] at hq ⊢
      exact ⟨neg_fst_mem_properDefSolutions hq.1, by linarith [hq.2]⟩, by simp⟩)
  have hbij_nat : (posProperDefSolutions a).card = Spos.card := Finset.card_bij
    (fun p _ ↦ ((p.1 : ℤ), (p.2 : ℤ)))
    (fun p hp ↦ by
      obtain ⟨_, _, hcop, heq⟩ := mem_posProperDefSolutions.mp hp
      simp only [Spos, Finset.mem_filter, mem_properDefSolutions]
      exact ⟨⟨Nat.isCoprime_iff_coprime.mpr hcop, by positivity, by exact_mod_cast heq⟩, by omega⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Int.ofNat.inj (Prod.mk.inj h).2))
    (fun q hq ↦ by
      simp only [Spos, Finset.mem_filter, mem_properDefSolutions] at hq
      obtain ⟨⟨hcop, hk, heq⟩, ht⟩ := hq
      refine ⟨(q.1.toNat, q.2.toNat), mem_posProperDefSolutions.mpr ⟨by omega, by omega, ?_, ?_⟩,
        Prod.ext (Int.toNat_of_nonneg ht.le) (Int.toNat_of_nonneg hk.le)⟩
      · rwa [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg ht.le, Int.toNat_of_nonneg hk.le]
      · zify; rw [Int.toNat_of_nonneg ht.le, Int.toNat_of_nonneg hk.le]; exact heq)
  have htot : 2 ^ (primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a) =
      2 * (posProperDefSolutions a).card := by
    rw [← card_properDefSolutions (by omega) hsol, ← hunion, Finset.card_union_of_disjoint hdisj,
      ← hbij_sign, ← hbij_nat]; ring
  rw [show primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a =
    (primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a - 1) + 1 by omega, pow_succ'] at htot
  omega

private theorem defRpaf_eq_mk {a j : ℕ} (c : ℕ) (ha : (a : ℤ) ≠ 0)
    (hc : (j : ℤ) ^ 2 + 2 = a * c) : defRpaf 2 a j = ⟨a, 2 * j, c⟩ := by
  ext <;> simp only [defRpaf_def]; rw [hc, Int.mul_ediv_cancel_left _ ha]

private theorem sqCongruenceRoots_neg_two_153 : sqCongruenceRoots (-2) 153 = {41, 58, 95, 112} := by
  have h9 : ∀ m < 9, (m ^ 2 + 2) % 9 = 0 → m = 4 ∨ m = 5 := by decide
  have h17 : ∀ m < 17, (m ^ 2 + 2) % 17 = 0 → m = 7 ∨ m = 10 := by decide
  ext j; rw [mem_sqCongruenceRoots_neg_two]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hj, hd⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> norm_num⟩
  have hdN : 153 ∣ j ^ 2 + 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hd)
  have hm9 : ((j % 9) ^ 2 + 2) % 9 = 0 := by
    simpa [Nat.add_mod, Nat.pow_mod] using
      Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 9 ∣ 153) hdN)
  have hm17 : ((j % 17) ^ 2 + 2) % 17 = 0 := by
    simpa [Nat.add_mod, Nat.pow_mod] using
      Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 17 ∣ 153) hdN)
  rcases h9 (j % 9) (Nat.mod_lt j (by decide)) hm9 with h9' | h9' <;>
    rcases h17 (j % 17) (Nat.mod_lt j (by decide)) hm17 with h17' | h17' <;> omega

private theorem defRpapfs_153 :
    defRpapfs 2 153 = {⟨153, 82, 11⟩, ⟨153, 116, 22⟩, ⟨153, 190, 59⟩, ⟨153, 224, 82⟩} := by
  rw [defRpapfs_two_eq_image.1, sqCongruenceRoots_neg_two_153]
  simp only [Finset.image_insert, Finset.image_singleton]
  rw [defRpaf_eq_mk 11 (by norm_num) (by norm_num), defRpaf_eq_mk 22 (by norm_num) (by norm_num),
    defRpaf_eq_mk 59 (by norm_num) (by norm_num), defRpaf_eq_mk 82 (by norm_num) (by norm_num)]
  norm_num

private theorem int_sq_add_two_mul_sq_eq_153 {t k : ℤ} (hcop : IsCoprime t k) (hk : 0 < k)
    (heq : t ^ 2 + 2 * k ^ 2 = 153) :
    (t = -11 ∧ k = 4) ∨ (t = -5 ∧ k = 8) ∨ (t = 5 ∧ k = 8) ∨ (t = 11 ∧ k = 4) := by
  have hk_le : k ≤ 8 := by nlinarith [sq_nonneg t]
  have hbad {P : Prop} (m : ℤ) (h0 : 0 ≤ m) (h1 : m ^ 2 < t ^ 2) (h2 : t ^ 2 < (m + 1) ^ 2) :
      P := by exfalso; rcases le_or_gt |t| m with h | h <;> nlinarith [abs_nonneg t, sq_abs t]
  have hsq (n : ℤ) (hn : t ^ 2 = n ^ 2) : t = n ∨ t = -n := by
    rcases mul_eq_zero.mp (by linear_combination hn : (t - n) * (t + n) = 0) with h | h <;>
      [left; right] <;> linarith
  interval_cases k
  · exact hbad 12 (by omega) (by linarith) (by linarith)
  · exact hbad 12 (by omega) (by linarith) (by linarith)
  · exact hbad 11 (by omega) (by linarith) (by linarith)
  · rcases hsq 11 (by linarith) with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩));
      exact Or.inl ⟨rfl, rfl⟩]
  · exact hbad 10 (by omega) (by linarith) (by linarith)
  · rcases hsq 9 (by linarith) with rfl | rfl <;> exact absurd hcop (by decide)
  · exact hbad 7 (by omega) (by linarith) (by linarith)
  · rcases hsq 5 (by linarith) with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩));
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)]

private theorem example_12_chains :
    defRightNeighborChain (defRpaf 2 153 41) [4, 3] = principalDefForm2 ∧
      defRightNeighborChain (defRpaf 2 153 58) [3, 3, 1] = principalDefForm2 ∧
      defRightNeighborChain (defRpaf 2 153 95) [2, 3, 2, 0] = principalDefForm2 ∧
      defRightNeighborChain (defRpaf 2 153 112) [1, -3, -3] = principalDefForm2 := by
  have st (a b c t b' c' : ℤ) (hb : -b + 2 * c * t = b') (hc : a - b * t + c * t ^ 2 = c') :
      defRightNeighbor ⟨a, b, c⟩ t = ⟨c, b', c'⟩ := by subst hb hc; rw [defRightNeighbor_eq_mk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [defRpaf_eq_mk 11 (by norm_num) (by norm_num), defRightNeighborChain_cons,
      st _ _ _ _ 6 1 rfl rfl, defRightNeighborChain_cons, st _ _ _ _ 0 2 rfl rfl]; rfl
  · rw [defRpaf_eq_mk 22 (by norm_num) (by norm_num), defRightNeighborChain_cons,
      st _ _ _ _ 16 3 rfl rfl, defRightNeighborChain_cons, st _ _ _ _ 2 1 rfl rfl,
      defRightNeighborChain_cons, st _ _ _ _ 0 2 rfl rfl]; rfl
  · rw [defRpaf_eq_mk 59 (by norm_num) (by norm_num), defRightNeighborChain_cons, st _ _ _ _ 46 9
      rfl rfl, defRightNeighborChain_cons, st _ _ _ _ 8 2 rfl rfl, defRightNeighborChain_cons,
      st _ _ _ _ 0 1 rfl rfl, defRightNeighborChain_cons, st _ _ _ _ 0 2 rfl rfl]; rfl
  · rw [defRpaf_eq_mk 82 (by norm_num) (by norm_num), defRightNeighborChain_cons,
      st _ _ _ _ (-60) 11 rfl rfl, defRightNeighborChain_cons, st _ _ _ _ (-6) 1 rfl rfl,
      defRightNeighborChain_cons, st _ _ _ _ 0 2 rfl rfl]; rfl

/-- **Example 12** (`DescartesSteiner.tex`, lines 971–974): for $a = 153 = 3^2 \cdot 17$,
the congruence roots are $\{41, 58, 95, 112\}$, the four `rpapf`s reduce via
$(4, 3)$, $(3, 3, 1)$, $(2, 3, 2, 0)$, $(1, -3, -3)$ to $[1, 0, 2]$,
`properDefSolutions 153 = {(-11, 4), (-5, 8), (5, 8), (11, 4)}`, and
`posProperDefSolutions 153 = {(5, 8), (11, 4)}`. -/
theorem example_12_proper_solutions_153 :
    sqCongruenceRoots (-2) 153 = {41, 58, 95, 112} ∧
      defRpapfs 2 153 = {⟨153, 82, 11⟩, ⟨153, 116, 22⟩, ⟨153, 190, 59⟩, ⟨153, 224, 82⟩} ∧
      defRightNeighborChain (defRpaf 2 153 41) [4, 3] = principalDefForm2 ∧
      defRightNeighborChain (defRpaf 2 153 58) [3, 3, 1] = principalDefForm2 ∧
      defRightNeighborChain (defRpaf 2 153 95) [2, 3, 2, 0] = principalDefForm2 ∧
      defRightNeighborChain (defRpaf 2 153 112) [1, -3, -3] = principalDefForm2 ∧
      properDefSolutions 153 = {(-11, 4), (-5, 8), (5, 8), (11, 4)} ∧
      posProperDefSolutions 153 = {(5, 8), (11, 4)} := by
  refine ⟨sqCongruenceRoots_neg_two_153, defRpapfs_153, example_12_chains.1, example_12_chains.2.1,
    example_12_chains.2.2.1, example_12_chains.2.2.2, ?_, ?_⟩
  · ext ⟨t, k⟩; rw [mem_properDefSolutions]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨hcop, hk, heq⟩ ↦ int_sq_add_two_mul_sq_eq_153 hcop hk (by exact_mod_cast heq),
      fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by decide, by norm_num, by norm_num⟩⟩
  · ext ⟨t, k⟩; rw [mem_posProperDefSolutions]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨_, hk, hcop, heq⟩ ↦ ?_, fun h ↦ by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by decide, by decide, by decide⟩⟩
    have h := int_sq_add_two_mul_sq_eq_153 (Nat.isCoprime_iff_coprime.mpr hcop)
      (Int.natCast_pos.mpr hk) (by exact_mod_cast heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

end Papers.arxiv_2503_08631

end
