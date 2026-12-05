module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "$SL(2, \mathbb{Z})$, les
   tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$", arXiv:2506.19371 (v1),
   https://arxiv.org/abs/2506.19371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Papers.arxiv_2506_19371.BraidFreeGroupRep

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Appendix B (Part 2): Substitution Decomposition and Nielsen's Main Lemma

This module formalizes the combinatorial word-cancellation and double-coset minimality machinery of
Appendix B (*Les théorèmes de Nielsen de structure et caractérisation de $Aut^{+}(F_{2})$*) of
Alexis Marin, *"$SL(2, \mathbb{Z})$, les tresses à trois brins, le tore modulaire et
$Aut^{+}(F_{2})$"* (`arXiv:2506.19371v1`, French original), covering reduced-word splitting and
`[u, v]` centralizers (`commute_commUV_iff_mem_zpowers`), `endSize` double-coset minimality and the
Heisenberg determinant identity (`det_endAbelianMat_eq_one_of_preservesCommConj`), substitution
decompositions (`SubstDecomp`, `exists_substDecomp`), and Nielsen's *Affirmation 1*, *Complément 1*,
*Affirmation 2*, and *Lemme* (`appendixB_main_lemma`).

## Main declarations

- `wordLen`, `IsCyclicallyReducedWord`, `isCyclicallyReducedWord_commUV`, `IsReducedProduct`,
  `exists_reduced_split`, `exists_reduced_prefix_of_wordLen_le`,
  `exists_reduced_suffix_of_wordLen_le`, `commute_commUV_iff_mem_zpowers`: reduced-word calculus
  and centralizer of `[u, v]` in `F₂`.
- `endSize`, `IsAdmissibleEnd`, `doubleCosetAction`, `IsMinimalInDoubleCoset`,
  `exists_minimalInDoubleCoset`, `isAdmissibleEnd_doubleCoset`, `surjective_doubleCoset`,
  `preservesCommConj_doubleCoset`, `det_endAbelianMat_eq_one_of_preservesCommConj`,
  `isDirectEnd_of_preservesCommConj`: endomorphism size and double-coset minimality.
- `signedGen`, `IsReducedWordSeq`, `wordOfSeq`, `exists_wordOfSeq_of_wordLen`, `leftD`, `rightD`,
  `SubstDecomp`, `exists_substDecomp`, `toWord_ofFn_C_prod`, `substDecomp_prod_eq_of_ne_one`:
  left-to-right substitution decomposition along reduced words.
- `rotAut1`, `rotAut2`, `rotAut3`, `affirmation_one`, `complement_one_caseI`,
  `complement_one_caseII`, `substDecomp_first_ne_one`, `substDecomp_last_ne_one`,
  `affirmation_two`, `appendixB_main_lemma`: Appendix B *Affirmation 1*, *Complément 1*,
  *Affirmation 2*, and *Lemme*.

## Source correspondence

- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`, French original):
  - Lines 949–1097: `wordLen`, `IsCyclicallyReducedWord`, `isCyclicallyReducedWord_commUV`,
    `IsReducedProduct`, `exists_reduced_split`, `signedGen`, `IsReducedWordSeq`, `wordOfSeq`.
  - Line 1280: `commute_commUV_iff_mem_zpowers`.
  - Lines 1300–1396 (*Définitions*): `endSize`, `IsAdmissibleEnd`, `doubleCosetAction`,
    `IsMinimalInDoubleCoset`, `exists_minimalInDoubleCoset`, `SubstDecomp`, `exists_substDecomp`.
  - Lines 1398–1412 & 1648–2013 (*Lemme*, *Affirmation 1*, *Complément 1*, *Affirmation 2*):
    `affirmation_one`, `complement_one_caseI`, `complement_one_caseII`, `substDecomp_first_ne_one`,
    `substDecomp_last_ne_one`, `affirmation_two`, `appendixB_main_lemma`.
  - Lines 1621–1636:
    `det_endAbelianMat_eq_one_of_preservesCommConj`, `isDirectEnd_of_preservesCommConj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19371

open TauCeti TauCeti.BraidGroup
open scoped MatrixGroups

private abbrev F2 := FreeGroup (Fin 2)
private abbrev EndF2 := FreeGroup (Fin 2) →* FreeGroup (Fin 2)
private abbrev AutF2 := MulAut (FreeGroup (Fin 2))

/-! ### 1. Reduced Words, Word Length, Cyclic Reduction, and Fundamental Cancellation -/

section ReducedWords

/-- The reduced word length `l(w)` of `w ∈ F₂` (Appendix B Definition). -/
def wordLen (w : FreeGroup (Fin 2)) : ℕ := (FreeGroup.toWord w).length
/-- Definitional unfolding of `wordLen`. -/
theorem wordLen_def (w : FreeGroup (Fin 2)) : wordLen w = (FreeGroup.toWord w).length := by rfl
/-- The identity element of `F₂` has reduced word length `0`. -/
@[simp, grind =] theorem wordLen_one : wordLen 1 = 0 := by rfl
/-- An element of `F₂` has reduced word length `0` if and only if it is `1`. -/
@[simp] theorem wordLen_eq_zero_iff {w : FreeGroup (Fin 2)} : wordLen w = 0 ↔ w = 1 := by
  rw [wordLen_def, List.length_eq_zero_iff, FreeGroup.toWord_eq_nil_iff]
/-- An element of `F₂` has positive reduced word length if and only if it is nontrivial. -/
theorem wordLen_pos_iff {w : FreeGroup (Fin 2)} : 0 < wordLen w ↔ w ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wordLen_eq_zero_iff]
/-- Inversion in `F₂` preserves reduced word length. -/
@[simp, grind =] theorem wordLen_inv (w : FreeGroup (Fin 2)) : wordLen w⁻¹ = wordLen w := by
  simp [wordLen_def, FreeGroup.invRev]
/-- The first generator `genU` has reduced word length `1`. -/
@[simp, grind =] theorem wordLen_genU : wordLen genU = 1 := by simp [wordLen_def, genU_def]
/-- The second generator `genV` has reduced word length `1`. -/
@[simp, grind =] theorem wordLen_genV : wordLen genV = 1 := by simp [wordLen_def, genV_def]
/-- Each standard generator `FreeGroup.of i` of `F₂` has reduced word length `1`. -/
@[simp, grind =] theorem wordLen_of (i : Fin 2) : wordLen (FreeGroup.of i) = 1 := by
  simp [wordLen_def]
/-- Integer powers of a generator `FreeGroup.of i` have word length `k.natAbs`. -/
@[simp, grind =] theorem wordLen_of_zpow (i : Fin 2) (k : ℤ) :
    wordLen (FreeGroup.of i ^ k) = k.natAbs := by
  rw [wordLen_def, FreeGroup.toWord_of_zpow, List.length_replicate]
/-- Subadditivity of reduced word length under multiplication in `F₂`. -/
theorem wordLen_mul_le (x y : FreeGroup (Fin 2)) : wordLen (x * y) ≤ wordLen x + wordLen y := by
  simpa [wordLen_def] using (FreeGroup.toWord_mul_sublist x y).length_le
/-- Bound on the reduced word length of a conjugate `a * x * a⁻¹`. -/
theorem wordLen_conj_le (a x : FreeGroup (Fin 2)) :
    wordLen (a * x * a⁻¹) ≤ wordLen x + 2 * wordLen a := by
  have := wordLen_mul_le (a * x) a⁻¹; have := wordLen_mul_le a x; rw [wordLen_inv] at *; omega
/-- An element `w ∈ F₂` is *cyclically reduced* if its unique reduced word has no cancellation
between its first and last letters (Appendix B Definition). -/
def IsCyclicallyReducedWord (w : FreeGroup (Fin 2)) : Prop :=
  FreeGroup.IsCyclicallyReduced (FreeGroup.toWord w)
/-- Definitional equivalence for `IsCyclicallyReducedWord`. -/
theorem isCyclicallyReducedWord_def (w : FreeGroup (Fin 2)) :
    IsCyclicallyReducedWord w ↔ FreeGroup.IsCyclicallyReduced (FreeGroup.toWord w) := by rfl
private def commUVWord : List (Fin 2 × Bool) := [(0, false), (1, false), (0, true), (1, true)]
/-- Explicit reduced word of the commutator `commUV = [u, v]`. -/
theorem toWord_commUV :
    FreeGroup.toWord commUV = [(0, false), (1, false), (0, true), (1, true)] := by
  rw [commUV_def, genU_def, genV_def]; decide
/-- The commutator `commUV = [u, v]` has reduced word length `4`. -/
@[simp, grind =] theorem wordLen_commUV : wordLen commUV = 4 := by
  rw [wordLen_def, toWord_commUV]; rfl
private lemma commUV_toWord : FreeGroup.toWord commUV = commUVWord := toWord_commUV
/-- The commutator `commUV = [u, v]` is cyclically reduced. -/
theorem isCyclicallyReducedWord_commUV : IsCyclicallyReducedWord commUV := by
  rw [isCyclicallyReducedWord_def, commUV_toWord]
  refine ⟨by simp [FreeGroup.IsReduced, commUVWord], fun a ha b hb _ ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all [commUVWord]
/-- `IsReducedProduct x y` holds when there is no cancellation between `x.toWord` and `y.toWord`. -/
def IsReducedProduct (x y : FreeGroup (Fin 2)) : Prop :=
  FreeGroup.toWord (x * y) = FreeGroup.toWord x ++ FreeGroup.toWord y
/-- Definitional equivalence for `IsReducedProduct`. -/
theorem isReducedProduct_def (x y : FreeGroup (Fin 2)) :
    IsReducedProduct x y ↔
      FreeGroup.toWord (x * y) = FreeGroup.toWord x ++ FreeGroup.toWord y := by rfl
/-- `IsReducedProduct x y` is equivalent to additivity of `wordLen`. -/
theorem isReducedProduct_iff_wordLen {x y : FreeGroup (Fin 2)} :
    IsReducedProduct x y ↔ wordLen (x * y) = wordLen x + wordLen y := by
  simp only [isReducedProduct_def, wordLen_def]
  exact ⟨fun h ↦ by rw [h, List.length_append],
    fun h ↦ (FreeGroup.toWord_mul_sublist x y).eq_of_length (by simpa using h)⟩
/-- Additivity of `wordLen` on a reduced product. -/
theorem IsReducedProduct.wordLen_mul {x y : FreeGroup (Fin 2)} (h : IsReducedProduct x y) :
    wordLen (x * y) = wordLen x + wordLen y := isReducedProduct_iff_wordLen.mp h
/-- Left multiplication by `1` forms a reduced product. -/
@[simp] theorem isReducedProduct_one_left (y : FreeGroup (Fin 2)) : IsReducedProduct 1 y := by
  simp [IsReducedProduct]
/-- Right multiplication by `1` forms a reduced product. -/
@[simp] theorem isReducedProduct_one_right (x : FreeGroup (Fin 2)) : IsReducedProduct x 1 := by
  simp [IsReducedProduct]
/-- Inversion reverses a reduced product. -/
theorem IsReducedProduct.inv {x y : FreeGroup (Fin 2)} (h : IsReducedProduct x y) :
    IsReducedProduct y⁻¹ x⁻¹ := by
  rw [isReducedProduct_iff_wordLen, ← mul_inv_rev, wordLen_inv, wordLen_inv, wordLen_inv,
    h.wordLen_mul, Nat.add_comm]
private lemma red_triple_wl {a b c : F2}
    (h : wordLen (a * b * c) = wordLen a + wordLen b + wordLen c) :
    IsReducedProduct a b ∧ IsReducedProduct (a * b) c ∧ IsReducedProduct b c := by
  have := wordLen_mul_le (a * b) c; have := wordLen_mul_le a b
  have h3 := wordLen_mul_le a (b * c); have := wordLen_mul_le b c
  rw [← mul_assoc] at h3; simp only [isReducedProduct_iff_wordLen]
  exact ⟨by omega, by omega, by omega⟩
private lemma tw_mk_left {l₁ l₂ : List (Fin 2 × Bool)} (hr : FreeGroup.IsReduced (l₁ ++ l₂)) :
    FreeGroup.toWord (FreeGroup.mk l₁) = l₁ := by
  rw [FreeGroup.toWord_mk, (hr.infix ⟨[], l₂, by simp⟩).reduce_eq]
private lemma tw_mk_right {l₁ l₂ : List (Fin 2 × Bool)} (hr : FreeGroup.IsReduced (l₁ ++ l₂)) :
    FreeGroup.toWord (FreeGroup.mk l₂) = l₂ := by
  rw [FreeGroup.toWord_mk, (hr.infix ⟨l₁, [], by simp⟩).reduce_eq]
/-- Any concatenation `l₁ ++ l₂` that is reduced defines a reduced product in `F₂`. -/
theorem isReducedProduct_of_isReduced_append {l₁ l₂ : List (Fin 2 × Bool)}
    (hr : FreeGroup.IsReduced (l₁ ++ l₂)) :
    IsReducedProduct (FreeGroup.mk l₁) (FreeGroup.mk l₂) := by
  rw [isReducedProduct_def, FreeGroup.mul_mk, FreeGroup.toWord_mk, hr.reduce_eq,
    tw_mk_left hr, tw_mk_right hr]
/-- Appending a reduced list `l₂` to `l₁ ++ [a]` preserves `FreeGroup.IsReduced` when `a` does not
cancel with the head of `l₂`. -/
theorem isReduced_append_of_head_ne {l₁ l₂ : List (Fin 2 × Bool)} {a : Fin 2 × Bool}
    (h1 : FreeGroup.IsReduced (l₁ ++ [a])) (h2 : FreeGroup.IsReduced l₂)
    (hne : ∀ b ∈ l₂.head?, ¬(a.1 = b.1 ∧ a.2 = !b.2)) :
    FreeGroup.IsReduced ((l₁ ++ [a]) ++ l₂) := by
  cases l₂ with
  | nil => simpa using h1
  | cons b tl =>
    have hab : FreeGroup.IsReduced ([a] ++ [b]) := by
      rw [FreeGroup.IsReduced, List.singleton_append, List.isChain_cons_cons]
      refine ⟨fun hfst ↦ ?_, List.isChain_singleton b⟩
      by_contra hsnd; exact hne b rfl ⟨hfst, by cases a.2 <;> cases b.2 <;> simp_all⟩
    simpa [List.append_assoc] using
      FreeGroup.IsReduced.append_overlap (L₁ := l₁ ++ [a]) (L₂ := [b]) (L₃ := tl)
        (by simpa [List.append_assoc] using FreeGroup.IsReduced.append_overlap h1 hab (by simp))
        h2 (by simp)
/-- Every nontrivial element `w ≠ 1` in `F₂` has a non-empty reduced word `l ++ [a]`. -/
theorem exists_toWord_eq_append_singleton {w : FreeGroup (Fin 2)} (hw : w ≠ 1) :
    ∃ (l : List (Fin 2 × Bool)) (a : Fin 2 × Bool), FreeGroup.toWord w = l ++ [a] := by
  obtain ⟨l, a, ha⟩ := (List.eq_nil_or_concat (FreeGroup.toWord w)).resolve_left
    fun h0 ↦ hw (FreeGroup.toWord_eq_nil_iff.mp h0)
  exact ⟨l, a, by simpa using ha⟩
/-- **Fundamental Cancellation Lemma**: any product `x * y` in `F₂` factors as `x = p * d`
(reduced) and `y = d⁻¹ * q` (reduced) with `x * y = p * q` reduced. -/
theorem exists_reduced_split (x y : FreeGroup (Fin 2)) :
    ∃ p d q : FreeGroup (Fin 2),
      x = p * d ∧ IsReducedProduct p d ∧ y = d⁻¹ * q ∧ IsReducedProduct d⁻¹ q ∧
      IsReducedProduct p q := by
  generalize hl : FreeGroup.toWord x = l
  induction l using List.reverseRecOn generalizing x y with
  | nil => obtain rfl : x = 1 := FreeGroup.toWord_eq_nil_iff.mp hl; exact ⟨1, 1, y, by simp⟩
  | append_singleton l₁ a ih =>
    have hred_x : FreeGroup.IsReduced (l₁ ++ [a]) := hl ▸ FreeGroup.isReduced_toWord
    have hred_x1 := isReducedProduct_of_isReduced_append hred_x
    have hx_eq : x = FreeGroup.mk l₁ * FreeGroup.mk [a] := by
      rw [← FreeGroup.toWord_inj, hl, hred_x1, tw_mk_left hred_x]; simp [FreeGroup.toWord_mk]
    by_cases hcancel : (FreeGroup.toWord y).head? = some (a.1, !a.2)
    · cases hy_list : FreeGroup.toWord y with
      | nil => simp [hy_list] at hcancel
      | cons b l₂ =>
        rw [hy_list, List.head?_cons, Option.some.injEq] at hcancel; subst hcancel
        have hred_y : FreeGroup.IsReduced ([(a.1, !a.2)] ++ l₂) := by
          simpa [hy_list] using FreeGroup.isReduced_toWord (x := y)
        have hla_inv : (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [(a.1, !a.2)] := by
          simp [FreeGroup.inv_mk, FreeGroup.invRev]
        have hred_y1 : IsReducedProduct (FreeGroup.mk [a])⁻¹ (FreeGroup.mk l₂) :=
          hla_inv ▸ isReducedProduct_of_isReduced_append hred_y
        have hy_eq : y = (FreeGroup.mk [a])⁻¹ * FreeGroup.mk l₂ := by
          rw [← FreeGroup.toWord_inj, hy_list, hred_y1, hla_inv, tw_mk_right hred_y]
          simp [FreeGroup.toWord_mk]
        obtain ⟨p, d₁, q, hxp, hr_pd1, hyq, hr_d1q, hr_pq⟩ :=
          ih (FreeGroup.mk l₁) (FreeGroup.mk l₂) (tw_mk_left hred_x)
        have hx_wl : wordLen (p * d₁ * FreeGroup.mk [a]) =
            wordLen p + wordLen d₁ + wordLen (FreeGroup.mk [a]) := by
          rw [← hxp, hred_x1.wordLen_mul, hxp, hr_pd1.wordLen_mul]
        have hy_wl : wordLen ((FreeGroup.mk [a])⁻¹ * d₁⁻¹ * q) =
            wordLen (FreeGroup.mk [a])⁻¹ + wordLen d₁⁻¹ + wordLen q := by
          rw [mul_assoc, ← hyq, hred_y1.wordLen_mul, hyq, hr_d1q.wordLen_mul, ← Nat.add_assoc]
        refine ⟨p, d₁ * FreeGroup.mk [a], q, by rw [hx_eq, hxp, mul_assoc], ?_,
          by rw [hy_eq, hyq, mul_inv_rev, mul_assoc],
          by rw [mul_inv_rev]; exact (red_triple_wl hy_wl).2.1, hr_pq⟩
        rw [isReducedProduct_iff_wordLen, ← mul_assoc, hx_wl,
          (red_triple_wl hx_wl).2.2.wordLen_mul, Nat.add_assoc]
    · exact ⟨x, 1, y, by simp, isReducedProduct_one_right x, by simp, by simp, by
        rw [← FreeGroup.mk_toWord (x := x), ← FreeGroup.mk_toWord (x := y), hl]
        exact isReducedProduct_of_isReduced_append
          (isReduced_append_of_head_ne hred_x FreeGroup.isReduced_toWord
            fun b hb hp ↦ hcancel ((Option.mem_def.mp hb).trans
              (congrArg some (Prod.ext hp.1.symm (by simp [hp.2])))))⟩
/-- If `a * b = c * d` are both reduced products and `wordLen a ≤ wordLen c`, then `c = a * e`
and `b = e * d` as reduced products. -/
theorem exists_reduced_prefix_of_wordLen_le {a b c d : FreeGroup (Fin 2)}
    (hab : IsReducedProduct a b) (hcd : IsReducedProduct c d)
    (heq : a * b = c * d) (hle : wordLen a ≤ wordLen c) :
    ∃ e : FreeGroup (Fin 2),
      c = a * e ∧ IsReducedProduct a e ∧ b = e * d ∧ IsReducedProduct e d := by
  have happend : FreeGroup.toWord a ++ FreeGroup.toWord b =
      FreeGroup.toWord c ++ FreeGroup.toWord d := by rw [← hab, heq, hcd]
  obtain ⟨l, hcl, hbl⟩ | ⟨l', ha', hb'⟩ := List.append_eq_append_iff.mp happend
  · have hae : IsReducedProduct a (FreeGroup.mk l) := FreeGroup.mk_toWord (x := a) ▸
      isReducedProduct_of_isReduced_append (hcl ▸ FreeGroup.isReduced_toWord)
    have hed : IsReducedProduct (FreeGroup.mk l) d := FreeGroup.mk_toWord (x := d) ▸
      isReducedProduct_of_isReduced_append (hbl ▸ FreeGroup.isReduced_toWord)
    have hlw := tw_mk_right (hcl ▸ FreeGroup.isReduced_toWord)
    exact ⟨FreeGroup.mk l, by rw [← FreeGroup.toWord_inj, hae, hlw, hcl], hae,
      by rw [← FreeGroup.toWord_inj, hed, hlw, hbl], hed⟩
  · have := congrArg List.length ha'; simp only [← wordLen_def, List.length_append] at this
    obtain rfl : l' = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [List.append_nil, List.nil_append] at ha' hb'
    exact ⟨1, by rw [FreeGroup.toWord_inj.mp ha'.symm, mul_one], isReducedProduct_one_right a,
      by rw [FreeGroup.toWord_inj.mp hb'.symm, one_mul], isReducedProduct_one_left d⟩
/-- Symmetric suffix factorization when `a * b = c * d` are reduced and `wordLen b ≤ wordLen d`. -/
theorem exists_reduced_suffix_of_wordLen_le {a b c d : FreeGroup (Fin 2)}
    (hab : IsReducedProduct a b) (hcd : IsReducedProduct c d)
    (heq : a * b = c * d) (hle : wordLen b ≤ wordLen d) :
    ∃ e : FreeGroup (Fin 2),
      d = e * b ∧ IsReducedProduct e b ∧ a = c * e ∧ IsReducedProduct c e := by
  obtain ⟨e', hd', hbd', ha', hce'⟩ := exists_reduced_prefix_of_wordLen_le hab.inv hcd.inv
    (by rw [← mul_inv_rev, ← mul_inv_rev, heq]) (by simpa using hle)
  exact ⟨e'⁻¹, by simpa [mul_inv_rev] using congrArg Inv.inv hd', by simpa using hbd'.inv,
    by simpa [mul_inv_rev] using congrArg Inv.inv ha', by simpa using hce'.inv⟩
private lemma eq_red_wl_left {a b c d : F2} (hab : IsReducedProduct a b)
    (hcd : IsReducedProduct c d) (heq : a * b = c * d) (hlen : wordLen a = wordLen c) :
    a = c ∧ b = d := by
  obtain ⟨ha, hb⟩ := List.append_inj
    (by rw [← hab, heq, hcd] :
      FreeGroup.toWord a ++ FreeGroup.toWord b = FreeGroup.toWord c ++ FreeGroup.toWord d) hlen
  exact ⟨FreeGroup.toWord_inj.mp ha, FreeGroup.toWord_inj.mp hb⟩
private lemma eq_red_wl_right {a b c d : F2} (hab : IsReducedProduct a b)
    (hcd : IsReducedProduct c d) (heq : a * b = c * d) (hlen : wordLen b = wordLen d) :
    a = c ∧ b = d := by
  have h1 := hab.wordLen_mul; have h2 := hcd.wordLen_mul; rw [heq] at h1
  exact eq_red_wl_left hab hcd heq (by omega)
private lemma red_commUV_left {c : F2} (hhead : (FreeGroup.toWord c).head? ≠ some (1, false)) :
    IsReducedProduct commUV c := by
  rw [← FreeGroup.mk_toWord (x := commUV), ← FreeGroup.mk_toWord (x := c), commUV_toWord]
  refine isReducedProduct_of_isReduced_append (isReduced_append_of_head_ne
    (l₁ := [(0, false), (1, false), (0, true)]) (a := (1, true)) (by simp [FreeGroup.IsReduced])
    FreeGroup.isReduced_toWord fun b hb hp ↦ hhead ?_)
  rw [Option.mem_def.mp hb]
  exact congrArg some (Prod.ext hp.1.symm (by cases hb2 : b.2 <;> simp [hb2] at hp ⊢))
private lemma red_commUV_right {c : F2} (hlast : (FreeGroup.toWord c).getLast? ≠ some (0, true)) :
    IsReducedProduct c commUV := by
  by_cases hc1 : c = 1; · subst hc1; exact isReducedProduct_one_left commUV
  obtain ⟨l', a, ha⟩ := exists_toWord_eq_append_singleton hc1
  rw [← FreeGroup.mk_toWord (x := commUV), ← FreeGroup.mk_toWord (x := c), ha, commUV_toWord]
  refine isReducedProduct_of_isReduced_append (isReduced_append_of_head_ne
    (ha ▸ FreeGroup.isReduced_toWord) (commUV_toWord ▸ FreeGroup.isReduced_toWord)
    fun b hb hp ↦ hlast ?_)
  rw [commUVWord, List.head?_cons, Option.mem_some_iff] at hb; subst hb
  rw [ha, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
  exact congrArg some (Prod.ext hp.1 (by cases ha2 : a.2 <;> simp [ha2] at hp ⊢))
private lemma comm_commUV_nc {c : F2} (hc : Commute c commUV)
    (hhead : (FreeGroup.toWord c).head? ≠ some (1, false))
    (hlast : (FreeGroup.toWord c).getLast? ≠ some (0, true))
    (ih : ∀ c' : F2, wordLen c' < wordLen c → Commute c' commUV → c' ∈ Subgroup.zpowers commUV) :
    c ∈ Subgroup.zpowers commUV := by
  have hweq : commUVWord ++ FreeGroup.toWord c = FreeGroup.toWord c ++ commUVWord := by
    rw [← commUV_toWord, ← red_commUV_left hhead, ← red_commUV_right hlast, hc.eq]
  obtain ⟨l, hl, _⟩ | ⟨l, hl1, hl2⟩ := List.append_eq_append_iff.mp hweq
  · have hred_l : FreeGroup.IsReduced (commUVWord ++ l) := hl ▸ FreeGroup.isReduced_toWord
    have hpr : IsReducedProduct commUV (FreeGroup.mk l) := by
      simpa [← commUV_toWord, FreeGroup.mk_toWord] using isReducedProduct_of_isReduced_append hred_l
    have hc_eq : c = commUV * FreeGroup.mk l := by
      rw [← FreeGroup.toWord_inj, hl, hpr, commUV_toWord, tw_mk_right hred_l]
    have hlen_l : wordLen (FreeGroup.mk l) < wordLen c := by
      rw [wordLen_def, tw_mk_right hred_l]
      have := congrArg List.length hl; simp [← wordLen_def, commUVWord] at this; omega
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (ih _ hlen_l (mul_left_cancel (a := commUV) (by
      calc commUV * (FreeGroup.mk l * commUV) = (commUV * FreeGroup.mk l) * commUV := by group
        _ = commUV * (commUV * FreeGroup.mk l) := by rw [← hc_eq, hc.eq])))
    exact Subgroup.mem_zpowers_iff.mpr ⟨m + 1, by rw [hc_eq, ← hm]; group⟩
  · cases l with
    | nil =>
      simp only [List.append_nil] at hl1
      exact Subgroup.mem_zpowers_iff.mpr
        ⟨1, by rw [zpow_one, ← FreeGroup.toWord_inj, commUV_toWord, hl1]⟩
    | cons d l' =>
      cases hw : FreeGroup.toWord c with
      | nil => exact Subgroup.mem_zpowers_iff.mpr ⟨0, by simp [FreeGroup.toWord_eq_nil_iff.mp hw]⟩
      | cons _ t1 =>
        rw [hw] at hl1 hl2; have hpair := And.intro hl1 hl2
        exfalso; clear hc hhead hlast ih hweq hl1 hl2 hw c
        rcases t1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;>
          simp only [commUVWord, List.cons_append, List.nil_append, List.cons.injEq] at hpair <;>
          (rcases hpair with ⟨h1, rfl, _⟩; simp at h1)
private lemma not_comm_head_neg_v {c : F2}
    (hhead : (FreeGroup.toWord c).head? = some (1, false))
    (hlast : (FreeGroup.toWord c).getLast? ≠ some (0, true)) : ¬ Commute c commUV := fun hc ↦ by
  cases hw : FreeGroup.toWord c with
  | nil => simp [hw] at hhead
  | cons x tl =>
    rw [hw, List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have hred_tl : FreeGroup.IsReduced tl :=
      (hw ▸ FreeGroup.isReduced_toWord).infix ⟨[(1, false)], [], by simp⟩
    have htl_len : wordLen (FreeGroup.mk tl) + 1 = wordLen c := by
      simp [wordLen_def, hw, FreeGroup.toWord_mk, hred_tl.reduce_eq]
    have hle_lhs : wordLen (commUV * c) ≤ wordLen c + 2 := by
      rw [show commUV * c = (genU⁻¹ * genV⁻¹ * genU) * FreeGroup.mk tl by
        rw [commUV_def, show c = genV⁻¹ * FreeGroup.mk tl by
          rw [← FreeGroup.mk_toWord (x := c), hw,
            show (1, false) :: tl = [(1, false)] ++ tl from rfl, ← FreeGroup.mul_mk,
            show FreeGroup.mk [(1, false)] = genV⁻¹ by rw [genV_def]; rfl]]; group]
      have := wordLen_mul_le (genU⁻¹ * genV⁻¹ * genU) (FreeGroup.mk tl)
      have := wordLen_mul_le (genU⁻¹ * genV⁻¹) genU; have := wordLen_mul_le genU⁻¹ genV⁻¹
      simp only [wordLen_inv, wordLen_genU, wordLen_genV] at *; omega
    have heq_rhs : wordLen (c * commUV) = wordLen c + 4 := by
      rw [(red_commUV_right hlast).wordLen_mul, wordLen_commUV]
    rw [← hc.eq] at hle_lhs; omega
private lemma not_comm_last_pos_u {c : F2}
    (hhead : (FreeGroup.toWord c).head? ≠ some (1, false))
    (hlast : (FreeGroup.toWord c).getLast? = some (0, true)) : ¬ Commute c commUV := fun hc ↦ by
  obtain ⟨lw, a, ha⟩ := exists_toWord_eq_append_singleton (w := c) fun h0 ↦ by
    rw [h0] at hlast; simp at hlast
  rw [ha, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
    Option.some.injEq] at hlast; subst hlast
  have hred_lw : FreeGroup.IsReduced lw :=
    (ha ▸ FreeGroup.isReduced_toWord).infix ⟨[], [(0, true)], by simp⟩
  have hlw_len : wordLen (FreeGroup.mk lw) + 1 = wordLen c := by
    simp [wordLen_def, ha, FreeGroup.toWord_mk, hred_lw.reduce_eq]
  have hle_rhs : wordLen (c * commUV) ≤ wordLen c + 2 := by
    rw [show c * commUV = FreeGroup.mk lw * (genV⁻¹ * genU * genV) by
      rw [commUV_def, show c = FreeGroup.mk lw * genU by
        rw [← FreeGroup.mk_toWord (x := c), ha, ← FreeGroup.mul_mk,
          show FreeGroup.mk [(0, true)] = genU by rw [genU_def]; rfl]]; group]
    have := wordLen_mul_le (FreeGroup.mk lw) (genV⁻¹ * genU * genV)
    have := wordLen_mul_le (genV⁻¹ * genU) genV; have := wordLen_mul_le genV⁻¹ genU
    simp only [wordLen_inv, wordLen_genU, wordLen_genV] at *; omega
  have heq_lhs : wordLen (commUV * c) = 4 + wordLen c := by
    rw [(red_commUV_left hhead).wordLen_mul, wordLen_commUV]
  rw [hc.eq] at hle_rhs; omega
/-- The centralizer of `[u, v]` in `F₂` is the infinite cyclic subgroup `⟨[u, v]⟩`
(Appendix B Remark (4)). -/
theorem commute_commUV_iff_mem_zpowers (c : FreeGroup (Fin 2)) :
    Commute c commUV ↔ c ∈ Subgroup.zpowers commUV := by
  refine ⟨fun hc ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ Commute.zpow_left rfl m⟩
  induction hn : wordLen c using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hhead : (FreeGroup.toWord c).head? = some (1, false)
    · by_cases hlast : (FreeGroup.toWord c).getLast? = some (0, true)
      · have hinv_h : (FreeGroup.toWord c⁻¹).getLast? = some (1, true) := by
          cases hw : FreeGroup.toWord c with
          | nil => simp [hw] at hhead
          | cons _ _ =>
            rw [hw, List.head?_cons, Option.some.injEq] at hhead; subst hhead
            rw [FreeGroup.toWord_inv, hw]; simp [FreeGroup.invRev]
        have hinv_l : (FreeGroup.toWord c⁻¹).head? = some (0, false) := by
          obtain ⟨l', a, ha⟩ := exists_toWord_eq_append_singleton (w := c) fun h0 ↦ by
            rw [h0] at hlast; simp at hlast
          rw [ha, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
            Option.some.injEq] at hlast; subst hlast
          rw [FreeGroup.toWord_inv, ha, FreeGroup.invRev_append]; rfl
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (comm_commUV_nc hc.inv_left
          (by rw [hinv_l]; decide) (by rw [hinv_h]; decide)
          (fun c' hlt hc' ↦ ih _ (by rw [wordLen_inv, hn] at hlt; exact hlt) c' hc' rfl))
        exact Subgroup.mem_zpowers_iff.mpr ⟨-m, by rw [zpow_neg, hm, inv_inv]⟩
      · exact absurd hc (not_comm_head_neg_v hhead hlast)
    · by_cases hlast : (FreeGroup.toWord c).getLast? = some (0, true)
      · exact absurd hc (not_comm_last_pos_u hhead hlast)
      · exact comm_commUV_nc hc hhead hlast fun c' hlt hc' ↦ ih _ (hn ▸ hlt) c' hc' rfl

end ReducedWords

/-! ### 2. Endomorphism Size `|x|`, Admissibility, and Double Coset Action -/

section EndomorphismSizeAndDoubleCosets

/-- The size `|f| = l(f(u)) + l(f(v))` of an endomorphism `f : F₂ →* F₂`
(Appendix B Definition). -/
def endSize (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : ℕ := wordLen (f genU) + wordLen (f genV)
/-- Definitional unfolding of `endSize`. -/
theorem endSize_def (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    endSize f = wordLen (f genU) + wordLen (f genV) := by rfl
/-- An endomorphism `f : F₂ →* F₂` is *admissible* if it is direct (`det(ab(f)) > 0`) and either
surjective or preserves `[u, v]` up to conjugacy (`(Cw)`) (Appendix B *Définitions*). -/
def IsAdmissibleEnd (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : Prop :=
  IsDirectEnd f ∧ (Function.Surjective f ∨ PreservesCommConj f)
/-- Definitional equivalence for `IsAdmissibleEnd`. -/
theorem isAdmissibleEnd_def (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    IsAdmissibleEnd f ↔ IsDirectEnd f ∧ (Function.Surjective f ∨ PreservesCommConj f) := by rfl
/-- Left-right double-coset action `(k, h) · f = k ∘ f ∘ h` of `Aut(F₂) × Aut(F₂)` on `End(F₂)`
(Appendix B Definition). -/
def doubleCosetAction (k h : MulAut (FreeGroup (Fin 2)))
    (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  k.toMonoidHom.comp (f.comp h.toMonoidHom)
/-- Definitional unfolding of `doubleCosetAction`. -/
theorem doubleCosetAction_def (k h : MulAut (FreeGroup (Fin 2)))
    (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    doubleCosetAction k h f = k.toMonoidHom.comp (f.comp h.toMonoidHom) := by rfl
/-- Pointwise evaluation of `doubleCosetAction k h f`. -/
@[simp, grind =] theorem doubleCosetAction_apply (k h : MulAut (FreeGroup (Fin 2)))
    (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) (x : FreeGroup (Fin 2)) :
    doubleCosetAction k h f x = k (f (h x)) := by rfl
/-- An endomorphism `f : F₂ →* F₂` is *minimal* if `|f|` is minimal in its double coset
`nielsenSubgroupH f nielsenSubgroupH` (Appendix B Definition). -/
def IsMinimalInDoubleCoset (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : Prop :=
  ∀ k ∈ nielsenSubgroupH, ∀ h ∈ nielsenSubgroupH,
    endSize f ≤ endSize (k.toMonoidHom.comp (f.comp h.toMonoidHom))
/-- Definitional equivalence for `IsMinimalInDoubleCoset`. -/
theorem isMinimalInDoubleCoset_def (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    IsMinimalInDoubleCoset f ↔ ∀ k ∈ nielsenSubgroupH, ∀ h ∈ nielsenSubgroupH,
      endSize f ≤ endSize (k.toMonoidHom.comp (f.comp h.toMonoidHom)) := by rfl
private lemma dca_comp (k' h' k h : AutF2) (f : EndF2) :
    k'.toMonoidHom.comp ((k.toMonoidHom.comp (f.comp h.toMonoidHom)).comp h'.toMonoidHom) =
      (k' * k).toMonoidHom.comp (f.comp (h * h').toMonoidHom) := MonoidHom.ext fun _ ↦ rfl
/-- Double-coset minimality transfers to any representative in the same `nielsenSubgroupH`
double coset having the same `endSize`. -/
theorem isMinimalInDoubleCoset_of_eq_endSize {f g : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (hf : IsMinimalInDoubleCoset f) {k h : MulAut (FreeGroup (Fin 2))}
    (hk : k ∈ nielsenSubgroupH) (hh : h ∈ nielsenSubgroupH)
    (hg : g = k.toMonoidHom.comp (f.comp h.toMonoidHom))
    (hsize : endSize g = endSize f) : IsMinimalInDoubleCoset g := by
  intro k' hk' h' hh'; rw [hsize, hg, dca_comp]
  exact hf (k' * k) (nielsenSubgroupH.mul_mem hk' hk) (h * h') (nielsenSubgroupH.mul_mem hh hh')
/-- Every double coset `nielsenSubgroupH f₀ nielsenSubgroupH` contains an element minimizing
`endSize`. -/
theorem exists_minimalInDoubleCoset (f₀ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    ∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      IsMinimalInDoubleCoset (k.toMonoidHom.comp (f₀.comp h.toMonoidHom)) := by
  obtain ⟨m, ⟨k, hk, h, hh, hm⟩, hmin⟩ := wellFounded_lt.has_min
    { n | ∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      endSize (k.toMonoidHom.comp (f₀.comp h.toMonoidHom)) = n }
    ⟨endSize f₀, 1, nielsenSubgroupH.one_mem, 1, nielsenSubgroupH.one_mem, rfl⟩
  refine ⟨k, hk, h, hh, fun k' hk' h' hh' ↦ ?_⟩
  rw [hm, dca_comp]; by_contra hlt; push Not at hlt
  exact hmin _ ⟨k' * k, nielsenSubgroupH.mul_mem hk' hk, h * h',
    nielsenSubgroupH.mul_mem hh hh', rfl⟩ hlt
private lemma isDirectEnd_doubleCoset {f : EndF2} {k h : AutF2}
    (hk : k ∈ nielsenSubgroupH) (hh : h ∈ nielsenSubgroupH) :
    IsDirectEnd (k.toMonoidHom.comp (f.comp h.toMonoidHom)) ↔ IsDirectEnd f := by
  rw [isDirectEnd_def, isDirectEnd_def, endAbelianMat_comp, endAbelianMat_comp,
    Matrix.det_mul, Matrix.det_mul, ← coe_autAbelianHom, ← coe_autAbelianHom,
    (mem_autPlusF2_iff k).mp (nielsenSubgroupH_le_autPlusF2 hk),
    (mem_autPlusF2_iff h).mp (nielsenSubgroupH_le_autPlusF2 hh), one_mul, mul_one]
/-- Surjectivity of an endomorphism of `F₂` is invariant under pre- and post-composition with
automorphisms. -/
theorem surjective_doubleCoset {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (k h : MulAut (FreeGroup (Fin 2))) :
    Function.Surjective (k.toMonoidHom.comp (f.comp h.toMonoidHom)) ↔ Function.Surjective f :=
  ⟨fun hs y ↦ let ⟨x, hx⟩ := hs (k y); ⟨h x, k.injective hx⟩,
   fun hs y ↦ let ⟨x, hx⟩ := hs (k.symm y); ⟨h.symm x, by simp [hx]⟩⟩
private lemma comm_genUV_eq (g : EndF2) :
    (g genU)⁻¹ * (g genV)⁻¹ * g genU * g genV = g commUV := by
  rw [commUV_def, map_mul, map_mul, map_mul, map_inv, map_inv]
/-- Condition `(Cw)` is invariant under the double-coset action of `nielsenSubgroupH`. -/
theorem preservesCommConj_doubleCoset {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    {k h : MulAut (FreeGroup (Fin 2))} (hk : k ∈ nielsenSubgroupH) (hh : h ∈ nielsenSubgroupH) :
    PreservesCommConj (k.toMonoidHom.comp (f.comp h.toMonoidHom)) ↔ PreservesCommConj f := by
  have hfwd : ∀ (f' : EndF2) (k' h' : AutF2), k' ∈ nielsenSubgroupH → h' ∈ nielsenSubgroupH →
      PreservesCommConj f' → PreservesCommConj (k'.toMonoidHom.comp (f'.comp h'.toMonoidHom)) := by
    intro f' k' h' hk' hh' hcw'
    rw [preservesCommConj_def] at hcw'; obtain ⟨w, hw⟩ := hcw'
    obtain ⟨wh, hwh⟩ := preservesCommConj_of_mem_nielsenSubgroupH hh'
    obtain ⟨wk, hwk⟩ := preservesCommConj_of_mem_nielsenSubgroupH hk'
    rw [comm_genUV_eq] at hw hwh hwk; rw [preservesCommConj_def, comm_genUV_eq]
    refine ⟨wk * k' w * k' (f' wh), ?_⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hwh, map_mul, map_inv, hw, hwk]
    group
  refine ⟨fun hcw ↦ ?_, hfwd f k h hk hh⟩
  rw [show f = k⁻¹.toMonoidHom.comp
    ((k.toMonoidHom.comp (f.comp h.toMonoidHom)).comp h⁻¹.toMonoidHom)
    from MonoidHom.ext fun _ ↦ by simp]
  exact hfwd _ k⁻¹ h⁻¹ (nielsenSubgroupH.inv_mem hk) (nielsenSubgroupH.inv_mem hh) hcw
/-- Admissibility is invariant under the double-coset action of `nielsenSubgroupH`. -/
theorem isAdmissibleEnd_doubleCoset {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    {k h : MulAut (FreeGroup (Fin 2))} (hk : k ∈ nielsenSubgroupH) (hh : h ∈ nielsenSubgroupH) :
    IsAdmissibleEnd (k.toMonoidHom.comp (f.comp h.toMonoidHom)) ↔ IsAdmissibleEnd f := by
  rw [isAdmissibleEnd_def, isAdmissibleEnd_def, isDirectEnd_doubleCoset hk hh,
    surjective_doubleCoset k h, preservesCommConj_doubleCoset hk hh]
private abbrev M3 := Matrix (Fin 3) (Fin 3) ℤ
private def heisMat (a b c : ℤ) : M3 := !![1, a, c; 0, 1, b; 0, 0, 1]
private lemma heisMat_02 (a b c : ℤ) : heisMat a b c 0 2 = c := rfl
private lemma heisMat_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    heisMat a₁ b₁ c₁ * heisMat a₂ b₂ c₂ = heisMat (a₁ + a₂) (b₁ + b₂) (c₁ + c₂ + a₁ * b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [heisMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring
private lemma heisMat_mul_inv (a b c : ℤ) :
    heisMat a b c * heisMat (-a) (-b) (a * b - c) = 1 ∧
      heisMat (-a) (-b) (a * b - c) * heisMat a b c = 1 := by
  refine ⟨?_, ?_⟩ <;>
    (rw [heisMat_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [heisMat])
private def heisGen (a b : ℤ) : GL (Fin 3) ℤ :=
  ⟨heisMat a b 0, heisMat (-a) (-b) (a * b),
    by simpa using (heisMat_mul_inv a b 0).1, by simpa using (heisMat_mul_inv a b 0).2⟩
private def heisHom : F2 →* GL (Fin 3) ℤ :=
  FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then heisGen 1 0 else heisGen 0 1
private noncomputable def abCoord (w : F2) (i : Fin 2) : ℤ :=
  abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of w)) i
private lemma heisHom_eq_heisMat (w : F2) :
    ∃ c : ℤ, (heisHom w : M3) = heisMat (abCoord w 0) (abCoord w 1) c := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, by ext i j; fin_cases i <;> fin_cases j <;> simp [heisHom, heisMat, abCoord]⟩
  | of i => fin_cases i <;> exact ⟨0, by simp [heisHom, heisGen, abCoord]⟩
  | inv_of i _ =>
    fin_cases i <;> exact ⟨0, by
      ext r s; fin_cases r <;> fin_cases s <;> simp [heisHom, heisGen, heisMat, abCoord]⟩
  | mul x y hx hy =>
    obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
    refine ⟨cx + cy + abCoord x 0 * abCoord y 1, ?_⟩
    rw [map_mul, Units.val_mul, hcx, hcy, heisMat_mul]; simp [abCoord, ofMul_mul]
private lemma heisHom_inv_eq_heisMat {w : F2} {c : ℤ}
    (hw : (heisHom w : M3) = heisMat (abCoord w 0) (abCoord w 1) c) :
    (heisHom w⁻¹ : M3) =
      heisMat (-abCoord w 0) (-abCoord w 1) (abCoord w 0 * abCoord w 1 - c) := by
  have h1 : (heisHom w : M3) * (heisHom w⁻¹ : M3) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  rw [hw] at h1
  rw [← Matrix.one_mul (heisHom w⁻¹ : M3), ← (heisMat_mul_inv _ _ _).2,
    Matrix.mul_assoc, h1, Matrix.mul_one]
/-- Any endomorphism `f : F₂ →* F₂` preserving `[u, v]` up to conjugacy (`(Cw)`) has
`det(ab(f)) = 1` and is therefore direct (`IsDirectEnd f`) (Appendix B). -/
theorem det_endAbelianMat_eq_one_of_preservesCommConj
    {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)} (hf : PreservesCommConj f) :
    (endAbelianMat f).det = 1 := by
  obtain ⟨w, hw⟩ := (preservesCommConj_def f).mp hf
  obtain ⟨cw, hcw⟩ := heisHom_eq_heisMat w
  obtain ⟨cu, hcu⟩ := heisHom_eq_heisMat (f genU)
  obtain ⟨cv, hcv⟩ := heisHom_eq_heisMat (f genV)
  have hcomm : (heisHom commUV : M3) = heisMat 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [commUV_def, genU_def, genV_def, heisHom, heisGen, heisMat, Matrix.mul_apply,
        Fin.sum_univ_three]
  have h02 := congrArg (fun x : F2 ↦ (heisHom x : M3) 0 2) hw
  simp only [map_mul, Units.val_mul, heisHom_inv_eq_heisMat hcw,
    heisHom_inv_eq_heisMat hcu, heisHom_inv_eq_heisMat hcv, hcomm, hcw, hcu, hcv,
    heisMat_mul, heisMat_02] at h02
  have hdet_coord :
      abCoord (f genU) 0 * abCoord (f genV) 1 - abCoord (f genV) 0 * abCoord (f genU) 1 = 1 := by
    calc abCoord (f genU) 0 * abCoord (f genV) 1 - abCoord (f genV) 0 * abCoord (f genU) 1
        = abCoord (f genU) 0 * abCoord (f genU) 1 - cu +
            (abCoord (f genV) 0 * abCoord (f genV) 1 - cv) +
            -abCoord (f genU) 0 * -abCoord (f genV) 1 + cu +
            (-abCoord (f genU) 0 + -abCoord (f genV) 0) * abCoord (f genU) 1 + cv +
            (-abCoord (f genU) 0 + -abCoord (f genV) 0 + abCoord (f genU) 0) *
              abCoord (f genV) 1 := by ring
      _ = abCoord w 0 * abCoord w 1 - cw + 1 + -abCoord w 0 * 0 + cw +
            (-abCoord w 0 + 0) * abCoord w 1 := h02
      _ = 1 := by ring
  rw [Matrix.det_fin_two]
  simpa only [endAbelianMat_def, Matrix.of_apply, ← genU_def, ← genV_def, abCoord] using hdet_coord
/-- Every endomorphism of `F₂` preserving `[u, v]` up to conjugacy (`(Cw)`) is direct. -/
theorem isDirectEnd_of_preservesCommConj {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (hf : PreservesCommConj f) : IsDirectEnd f := by
  rw [isDirectEnd_def, det_endAbelianMat_eq_one_of_preservesCommConj hf]; exact zero_lt_one

end EndomorphismSizeAndDoubleCosets

/-! ### 3. Substitution Decomposition -/

section SubstitutionDecomposition

/-- Signed generator `t_i^ε` (`i ∈ {0, 1}`, `ε ∈ {+1, -1}` encoded by `b : Bool`). -/
def signedGen (i : Fin 2) (b : Bool) : FreeGroup (Fin 2) :=
  if b then FreeGroup.of i else (FreeGroup.of i)⁻¹
/-- Definitional unfolding of `signedGen`. -/
theorem signedGen_def (i : Fin 2) (b : Bool) :
    signedGen i b = if b then FreeGroup.of i else (FreeGroup.of i)⁻¹ := by rfl
/-- Every signed generator has reduced word length `1`. -/
@[simp, grind =] theorem wordLen_signedGen (i : Fin 2) (b : Bool) :
    wordLen (signedGen i b) = 1 := by cases b <;> simp [signedGen]
/-- Explicit reduced word of `signedGen i b`. -/
@[simp, grind =] theorem toWord_signedGen (i : Fin 2) (b : Bool) :
    FreeGroup.toWord (signedGen i b) = [(i, b)] := by cases b <;> simp [signedGen, FreeGroup.invRev]
/-- Inverting a signed generator flips its `Bool` sign. -/
@[simp] theorem signedGen_inv (i : Fin 2) (b : Bool) : (signedGen i b)⁻¹ = signedGen i (!b) := by
  cases b <;> simp [signedGen]
/-- `signedGen 0 true` is `genU`. -/
@[simp] theorem signedGen_zero_true : signedGen 0 true = genU := by simp [signedGen, genU_def]
/-- `signedGen 0 false` is `genU⁻¹`. -/
@[simp] theorem signedGen_zero_false : signedGen 0 false = genU⁻¹ := by simp [signedGen, genU_def]
/-- `signedGen 1 true` is `genV`. -/
@[simp] theorem signedGen_one_true : signedGen 1 true = genV := by simp [signedGen, genV_def]
/-- `signedGen 1 false` is `genV⁻¹`. -/
@[simp] theorem signedGen_one_false : signedGen 1 false = genV⁻¹ := by simp [signedGen, genV_def]
/-- Predicate that a non-empty letter sequence `(idx, sgn)` has no adjacent cancellations
(Appendix B Definition). -/
def IsReducedWordSeq {n : ℕ} (idx : Fin (n + 1) → Fin 2) (sgn : Fin (n + 1) → Bool) : Prop :=
  ∀ k : Fin n, ¬(idx k.castSucc = idx k.succ ∧ sgn k.castSucc = !sgn k.succ)
/-- Definitional equivalence for `IsReducedWordSeq`. -/
theorem isReducedWordSeq_def {n : ℕ} (idx : Fin (n + 1) → Fin 2) (sgn : Fin (n + 1) → Bool) :
    IsReducedWordSeq idx sgn ↔
      ∀ k : Fin n, ¬(idx k.castSucc = idx k.succ ∧ sgn k.castSucc = !sgn k.succ) := by rfl
/-- Element of `F₂` represented by a non-empty word sequence `(idx, sgn)`. -/
def wordOfSeq {n : ℕ} (idx : Fin (n + 1) → Fin 2) (sgn : Fin (n + 1) → Bool) : FreeGroup (Fin 2) :=
  (List.ofFn fun k : Fin (n + 1) ↦ signedGen (idx k) (sgn k)).prod
/-- Definitional unfolding of `wordOfSeq`. -/
theorem wordOfSeq_def {n : ℕ} (idx : Fin (n + 1) → Fin 2) (sgn : Fin (n + 1) → Bool) :
    wordOfSeq idx sgn = (List.ofFn fun k : Fin (n + 1) ↦ signedGen (idx k) (sgn k)).prod := by rfl
/-- Single-letter evaluation of `wordOfSeq`. -/
theorem wordOfSeq_zero (idx : Fin 1 → Fin 2) (sgn : Fin 1 → Bool) :
    wordOfSeq idx sgn = signedGen (idx 0) (sgn 0) := by simp [wordOfSeq]
/-- Snoc recursion formula for `wordOfSeq` on `Fin (n + 2)`. -/
theorem wordOfSeq_succ {n : ℕ} (idx : Fin (n + 2) → Fin 2) (sgn : Fin (n + 2) → Bool) :
    wordOfSeq idx sgn =
      wordOfSeq (fun k : Fin (n + 1) ↦ idx k.castSucc) (fun k : Fin (n + 1) ↦ sgn k.castSucc) *
      signedGen (idx (Fin.last (n + 1))) (sgn (Fin.last (n + 1))) := by
  simp only [wordOfSeq, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton]
/-- Explicit reduced word of `wordOfSeq idx sgn` when `(idx, sgn)` is reduced. -/
theorem toWord_wordOfSeq {n : ℕ} {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (hred : IsReducedWordSeq idx sgn) :
    FreeGroup.toWord (wordOfSeq idx sgn) = List.ofFn fun k : Fin (n + 1) ↦ (idx k, sgn k) := by
  induction n with
  | zero => simp [wordOfSeq]
  | succ m ih =>
    have hprev := ih (idx := fun k ↦ idx k.castSucc) (sgn := fun k ↦ sgn k.castSucc)
      fun k ↦ hred k.castSucc
    have hprev_snoc :
        List.ofFn (fun k : Fin (m + 1) ↦ (idx k.castSucc, sgn k.castSucc)) =
          (List.ofFn fun j : Fin m ↦ (idx j.castSucc.castSucc, sgn j.castSucc.castSucc)) ++
            [(idx (Fin.last m).castSucc, sgn (Fin.last m).castSucc)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    have hfull : FreeGroup.IsReduced
        ((List.ofFn fun k : Fin (m + 1) ↦ (idx k.castSucc, sgn k.castSucc)) ++
          [(idx (Fin.last (m + 1)), sgn (Fin.last (m + 1)))]) := by
      rw [hprev_snoc]
      refine isReduced_append_of_head_ne (by
        rw [← hprev_snoc, ← hprev]; exact FreeGroup.isReduced_toWord)
        (by simp [FreeGroup.IsReduced]) fun b hb hc ↦ by
          simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb
          exact hred (Fin.last m) hc
    have hprod := isReducedProduct_of_isReduced_append hfull
    rw [← hprev, FreeGroup.mk_toWord, ← toWord_signedGen, FreeGroup.mk_toWord] at hprod
    rw [wordOfSeq_succ, hprod, hprev, toWord_signedGen]
    symm; rw [List.ofFn_succ', List.concat_eq_append]
/-- Reduced word length of `wordOfSeq idx sgn` for a reduced word sequence. -/
theorem wordLen_wordOfSeq {n : ℕ} {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (hred : IsReducedWordSeq idx sgn) : wordLen (wordOfSeq idx sgn) = n + 1 := by
  rw [wordLen_def, toWord_wordOfSeq hred, List.length_ofFn]
/-- Every element `w ∈ F₂` of length `n + 1` is represented by a reduced word sequence. -/
theorem exists_wordOfSeq_of_wordLen {n : ℕ} (w : FreeGroup (Fin 2)) (hlen : wordLen w = n + 1) :
    ∃ (idx : Fin (n + 1) → Fin 2) (sgn : Fin (n + 1) → Bool),
      IsReducedWordSeq idx sgn ∧ wordOfSeq idx sgn = w := by
  have hl_len : (FreeGroup.toWord w).length = n + 1 := hlen
  let idx : Fin (n + 1) → Fin 2 := fun k ↦ ((FreeGroup.toWord w)[k.1]'(by omega)).1
  let sgn : Fin (n + 1) → Bool := fun k ↦ ((FreeGroup.toWord w)[k.1]'(by omega)).2
  have hred_seq : IsReducedWordSeq idx sgn := fun k hc ↦ by
    have hr := List.isChain_iff_getElem.mp (FreeGroup.isReduced_toWord (x := w)) k.1 (by omega) hc.1
    cases h1 : (FreeGroup.toWord w)[k.1].2 <;>
      cases h2 : (FreeGroup.toWord w)[k.1 + 1].2 <;> simp_all [idx, sgn]
  refine ⟨idx, sgn, hred_seq, ?_⟩
  rw [← FreeGroup.toWord_inj, toWord_wordOfSeq hred_seq]
  exact List.ext_getElem (by rw [List.length_ofFn, hl_len]) fun i _ _ ↦ by
    simp only [List.getElem_ofFn, idx, sgn, Prod.mk.eta]
/-- Left boundary connector `D_{k-1}` (with `D_{-1} = 1`) in a substitution decomposition. -/
def leftD {n : ℕ} (D : Fin n → FreeGroup (Fin 2)) (k : Fin (n + 1)) : FreeGroup (Fin 2) :=
  if hk : 0 < k.1 then D ⟨k.1 - 1, by omega⟩ else 1
/-- Definitional unfolding of `leftD`. -/
theorem leftD_def {n : ℕ} (D : Fin n → FreeGroup (Fin 2)) (k : Fin (n + 1)) :
    leftD D k = if hk : 0 < k.1 then D ⟨k.1 - 1, by omega⟩ else 1 := by rfl
/-- Right boundary connector `D_k` (with `D_n = 1`) in a substitution decomposition. -/
def rightD {n : ℕ} (D : Fin n → FreeGroup (Fin 2)) (k : Fin (n + 1)) : FreeGroup (Fin 2) :=
  if hk : k.1 < n then D ⟨k.1, hk⟩ else 1
/-- Definitional unfolding of `rightD`. -/
theorem rightD_def {n : ℕ} (D : Fin n → FreeGroup (Fin 2)) (k : Fin (n + 1)) :
    rightD D k = if hk : k.1 < n then D ⟨k.1, hk⟩ else 1 := by rfl
/-- `leftD` at index `0` is `1`. -/
@[simp] theorem leftD_zero {n : ℕ} (D : Fin n → FreeGroup (Fin 2)) : leftD D 0 = 1 := by rfl
/-- `leftD` at `k.succ` is `D k`. -/
@[simp] theorem leftD_succ {n : ℕ} (D : Fin n → FreeGroup (Fin 2)) (k : Fin n) :
    leftD D k.succ = D k := by simp [leftD]
/-- `rightD` at `k.castSucc` is `D k`. -/
@[simp] theorem rightD_castSucc {n : ℕ} (D : Fin n → FreeGroup (Fin 2)) (k : Fin n) :
    rightD D k.castSucc = D k := by simp [rightD]
/-- `rightD` at `Fin.last n` is `1`. -/
@[simp] theorem rightD_last {n : ℕ} (D : Fin n → FreeGroup (Fin 2)) :
    rightD D (Fin.last n) = 1 := by simp [rightD]
private lemma leftD_lastCases_castSucc {m : ℕ} (dn : F2) (D : Fin m → F2) (k : Fin (m + 1)) :
    leftD (Fin.lastCases dn D) k.castSucc = leftD D k :=
  Fin.cases (by simp) (fun j ↦ by
    rw [Fin.castSucc_succ, leftD_succ, leftD_succ, Fin.lastCases_castSucc]) k
private lemma leftD_lastCases_last {m : ℕ} (dn : F2) (D : Fin m → F2) :
    leftD (Fin.lastCases dn D) (Fin.last (m + 1)) = dn := by
  rw [← Fin.succ_last, leftD_succ, Fin.lastCases_last]
/-- Left-to-right reduced substitution decomposition `(C, D)` of an endomorphism `f` along
a word sequence `(idx, sgn)` (Appendix B Definition). -/
structure SubstDecomp {n : ℕ} (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2))
    (idx : Fin (n + 1) → Fin 2) (sgn : Fin (n + 1) → Bool) where
  /-- Surviving middle word segments `C_0, …, C_n`. -/
  C : Fin (n + 1) → FreeGroup (Fin 2)
  /-- Cancelling boundary connectors `D_0, …, D_{n-1}`. -/
  D : Fin n → FreeGroup (Fin 2)
  /-- Factorization `f(t_{i_k}^{ε_k}) = D_{k-1}⁻¹ * C_k * D_k`. -/
  eq_spec : ∀ k : Fin (n + 1), f (signedGen (idx k) (sgn k)) = (leftD D k)⁻¹ * C k * rightD D k
  /-- Reducedness of `D_{k-1}⁻¹ * C_k * D_k` expressed via word-length additivity. -/
  red_spec : ∀ k : Fin (n + 1),
    wordLen (f (signedGen (idx k) (sgn k))) =
      wordLen (leftD D k) + wordLen (C k) + wordLen (rightD D k)
  /-- Adjacent survivors `C_k` and `C_{k+1}` have no cancellation between them. -/
  adj_red : ∀ k : Fin n, IsReducedProduct (C k.castSucc) (C k.succ)
/-- Every endomorphism `f` admits a left-to-right reduced substitution decomposition along any
word sequence `(idx, sgn)` (Appendix B). -/
theorem exists_substDecomp {n : ℕ} (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2))
    (idx : Fin (n + 1) → Fin 2) (sgn : Fin (n + 1) → Bool) : Nonempty (SubstDecomp f idx sgn) := by
  induction n with
  | zero =>
    exact ⟨{ C := fun _ ↦ f (signedGen (idx 0) (sgn 0)), D := Fin.elim0
             eq_spec := fun k ↦ by fin_cases k; simp [rightD]
             red_spec := fun k ↦ by fin_cases k; simp [rightD]
             adj_red := Fin.elim0 }⟩
  | succ m ih =>
    obtain ⟨sd⟩ := ih (fun k : Fin (m + 1) ↦ idx k.castSucc) (fun k : Fin (m + 1) ↦ sgn k.castSucc)
    obtain ⟨cn, dn, cn1, hcn_eq, hr_cndn, hlast_eq, hr_dn_cn1, hr_cn_cn1⟩ :=
      exists_reduced_split (sd.C (Fin.last m))
        (f (signedGen (idx (Fin.last (m + 1))) (sgn (Fin.last (m + 1)))))
    refine ⟨{
      C := Fin.lastCases cn1 (Fin.lastCases cn (fun k : Fin m ↦ sd.C k.castSucc))
      D := Fin.lastCases dn sd.D
      eq_spec := Fin.lastCases (by simp [leftD_lastCases_last, hlast_eq]) (Fin.lastCases
        (by have hm := sd.eq_spec (Fin.last m); simp only [rightD_last, mul_one] at hm
            simp [leftD_lastCases_castSucc, hm, hcn_eq, mul_assoc])
        (fun j : Fin m ↦ by simpa [leftD_lastCases_castSucc] using sd.eq_spec j.castSucc))
      red_spec := Fin.lastCases
        (by simp [leftD_lastCases_last, hlast_eq, hr_dn_cn1.wordLen_mul])
        (Fin.lastCases
          (by have hm := sd.red_spec (Fin.last m)
              simp only [rightD_last, wordLen_one, add_zero] at hm
              simp [leftD_lastCases_castSucc, hm, hcn_eq, hr_cndn.wordLen_mul]; omega)
          (fun j : Fin m ↦ by simpa [leftD_lastCases_castSucc] using sd.red_spec j.castSucc))
      adj_red := Fin.lastCases (by simpa [Fin.succ_last] using hr_cn_cn1) fun j : Fin m ↦ by
        by_cases hj : j.1 + 1 = m
        · have hadj := sd.adj_red j
          rw [show j.succ = Fin.last m from Fin.ext (by simp [hj]),
            isReducedProduct_iff_wordLen, hcn_eq, hr_cndn.wordLen_mul] at hadj
          simp only [Fin.lastCases_castSucc, show j.castSucc.succ = (Fin.last m).castSucc from
            Fin.ext (by simp [hj]), Fin.lastCases_last, isReducedProduct_iff_wordLen]
          have h1 := wordLen_mul_le (sd.C j.castSucc * cn) dn; rw [mul_assoc] at h1
          have h2 := wordLen_mul_le (sd.C j.castSucc) cn; omega
        · let j' : Fin m := ⟨j.1 + 1, by omega⟩
          have hj1 : j.castSucc.succ = j'.castSucc.castSucc := Fin.ext rfl
          have hj2 : j'.castSucc = j.succ := Fin.ext rfl
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, hj1, Fin.lastCases_castSucc,
            Fin.lastCases_castSucc, hj2]
          exact sd.adj_red j }⟩
/-- When every survivor `sd.C k` is nontrivial, the reduced word of `(List.ofFn sd.C).prod` is the
concatenation of the reduced words of the segments `sd.C k`. -/
theorem toWord_ofFn_C_prod {n : ℕ} {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (sd : SubstDecomp f idx sgn) (hne : ∀ k : Fin (n + 1), sd.C k ≠ 1) :
    FreeGroup.toWord (List.ofFn sd.C).prod = ((List.ofFn sd.C).map FreeGroup.toWord).flatten := by
  have aux : ∀ (L : List F2), (∀ x ∈ L, x ≠ 1) → L.IsChain IsReducedProduct →
      FreeGroup.toWord L.prod = (L.map FreeGroup.toWord).flatten := by
    intro L; induction L with
    | nil => simp
    | cons x tl ih =>
      cases tl with
      | nil => simp
      | cons y rest =>
        intro hneL hchain; rw [List.isChain_cons_cons] at hchain
        have hy_ne : FreeGroup.toWord y ≠ [] := by
          rw [ne_eq, FreeGroup.toWord_eq_nil_iff]; exact hneL y (by simp)
        have hrest := ih (fun z hz ↦ hneL z (List.mem_cons_of_mem x hz)) hchain.2
        have hrest_eq : FreeGroup.toWord (y :: rest).prod =
            FreeGroup.toWord y ++ (rest.map FreeGroup.toWord).flatten := by simpa using hrest
        have hpr := isReducedProduct_of_isReduced_append (l₁ := FreeGroup.toWord x)
          (l₂ := FreeGroup.toWord (y :: rest).prod) (by
            rw [hrest_eq, ← List.append_assoc]
            exact FreeGroup.IsReduced.append_overlap (hchain.1 ▸ FreeGroup.isReduced_toWord)
              (hrest_eq ▸ FreeGroup.isReduced_toWord) hy_ne)
        rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord] at hpr
        rw [List.prod_cons, List.map_cons, List.flatten_cons, ← hrest, hpr]
  refine aux _ (fun x hx ↦ let ⟨k, hk⟩ := List.mem_ofFn.mp hx; hk ▸ hne k) ?_
  rw [List.isChain_iff_getElem]; intro i hi
  simp only [List.length_ofFn] at hi; simp only [List.getElem_ofFn]; exact sd.adj_red ⟨i, by omega⟩
private lemma leftD_restrict_castSucc {m : ℕ} (D : Fin (m + 1) → F2) (q : Fin (m + 1)) :
    leftD (fun k : Fin m ↦ D k.castSucc) q = leftD D q.castSucc := by
  simp only [leftD, Fin.val_castSucc]; split_ifs <;> rfl
private lemma telescope_prod_eq : ∀ {n : ℕ} {f : EndF2}
      {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
      (C : Fin (n + 1) → F2) (D : Fin n → F2),
      (∀ k : Fin (n + 1), f (signedGen (idx k) (sgn k)) = (leftD D k)⁻¹ * C k * rightD D k) →
      f (wordOfSeq idx sgn) = (List.ofFn C).prod
  | 0, _, _, _, _, _, heq => by
    have h0 := heq 0; simp [leftD, rightD] at h0; simp [wordOfSeq_zero, h0]
  | m + 1, f, idx, sgn, C, D, heq => by
    let C' : Fin (m + 1) → F2 := Fin.lastCases (C (Fin.last m).castSucc * D (Fin.last m))
        (fun k : Fin m ↦ C k.castSucc.castSucc)
    have ih := telescope_prod_eq (f := f) (idx := fun k ↦ idx k.castSucc)
      (sgn := fun k ↦ sgn k.castSucc) C' (fun k ↦ D k.castSucc) (Fin.lastCases
        (by have hk := heq (Fin.last m).castSucc; rw [rightD_castSucc] at hk
            simp [C', leftD_restrict_castSucc, hk, mul_assoc])
        (fun j : Fin m ↦ by
          have hj := heq j.castSucc.castSucc; rw [rightD_castSucc] at hj
          simpa [C', leftD_restrict_castSucc] using hj))
    have hlast := heq (Fin.last (m + 1))
    have hleft_last : leftD D (Fin.last (m + 1)) = D (Fin.last m) := by
      rw [← Fin.succ_last, leftD_succ]
    rw [rightD_last, mul_one, hleft_last] at hlast
    rw [wordOfSeq_succ, map_mul, ih, hlast]; nth_rw 2 [List.ofFn_succ']
    simp only [C', List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Fin.lastCases_last, Fin.lastCases_castSucc]; group
/-- When every `C k ≠ 1`, `f (wordOfSeq idx sgn) = ∏ k, C k` with `wordLen = ∑ k, wordLen (C k)`
(Appendix B Lemma conclusion). -/
theorem substDecomp_prod_eq_of_ne_one {n : ℕ} {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (sd : SubstDecomp f idx sgn) (hne : ∀ k : Fin (n + 1), sd.C k ≠ 1) :
    f (wordOfSeq idx sgn) = (List.ofFn sd.C).prod ∧
      wordLen (f (wordOfSeq idx sgn)) = ∑ k : Fin (n + 1), wordLen (sd.C k) := by
  have hprod := telescope_prod_eq sd.C sd.D sd.eq_spec
  have hlen_flat (L : List F2) :
      (L.map FreeGroup.toWord).flatten.length = (L.map wordLen).sum := by
    induction L with | nil => rfl | cons _ _ ih => simp [wordLen_def, ih]
  have hsum_ofFn {m : ℕ} (g : Fin m → ℕ) : (List.ofFn g).sum = ∑ k : Fin m, g k := by
    induction m with
    | zero => simp
    | succ _ ih => rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]
  exact ⟨hprod, by rw [hprod, wordLen_def, toWord_ofFn_C_prod sd hne, hlen_flat, List.map_ofFn,
    Function.comp_def, hsum_ofFn]⟩
end SubstitutionDecomposition

/-! ### 4. Affirmation 1, Complement 1, Affirmation 2, and Appendix B Main Lemma -/
section AffirmationsAndMainLemma
private lemma inner_mem_H (w : F2) : MulAut.conj w ∈ nielsenSubgroupH :=
  Subgroup.mem_sup_left ⟨w, rfl⟩
private lemma sAut_mem_H : sAut ∈ nielsenSubgroupH :=
  Subgroup.mem_sup_right ⟨halfTwist 3, braid3ToAutF2_halfTwist⟩
/-- Quarter-turn automorphism `rotAut1 = φ_u * s ∈ H` sending `(u, v) ↦ (v, u⁻¹)`. -/
def rotAut1 : MulAut (FreeGroup (Fin 2)) := MulAut.conj genU * sAut
/-- Definitional unfolding of `rotAut1`. -/
theorem rotAut1_def : rotAut1 = MulAut.conj genU * sAut := by rfl
/-- Half-turn automorphism `rotAut2 = φ_{v u} * s² ∈ H` sending `(u, v) ↦ (u⁻¹, v⁻¹)`. -/
def rotAut2 : MulAut (FreeGroup (Fin 2)) := MulAut.conj (genV * genU) * sAut ^ 2
/-- Definitional unfolding of `rotAut2`. -/
theorem rotAut2_def : rotAut2 = MulAut.conj (genV * genU) * sAut ^ 2 := by rfl
/-- Inverse quarter-turn automorphism `rotAut3 = φ_v * s⁻¹ ∈ H` sending `(u, v) ↦ (v⁻¹, u)`. -/
def rotAut3 : MulAut (FreeGroup (Fin 2)) := MulAut.conj genV * sAut⁻¹
/-- Definitional unfolding of `rotAut3`. -/
theorem rotAut3_def : rotAut3 = MulAut.conj genV * sAut⁻¹ := by rfl
/-- `rotAut1` belongs to `nielsenSubgroupH`. -/
theorem rotAut1_mem_nielsenSubgroupH : rotAut1 ∈ nielsenSubgroupH :=
  nielsenSubgroupH.mul_mem (inner_mem_H _) sAut_mem_H
/-- `rotAut2` belongs to `nielsenSubgroupH`. -/
theorem rotAut2_mem_nielsenSubgroupH : rotAut2 ∈ nielsenSubgroupH :=
  nielsenSubgroupH.mul_mem (inner_mem_H _) (nielsenSubgroupH.pow_mem sAut_mem_H 2)
/-- `rotAut3` belongs to `nielsenSubgroupH`. -/
theorem rotAut3_mem_nielsenSubgroupH : rotAut3 ∈ nielsenSubgroupH :=
  nielsenSubgroupH.mul_mem (inner_mem_H _) (nielsenSubgroupH.inv_mem sAut_mem_H)
/-- Action of `rotAut1` on `genU`. -/
@[simp, grind =] theorem rotAut1_genU : rotAut1 genU = genV := by simp [rotAut1, sAut_genU]; group
/-- Action of `rotAut1` on `genV`. -/
@[simp, grind =] theorem rotAut1_genV : rotAut1 genV = genU⁻¹ := by simp [rotAut1, sAut_genV]
/-- Action of `rotAut2` on `genU`. -/
@[simp, grind =] theorem rotAut2_genU : rotAut2 genU = genU⁻¹ := by
  simp [rotAut2, sAut_sq_genU]; group
/-- Action of `rotAut2` on `genV`. -/
@[simp, grind =] theorem rotAut2_genV : rotAut2 genV = genV⁻¹ := by
  simp [rotAut2, sAut_sq_genV]; group
/-- Action of `rotAut3` on `genU`. -/
@[simp, grind =] theorem rotAut3_genU : rotAut3 genU = genV⁻¹ := by
  have hs : sAut⁻¹ genU = genV⁻¹ := sAut.injective (by simp [sAut_genV]); simp [rotAut3, hs]
/-- Action of `rotAut3` on `genV`. -/
@[simp, grind =] theorem rotAut3_genV : rotAut3 genV = genU := by
  have hs : sAut⁻¹ genV = genV⁻¹ * genU * genV :=
    sAut.injective (by simp [sAut_genU, sAut_genV]; group)
  simp [rotAut3, hs]; group
/-- **Affirmation 1** (Appendix B): for any adjacent pair `U = f(t_{i_{k-1}}^{ε_{k-1}})`,
`V = f(t_{i_k}^{ε_k})` with `i_{k-1} ≠ i_k`, there exists `h ∈ nielsenSubgroupH` with
`endSize (f ∘ h) = endSize f` sending `(u, v)` to `(U, V)` or `(V, U)`. -/
theorem affirmation_one (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2))
    {i₁ i₂ : Fin 2} (hne : i₁ ≠ i₂) (b₁ b₂ : Bool) :
    ∃ h ∈ nielsenSubgroupH, endSize (f.comp h.toMonoidHom) = endSize f ∧
      (((f.comp h.toMonoidHom) genU = f (signedGen i₁ b₁) ∧
          (f.comp h.toMonoidHom) genV = f (signedGen i₂ b₂)) ∨
        ((f.comp h.toMonoidHom) genU = f (signedGen i₂ b₂) ∧
          (f.comp h.toMonoidHom) genV = f (signedGen i₁ b₁))) := by
  have h1 : (1 : AutF2) ∈ nielsenSubgroupH := nielsenSubgroupH.one_mem
  have hr1 := rotAut1_mem_nielsenSubgroupH; have hr2 := rotAut2_mem_nielsenSubgroupH
  have hr3 := rotAut3_mem_nielsenSubgroupH
  match i₁, i₂, b₁, b₂ with
  | 0, 0, _, _ | 1, 1, _, _ => exact absurd rfl hne
  | 0, 1, true, true => exact ⟨1, h1, by simp [endSize_def], Or.inl ⟨by simp, by simp⟩⟩
  | 0, 1, false, false => exact ⟨rotAut2, hr2, by simp [endSize_def], Or.inl ⟨by simp, by simp⟩⟩
  | 0, 1, true, false =>
    exact ⟨rotAut3, hr3, by simp [endSize_def, Nat.add_comm], Or.inr ⟨by simp, by simp⟩⟩
  | 0, 1, false, true =>
    exact ⟨rotAut1, hr1, by simp [endSize_def, Nat.add_comm], Or.inr ⟨by simp, by simp⟩⟩
  | 1, 0, true, true => exact ⟨1, h1, by simp [endSize_def], Or.inr ⟨by simp, by simp⟩⟩
  | 1, 0, false, false => exact ⟨rotAut2, hr2, by simp [endSize_def], Or.inr ⟨by simp, by simp⟩⟩
  | 1, 0, false, true =>
    exact ⟨rotAut3, hr3, by simp [endSize_def, Nat.add_comm], Or.inl ⟨by simp, by simp⟩⟩
  | 1, 0, true, false =>
    exact ⟨rotAut1, hr1, by simp [endSize_def, Nat.add_comm], Or.inl ⟨by simp, by simp⟩⟩
private lemma alphaAut_mem_H : alphaAut ∈ nielsenSubgroupH :=
  Subgroup.mem_sup_right ⟨sigma (0 : Fin (3 - 1)), braid3ToAutF2_sigma_zero⟩
private lemma betaAut_mem_H : betaAut ∈ nielsenSubgroupH :=
  Subgroup.mem_sup_right ⟨sigma (1 : Fin (3 - 1)), braid3ToAutF2_sigma_one⟩
/-- **Complement 1, Case I** (Appendix B): when `x(u, v) = (U, V)`, the pairs `(U, U * V)`,
`(U, V * U)`, and `(V * U, V)` are realized in `nielsenSubgroupH x nielsenSubgroupH` by
`x ∘ α⁻¹`, `φ_U⁻¹ ∘ x ∘ α⁻¹`, and `x ∘ β`. -/
theorem complement_one_caseI {x : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    {U V : FreeGroup (Fin 2)} (hU : x genU = U) (hV : x genV = V) :
    (∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genU = U ∧
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genV = U * V) ∧
    (∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genU = U ∧
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genV = V * U) ∧
    (∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genU = V * U ∧
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genV = V) :=
  ⟨⟨1, nielsenSubgroupH.one_mem, alphaAut.symm, nielsenSubgroupH.inv_mem alphaAut_mem_H,
      by simp [hU], by simp [hU, hV]⟩,
    ⟨(MulAut.conj U)⁻¹, nielsenSubgroupH.inv_mem (inner_mem_H U),
      alphaAut.symm, nielsenSubgroupH.inv_mem alphaAut_mem_H, by simp [hU], by simp [hU, hV]⟩,
    ⟨1, nielsenSubgroupH.one_mem, betaAut, betaAut_mem_H, by simp [hU, hV], by simp [hV]⟩⟩
/-- **Complement 1, Case II** (Appendix B): when `x(u, v) = (V, U)`, the pairs `(U * V, U)`,
`(V * U, U)`, and `(V, V * U)` are realized in `nielsenSubgroupH x nielsenSubgroupH` by
`x ∘ β`, `φ_U⁻¹ ∘ x ∘ β`, and `x ∘ α⁻¹`. -/
theorem complement_one_caseII {x : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    {U V : FreeGroup (Fin 2)} (hU : x genU = V) (hV : x genV = U) :
    (∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genU = U * V ∧
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genV = U) ∧
    (∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genU = V * U ∧
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genV = U) ∧
    (∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genU = V ∧
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genV = V * U) :=
  ⟨⟨1, nielsenSubgroupH.one_mem, betaAut, betaAut_mem_H, by simp [hU, hV], by simp [hV]⟩,
    ⟨(MulAut.conj U)⁻¹, nielsenSubgroupH.inv_mem (inner_mem_H U), betaAut, betaAut_mem_H,
      by simp [hU, hV], by simp [hV]⟩,
    ⟨1, nielsenSubgroupH.one_mem, alphaAut.symm,
      nielsenSubgroupH.inv_mem alphaAut_mem_H, by simp [hU], by simp [hU, hV]⟩⟩
private lemma contra_of_min_pair {x : EndF2} (hmin_x : IsMinimalInDoubleCoset x)
    {U V U' V' : F2} (hcases : (x genU = U ∧ x genV = V) ∨ (x genU = V ∧ x genV = U))
    (h1 : x genU = U ∧ x genV = V → ∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genU = U' ∧
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genV = V')
    (h2 : x genU = V ∧ x genV = U → ∃ k ∈ nielsenSubgroupH, ∃ h ∈ nielsenSubgroupH,
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genU = V' ∧
      (k.toMonoidHom.comp (x.comp h.toMonoidHom)) genV = U')
    (hlt : wordLen U' + wordLen V' < wordLen U + wordLen V) : False := by
  rcases hcases with hI | hII
  · obtain ⟨k, hk, h, hh, hgU, hgV⟩ := h1 hI
    have hle := hmin_x k hk h hh; simp only [endSize_def, hI.1, hI.2, hgU, hgV] at hle; omega
  · obtain ⟨k, hk, h, hh, hgU, hgV⟩ := h2 hII
    have hle := hmin_x k hk h hh; simp only [endSize_def, hII.1, hII.2, hgU, hgV] at hle; omega
private lemma contra_of_conj_letter {f : EndF2} (hmin : IsMinimalInDoubleCoset f)
    {i₁ i₂ : Fin 2} (hne : i₁ ≠ i₂) (b₁ b₂ : Bool) {ka : AutF2} (hka : ka ∈ nielsenSubgroupH)
    (hU_le : wordLen (ka (f (signedGen i₁ b₁))) ≤ wordLen (f (signedGen i₁ b₁)))
    (hV_lt : wordLen (ka (f (signedGen i₂ b₂))) + 2 = wordLen (f (signedGen i₂ b₂))) : False := by
  have hmin_le := hmin ka hka 1 nielsenSubgroupH.one_mem
  simp only [endSize_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.one_apply] at hmin_le
  match i₁, i₂ with
  | 0, 0 | 1, 1 => exact absurd rfl hne
  | 0, 1 | 1, 0 =>
    cases b₁ <;> cases b₂ <;>
      simp only [signedGen_zero_true, signedGen_zero_false, signedGen_one_true, signedGen_one_false,
        map_inv, wordLen_inv] at hU_le hV_lt <;> omega
private lemma map_sg_ne_one {f : EndF2} (hadm : IsAdmissibleEnd f) (i : Fin 2) (b : Bool) :
    f (signedGen i b) ≠ 1 := by
  intro h1; have hof1 : f (FreeGroup.of i) = 1 := by cases b <;> simpa [signedGen] using h1
  have hdet0 : (endAbelianMat f).det = 0 := by
    rw [Matrix.det_fin_two]; fin_cases i <;> simp [endAbelianMat_def] at hof1 ⊢ <;> simp [hof1]
  have hpos := hadm.1; rw [isDirectEnd_def] at hpos; omega
private lemma eq_inv_eq_one {x : F2} (h : x = x⁻¹) : x = 1 := by
  have hred_inv : ∀ {n : ℕ} (l : List (Fin 2 × Bool)),
      l.length = n → FreeGroup.IsReduced l → FreeGroup.invRev l = l → l = [] := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l hlen hred hinv
      cases l with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil =>
          simp only [FreeGroup.invRev, List.map_singleton, List.reverse_singleton,
            List.cons.injEq] at hinv
          have hb := congrArg Prod.snd hinv.1; cases a.2 <;> simp_all
        | cons b rest =>
          obtain ⟨mid, c, hmc⟩ := (List.eq_nil_or_concat (b :: rest)).resolve_left (by simp)
          rw [List.concat_eq_append] at hmc; rw [hmc] at hinv hred hlen
          have hinv_eq : FreeGroup.invRev (a :: (mid ++ [c])) =
              (c.1, !c.2) :: (FreeGroup.invRev mid ++ [(a.1, !a.2)]) := by simp [FreeGroup.invRev]
          rw [hinv_eq, List.cons.injEq] at hinv
          have hmid_inv : FreeGroup.invRev mid = mid :=
            (List.append_inj hinv.2 (by simp [FreeGroup.invRev])).1
          have hmid_red : FreeGroup.IsReduced mid :=
            (by simpa [List.append_assoc] using hred :
              FreeGroup.IsReduced ([a] ++ mid ++ [c])).infix ⟨[a], [c], rfl⟩
          have hmid_nil := ih mid.length (by simp [← hlen]) mid rfl hmid_red hmid_inv
          subst hmid_nil; simp only [FreeGroup.invRev, List.nil_append] at hinv
          have hstep := List.isChain_cons_cons.mp hred
          have h1 := hstep.1 (congrArg Prod.fst hinv.1).symm
          have h2 := congrArg Prod.snd hinv.1; cases c.2 <;> simp_all
  exact FreeGroup.toWord_eq_nil_iff.mp (hred_inv (FreeGroup.toWord x) rfl
    FreeGroup.isReduced_toWord (by rw [← FreeGroup.toWord_inv, ← h]))
/-- Extreme survivor `C_0 ≠ 1` for an admissible minimal endomorphism (Appendix B). -/
theorem substDecomp_first_ne_one {n : ℕ} {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (hadm : IsAdmissibleEnd f) (hmin : IsMinimalInDoubleCoset f)
    {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (hred : IsReducedWordSeq idx sgn) (sd : SubstDecomp f idx sgn) : sd.C 0 ≠ 1 := by
  intro hC0; cases n with
  | zero =>
    have h0 := sd.eq_spec 0
    simp only [leftD_zero, rightD, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, inv_one,
      mul_one, hC0] at h0
    exact map_sg_ne_one hadm _ _ h0
  | succ m =>
    let D0 := sd.D 0; let D1 := rightD sd.D 1
    have heq0 : f (signedGen (idx 0) (sgn 0)) = D0 := by simpa [hC0, rightD, D0] using sd.eq_spec 0
    have hred0 : wordLen (f (signedGen (idx 0) (sgn 0))) = wordLen D0 := by
      simpa [hC0, rightD, D0] using sd.red_spec 0
    have heq1 : f (signedGen (idx 1) (sgn 1)) = D0⁻¹ * sd.C 1 * D1 := by
      simpa [leftD, D0, D1] using sd.eq_spec 1
    have hred1 : wordLen (f (signedGen (idx 1) (sgn 1))) =
        wordLen D0 + wordLen (sd.C 1) + wordLen D1 := by
      simpa [leftD, D0, D1] using sd.red_spec 1
    have hi_ne : idx 0 ≠ idx 1 := fun hi_eq ↦ by
      have hsgn : sgn 0 = sgn 1 := by
        have h0 := hred 0; rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hi_eq] at h0
        cases h1 : sgn 0 <;> cases h2 : sgn 1 <;> simp [h1, h2] at h0 ⊢
      have hsame : f (signedGen (idx 0) (sgn 0)) = f (signedGen (idx 1) (sgn 1)) := by
        rw [hi_eq, hsgn]
      have hlen : wordLen D0 = wordLen D0 + wordLen (sd.C 1) + wordLen D1 := by
        nth_rw 1 [← hred0]; rw [hi_eq, hsgn, hred1]
      rw [heq0, heq1, wordLen_eq_zero_iff.mp (by omega : wordLen (sd.C 1) = 0),
        wordLen_eq_zero_iff.mp (by omega : wordLen D1 = 0), mul_one, mul_one] at hsame
      exact map_sg_ne_one hadm _ _ (heq0.trans (eq_inv_eq_one hsame))
    have hUV : wordLen (f (signedGen (idx 0) (sgn 0)) * f (signedGen (idx 1) (sgn 1))) <
        wordLen (f (signedGen (idx 1) (sgn 1))) := by
      rw [show f (signedGen (idx 0) (sgn 0)) * f (signedGen (idx 1) (sgn 1)) = sd.C 1 * D1 by
        rw [heq0, heq1]; group, hred1]
      have := wordLen_mul_le (sd.C 1) D1
      have : 0 < wordLen D0 := wordLen_pos_iff.mpr fun h1 : D0 = 1 ↦
        map_sg_ne_one hadm _ _ (heq0.trans h1)
      omega
    obtain ⟨_, hh1, hsize1, hcases⟩ := affirmation_one f hi_ne (sgn 0) (sgn 1)
    exact contra_of_min_pair (isMinimalInDoubleCoset_of_eq_endSize hmin nielsenSubgroupH.one_mem
      hh1 (MonoidHom.ext fun _ ↦ rfl) hsize1) hcases
      (fun ⟨hxU, hxV⟩ ↦ (complement_one_caseI hxU hxV).1)
      (fun ⟨hxU, hxV⟩ ↦ (complement_one_caseII hxU hxV).1) (by omega)
private def revIdx {n : ℕ} (idx : Fin (n + 1) → Fin 2) : Fin (n + 1) → Fin 2 := fun k ↦ idx k.rev
private def revSgn {n : ℕ} (sgn : Fin (n + 1) → Bool) : Fin (n + 1) → Bool := fun k ↦ !sgn k.rev
private lemma fin_rev_sub {n k : ℕ} (hk : k ≤ n) :
    (Fin.rev (⟨n - k, by omega⟩ : Fin (n + 1))) = ⟨k, by omega⟩ := by ext; simp [Fin.rev]; omega
private lemma rev_succ_lt {n : ℕ} (k : Fin n) : (Fin.rev k.succ).1 < n := by
  have := k.2; simp [Fin.rev]; omega
private lemma rev_succ_eq {n : ℕ} (k : Fin n) :
    (⟨(Fin.rev k.succ).1, rev_succ_lt k⟩ : Fin n).succ = Fin.rev k.castSucc := by
  ext; simp [Fin.rev]; omega
private lemma rev_castSucc_eq {n : ℕ} (k : Fin n) :
    (⟨(Fin.rev k.succ).1, rev_succ_lt k⟩ : Fin n).castSucc = Fin.rev k.succ := by ext; simp
private lemma isReducedWordSeq_rev {n : ℕ} {idx : Fin (n + 1) → Fin 2}
    {sgn : Fin (n + 1) → Bool} (hred : IsReducedWordSeq idx sgn) :
    IsReducedWordSeq (revIdx idx) (revSgn sgn) := fun k ⟨hi, hs⟩ ↦ by
  simp only [revIdx, revSgn, Bool.not_not] at hi hs
  exact hred ⟨(Fin.rev k.succ).1, rev_succ_lt k⟩
    ⟨by rw [rev_castSucc_eq, rev_succ_eq]; exact hi.symm,
     by rw [rev_castSucc_eq, rev_succ_eq, ← hs]⟩
private lemma leftD_rev {n : ℕ} (D : Fin n → F2) (k : Fin (n + 1)) :
    leftD (fun j : Fin n ↦ D ⟨n - 1 - j.1, by omega⟩) k = rightD D (Fin.rev k) := by
  simp only [leftD, rightD, Fin.val_rev]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)
private lemma rightD_rev {n : ℕ} (D : Fin n → F2) (k : Fin (n + 1)) :
    rightD (fun j : Fin n ↦ D ⟨n - 1 - j.1, by omega⟩) k = leftD D (Fin.rev k) := by
  simp only [leftD, rightD, Fin.val_rev]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)
private def substDecompRev {n : ℕ} {f : EndF2} {idx : Fin (n + 1) → Fin 2}
    {sgn : Fin (n + 1) → Bool} (sd : SubstDecomp f idx sgn) :
    SubstDecomp f (revIdx idx) (revSgn sgn) where
  C := fun k ↦ (sd.C (Fin.rev k))⁻¹
  D := fun k ↦ sd.D ⟨n - 1 - k.1, by omega⟩
  eq_spec := fun k ↦ by
    simp only [revIdx, revSgn, ← signedGen_inv, map_inv, leftD_rev, rightD_rev,
      sd.eq_spec (Fin.rev k), mul_inv_rev, inv_inv, mul_assoc]
  red_spec := fun k ↦ by
    simp only [revIdx, revSgn, ← signedGen_inv, map_inv, wordLen_inv,
      leftD_rev, rightD_rev, sd.red_spec (Fin.rev k)]; omega
  adj_red := fun k ↦ by
    have hadj := sd.adj_red ⟨(Fin.rev k.succ).1, rev_succ_lt k⟩
    rw [rev_castSucc_eq, rev_succ_eq] at hadj; exact hadj.inv
/-- Extreme survivor `C_n ≠ 1` by applying `substDecomp_first_ne_one` to the inverse word `M⁻¹`
(Appendix B). -/
theorem substDecomp_last_ne_one {n : ℕ} {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (hadm : IsAdmissibleEnd f) (hmin : IsMinimalInDoubleCoset f)
    {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (hred : IsReducedWordSeq idx sgn) (sd : SubstDecomp f idx sgn) : sd.C (Fin.last n) ≠ 1 := by
  simpa [substDecompRev, Fin.rev_zero] using
    substDecomp_first_ne_one hadm hmin (isReducedWordSeq_rev hred) (substDecompRev sd)
private lemma sd_inner_D_ne {n : ℕ} {f : EndF2}
    (hadm : IsAdmissibleEnd f) (hmin : IsMinimalInDoubleCoset f)
    {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (hred : IsReducedWordSeq idx sgn) (sd : SubstDecomp f idx sgn)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (hCk : sd.C ⟨k, by omega⟩ = 1) :
    sd.D ⟨k - 1, by omega⟩ ≠ 1 ∧ sd.D ⟨k, hkn⟩ ≠ 1 := by
  have hnext : ∀ {m : ℕ} {idx' : Fin (m + 1) → Fin 2} {sgn' : Fin (m + 1) → Bool}
      (hr' : IsReducedWordSeq idx' sgn') (sd' : SubstDecomp f idx' sgn')
      {j : ℕ} (hjm : j < m) (hCj : sd'.C ⟨j, by omega⟩ = 1), sd'.D ⟨j, hjm⟩ ≠ 1 := by
    intro m idx' sgn' hr' sd' j hjm hCj hDj
    have hL (q : Fin (j + 1)) :
        leftD (fun i : Fin j ↦ sd'.D ⟨i.1, by omega⟩) q = leftD sd'.D ⟨q.1, by omega⟩ := by
      simp only [leftD]
    have hR (q : Fin (j + 1)) :
        rightD (fun i : Fin j ↦ sd'.D ⟨i.1, by omega⟩) q = rightD sd'.D ⟨q.1, by omega⟩ := by
      simp only [rightD]
      split_ifs
      · rfl
      · omega
      · symm; convert hDj using 1; congr 1; ext; simp; have := q.2; omega
      · have := q.2; omega
    have hr_sub : IsReducedWordSeq (fun q : Fin (j + 1) ↦ idx' ⟨q.1, by omega⟩)
        (fun q : Fin (j + 1) ↦ sgn' ⟨q.1, by omega⟩) :=
      fun x ⟨hi, hs⟩ ↦ hr' ⟨x.1, by have := x.2; omega⟩ ⟨hi, hs⟩
    exact substDecomp_last_ne_one (n := j) hadm hmin hr_sub
      { C := fun q ↦ sd'.C ⟨q.1, by omega⟩, D := fun i ↦ sd'.D ⟨i.1, by omega⟩
        eq_spec := fun q ↦ by rw [hL, hR]; exact sd'.eq_spec ⟨q.1, by omega⟩
        red_spec := fun q ↦ by rw [hL, hR]; exact sd'.red_spec ⟨q.1, by omega⟩
        adj_red := fun q ↦ sd'.adj_red ⟨q.1, by omega⟩ } hCj
  refine ⟨fun hD_prev ↦ hnext (isReducedWordSeq_rev hred) (substDecompRev sd) (j := n - k)
    (by omega) (by simp [substDecompRev, fin_rev_sub (by omega : k ≤ n), hCk]) ?_,
    hnext hred sd hkn hCk⟩
  simp only [substDecompRev]; convert hD_prev using 1; congr 1; ext; simp; omega
/-- Conjugating `x` by a single-letter element `FreeGroup.mk [a]` does not increase `wordLen`
whenever `a` is the last letter of `x.toWord`. -/
theorem wordLen_conj_mk_singleton_le {x : FreeGroup (Fin 2)} {a : Fin 2 × Bool}
    (hsuff : ∃ l : List (Fin 2 × Bool), FreeGroup.toWord x = l ++ [a]) :
    wordLen (FreeGroup.mk [a] * x * (FreeGroup.mk [a])⁻¹) ≤ wordLen x := by
  obtain ⟨l, hl⟩ := hsuff
  have hred : FreeGroup.IsReduced (l ++ [a]) := hl ▸ FreeGroup.isReduced_toWord
  have hx : x * (FreeGroup.mk [a])⁻¹ = FreeGroup.mk l := by
    rw [show x = FreeGroup.mk l * FreeGroup.mk [a] by
      rw [← FreeGroup.toWord_inj, FreeGroup.mul_mk, FreeGroup.toWord_mk, hred.reduce_eq]
      exact hl]; group
  rw [mul_assoc, hx]
  have hle := wordLen_mul_le (FreeGroup.mk [a]) (FreeGroup.mk l)
  have hll : wordLen (FreeGroup.mk l) = l.length := by
    rw [wordLen_def, FreeGroup.toWord_mk, (hred.infix ⟨[], [a], by simp⟩).reduce_eq]
  have hla : wordLen (FreeGroup.mk [a]) = 1 := by
    rw [wordLen_def, FreeGroup.toWord_mk]; cases a; rfl
  have hxl : wordLen x = l.length + 1 := by simp [wordLen_def, hl]
  omega
private lemma wl_conj_lt {x : F2} {a : Fin 2 × Bool}
    (hpref : ∃ l₁ : List (Fin 2 × Bool), FreeGroup.toWord x = (a.1, !a.2) :: l₁)
    (hsuff : ∃ l₂ : List (Fin 2 × Bool), FreeGroup.toWord x = l₂ ++ [a]) :
    wordLen (FreeGroup.mk [a] * x * (FreeGroup.mk [a])⁻¹) + 2 = wordLen x := by
  obtain ⟨l₁, hl1⟩ := hpref; obtain ⟨l₂, hl2⟩ := hsuff
  obtain ⟨mid, hmid⟩ : ∃ mid, FreeGroup.toWord x = (a.1, !a.2) :: (mid ++ [a]) := by
    cases l₂ with
    | nil => rw [List.nil_append, hl1] at hl2; rcases a with ⟨_, b⟩; cases b <;> simp_all
    | cons _ tl =>
      rw [List.cons_append, hl1] at hl2; injection hl2 with _ htl; exact ⟨tl, by rw [hl1, htl]⟩
  have hred : FreeGroup.IsReduced ((a.1, !a.2) :: (mid ++ [a])) := hmid ▸ FreeGroup.isReduced_toWord
  have hred_m : FreeGroup.IsReduced mid := (by simpa [List.append_assoc] using hred :
      FreeGroup.IsReduced ([(a.1, !a.2)] ++ mid ++ [a])).infix ⟨[(a.1, !a.2)], [a], rfl⟩
  have hla_inv : (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [(a.1, !a.2)] := by
    simp [FreeGroup.inv_mk, FreeGroup.invRev]
  have hconj : FreeGroup.mk [a] * x * (FreeGroup.mk [a])⁻¹ = FreeGroup.mk mid := by
    rw [show x = (FreeGroup.mk [a])⁻¹ * FreeGroup.mk mid * FreeGroup.mk [a] by
      rw [← FreeGroup.toWord_inj, hla_inv, FreeGroup.mul_mk, FreeGroup.mul_mk,
        List.singleton_append, List.cons_append, FreeGroup.toWord_mk, hred.reduce_eq]
      exact hmid]; group
  rw [hconj, wordLen_def, FreeGroup.toWord_mk, hred_m.reduce_eq, wordLen_def, hmid]
  simp [List.length_append]
private lemma getLast_eq_tw {w p : F2} {lw lp : List (Fin 2 × Bool)} {a b : Fin 2 × Bool}
    (hw : FreeGroup.toWord w = lw ++ [a]) (hp : FreeGroup.toWord p = lp ++ [b])
    (hpref : ∃ pref : List (Fin 2 × Bool), FreeGroup.toWord w = pref ++ FreeGroup.toWord p) :
    b = a := by
  obtain ⟨pref, hpref⟩ := hpref; have h1 := congrArg List.getLast? hpref
  rw [hw, hp, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp),
    List.getLast?_append_of_ne_nil _ (by simp)] at h1
  exact (Option.some.inj (by simpa using h1)).symm
private lemma contra_both_D {f : EndF2} (hmin : IsMinimalInDoubleCoset f)
    {i₁ i₂ : Fin 2} (hne : i₁ ≠ i₂) (b₁ b₂ : Bool) {U_m Dprev Dnext : F2} {a : Fin 2 × Bool}
    (heq_prev : f (signedGen i₁ b₁) = U_m * Dprev) (hr_prev : IsReducedProduct U_m Dprev)
    (heq_k : f (signedGen i₂ b₂) = Dprev⁻¹ * Dnext) (hr_k : IsReducedProduct Dprev⁻¹ Dnext)
    (hP : ∃ lP, FreeGroup.toWord Dprev = lP ++ [a])
    (hN : ∃ lN, FreeGroup.toWord Dnext = lN ++ [a]) : False := by
  obtain ⟨lP, hp⟩ := hP; obtain ⟨lN, hn⟩ := hN
  refine contra_of_conj_letter hmin hne b₁ b₂ (inner_mem_H (FreeGroup.mk [a]))
    (wordLen_conj_mk_singleton_le ⟨FreeGroup.toWord U_m ++ lP, ?_⟩)
    (wl_conj_lt ⟨FreeGroup.invRev lP ++ FreeGroup.toWord Dnext, ?_⟩
      ⟨FreeGroup.toWord Dprev⁻¹ ++ lN, ?_⟩)
  · rw [heq_prev, hr_prev, hp, List.append_assoc]
  · rw [heq_k, hr_k, FreeGroup.toWord_inv, hp, FreeGroup.invRev_append]; simp [FreeGroup.invRev]
  · rw [heq_k, hr_k, hn, List.append_assoc]
private lemma sd_mid_zero {n : ℕ} {f : EndF2}
    {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool} (sd : SubstDecomp f idx sgn)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (hCk : sd.C ⟨k, by omega⟩ = 1) :
    f (signedGen (idx ⟨k, by omega⟩) (sgn ⟨k, by omega⟩)) =
      (sd.D ⟨k - 1, by omega⟩)⁻¹ * sd.D ⟨k, hkn⟩ ∧
    wordLen (f (signedGen (idx ⟨k, by omega⟩) (sgn ⟨k, by omega⟩))) =
      wordLen (sd.D ⟨k - 1, by omega⟩) + wordLen (sd.D ⟨k, hkn⟩) ∧
    IsReducedProduct (sd.D ⟨k - 1, by omega⟩)⁻¹ (sd.D ⟨k, hkn⟩) ∧
    f (signedGen (idx ⟨k - 1, by omega⟩) (sgn ⟨k - 1, by omega⟩)) =
      ((leftD sd.D ⟨k - 1, by omega⟩)⁻¹ * sd.C ⟨k - 1, by omega⟩) * sd.D ⟨k - 1, by omega⟩ ∧
    IsReducedProduct ((leftD sd.D ⟨k - 1, by omega⟩)⁻¹ * sd.C ⟨k - 1, by omega⟩)
      (sd.D ⟨k - 1, by omega⟩) ∧
    f (signedGen (idx ⟨k + 1, by omega⟩) (sgn ⟨k + 1, by omega⟩)) =
      (sd.D ⟨k, hkn⟩)⁻¹ * (sd.C ⟨k + 1, by omega⟩ * rightD sd.D ⟨k + 1, by omega⟩) ∧
    IsReducedProduct (sd.D ⟨k, hkn⟩)⁻¹
      (sd.C ⟨k + 1, by omega⟩ * rightD sd.D ⟨k + 1, by omega⟩) := by
  have heq_k : f (signedGen (idx ⟨k, by omega⟩) (sgn ⟨k, by omega⟩)) =
      (sd.D ⟨k - 1, by omega⟩)⁻¹ * sd.D ⟨k, hkn⟩ := by
    simpa only [leftD, rightD, hk0, ↓reduceDIte, hkn, hCk, mul_one] using sd.eq_spec ⟨k, by omega⟩
  have hred_k : wordLen (f (signedGen (idx ⟨k, by omega⟩) (sgn ⟨k, by omega⟩))) =
      wordLen (sd.D ⟨k - 1, by omega⟩) + wordLen (sd.D ⟨k, hkn⟩) := by
    simpa only [leftD, rightD, hk0, ↓reduceDIte, hkn, hCk, wordLen_one, add_zero] using
      sd.red_spec ⟨k, by omega⟩
  have heq_prev : f (signedGen (idx ⟨k - 1, by omega⟩) (sgn ⟨k - 1, by omega⟩)) =
      ((leftD sd.D ⟨k - 1, by omega⟩)⁻¹ * sd.C ⟨k - 1, by omega⟩) * sd.D ⟨k - 1, by omega⟩ := by
    simpa only [rightD, show k - 1 < n by omega, ↓reduceDIte] using sd.eq_spec ⟨k - 1, by omega⟩
  have hred_prev := sd.red_spec ⟨k - 1, by omega⟩
  simp only [rightD, show k - 1 < n by omega, ↓reduceDIte] at hred_prev
  rw [← wordLen_inv (leftD sd.D ⟨k - 1, by omega⟩)] at hred_prev
  have heq_next : f (signedGen (idx ⟨k + 1, by omega⟩) (sgn ⟨k + 1, by omega⟩)) =
      (sd.D ⟨k, hkn⟩)⁻¹ * (sd.C ⟨k + 1, by omega⟩ * rightD sd.D ⟨k + 1, by omega⟩) := by
    have h := sd.eq_spec ⟨k + 1, by omega⟩
    simp only [leftD, show 0 < k + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel] at h
    rwa [mul_assoc] at h
  have hred_next := sd.red_spec ⟨k + 1, by omega⟩
  simp only [leftD, show 0 < k + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel] at hred_next
  rw [← wordLen_inv (sd.D ⟨k, hkn⟩), heq_next, ← mul_assoc] at hred_next
  exact ⟨heq_k, hred_k, by rw [isReducedProduct_iff_wordLen, ← heq_k, wordLen_inv]; exact hred_k,
    heq_prev, (red_triple_wl (heq_prev ▸ hred_prev)).2.1, heq_next, by
      rw [isReducedProduct_iff_wordLen, ← mul_assoc, hred_next,
        (red_triple_wl hred_next).2.2.wordLen_mul, Nat.add_assoc]⟩
private lemma affirmation_two_right {n : ℕ} {f : EndF2}
    (hadm : IsAdmissibleEnd f) (hmin : IsMinimalInDoubleCoset f)
    {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (hred : IsReducedWordSeq idx sgn) (sd : SubstDecomp f idx sgn)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (hCk : sd.C ⟨k, by omega⟩ = 1) :
    idx ⟨k, by omega⟩ ≠ idx ⟨k + 1, by omega⟩ := by
  obtain ⟨hD_prev_ne, hD_next_ne⟩ := sd_inner_D_ne hadm hmin hred sd hk0 hkn hCk
  obtain ⟨heq_k, _, hr_k, heq_prev, hr_prev, heq_next, hr_next⟩ := sd_mid_zero sd hk0 hkn hCk
  let Dprev := sd.D ⟨k - 1, by omega⟩; let Dnext := sd.D ⟨k, hkn⟩
  let U_m := (leftD sd.D ⟨k - 1, by omega⟩)⁻¹ * sd.C ⟨k - 1, by omega⟩
  let U_p := sd.C ⟨k + 1, by omega⟩ * rightD sd.D ⟨k + 1, by omega⟩
  have hno_pair {j : ℕ} (hj : j + 1 < n + 1) (hij : idx ⟨j, by omega⟩ = idx ⟨j + 1, hj⟩) :
      sgn ⟨j, by omega⟩ = sgn ⟨j + 1, hj⟩ := by
    have h0 := hred ⟨j, by omega⟩
    cases hs1 : sgn ⟨j, by omega⟩ <;> cases hs2 : sgn ⟨j + 1, hj⟩ <;> simp_all
  intro hi_eq; have hs_eq := hno_pair (by omega : k + 1 < n + 1) hi_eq
  have hV_eq : f (signedGen (idx ⟨k + 1, by omega⟩) (sgn ⟨k + 1, by omega⟩)) =
      f (signedGen (idx ⟨k, by omega⟩) (sgn ⟨k, by omega⟩)) := by rw [hi_eq, hs_eq]
  obtain ⟨lD, a, ha⟩ := exists_toWord_eq_append_singleton hD_next_ne
  have hV1 : FreeGroup.toWord (f (signedGen (idx ⟨k, by omega⟩) (sgn ⟨k, by omega⟩))) =
      FreeGroup.toWord Dprev⁻¹ ++ (lD ++ [a]) := by rw [heq_k, hr_k, ha]
  have hV2 : FreeGroup.toWord (f (signedGen (idx ⟨k, by omega⟩) (sgn ⟨k, by omega⟩))) =
      ((a.1, !a.2) :: FreeGroup.invRev lD) ++ FreeGroup.toWord U_p := by
    rw [← hV_eq, heq_next, hr_next, FreeGroup.toWord_inv, ha, FreeGroup.invRev_append]
    simp [FreeGroup.invRev, U_p]
  obtain ⟨l1, hl1⟩ : ∃ l1, FreeGroup.toWord Dprev⁻¹ = (a.1, !a.2) :: l1 := by
    cases hdp : FreeGroup.toWord Dprev⁻¹ with
    | nil => rw [FreeGroup.toWord_eq_nil_iff, inv_eq_one] at hdp; exact absurd hdp hD_prev_ne
    | cons _ tl =>
      rw [hdp, List.cons_append] at hV1; rw [List.cons_append, hV1] at hV2
      injection hV2 with hb _; exact ⟨tl, by rw [hb]⟩
  obtain ⟨l1', hl1'⟩ : ∃ l1', FreeGroup.toWord Dprev = l1' ++ [a] := by
    have := congrArg FreeGroup.invRev hl1; rw [← FreeGroup.toWord_inv, inv_inv] at this
    exact ⟨FreeGroup.invRev l1, by simpa [FreeGroup.invRev] using this⟩
  have hne_ik : idx ⟨k - 1, by omega⟩ ≠ idx ⟨k, by omega⟩ := fun hij ↦ by
    have hk1 : (⟨k - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    have hs := hno_pair (j := k - 1) (by omega) (hk1 ▸ hij); rw [hk1] at hs
    let W := f (signedGen (idx ⟨k, by omega⟩) (sgn ⟨k, by omega⟩))
    have hW1 : W = U_m * Dprev := by dsimp only [W]; rw [← hij, ← hs]; exact heq_prev
    have hW2 : W = Dnext⁻¹ * U_p := by dsimp only [W]; rw [← hV_eq]; exact heq_next
    have hUm : wordLen U_m = wordLen Dnext := by
      have hp := congrArg wordLen (hW1.symm.trans heq_k); dsimp only [U_m, Dprev, Dnext] at hp ⊢
      rw [hr_prev.wordLen_mul, hr_k.wordLen_mul, wordLen_inv] at hp; omega
    have hUp : wordLen U_p = wordLen Dprev := by
      have hn := congrArg wordLen (hW2.symm.trans heq_k); dsimp only [U_p, Dprev, Dnext] at hn ⊢
      rw [hr_next.wordLen_mul, hr_k.wordLen_mul, wordLen_inv, wordLen_inv] at hn; omega
    have hW_inv : W = Dnext⁻¹ * Dprev := by
      by_cases hleD : wordLen Dprev ≤ wordLen Dnext
      · obtain ⟨_, hDn, hr_EDp, _, _⟩ :=
          exists_reduced_suffix_of_wordLen_le hr_prev hr_k (hW1.symm.trans heq_k) hleD
        obtain ⟨_, hDn', hr_E'Up, _, _⟩ := exists_reduced_suffix_of_wordLen_le hr_next hr_k
          (hW2.symm.trans heq_k) (by dsimp only [Dprev, Dnext, U_p] at hUp hleD ⊢; omega)
        obtain ⟨_, he2⟩ := eq_red_wl_right hr_EDp hr_E'Up (hDn.symm.trans hDn')
          (by dsimp only [Dprev, U_p] at hUp ⊢; omega)
        change W = Dnext⁻¹ * sd.D ⟨k - 1, by omega⟩; rw [he2]; exact hW2
      · obtain ⟨he1, _⟩ := eq_red_wl_left hr_prev hr_next (hW1.symm.trans hW2)
          (by rw [wordLen_inv]; dsimp only [Dprev, Dnext, U_m] at hUm ⊢; omega)
        change W = (sd.D ⟨k, hkn⟩)⁻¹ * Dprev; rw [← he1]; exact hW1
    have hself : W = W⁻¹ := by
      calc W = Dnext⁻¹ * Dprev := hW_inv
        _ = ((sd.D ⟨k - 1, by omega⟩)⁻¹ * sd.D ⟨k, hkn⟩)⁻¹ := by dsimp [Dprev, Dnext]; group
        _ = W⁻¹ := by rw [← heq_k]
    exact map_sg_ne_one hadm (idx ⟨k, by omega⟩) (sgn ⟨k, by omega⟩) (eq_inv_eq_one hself)
  exact contra_both_D hmin hne_ik _ _ heq_prev hr_prev heq_k hr_k ⟨l1', hl1'⟩ ⟨lD, ha⟩
/-- **Affirmation 2** (Appendix B): if `0 < k < n` and `C_k = 1` for an admissible minimal
endomorphism `f`, then `i_{k-1} ≠ i_k`, `i_k ≠ i_{k+1}`, `i_{k-1} = i_{k+1}`, and
`ε_{k-1} = ε_{k+1}`. -/
theorem affirmation_two {n : ℕ} {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (hadm : IsAdmissibleEnd f) (hmin : IsMinimalInDoubleCoset f)
    {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (hred : IsReducedWordSeq idx sgn) (sd : SubstDecomp f idx sgn)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (hCk : sd.C ⟨k, by omega⟩ = 1) :
    idx ⟨k - 1, by omega⟩ ≠ idx ⟨k, by omega⟩ ∧ idx ⟨k, by omega⟩ ≠ idx ⟨k + 1, by omega⟩ ∧
    idx ⟨k - 1, by omega⟩ = idx ⟨k + 1, by omega⟩ ∧
    sgn ⟨k - 1, by omega⟩ = sgn ⟨k + 1, by omega⟩ := by
  have hne_r := affirmation_two_right hadm hmin hred sd hk0 hkn hCk
  have hne_l : idx ⟨k - 1, by omega⟩ ≠ idx ⟨k, by omega⟩ := by
    have h1 := fin_rev_sub (n := n) (k := k) (by omega)
    have h2 : (Fin.rev (⟨n - k + 1, by omega⟩ : Fin (n + 1))) = ⟨k - 1, by omega⟩ := by
      ext; simp [Fin.rev]; omega
    simpa [revIdx, h1, h2, ne_comm] using affirmation_two_right hadm hmin
      (isReducedWordSeq_rev hred) (substDecompRev sd) (k := n - k) (by omega) (by omega)
      (by simp [substDecompRev, h1, hCk])
  have heq_lr : idx ⟨k - 1, by omega⟩ = idx ⟨k + 1, by omega⟩ := by
    have := (idx ⟨k - 1, by omega⟩).2; have := (idx ⟨k, by omega⟩).2
    have := (idx ⟨k + 1, by omega⟩).2
    have := Fin.val_ne_of_ne hne_l; have := Fin.val_ne_of_ne hne_r; exact Fin.ext (by omega)
  refine ⟨hne_l, hne_r, heq_lr, ?_⟩; by_contra hs_ne
  have hs_opp : sgn ⟨k + 1, by omega⟩ = !sgn ⟨k - 1, by omega⟩ := by
    cases hs1 : sgn ⟨k - 1, by omega⟩ <;> cases hs2 : sgn ⟨k + 1, by omega⟩ <;> simp_all
  obtain ⟨hD_prev_ne, hD_next_ne⟩ := sd_inner_D_ne hadm hmin hred sd hk0 hkn hCk
  obtain ⟨heq_k, _, hr_k, heq_prev, hr_prev, heq_next, hr_next⟩ := sd_mid_zero sd hk0 hkn hCk
  let U_m := (leftD sd.D ⟨k - 1, by omega⟩)⁻¹ * sd.C ⟨k - 1, by omega⟩
  let U_p := sd.C ⟨k + 1, by omega⟩ * rightD sd.D ⟨k + 1, by omega⟩
  obtain ⟨_, a, ha⟩ := exists_toWord_eq_append_singleton
    (map_sg_ne_one hadm (idx ⟨k - 1, by omega⟩) (sgn ⟨k - 1, by omega⟩))
  obtain ⟨lP, pLast, hpLast⟩ := exists_toWord_eq_append_singleton hD_prev_ne
  obtain ⟨lN, nLast, hnLast⟩ := exists_toWord_eq_append_singleton hD_next_ne
  obtain rfl : a = pLast := (getLast_eq_tw ha hpLast
    ⟨FreeGroup.toWord U_m, by rw [heq_prev, hr_prev]⟩).symm
  obtain rfl : a = nLast := (getLast_eq_tw ha hnLast ⟨FreeGroup.toWord U_p⁻¹, by
    have h0 : f (signedGen (idx ⟨k - 1, by omega⟩) (sgn ⟨k - 1, by omega⟩)) =
        (f (signedGen (idx ⟨k + 1, by omega⟩) (sgn ⟨k + 1, by omega⟩)))⁻¹ := by
      rw [← heq_lr, hs_opp, ← signedGen_inv, map_inv, inv_inv]
    have h2 := hr_next.inv; rw [inv_inv] at h2
    rw [h0, heq_next, mul_inv_rev, inv_inv, h2]⟩).symm
  exact contra_both_D hmin hne_l _ _ heq_prev hr_prev heq_k hr_k ⟨lP, hpLast⟩ ⟨lN, hnLast⟩
private lemma no_zero_middle_ordered {f : EndF2}
    (hmin : IsMinimalInDoubleCoset f) {i₁ i₂ : Fin 2} (hne : i₁ ≠ i₂) (b₁ b₂ : Bool)
    {D E U_m U_p : F2} (hD : D ≠ 1) (hV_eq : f (signedGen i₂ b₂) = D * E)
    (hr_V : IsReducedProduct D E)
    (hU_eq1 : f (signedGen i₁ b₁) = U_m * D⁻¹) (hr_U1 : IsReducedProduct U_m D⁻¹)
    (hU_eq2 : f (signedGen i₁ b₁) = E⁻¹ * U_p) (hr_U2 : IsReducedProduct E⁻¹ U_p)
    (hle_DE : wordLen D ≤ wordLen E) : False := by
  let U := f (signedGen i₁ b₁); let V := f (signedGen i₂ b₂)
  obtain ⟨_, hh1, hsize1, hcases⟩ := affirmation_one f hne b₁ b₂
  have hmin_x := isMinimalInDoubleCoset_of_eq_endSize hmin nielsenSubgroupH.one_mem hh1
    (MonoidHom.ext fun _ ↦ rfl) hsize1
  by_cases hlt_Up : wordLen U_p < wordLen E
  · have hVU_eq : V * U = D * U_p := by
      rw [show V = D * E from hV_eq, show U = E⁻¹ * U_p from hU_eq2]; group
    have hVU_len : wordLen (V * U) < wordLen V := by
      rw [hVU_eq, show V = D * E from hV_eq, hr_V.wordLen_mul]; have := wordLen_mul_le D U_p; omega
    dsimp only [U, V] at hVU_len
    exact contra_of_min_pair hmin_x hcases (fun ⟨hxU, hxV⟩ ↦ (complement_one_caseI hxU hxV).2.1)
      (fun ⟨hxU, hxV⟩ ↦ (complement_one_caseII hxU hxV).2.1) (by omega)
  · push Not at hlt_Up
    obtain ⟨F, hUp_eq, hr_FD, _, _⟩ := exists_reduced_suffix_of_wordLen_le hr_U1 hr_U2
      (hU_eq1.symm.trans hU_eq2) (by rw [wordLen_inv]; omega)
    have hU_len : wordLen U = wordLen E + wordLen F + wordLen D := by
      rw [show U = E⁻¹ * U_p from hU_eq2, hr_U2.wordLen_mul, wordLen_inv, hUp_eq,
        hr_FD.wordLen_mul, wordLen_inv]; omega
    let kD : AutF2 := MulAut.conj D⁻¹
    have hkD_V : wordLen (kD V) ≤ wordLen V := by
      rw [show kD V = E * D by rw [MulAut.conj_apply, inv_inv, show V = D * E from hV_eq]; group,
        show V = D * E from hV_eq, hr_V.wordLen_mul]
      have := wordLen_mul_le E D; omega
    have hkD_VU : wordLen (kD (V * U)) < wordLen U := by
      rw [show kD (V * U) = F by
        rw [MulAut.conj_apply, inv_inv, show V = D * E from hV_eq,
          show U = E⁻¹ * U_p from hU_eq2, hUp_eq]; group, hU_len]
      have := wordLen_pos_iff.mpr hD; omega
    dsimp only [U, V] at hkD_V hkD_VU
    exact contra_of_min_pair hmin_x hcases
      (fun ⟨hxU, hxV⟩ ↦ let ⟨_, _, ⟨k2, hk2, h2, hh2, hgU, hgV⟩⟩ := complement_one_caseI hxU hxV
        ⟨kD * k2, nielsenSubgroupH.mul_mem (inner_mem_H D⁻¹) hk2, h2, hh2,
          by change kD ((k2.toMonoidHom.comp _) genU) = _; rw [hgU],
          by change kD ((k2.toMonoidHom.comp _) genV) = _; rw [hgV]⟩)
      (fun ⟨hxU, hxV⟩ ↦ let ⟨_, _, ⟨k2, hk2, h2, hh2, hgU, hgV⟩⟩ := complement_one_caseII hxU hxV
        ⟨kD * k2, nielsenSubgroupH.mul_mem (inner_mem_H D⁻¹) hk2, h2, hh2,
          by change kD ((k2.toMonoidHom.comp _) genU) = _; rw [hgU],
          by change kD ((k2.toMonoidHom.comp _) genV) = _; rw [hgV]⟩) (by omega)
/-- **Appendix B Main Lemma**: if `f` is admissible and minimal in
`nielsenSubgroupH f₀ nielsenSubgroupH`, then every survivor `C_k` (`0 ≤ k ≤ n`) is nonempty, so
`f(M) = C_0 ⋯ C_n` is reduced and `l(f(M)) = ∑_{k=0}^n l(C_k)`. -/
theorem appendixB_main_lemma {n : ℕ} {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (hadm : IsAdmissibleEnd f) (hmin : IsMinimalInDoubleCoset f)
    {idx : Fin (n + 1) → Fin 2} {sgn : Fin (n + 1) → Bool}
    (hred : IsReducedWordSeq idx sgn) (sd : SubstDecomp f idx sgn) :
    (∀ k : Fin (n + 1), sd.C k ≠ 1) ∧ f (wordOfSeq idx sgn) = (List.ofFn sd.C).prod ∧
      wordLen (f (wordOfSeq idx sgn)) = ∑ k : Fin (n + 1), wordLen (sd.C k) := by
  have hne : ∀ k : Fin (n + 1), sd.C k ≠ 1 := by
    intro k
    by_cases hk0 : k.1 = 0
    · rw [Fin.ext hk0 (b := (0 : Fin (n + 1)))]; exact substDecomp_first_ne_one hadm hmin hred sd
    · by_cases hkn : k.1 = n
      · rw [Fin.ext hkn (b := Fin.last n)]; exact substDecomp_last_ne_one hadm hmin hred sd
      · intro hCk
        have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        have hk_lt : k.1 < n := by omega
        obtain ⟨hne_l, _, heq_lr, hs_lr⟩ := affirmation_two hadm hmin hred sd hk_pos hk_lt hCk
        obtain ⟨hD_prev_ne, hD_next_ne⟩ := sd_inner_D_ne hadm hmin hred sd hk_pos hk_lt hCk
        obtain ⟨hV_eq, _, hr_V, hU_eq1, hr_U1, hU_eq2_next, hr_U2_next⟩ :=
          sd_mid_zero sd hk_pos hk_lt hCk
        have hU_eq2 : f (signedGen (idx ⟨k.1 - 1, by omega⟩) (sgn ⟨k.1 - 1, by omega⟩)) =
            (sd.D ⟨k.1, hk_lt⟩)⁻¹ *
              (sd.C ⟨k.1 + 1, by omega⟩ * rightD sd.D ⟨k.1 + 1, by omega⟩) :=
          heq_lr ▸ hs_lr ▸ hU_eq2_next
        by_cases hle_DE : wordLen (sd.D ⟨k.1 - 1, by omega⟩)⁻¹ ≤ wordLen (sd.D ⟨k.1, hk_lt⟩)
        · exact no_zero_middle_ordered hmin hne_l _ _ (inv_ne_one.mpr hD_prev_ne)
            hV_eq hr_V (by rwa [inv_inv]) (by rwa [inv_inv]) hU_eq2 hr_U2_next hle_DE
        · push Not at hle_DE
          let f' := f.comp rotAut2.toMonoidHom
          have hf'_sg : ∀ (i : Fin 2) (b : Bool), f' (signedGen i b) = (f (signedGen i b))⁻¹ :=
            fun i b ↦ by fin_cases i <;> cases b <;> simp [f', signedGen, ← genU_def, ← genV_def]
          have hU1_inv : f (signedGen (idx ⟨k.1 - 1, by omega⟩) (sgn ⟨k.1 - 1, by omega⟩)) =
              ((leftD sd.D ⟨k.1 - 1, by omega⟩)⁻¹ * sd.C ⟨k.1 - 1, by omega⟩) *
                (sd.D ⟨k.1 - 1, by omega⟩)⁻¹⁻¹ := by rwa [inv_inv]
          exact no_zero_middle_ordered
            (isMinimalInDoubleCoset_of_eq_endSize (g := f') hmin nielsenSubgroupH.one_mem
              rotAut2_mem_nielsenSubgroupH (MonoidHom.ext fun _ ↦ rfl) (by simp [endSize_def, f']))
            hne_l _ _ (inv_ne_one.mpr hD_next_ne) (by rw [hf'_sg, hV_eq, mul_inv_rev]) hr_V.inv
            (by rw [hf'_sg, hU_eq2, mul_inv_rev])
            (by rw [inv_inv]; have h := hr_U2_next.inv; rwa [inv_inv] at h)
            (by rw [hf'_sg, hU1_inv, mul_inv_rev])
            (by rw [inv_inv]; exact hr_U1.inv) (by simpa using Nat.le_of_lt hle_DE)
  exact ⟨hne, substDecomp_prod_eq_of_ne_one sd hne⟩

end AffirmationsAndMainLemma

end Papers.arxiv_2506_19371
