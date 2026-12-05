module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Aristote, "Active Learning of
   Upward-Closed Sets of Words", arXiv:2504.21429, https://arxiv.org/abs/2504.21429, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2025.16. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.FinEnum
public import Papers.arxiv_2504_21429.SubwordOrder

import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Common

/-!
# Generalized Valk–Jantzen Lemma and Rewriting Proof for Subword Orderings

Formalization of the effective complement property for `*`-products, the characterization of
ideals of `(Σ*, ⪯*)` as `*`-products (Goubault-Larrecq 2020, Theorem 4.11), the generalized
Valk–Jantzen lemma (`thm:generalized-vj`, `main.tex` lines 275–285), and Section 2's rewriting
proof of the generalized Valk–Jantzen lemma for subword orderings
(`corollary:generalized-vg-words`, `main.tex` lines 304–309 and 351–404).

## Main definitions

* `Papers.arxiv_2504_21429.enumWords`: computable surjective enumeration `ℕ → List α` from
  `[FinEnum α]`.
* `Papers.arxiv_2504_21429.complSingleWord`, `Papers.arxiv_2504_21429.interStarProducts`,
  `Papers.arxiv_2504_21429.complFiniteBasis`: computable rewriting of `(↑B)ᶜ` into a finite
  union of `*`-products.
* `Papers.arxiv_2504_21429.EffectiveWQO`: effective WQO with decidable order, computable
  enumeration, ideal representation, principal ideals, and effective complement property.
* `Papers.arxiv_2504_21429.generalizedValkJantzen`: computable algorithm computing a minimal
  finite basis from an ideal-intersection oracle (`thm:generalized-vj`).
* `Papers.arxiv_2504_21429.generalizedVJWordsByRewriting`: Section 2 rewriting proof of
  `corollary:generalized-vg-words`.

## Main results

* `Papers.arxiv_2504_21429.isIdeal_subword_iff_exists_starProduct`: the ideals of `(Σ*, ⪯*)`
  are exactly the languages specified by `*`-products (Goubault-Larrecq 2020, Theorem 4.11).
* `Papers.arxiv_2504_21429.generalizedValkJantzen_isMinimalBasis`: correctness of the
  generalized Valk–Jantzen algorithm (`thm:generalized-vj`).
* `Papers.arxiv_2504_21429.generalizedVJWordsByRewriting_isMinimalBasis`: correctness of the
  Section 2 rewriting algorithm (`corollary:generalized-vg-words`).
-/

public section

namespace Papers.arxiv_2504_21429

universe u v

/-! ### Computable word enumeration -/

section EnumWords

private def decodeFinListPos {k : ℕ} (hk : 0 < k) : ℕ → List (Fin k)
  | 0 => []
  | n + 1 => ⟨n % k, Nat.mod_lt n hk⟩ :: decodeFinListPos hk (n / k)
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.div_le_self n k)

private def encodeFinListPos {k : ℕ} : List (Fin k) → ℕ
  | [] => 0
  | a :: w => a.val + k * encodeFinListPos w + 1

private theorem decodeFinListPos_encode {k : ℕ} (hk : 0 < k) (w : List (Fin k)) :
    decodeFinListPos hk (encodeFinListPos w) = w := by
  induction w with
  | nil => simp [encodeFinListPos, decodeFinListPos]
  | cons a w ih =>
    simp only [encodeFinListPos, decodeFinListPos]
    have hmod : (a.val + k * encodeFinListPos w) % k = a.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
    have hdiv : (a.val + k * encodeFinListPos w) / k = encodeFinListPos w := by
      rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
    congr 1
    · exact Fin.ext hmod
    · rw [hdiv]; exact ih

/-- Computable surjective enumeration of all finite words over a `FinEnum` alphabet. -/
def enumWords {α : Type u} [FinEnum α] (n : ℕ) : List α :=
  if h : 0 < FinEnum.card α then
    (decodeFinListPos h n).map (FinEnum.equiv (α := α)).symm
  else []

/-- `enumWords` enumerates every word over `α`. -/
theorem enumWords_surjective {α : Type u} [FinEnum α] :
    Function.Surjective (enumWords (α := α)) := by
  intro w
  by_cases h : 0 < FinEnum.card α
  · let w' : List (Fin (FinEnum.card α)) := w.map (FinEnum.equiv (α := α))
    refine ⟨encodeFinListPos w', ?_⟩
    simp only [enumWords, h, ↓reduceDIte, decodeFinListPos_encode, w', List.map_map]
    have hcomp : (FinEnum.equiv (α := α)).symm ∘ (FinEnum.equiv (α := α)) = id := by
      funext a; exact Equiv.symm_apply_apply _ a
    rw [hcomp, List.map_id]
  · refine ⟨0, ?_⟩
    simp only [enumWords, h, ↓reduceDIte]
    cases w with
    | nil => rfl
    | cons a _ =>
      have hpos : 0 < FinEnum.card α := FinEnum.card_pos_iff.mpr ⟨a⟩
      exact absurd hpos h

end EnumWords

/-! ### Effective complement property for `*`-products -/

section EffectiveComplement

variable {α : Type u}

private theorem append_eq_append_split {x₁ y₁ x₂ y₂ : List α} (h : x₁ ++ y₁ = x₂ ++ y₂) :
    (∃ z, x₂ = x₁ ++ z ∧ y₁ = z ++ y₂) ∨ (∃ z, x₁ = x₂ ++ z ∧ y₂ = z ++ y₁) := by
  by_cases hle : x₁.length ≤ x₂.length
  · left
    refine ⟨x₂.drop x₁.length, ?_, ?_⟩
    · have htake : x₂.take x₁.length = x₁ := by
        have h1 := congrArg (List.take x₁.length) h
        rw [List.take_left, List.take_append_of_le_length hle] at h1
        exact h1.symm
      conv_lhs => rw [← List.take_append_drop x₁.length x₂, htake]
    · have hdrop := congrArg (List.drop x₁.length) h
      rw [List.drop_left, List.drop_append_of_le_length hle] at hdrop
      exact hdrop
  · right
    have hge : x₂.length ≤ x₁.length := Nat.le_of_not_ge hle
    refine ⟨x₁.drop x₂.length, ?_, ?_⟩
    · have htake : x₁.take x₂.length = x₂ := by
        have h1 := congrArg (List.take x₂.length) h
        rw [List.take_left, List.take_append_of_le_length hge] at h1
        exact h1
      conv_lhs => rw [← List.take_append_drop x₂.length x₁, htake]
    · have hdrop := congrArg (List.drop x₂.length) h
      rw [List.drop_left, List.drop_append_of_le_length hge] at hdrop
      exact hdrop.symm

section Preorder

variable [Preorder α]

private theorem exists_ge_mem_of_cons_sublistForall₂ {a : α} {b w : List α}
    (h : List.SublistForall₂ (· ≤ ·) (a :: b) w) :
    ∃ c ∈ w, a ≤ c := by
  induction w with
  | nil => cases h
  | cons d w ih =>
    cases h with
    | cons had _ => exact ⟨d, List.mem_cons_self, had⟩
    | cons_right h' =>
      obtain ⟨c, hc, hac⟩ := ih h'
      exact ⟨c, List.mem_cons_of_mem d hc, hac⟩

private theorem split_first_ge (a : α) (w : List α) (hex : ∃ c ∈ w, a ≤ c) :
    ∃ u c v, w = u ++ c :: v ∧ (∀ x ∈ u, ¬ (a ≤ x)) ∧ a ≤ c := by
  classical
  induction w with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons d w ih =>
    by_cases had : a ≤ d
    · exact ⟨[], d, w, rfl, (fun _ h => by cases h), had⟩
    · have hex' : ∃ c ∈ w, a ≤ c := by
        obtain ⟨c, hc, hac⟩ := hex
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact absurd hac had
        · exact ⟨c, hc', hac⟩
      obtain ⟨u, c, v, rfl, hu, hac⟩ := ih hex'
      refine ⟨d :: u, c, v, rfl, ?_, hac⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact had
      · exact hu x hx'

/-- Helper exposing `StarProduct.lang P` with syntactic type `Set (List α)`. -/
private abbrev langSet (P : StarProduct α) : Set (List α) := {w | w ∈ StarProduct.lang P}

private theorem mem_biUnion_langSet {L : List (StarProduct α)} {w : List α} :
    w ∈ (⋃ P ∈ L, langSet P) ↔ ∃ P ∈ L, w ∈ StarProduct.lang P := by
  simp only [Set.mem_iUnion, exists_prop, langSet, Set.mem_ofPred_eq]

variable [FinEnum α] [DecidableEq α] [DecidableLE α]

/-- The downwards-closed finite subset `{x : α | ¬ (a ≤ x)}`. -/
private def avoidSet (a : α) : Finset α :=
  ((FinEnum.toList α).filter (fun x => !decide (a ≤ x))).toFinset

private theorem mem_avoidSet_iff (a x : α) : x ∈ avoidSet a ↔ ¬ (a ≤ x) := by
  simp [avoidSet, FinEnum.mem_toList]

private theorem avoidSet_isLowerSet (a : α) : IsLowerSet (avoidSet a : Set α) := by
  intro x y hyx hx
  rw [Finset.mem_coe, mem_avoidSet_iff] at hx ⊢
  exact fun hay => hx (hay.trans hyx)

/-- Computable decomposition of `(↑{b})ᶜ` as a finite union of `*`-products
(Goubault-Larrecq 2020, Lemma 4.14; `main.tex` lines 388–391). -/
def complSingleWord : List α → List (StarProduct α)
  | [] => []
  | a :: b =>
    let av := StarProduct.starAtoms (avoidSet a) (avoidSet_isLowerSet a)
    let above := (FinEnum.toList α).filter (fun c => decide (a ≤ c))
    av :: (above.flatMap fun c => (complSingleWord b).map fun P => av ++ [AtomicExpr.opt c] ++ P)

/-- Correctness of `complSingleWord`: the union of its `*`-products is `{w | ¬ (b ⪯* w)}`. -/
theorem complSingleWord_spec (b : List α) :
    {w : List α | ¬ List.SublistForall₂ (· ≤ ·) b w} =
      ⋃ P ∈ complSingleWord b, {w : List α | w ∈ StarProduct.lang P} := by
  induction b with
  | nil =>
    ext w
    rw [Set.mem_ofPred_eq, mem_biUnion_langSet]
    constructor
    · intro h; exact absurd List.SublistForall₂.nil h
    · rintro ⟨_, h, _⟩; simp [complSingleWord] at h
  | cons a b ih =>
    ext w
    rw [Set.mem_ofPred_eq, mem_biUnion_langSet]
    let av := StarProduct.starAtoms (avoidSet a) (avoidSet_isLowerSet a)
    have hav : StarProduct.lang av = {u : List α | ∀ x ∈ u, ¬ (a ≤ x)} := by
      rw [StarProduct.lang_starAtoms]
      ext u
      simp [mem_avoidSet_iff]
    constructor
    · intro hnot
      by_cases hex : ∃ c ∈ w, a ≤ c
      · obtain ⟨u, c, v, rfl, hu, hac⟩ := split_first_ge a w hex
        have hnot_b : ¬ List.SublistForall₂ (· ≤ ·) b v := by
          intro hbv
          apply hnot
          have h1 : List.SublistForall₂ (· ≤ ·) (a :: b) (c :: v) :=
            List.SublistForall₂.cons hac hbv
          exact List.SublistForall₂.is_trans.trans _ _ _ h1
            (Subword.sublistForall₂_append_right u (c :: v))
        have hv_mem : v ∈ ⋃ P ∈ complSingleWord b, langSet P := by
          rw [← ih]; exact hnot_b
        obtain ⟨P, hP, hvP⟩ := mem_biUnion_langSet.mp hv_mem
        refine ⟨av ++ [AtomicExpr.opt c] ++ P, ?_, ?_⟩
        · simp only [complSingleWord, List.mem_cons, List.mem_flatMap, List.mem_map,
            List.mem_filter, FinEnum.mem_toList, true_and, decide_eq_true_eq]
          exact Or.inr ⟨c, hac, P, hP, rfl⟩
        · rw [StarProduct.lang_append, StarProduct.lang_append]
          have hu' : u ∈ StarProduct.lang av := by rw [hav]; exact hu
          have hc' : [c] ∈ StarProduct.lang [AtomicExpr.opt c] := by
            simp only [StarProduct.lang_cons, StarProduct.lang_nil, mul_one,
              AtomicExpr.mem_lang_opt]
            exact Or.inr ⟨c, le_rfl, rfl⟩
          have huc : u ++ [c] ∈ StarProduct.lang av * StarProduct.lang [AtomicExpr.opt c] :=
            Language.append_mem_mul hu' hc'
          have hucv : (u ++ [c]) ++ v ∈
              StarProduct.lang av * StarProduct.lang [AtomicExpr.opt c] * StarProduct.lang P :=
            Language.append_mem_mul huc hvP
          simpa [List.append_assoc] using hucv
      · push Not at hex
        refine ⟨av, List.mem_cons_self, ?_⟩
        rw [hav]
        exact hex
    · rintro ⟨Q, hQ, hwQ⟩ hab
      simp only [complSingleWord, List.mem_cons, List.mem_flatMap, List.mem_map,
        List.mem_filter, FinEnum.mem_toList, true_and, decide_eq_true_eq] at hQ
      rcases hQ with rfl | ⟨c, _, P, hP, rfl⟩
      · rw [hav] at hwQ
        obtain ⟨x, hxw, hax⟩ := exists_ge_mem_of_cons_sublistForall₂ hab
        exact hwQ x hxw hax
      · rw [StarProduct.lang_append, StarProduct.lang_append] at hwQ
        obtain ⟨ux, hux, v, hvP, rfl⟩ := Language.mem_mul.mp hwQ
        obtain ⟨u, hu, x, hx, rfl⟩ := Language.mem_mul.mp hux
        rw [hav] at hu
        rw [List.append_assoc] at hab
        obtain ⟨p₁, p₂, hp_eq, hp₁, hp₂⟩ := Subword.sublistForall₂_append_right_iff.mp hab
        cases p₁ with
        | nil =>
          simp only [List.nil_append] at hp_eq
          rw [← hp_eq] at hp₂
          have hv_not : ¬ List.SublistForall₂ (· ≤ ·) b v := by
            have : v ∈ ⋃ R ∈ complSingleWord b, langSet R :=
              mem_biUnion_langSet.mpr ⟨P, hP, hvP⟩
            rwa [← ih] at this
          simp only [StarProduct.lang_cons, StarProduct.lang_nil, mul_one,
            AtomicExpr.mem_lang_opt] at hx
          rcases hx with rfl | ⟨d, _, rfl⟩
          · simp only [List.nil_append] at hp₂
            exact hv_not (List.SublistForall₂.is_trans.trans b (a :: b) v
              (List.tail_sublistForall₂_self (a :: b)) hp₂)
          · simp only [List.cons_append, List.nil_append] at hp₂
            cases hp₂ with
            | cons _ hbv => exact hv_not hbv
            | cons_right habv =>
              exact hv_not (List.SublistForall₂.is_trans.trans b (a :: b) v
                (List.tail_sublistForall₂_self (a :: b)) habv)
        | cons a' p₁' =>
          simp only [List.cons_append, List.cons.injEq] at hp_eq
          rcases hp_eq with ⟨rfl, _⟩
          obtain ⟨d, hdu, had⟩ := exists_ge_mem_of_cons_sublistForall₂ hp₁
          exact hu d hdu had

/-- Computable rewriting of the intersection of two `*`-products into a finite union of
`*`-products (Goubault-Larrecq 2020, Lemma 4.16; `main.tex` lines 394–397). -/
def interStarProducts : StarProduct α → StarProduct α → List (StarProduct α)
  | [], _ => [[]]
  | _ :: _, [] => [[]]
  | AtomicExpr.opt a :: P, AtomicExpr.opt b :: Q =>
    interStarProducts P (AtomicExpr.opt b :: Q) ++
      interStarProducts (AtomicExpr.opt a :: P) Q ++
      (((FinEnum.toList α).filter (fun c => decide (c ≤ a ∧ c ≤ b))).flatMap fun c =>
        (interStarProducts P Q).map (AtomicExpr.opt c :: ·))
  | AtomicExpr.star S hS hLS :: P, AtomicExpr.opt b :: Q =>
    interStarProducts P (AtomicExpr.opt b :: Q) ++
      interStarProducts (AtomicExpr.star S hS hLS :: P) Q ++
      (((FinEnum.toList α).filter (fun c => decide (c ∈ S ∧ c ≤ b))).flatMap fun c =>
        (interStarProducts (AtomicExpr.star S hS hLS :: P) Q).map (AtomicExpr.opt c :: ·))
  | AtomicExpr.opt a :: P, AtomicExpr.star T hT hLT :: Q =>
    interStarProducts P (AtomicExpr.star T hT hLT :: Q) ++
      interStarProducts (AtomicExpr.opt a :: P) Q ++
      (((FinEnum.toList α).filter (fun c => decide (c ≤ a ∧ c ∈ T))).flatMap fun c =>
        (interStarProducts P (AtomicExpr.star T hT hLT :: Q)).map (AtomicExpr.opt c :: ·))
  | AtomicExpr.star S hS hLS :: P, AtomicExpr.star T hT hLT :: Q =>
    let st := StarProduct.starAtoms (S ∩ T) (by rw [Finset.coe_inter]; exact hLS.inter hLT)
    (interStarProducts P (AtomicExpr.star T hT hLT :: Q) ++
      interStarProducts (AtomicExpr.star S hS hLS :: P) Q).map (st ++ ·)
termination_by P Q => P.length + Q.length

/-- Correctness of `interStarProducts`: the union of its outputs equals `P.lang ⊓ Q.lang`. -/
theorem interStarProducts_spec (P Q : StarProduct α) :
    (StarProduct.lang P ⊓ StarProduct.lang Q : Language α) =
      ⋃ R ∈ interStarProducts P Q, {w : List α | w ∈ StarProduct.lang R} := by
  have haux : ∀ n : ℕ, ∀ P Q : StarProduct α, P.length + Q.length = n →
      (StarProduct.lang P ⊓ StarProduct.lang Q : Language α) =
        ⋃ R ∈ interStarProducts P Q, langSet R := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P Q hlen
      cases P with
      | nil =>
        ext w
        change w ∈ StarProduct.lang [] ∧ w ∈ StarProduct.lang Q ↔
          w ∈ ⋃ R ∈ interStarProducts [] Q, langSet R
        rw [mem_biUnion_langSet, StarProduct.lang_nil]
        simp only [interStarProducts, List.mem_singleton, exists_eq_left, StarProduct.lang_nil]
        constructor
        · exact And.left
        · intro hw
          have hw' : w = [] := (Language.mem_one w).mp hw
          exact ⟨hw, hw' ▸ StarProduct.nil_mem_lang Q⟩
      | cons A P =>
        cases Q with
        | nil =>
          ext w
          change w ∈ StarProduct.lang (A :: P) ∧ w ∈ StarProduct.lang [] ↔
            w ∈ ⋃ R ∈ interStarProducts (A :: P) [], langSet R
          rw [mem_biUnion_langSet, StarProduct.lang_nil]
          simp only [interStarProducts, List.mem_singleton, exists_eq_left, StarProduct.lang_nil]
          constructor
          · exact And.right
          · intro hw
            have hw' : w = [] := (Language.mem_one w).mp hw
            exact ⟨hw' ▸ StarProduct.nil_mem_lang (A :: P), hw⟩
        | cons B Q =>
          have ih₁ : (StarProduct.lang P ⊓ StarProduct.lang (B :: Q) : Language α) =
              ⋃ R ∈ interStarProducts P (B :: Q), langSet R :=
            ih (P.length + (B :: Q).length)
              (by simp only [List.length_cons] at hlen ⊢; omega) P (B :: Q) rfl
          have ih₂ : (StarProduct.lang (A :: P) ⊓ StarProduct.lang Q : Language α) =
              ⋃ R ∈ interStarProducts (A :: P) Q, langSet R :=
            ih ((A :: P).length + Q.length)
              (by simp only [List.length_cons] at hlen ⊢; omega) (A :: P) Q rfl
          have ih₃ : (StarProduct.lang P ⊓ StarProduct.lang Q : Language α) =
              ⋃ R ∈ interStarProducts P Q, langSet R :=
            ih (P.length + Q.length)
              (by simp only [List.length_cons] at hlen ⊢; omega) P Q rfl
          cases A with
          | opt a =>
            cases B with
            | opt b =>
              ext w
              change w ∈ StarProduct.lang (AtomicExpr.opt a :: P) ∧
                  w ∈ StarProduct.lang (AtomicExpr.opt b :: Q) ↔
                w ∈ ⋃ R ∈ interStarProducts (AtomicExpr.opt a :: P) (AtomicExpr.opt b :: Q),
                  langSet R
              rw [mem_biUnion_langSet]
              simp only [interStarProducts, List.mem_append, List.mem_flatMap, List.mem_map,
                List.mem_filter, FinEnum.mem_toList, true_and, decide_eq_true_eq]
              constructor
              · rintro ⟨hwP, hwQ⟩
                rw [StarProduct.lang_cons] at hwP hwQ
                obtain ⟨x₁, hx₁, y₁, hy₁, heq₁⟩ := Language.mem_mul.mp hwP
                obtain ⟨x₂, hx₂, y₂, hy₂, heq₂⟩ := Language.mem_mul.mp hwQ
                rw [AtomicExpr.mem_lang_opt] at hx₁ hx₂
                rcases hx₁ with rfl | ⟨c₁, hc₁, rfl⟩
                · simp only [List.nil_append] at heq₁
                  subst heq₁
                  have hmem : y₁ ∈ ⋃ R ∈ interStarProducts P (AtomicExpr.opt b :: Q),
                      langSet R := by
                    rw [← ih₁]; exact ⟨hy₁, by rwa [StarProduct.lang_cons]⟩
                  obtain ⟨R, hR, hyR⟩ := mem_biUnion_langSet.mp hmem
                  exact ⟨R, Or.inl (Or.inl hR), hyR⟩
                · rcases hx₂ with rfl | ⟨c₂, hc₂, rfl⟩
                  · simp only [List.nil_append] at heq₂
                    subst heq₂
                    have hmem : y₂ ∈ ⋃ R ∈ interStarProducts (AtomicExpr.opt a :: P) Q,
                        langSet R := by
                      rw [← ih₂]; exact ⟨by rwa [StarProduct.lang_cons], hy₂⟩
                    obtain ⟨R, hR, hyR⟩ := mem_biUnion_langSet.mp hmem
                    exact ⟨R, Or.inl (Or.inr hR), hyR⟩
                  · simp only [List.cons_append, List.nil_append] at heq₁ heq₂
                    have heq : c₁ :: y₁ = c₂ :: y₂ := heq₁.trans heq₂.symm
                    injection heq with hc hy
                    subst hc; subst hy; subst heq₁
                    have hmem : y₁ ∈ ⋃ R ∈ interStarProducts P Q, langSet R := by
                      rw [← ih₃]; exact ⟨hy₁, hy₂⟩
                    obtain ⟨R, hR, hyR⟩ := mem_biUnion_langSet.mp hmem
                    refine ⟨AtomicExpr.opt c₁ :: R, Or.inr ⟨c₁, ⟨hc₁, hc₂⟩, R, hR, rfl⟩, ?_⟩
                    rw [StarProduct.lang_cons]
                    exact Language.append_mem_mul
                      (AtomicExpr.mem_lang_opt.mpr (Or.inr ⟨c₁, le_rfl, rfl⟩)) hyR
              · rintro ⟨R, (hR | hR) | ⟨c, ⟨hca, hcb⟩, R', hR', rfl⟩, hwR⟩
                · have hmem : w ∈ (StarProduct.lang P ⊓
                      StarProduct.lang (AtomicExpr.opt b :: Q) : Language α) := by
                    rw [ih₁]; exact mem_biUnion_langSet.mpr ⟨R, hR, hwR⟩
                  refine ⟨?_, hmem.2⟩
                  rw [StarProduct.lang_cons]
                  simpa using Language.append_mem_mul (AtomicExpr.nil_mem_lang (.opt a)) hmem.1
                · have hmem : w ∈ (StarProduct.lang (AtomicExpr.opt a :: P) ⊓
                      StarProduct.lang Q : Language α) := by
                    rw [ih₂]; exact mem_biUnion_langSet.mpr ⟨R, hR, hwR⟩
                  refine ⟨hmem.1, ?_⟩
                  rw [StarProduct.lang_cons]
                  simpa using Language.append_mem_mul (AtomicExpr.nil_mem_lang (.opt b)) hmem.2
                · rw [StarProduct.lang_cons] at hwR
                  obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hwR
                  have hmem : y ∈ (StarProduct.lang P ⊓ StarProduct.lang Q : Language α) := by
                    rw [ih₃]; exact mem_biUnion_langSet.mpr ⟨R', hR', hy⟩
                  rw [AtomicExpr.mem_lang_opt] at hx
                  rcases hx with rfl | ⟨d, hdc, rfl⟩
                  · rw [StarProduct.lang_cons, StarProduct.lang_cons]
                    constructor
                    · simpa using Language.append_mem_mul (AtomicExpr.nil_mem_lang (.opt a)) hmem.1
                    · simpa using Language.append_mem_mul
                        (AtomicExpr.nil_mem_lang (.opt b)) hmem.2
                  · rw [StarProduct.lang_cons, StarProduct.lang_cons]
                    exact ⟨Language.append_mem_mul
                        (AtomicExpr.mem_lang_opt.mpr (Or.inr ⟨d, hdc.trans hca, rfl⟩)) hmem.1,
                      Language.append_mem_mul
                        (AtomicExpr.mem_lang_opt.mpr (Or.inr ⟨d, hdc.trans hcb, rfl⟩)) hmem.2⟩
            | star T hT hLT =>
              ext w
              change w ∈ StarProduct.lang (AtomicExpr.opt a :: P) ∧
                  w ∈ StarProduct.lang (AtomicExpr.star T hT hLT :: Q) ↔
                w ∈ ⋃ R ∈ interStarProducts (AtomicExpr.opt a :: P) (AtomicExpr.star T hT hLT :: Q),
                  langSet R
              rw [mem_biUnion_langSet]
              simp only [interStarProducts, List.mem_append, List.mem_flatMap, List.mem_map,
                List.mem_filter, FinEnum.mem_toList, true_and, decide_eq_true_eq]
              constructor
              · rintro ⟨hwP, hwQ⟩
                rw [StarProduct.lang_cons] at hwP hwQ
                obtain ⟨x₁, hx₁, y₁, hy₁, heq₁⟩ := Language.mem_mul.mp hwP
                obtain ⟨x₂, hx₂, y₂, hy₂, heq₂⟩ := Language.mem_mul.mp hwQ
                rw [AtomicExpr.mem_lang_opt] at hx₁
                rw [AtomicExpr.mem_lang_star] at hx₂
                rcases hx₁ with rfl | ⟨c₁, hc₁, rfl⟩
                · simp only [List.nil_append] at heq₁
                  subst heq₁
                  have hmem : y₁ ∈ ⋃ R ∈ interStarProducts P (AtomicExpr.star T hT hLT :: Q),
                      langSet R := by
                    rw [← ih₁]; exact ⟨hy₁, by rwa [StarProduct.lang_cons]⟩
                  obtain ⟨R, hR, hyR⟩ := mem_biUnion_langSet.mp hmem
                  exact ⟨R, Or.inl (Or.inl hR), hyR⟩
                · cases x₂ with
                  | nil =>
                    simp only [List.nil_append] at heq₂
                    subst heq₂
                    have hmem : y₂ ∈ ⋃ R ∈ interStarProducts (AtomicExpr.opt a :: P) Q,
                        langSet R := by
                      rw [← ih₂]; exact ⟨by rwa [StarProduct.lang_cons], hy₂⟩
                    obtain ⟨R, hR, hyR⟩ := mem_biUnion_langSet.mp hmem
                    exact ⟨R, Or.inl (Or.inr hR), hyR⟩
                  | cons c₂ x₂' =>
                    simp only [List.cons_append, List.nil_append] at heq₁ heq₂
                    have heq : c₁ :: y₁ = c₂ :: (x₂' ++ y₂) := heq₁.trans heq₂.symm
                    injection heq with hc hy
                    subst hc; subst heq₁
                    have hcT : c₁ ∈ T := hx₂ c₁ List.mem_cons_self
                    have hyQ : y₁ ∈ StarProduct.lang (AtomicExpr.star T hT hLT :: Q) := by
                      rw [hy, StarProduct.lang_cons]
                      exact Language.append_mem_mul
                        (AtomicExpr.mem_lang_star.mpr
                          (fun d hd => hx₂ d (List.mem_cons_of_mem c₁ hd))) hy₂
                    have hmem : y₁ ∈ ⋃ R ∈ interStarProducts P (AtomicExpr.star T hT hLT :: Q),
                        langSet R := by
                      rw [← ih₁]; exact ⟨hy₁, hyQ⟩
                    obtain ⟨R, hR, hyR⟩ := mem_biUnion_langSet.mp hmem
                    refine ⟨AtomicExpr.opt c₁ :: R, Or.inr ⟨c₁, ⟨hc₁, hcT⟩, R, hR, rfl⟩, ?_⟩
                    rw [StarProduct.lang_cons]
                    exact Language.append_mem_mul
                      (AtomicExpr.mem_lang_opt.mpr (Or.inr ⟨c₁, le_rfl, rfl⟩)) hyR
              · rintro ⟨R, (hR | hR) | ⟨c, ⟨hca, hcT⟩, R', hR', rfl⟩, hwR⟩
                · have hmem : w ∈ (StarProduct.lang P ⊓
                      StarProduct.lang (AtomicExpr.star T hT hLT :: Q) : Language α) := by
                    rw [ih₁]; exact mem_biUnion_langSet.mpr ⟨R, hR, hwR⟩
                  refine ⟨?_, hmem.2⟩
                  rw [StarProduct.lang_cons]
                  simpa using Language.append_mem_mul (AtomicExpr.nil_mem_lang (.opt a)) hmem.1
                · have hmem : w ∈ (StarProduct.lang (AtomicExpr.opt a :: P) ⊓
                      StarProduct.lang Q : Language α) := by
                    rw [ih₂]; exact mem_biUnion_langSet.mpr ⟨R, hR, hwR⟩
                  refine ⟨hmem.1, ?_⟩
                  rw [StarProduct.lang_cons]
                  simpa using Language.append_mem_mul
                    (AtomicExpr.nil_mem_lang (.star T hT hLT)) hmem.2
                · rw [StarProduct.lang_cons] at hwR
                  obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hwR
                  have hmem : y ∈ (StarProduct.lang P ⊓
                      StarProduct.lang (AtomicExpr.star T hT hLT :: Q) : Language α) := by
                    rw [ih₁]; exact mem_biUnion_langSet.mpr ⟨R', hR', hy⟩
                  have hmem2 := hmem.2
                  rw [StarProduct.lang_cons] at hmem2
                  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hmem2
                  rw [AtomicExpr.mem_lang_star] at hu
                  rw [AtomicExpr.mem_lang_opt] at hx
                  rcases hx with rfl | ⟨d, hdc, rfl⟩
                  · rw [StarProduct.lang_cons, StarProduct.lang_cons]
                    constructor
                    · simpa using Language.append_mem_mul (AtomicExpr.nil_mem_lang (.opt a)) hmem.1
                    · simpa using Language.append_mem_mul (AtomicExpr.mem_lang_star.mpr hu) hv
                  · have hdT : d ∈ T := hLT hdc hcT
                    rw [StarProduct.lang_cons, StarProduct.lang_cons]
                    refine ⟨Language.append_mem_mul
                        (AtomicExpr.mem_lang_opt.mpr (Or.inr ⟨d, hdc.trans hca, rfl⟩)) hmem.1, ?_⟩
                    have hdu : ∀ z ∈ d :: u, z ∈ T := by
                      intro z hz
                      rcases List.mem_cons.mp hz with rfl | hz'
                      · exact hdT
                      · exact hu z hz'
                    simpa [List.cons_append] using Language.append_mem_mul
                      (AtomicExpr.mem_lang_star.mpr hdu) hv
          | star S hS hLS =>
            cases B with
            | opt b =>
              ext w
              change w ∈ StarProduct.lang (AtomicExpr.star S hS hLS :: P) ∧
                  w ∈ StarProduct.lang (AtomicExpr.opt b :: Q) ↔
                w ∈ ⋃ R ∈ interStarProducts (AtomicExpr.star S hS hLS :: P) (AtomicExpr.opt b :: Q),
                  langSet R
              rw [mem_biUnion_langSet]
              simp only [interStarProducts, List.mem_append, List.mem_flatMap, List.mem_map,
                List.mem_filter, FinEnum.mem_toList, true_and, decide_eq_true_eq]
              constructor
              · rintro ⟨hwP, hwQ⟩
                rw [StarProduct.lang_cons] at hwP hwQ
                obtain ⟨x₁, hx₁, y₁, hy₁, heq₁⟩ := Language.mem_mul.mp hwP
                obtain ⟨x₂, hx₂, y₂, hy₂, heq₂⟩ := Language.mem_mul.mp hwQ
                rw [AtomicExpr.mem_lang_star] at hx₁
                rw [AtomicExpr.mem_lang_opt] at hx₂
                cases x₁ with
                | nil =>
                  simp only [List.nil_append] at heq₁
                  subst heq₁
                  have hmem : y₁ ∈ ⋃ R ∈ interStarProducts P (AtomicExpr.opt b :: Q),
                      langSet R := by
                    rw [← ih₁]; exact ⟨hy₁, by rwa [StarProduct.lang_cons]⟩
                  obtain ⟨R, hR, hyR⟩ := mem_biUnion_langSet.mp hmem
                  exact ⟨R, Or.inl (Or.inl hR), hyR⟩
                | cons c₁ x₁' =>
                  rcases hx₂ with rfl | ⟨c₂, hc₂, rfl⟩
                  · simp only [List.nil_append] at heq₂
                    subst heq₂
                    have hmem : y₂ ∈ ⋃ R ∈ interStarProducts (AtomicExpr.star S hS hLS :: P) Q,
                        langSet R := by
                      rw [← ih₂]; exact ⟨by rwa [StarProduct.lang_cons], hy₂⟩
                    obtain ⟨R, hR, hyR⟩ := mem_biUnion_langSet.mp hmem
                    exact ⟨R, Or.inl (Or.inr hR), hyR⟩
                  · simp only [List.cons_append, List.nil_append] at heq₁ heq₂
                    have heq : c₁ :: (x₁' ++ y₁) = c₂ :: y₂ := heq₁.trans heq₂.symm
                    injection heq with hc hy
                    subst hc; subst heq₂
                    have hcS : c₁ ∈ S := hx₁ c₁ List.mem_cons_self
                    have hyP : y₂ ∈ StarProduct.lang (AtomicExpr.star S hS hLS :: P) := by
                      rw [← hy, StarProduct.lang_cons]
                      exact Language.append_mem_mul
                        (AtomicExpr.mem_lang_star.mpr
                          (fun d hd => hx₁ d (List.mem_cons_of_mem c₁ hd))) hy₁
                    have hmem : y₂ ∈ ⋃ R ∈ interStarProducts (AtomicExpr.star S hS hLS :: P) Q,
                        langSet R := by
                      rw [← ih₂]; exact ⟨hyP, hy₂⟩
                    obtain ⟨R, hR, hyR⟩ := mem_biUnion_langSet.mp hmem
                    refine ⟨AtomicExpr.opt c₁ :: R, Or.inr ⟨c₁, ⟨hcS, hc₂⟩, R, hR, rfl⟩, ?_⟩
                    rw [StarProduct.lang_cons]
                    exact Language.append_mem_mul
                      (AtomicExpr.mem_lang_opt.mpr (Or.inr ⟨c₁, le_rfl, rfl⟩)) hyR
              · rintro ⟨R, (hR | hR) | ⟨c, ⟨hcS, hcb⟩, R', hR', rfl⟩, hwR⟩
                · have hmem : w ∈ (StarProduct.lang P ⊓
                      StarProduct.lang (AtomicExpr.opt b :: Q) : Language α) := by
                    rw [ih₁]; exact mem_biUnion_langSet.mpr ⟨R, hR, hwR⟩
                  refine ⟨?_, hmem.2⟩
                  rw [StarProduct.lang_cons]
                  simpa using Language.append_mem_mul
                    (AtomicExpr.nil_mem_lang (.star S hS hLS)) hmem.1
                · have hmem : w ∈ (StarProduct.lang (AtomicExpr.star S hS hLS :: P) ⊓
                      StarProduct.lang Q : Language α) := by
                    rw [ih₂]; exact mem_biUnion_langSet.mpr ⟨R, hR, hwR⟩
                  refine ⟨hmem.1, ?_⟩
                  rw [StarProduct.lang_cons]
                  simpa using Language.append_mem_mul (AtomicExpr.nil_mem_lang (.opt b)) hmem.2
                · rw [StarProduct.lang_cons] at hwR
                  obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hwR
                  have hmem : y ∈ (StarProduct.lang (AtomicExpr.star S hS hLS :: P) ⊓
                      StarProduct.lang Q : Language α) := by
                    rw [ih₂]; exact mem_biUnion_langSet.mpr ⟨R', hR', hy⟩
                  have hmem1 := hmem.1
                  rw [StarProduct.lang_cons] at hmem1
                  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hmem1
                  rw [AtomicExpr.mem_lang_star] at hu
                  rw [AtomicExpr.mem_lang_opt] at hx
                  rcases hx with rfl | ⟨d, hdc, rfl⟩
                  · rw [StarProduct.lang_cons, StarProduct.lang_cons]
                    constructor
                    · simpa using Language.append_mem_mul (AtomicExpr.mem_lang_star.mpr hu) hv
                    · simpa using Language.append_mem_mul
                        (AtomicExpr.nil_mem_lang (.opt b)) hmem.2
                  · have hdS : d ∈ S := hLS hdc hcS
                    rw [StarProduct.lang_cons, StarProduct.lang_cons]
                    refine ⟨?_, Language.append_mem_mul
                        (AtomicExpr.mem_lang_opt.mpr (Or.inr ⟨d, hdc.trans hcb, rfl⟩)) hmem.2⟩
                    have hdu : ∀ z ∈ d :: u, z ∈ S := by
                      intro z hz
                      rcases List.mem_cons.mp hz with rfl | hz'
                      · exact hdS
                      · exact hu z hz'
                    simpa [List.cons_append] using Language.append_mem_mul
                      (AtomicExpr.mem_lang_star.mpr hdu) hv
            | star T hT hLT =>
              let st := StarProduct.starAtoms (S ∩ T)
                (by rw [Finset.coe_inter]; exact hLS.inter hLT)
              have hst : StarProduct.lang st = {u : List α | ∀ c ∈ u, c ∈ S ∧ c ∈ T} := by
                rw [StarProduct.lang_starAtoms]
                ext u
                simp
              ext w
              change w ∈ StarProduct.lang (AtomicExpr.star S hS hLS :: P) ∧
                  w ∈ StarProduct.lang (AtomicExpr.star T hT hLT :: Q) ↔
                w ∈ ⋃ R ∈ interStarProducts (AtomicExpr.star S hS hLS :: P)
                  (AtomicExpr.star T hT hLT :: Q), langSet R
              rw [mem_biUnion_langSet]
              simp only [interStarProducts, List.mem_map, List.mem_append]
              constructor
              · rintro ⟨hwP, hwQ⟩
                rw [StarProduct.lang_cons] at hwP hwQ
                obtain ⟨u₁, hu₁, v₁, hv₁, heq₁⟩ := Language.mem_mul.mp hwP
                obtain ⟨u₂, hu₂, v₂, hv₂, heq₂⟩ := Language.mem_mul.mp hwQ
                rw [AtomicExpr.mem_lang_star] at hu₁ hu₂
                rcases append_eq_append_split (heq₁.trans heq₂.symm) with
                  ⟨z, rfl, hv₁_eq⟩ | ⟨z, rfl, hv₂_eq⟩
                · subst heq₁
                  have hu₁_st : u₁ ∈ StarProduct.lang st := by
                    rw [hst]
                    intro c hc
                    exact ⟨hu₁ c hc, hu₂ c (List.mem_append_left z hc)⟩
                  have hv₁_Q : v₁ ∈ StarProduct.lang (AtomicExpr.star T hT hLT :: Q) := by
                    rw [hv₁_eq, StarProduct.lang_cons]
                    exact Language.append_mem_mul
                      (AtomicExpr.mem_lang_star.mpr
                        (fun c hc => hu₂ c (List.mem_append_right u₁ hc))) hv₂
                  have hmem : v₁ ∈ ⋃ R ∈ interStarProducts P (AtomicExpr.star T hT hLT :: Q),
                      langSet R := by
                    rw [← ih₁]; exact ⟨hv₁, hv₁_Q⟩
                  obtain ⟨R, hR, hvR⟩ := mem_biUnion_langSet.mp hmem
                  refine ⟨st ++ R, ⟨R, Or.inl hR, rfl⟩, ?_⟩
                  rw [StarProduct.lang_append]
                  exact Language.append_mem_mul hu₁_st hvR
                · subst heq₂
                  have hu₂_st : u₂ ∈ StarProduct.lang st := by
                    rw [hst]
                    intro c hc
                    exact ⟨hu₁ c (List.mem_append_left z hc), hu₂ c hc⟩
                  have hv₂_P : v₂ ∈ StarProduct.lang (AtomicExpr.star S hS hLS :: P) := by
                    rw [hv₂_eq, StarProduct.lang_cons]
                    exact Language.append_mem_mul
                      (AtomicExpr.mem_lang_star.mpr
                        (fun c hc => hu₁ c (List.mem_append_right u₂ hc))) hv₁
                  have hmem : v₂ ∈ ⋃ R ∈ interStarProducts (AtomicExpr.star S hS hLS :: P) Q,
                      langSet R := by
                    rw [← ih₂]; exact ⟨hv₂_P, hv₂⟩
                  obtain ⟨R, hR, hvR⟩ := mem_biUnion_langSet.mp hmem
                  refine ⟨st ++ R, ⟨R, Or.inr hR, rfl⟩, ?_⟩
                  rw [StarProduct.lang_append]
                  exact Language.append_mem_mul hu₂_st hvR
              · rintro ⟨_, ⟨R, hR | hR, rfl⟩, hwR⟩
                · rw [StarProduct.lang_append] at hwR
                  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hwR
                  rw [hst] at hu
                  have hmem : v ∈ (StarProduct.lang P ⊓
                      StarProduct.lang (AtomicExpr.star T hT hLT :: Q) : Language α) := by
                    rw [ih₁]; exact mem_biUnion_langSet.mpr ⟨R, hR, hv⟩
                  have hmem2 := hmem.2
                  rw [StarProduct.lang_cons] at hmem2
                  obtain ⟨u', hu', v', hv', rfl⟩ := Language.mem_mul.mp hmem2
                  rw [AtomicExpr.mem_lang_star] at hu'
                  rw [StarProduct.lang_cons, StarProduct.lang_cons]
                  refine ⟨Language.append_mem_mul
                      (AtomicExpr.mem_lang_star.mpr (fun c hc => (hu c hc).1)) hmem.1, ?_⟩
                  have huu' : ∀ c ∈ u ++ u', c ∈ T := by
                    intro c hc
                    rcases List.mem_append.mp hc with hc' | hc'
                    · exact (hu c hc').2
                    · exact hu' c hc'
                  simpa [List.append_assoc] using Language.append_mem_mul
                    (AtomicExpr.mem_lang_star.mpr huu') hv'
                · rw [StarProduct.lang_append] at hwR
                  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hwR
                  rw [hst] at hu
                  have hmem : v ∈ (StarProduct.lang (AtomicExpr.star S hS hLS :: P) ⊓
                      StarProduct.lang Q : Language α) := by
                    rw [ih₂]; exact mem_biUnion_langSet.mpr ⟨R, hR, hv⟩
                  have hmem1 := hmem.1
                  rw [StarProduct.lang_cons] at hmem1
                  obtain ⟨u', hu', v', hv', rfl⟩ := Language.mem_mul.mp hmem1
                  rw [AtomicExpr.mem_lang_star] at hu'
                  rw [StarProduct.lang_cons, StarProduct.lang_cons]
                  refine ⟨?_, Language.append_mem_mul
                      (AtomicExpr.mem_lang_star.mpr (fun c hc => (hu c hc).2)) hmem.2⟩
                  have huu' : ∀ c ∈ u ++ u', c ∈ S := by
                    intro c hc
                    rcases List.mem_append.mp hc with hc' | hc'
                    · exact (hu c hc').1
                    · exact hu' c hc'
                  simpa [List.append_assoc] using Language.append_mem_mul
                    (AtomicExpr.mem_lang_star.mpr huu') hv'
  exact haux (P.length + Q.length) P Q rfl

/-- Computable decomposition of `(↑B)ᶜ` for a finite list of words `B` as a finite union of
`*`-products (`main.tex` lines 381–398). -/
def complFiniteBasis : List (List α) → List (StarProduct α)
  | [] => [StarProduct.univ]
  | b :: B =>
    (complSingleWord b).flatMap fun P =>
      (complFiniteBasis B).flatMap fun Q => interStarProducts P Q

/-- Correctness of `complFiniteBasis`: the union of its `*`-products equals `(↑B)ᶜ`. -/
theorem complFiniteBasis_spec (B : List (List α)) :
    (upperClosure (Subword.ofList '' {w | w ∈ B}) : Set (Subword α))ᶜ =
      ⋃ P ∈ complFiniteBasis B, (Subword.ofList '' (StarProduct.lang P : Set (List α))) := by
  induction B with
  | nil =>
    ext ⟨w⟩
    rw [Set.mem_iUnion₂]
    constructor
    · intro _
      refine ⟨StarProduct.univ, List.mem_singleton_self _, w, ?_, rfl⟩
      rw [StarProduct.lang_univ]
      trivial
    · intro _ h
      obtain ⟨_, ⟨_, hmem, _⟩, _⟩ := h
      cases hmem
  | cons b B ih =>
    ext ⟨w⟩
    have hsplit : Subword.ofList w ∈
        (upperClosure (Subword.ofList '' {u | u ∈ b :: B}) : Set (Subword α))ᶜ ↔
        ¬ List.SublistForall₂ (· ≤ ·) b w ∧
          Subword.ofList w ∈ (upperClosure (Subword.ofList '' {u | u ∈ B}) : Set (Subword α))ᶜ := by
      simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure, Set.mem_image,
        Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · intro h
        refine ⟨fun hbw => h ⟨Subword.ofList b, ⟨b, Or.inl rfl, rfl⟩, hbw⟩, ?_⟩
        rintro ⟨_, ⟨u, hu, rfl⟩, huw⟩
        exact h ⟨Subword.ofList u, ⟨u, Or.inr hu, rfl⟩, huw⟩
      · rintro ⟨h1, h2⟩ ⟨_, ⟨u, rfl | hu, rfl⟩, huw⟩
        · exact h1 huw
        · exact h2 ⟨Subword.ofList u, ⟨u, hu, rfl⟩, huw⟩
    change Subword.ofList w ∈ _ ↔ _
    rw [hsplit, ih]
    have hsingle : ¬ List.SublistForall₂ (· ≤ ·) b w ↔
        w ∈ ⋃ P ∈ complSingleWord b, langSet P := by
      rw [← complSingleWord_spec b]; rfl
    rw [hsingle]
    constructor
    · rintro ⟨hw₁, hw₂⟩
      obtain ⟨P, hP, hwP⟩ := mem_biUnion_langSet.mp hw₁
      obtain ⟨Q, hQ, ⟨w', hw'Q, heq⟩⟩ := Set.mem_iUnion₂.mp hw₂
      have hww' : w' = w := congrArg Subword.toList heq
      rw [hww'] at hw'Q
      have hmem : w ∈ ⋃ R ∈ interStarProducts P Q, langSet R := by
        rw [← interStarProducts_spec P Q]; exact ⟨hwP, hw'Q⟩
      obtain ⟨R, hR, hwR⟩ := mem_biUnion_langSet.mp hmem
      refine Set.mem_iUnion₂.mpr ⟨R, ?_, ⟨w, hwR, rfl⟩⟩
      simp only [complFiniteBasis, List.mem_flatMap]
      exact ⟨P, hP, Q, hQ, hR⟩
    · intro hw
      obtain ⟨R, hR, ⟨w', hw'R, heq⟩⟩ := Set.mem_iUnion₂.mp hw
      have hww' : w' = w := congrArg Subword.toList heq
      rw [hww'] at hw'R
      simp only [complFiniteBasis, List.mem_flatMap] at hR
      obtain ⟨P, hP, Q, hQ, hRPQ⟩ := hR
      have hmem : w ∈ (StarProduct.lang P ⊓ StarProduct.lang Q : Language α) := by
        rw [interStarProducts_spec P Q]; exact mem_biUnion_langSet.mpr ⟨R, hRPQ, hw'R⟩
      exact ⟨mem_biUnion_langSet.mpr ⟨P, hP, hmem.1⟩,
        Set.mem_iUnion₂.mpr ⟨Q, hQ, ⟨w, hmem.2, rfl⟩⟩⟩

end Preorder

end EffectiveComplement

/-! ### Characterization of ideals of `(α*, ⪯*)` as `*`-products -/

/-- **Goubault-Larrecq 2020, Theorem 4.11** (`main.tex` lines 291–302): for a finite quasi-ordered
alphabet `(α, ≤)`, the ideals of `(Subword α, ≤)` are precisely the languages specified by
`*`-products. -/
theorem isIdeal_subword_iff_exists_starProduct {α : Type u} [Finite α] [Preorder α]
    {I : Set (Subword α)} :
    Order.IsIdeal I ↔
      ∃ P : StarProduct α, I = Subword.ofList '' (StarProduct.lang P : Set (List α)) := by
  constructor
  · intro hI
    classical
    have : Fintype α := Fintype.ofFinite α
    have : FinEnum α := FinEnum.ofEquiv (Fin (Fintype.card α)) (Fintype.equivFin α)
    have hWQO : WellQuasiOrderedLE (Subword α) := Subword.finite_wellQuasiOrderedLE
    have hU : IsUpperSet Iᶜ := isUpperSet_compl.mpr hI.IsLowerSet
    obtain ⟨B, hBfin, hB⟩ :=
      wellQuasiOrderedLE_iff_forall_exists_finite_basis.mp hWQO Iᶜ hU
    have hB' : (upperClosure B : Set (Subword α)) = Iᶜ := isBasis_iff.mp hB
    let Bl : List (List α) := (hBfin.toFinset.toList).map Subword.toList
    have hBl : Subword.ofList '' {w | w ∈ Bl} = B := by
      ext ⟨w⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, Bl, List.mem_map, Finset.mem_toList,
        Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨⟨u⟩, huB, rfl⟩, heq⟩
        have : u = w := congrArg Subword.toList heq
        rwa [← this]
      · intro hwB
        exact ⟨w, ⟨⟨w⟩, hwB, rfl⟩, rfl⟩
    have hI_eq : I = ⋃ P ∈ (complFiniteBasis Bl).toFinset,
        (Subword.ofList '' (StarProduct.lang P : Set (List α))) := by
      have h1 := complFiniteBasis_spec Bl
      rw [hBl, hB', compl_compl] at h1
      rw [h1]
      ext x
      simp
    obtain ⟨P, _, hIP⟩ := isIdeal_eq_of_eq_biUnion hI
      (fun P _ => (StarProduct.isIdeal P).IsLowerSet) hI_eq
    exact ⟨P, hIP⟩
  · rintro ⟨P, rfl⟩
    exact StarProduct.isIdeal P

/-! ### Generalized Valk–Jantzen lemma (`thm:generalized-vj`) and Section 2 rewriting proof -/

/-- Effective WQO data corresponding to Goubault-Larrecq (2009), Definitions 3 and 5
(`main.tex` lines 282–285 and 382–385). -/
structure EffectiveWQO (X : Type u) [Preorder X] [DecidableLE X] where
  /-- The underlying preorder is a well quasi-order. -/
  wqo : WellQuasiOrderedLE X
  /-- Computable surjective enumeration of `X`. -/
  enum : ℕ → X
  /-- Surjectivity of `enum`. -/
  enum_surj : Function.Surjective enum
  /-- Representation type for ideals of `X`. -/
  IdlRep : Type v
  /-- Interpretation of an ideal representation as a subset of `X`. -/
  toSet : IdlRep → Set X
  /-- Every represented ideal is indeed an `Order.IsIdeal`. -/
  toSet_isIdeal : ∀ r : IdlRep, Order.IsIdeal (toSet r)
  /-- Principal ideal `↓x` for each `x : X`. -/
  principal : X → IdlRep
  /-- Correctness of `principal`. -/
  toSet_principal : ∀ x : X, toSet (principal x) = Set.Iic x
  /-- Effective complement property: decomposes `(↑B)ᶜ` into finitely many ideals. -/
  complDecomp : List X → List IdlRep
  /-- Correctness of `complDecomp`. -/
  complDecomp_spec : ∀ B : List X,
    (upperClosure ({x | x ∈ B} : Set X) : Set X)ᶜ = ⋃ r ∈ complDecomp B, toSet r

/-- Candidate basis after inspecting the first `n` enumerated elements using oracle `O`. -/
def vjPrefixBasis {X : Type u} [Preorder X] [DecidableLE X]
    (E : EffectiveWQO X) (O : E.IdlRep → Bool) (n : ℕ) : List X :=
  ((List.range n).map E.enum).filter (fun x => O (E.principal x))

private lemma vjPrefixBasis_terminates {X : Type u} [Preorder X] [DecidableLE X]
    (E : EffectiveWQO X) {U : Set X} (hU : IsUpperSet U)
    (O : E.IdlRep → Bool) (hO : ∀ r : E.IdlRep, O r = true ↔ (U ∩ E.toSet r).Nonempty) :
    ∃ n : ℕ, (E.complDecomp (vjPrefixBasis E O n)).all (fun r => !O r) = true := by
  classical
  have hWQO := E.wqo
  obtain ⟨B, hBfin, hB⟩ := wellQuasiOrderedLE_iff_forall_exists_finite_basis.mp hWQO U hU
  have hB' : (upperClosure B : Set X) = U := isBasis_iff.mp hB
  have hBsub : ∀ b ∈ B, ∃ k : ℕ, E.enum k = b := fun b _ => E.enum_surj b
  let idx : B → ℕ := fun b => Classical.choose (hBsub b.1 b.2)
  have hidx : ∀ b : B, E.enum (idx b) = b.1 := fun b => Classical.choose_spec (hBsub b.1 b.2)
  have : Finite B := hBfin.to_subtype
  have : Fintype B := Fintype.ofFinite B
  let N : ℕ := (Finset.univ.image idx).sup id + 1
  refine ⟨N, List.all_eq_true.mpr fun r hr => ?_⟩
  simp only [Bool.not_eq_true', Bool.eq_false_iff]
  intro hOr
  obtain ⟨u, huU, hur⟩ := (hO r).mp hOr
  have huB : u ∈ (upperClosure B : Set X) := by rwa [hB']
  obtain ⟨b, hbB, hbu⟩ := huB
  have hbU : b ∈ U := by rw [← hB']; exact subset_upperClosure hbB
  have hidx_lt : idx ⟨b, hbB⟩ < N := by
    have hle : idx ⟨b, hbB⟩ ≤ (Finset.univ.image idx).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem idx (Finset.mem_univ (⟨b, hbB⟩ : B)))
    omega
  have hb_in : b ∈ vjPrefixBasis E O N := by
    simp only [vjPrefixBasis, List.mem_filter, List.mem_map, List.mem_range]
    refine ⟨⟨idx ⟨b, hbB⟩, hidx_lt, hidx ⟨b, hbB⟩⟩, ?_⟩
    rw [hO, E.toSet_principal]
    exact ⟨b, hbU, le_rfl⟩
  have hu_compl : u ∈ (upperClosure ({x | x ∈ vjPrefixBasis E O N} : Set X) : Set X)ᶜ := by
    rw [E.complDecomp_spec]
    exact Set.mem_iUnion₂.mpr ⟨r, hr, hur⟩
  exact hu_compl ⟨b, hb_in, hbu⟩

/-- **Generalized Valk–Jantzen lemma** (`thm:generalized-vj`, Goubault-Larrecq 2009 Theorem 1;
`main.tex` lines 275–285): computable algorithm returning a minimal finite basis of an
upwards-closed subset `U` of an effective WQO from an ideal-intersection oracle. -/
def generalizedValkJantzen {X : Type u} [Preorder X] [DecidableLE X]
    (E : EffectiveWQO X) {U : Set X} (hU : IsUpperSet U)
    (O : E.IdlRep → Bool) (hO : ∀ r : E.IdlRep, O r = true ↔ (U ∩ E.toSet r).Nonempty) :
    List X :=
  pruneBasis (vjPrefixBasis E O (Nat.find (vjPrefixBasis_terminates E hU O hO)))

/-- Correctness of `generalizedValkJantzen`: the computed list is a duplicate-free inclusion-minimal
finite basis of `U` (`thm:generalized-vj`). -/
theorem generalizedValkJantzen_isMinimalBasis {X : Type u} [Preorder X] [DecidableLE X]
    (E : EffectiveWQO X) {U : Set X} (hU : IsUpperSet U)
    (O : E.IdlRep → Bool) (hO : ∀ r : E.IdlRep, O r = true ↔ (U ∩ E.toSet r).Nonempty) :
    IsMinimalBasis U {x | x ∈ generalizedValkJantzen E hU O hO} ∧
      (generalizedValkJantzen E hU O hO).Nodup := by
  let n := Nat.find (vjPrefixBasis_terminates E hU O hO)
  have hn : (E.complDecomp (vjPrefixBasis E O n)).all (fun r => !O r) = true :=
    Nat.find_spec (vjPrefixBasis_terminates E hU O hO)
  have hbasis : IsBasis U {x | x ∈ vjPrefixBasis E O n} := by
    rw [isBasis_iff]
    ext x
    simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb, hbx⟩
      simp only [vjPrefixBasis, List.mem_filter] at hb
      obtain ⟨y, hyU, hyb⟩ := (hO _).mp hb.2
      rw [E.toSet_principal] at hyb
      exact hU (hyb.trans hbx) hyU
    · intro hxU
      by_contra hnot
      have hx_compl : x ∈ (upperClosure ({z | z ∈ vjPrefixBasis E O n} : Set X) : Set X)ᶜ :=
        hnot
      rw [E.complDecomp_spec] at hx_compl
      obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.mp hx_compl
      have hfalse := List.all_eq_true.mp hn r hr
      have htrue : O r = true := (hO r).mpr ⟨x, hxU, hxr⟩
      simp [htrue] at hfalse
  exact ⟨pruneBasis_isMinimalBasis hbasis, pruneBasis_nodup _⟩

/-- The subword ordering `(Subword α, ≤)` over a finite quasi-ordered alphabet is an effective
WQO with `*`-products as its ideal representations. -/
def effectiveWQOSubword (α : Type u) [FinEnum α] [DecidableEq α] [Preorder α] [DecidableLE α] :
    EffectiveWQO (Subword α) where
  wqo := Subword.finite_wellQuasiOrderedLE
  enum n := Subword.ofList (enumWords n)
  enum_surj := fun ⟨w⟩ => by
    obtain ⟨n, hn⟩ := enumWords_surjective w
    exact ⟨n, Subword.ext (by rw [Subword.toList_ofList, hn])⟩
  IdlRep := StarProduct α
  toSet P := Subword.ofList '' (StarProduct.lang P : Set (List α))
  toSet_isIdeal P := StarProduct.isIdeal P
  principal w := StarProduct.downWord w.toList
  toSet_principal w := by
    ext ⟨u⟩
    simp only [Set.mem_image, StarProduct.lang_downWord, Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · rintro ⟨u', hu', heq⟩
      have : u' = u := congrArg Subword.toList heq
      rwa [← this]
    · intro hu
      exact ⟨u, hu, rfl⟩
  complDecomp B := complFiniteBasis (B.map Subword.toList)
  complDecomp_spec B := by
    have h := complFiniteBasis_spec (B.map Subword.toList)
    have heq : Subword.ofList '' {w | w ∈ B.map Subword.toList} = {x | x ∈ B} := by
      ext ⟨w⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨_, ⟨⟨u⟩, huB, rfl⟩, heq⟩
        have : u = w := congrArg Subword.toList heq
        rwa [← this]
      · intro hwB
        exact ⟨w, ⟨⟨w⟩, hwB, rfl⟩, rfl⟩
    rwa [heq] at h

/-- **Section 2 rewriting proof of `corollary:generalized-vg-words`** (`main.tex` lines 304–309 and
351–404): computes a minimal finite basis of an upwards-closed language `U ⊆ α*` from a
`*`-product intersection oracle via effective-complement rewriting. -/
def generalizedVJWordsByRewriting {α : Type u} [FinEnum α] [DecidableEq α] [Preorder α]
    [DecidableLE α] {U : Language α} (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P) :
    List (List α) :=
  (generalizedValkJantzen (effectiveWQOSubword α) hU O (fun P => by
    rw [hO P]
    simp only [effectiveWQOSubword]
    constructor
    · rintro ⟨w, hwU, hwP⟩
      exact ⟨Subword.ofList w, ⟨w, hwU, rfl⟩, ⟨w, hwP, rfl⟩⟩
    · rintro ⟨_, ⟨w, hwU, rfl⟩, ⟨w', hw'P, heq⟩⟩
      have : w' = w := congrArg Subword.toList heq
      exact ⟨w, hwU, this ▸ hw'P⟩)).map Subword.toList

/-- Correctness of `generalizedVJWordsByRewriting` (`corollary:generalized-vg-words`, Section 2). -/
theorem generalizedVJWordsByRewriting_isMinimalBasis {α : Type u} [FinEnum α] [DecidableEq α]
    [Preorder α] [DecidableLE α] {U : Language α}
    (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P) :
    IsMinimalBasis (Subword.ofList '' (U : Set (List α)))
        (Subword.ofList '' {w | w ∈ generalizedVJWordsByRewriting hU O hO}) ∧
      (generalizedVJWordsByRewriting hU O hO).Nodup := by
  have hO' : ∀ P : (effectiveWQOSubword α).IdlRep,
      O P = true ↔
        ((Subword.ofList '' (U : Set (List α))) ∩ (effectiveWQOSubword α).toSet P).Nonempty := by
    intro P
    rw [hO P]
    simp only [effectiveWQOSubword]
    constructor
    · rintro ⟨w, hwU, hwP⟩
      exact ⟨Subword.ofList w, ⟨w, hwU, rfl⟩, ⟨w, hwP, rfl⟩⟩
    · rintro ⟨_, ⟨w, hwU, rfl⟩, ⟨w', hw'P, heq⟩⟩
      have : w' = w := congrArg Subword.toList heq
      exact ⟨w, hwU, this ▸ hw'P⟩
  have hspec := generalizedValkJantzen_isMinimalBasis (effectiveWQOSubword α) hU O hO'
  have hset : Subword.ofList '' {w | w ∈ generalizedVJWordsByRewriting hU O hO} =
      {x | x ∈ generalizedValkJantzen (effectiveWQOSubword α) hU O hO'} := by
    ext ⟨w⟩
    simp only [generalizedVJWordsByRewriting, Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨⟨u⟩, hu, rfl⟩, heq⟩
      have : u = w := congrArg Subword.toList heq
      rwa [← this]
    · intro hw
      exact ⟨w, ⟨⟨w⟩, hw, rfl⟩, rfl⟩
  refine ⟨hset ▸ hspec.1, ?_⟩
  exact hspec.2.map (fun _ _ h => Subword.ext h)

end Papers.arxiv_2504_21429
