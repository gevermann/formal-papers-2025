module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.RationalQuantization
public import PaperLib.Algebra.ContinuedFractions.ReducedMatrix

import Mathlib.Tactic.FinCases

/-!
# Positive Continued Fractions and Classical Transfer Matrices

Develops positive continued fractions, parity-flipping canonical expansions of rational numbers
(`evenRegularCF` and `oddRegularCF`), classical `GL (Fin 2) ℤ` continuant transfer matrices, and
list parity splitting helpers used across the quantized continued-fraction modules.

## Main declarations

* `IsPosCF`, `isPosCF_def`, `isPosCF_ne_nil`, `isPosCF_tail`, `isPosCF_cons_iff`,
  `isOddRegularCF_iff_odd_and_isPosCF`.
* `evenOfOddPosCF`, `oddOfEvenPosCF`, `evenRegularCF`, `evenPosCF_existsUnique`,
  `oddPosCF_existsUnique`.
* `simpStepMatrixGL`, `continuantMatrixGL`, `continuantMatrix_posCF_spec`,
  `pgl2zToPGL2_continuantMatrixGL_smul_infty`.
* `list_even_split`, `list_odd_split`, `dropLast_append_singleton_eq`,
  `length_ge_two_of_even_of_cons_cons`.

## Source correspondence

* Section 2.2 (lines 662–705) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open Matrix
open scoped Matrix MatrixGroups OnePoint

/-! ### 1. Positive Continued Fractions and Canonical Parity Expansions -/

/-- A nonempty integer list `[a₁, a₂, …, aₙ]` is a positive continued fraction if `aᵢ ≥ 1` for
all `i ≥ 2` (every entry of `l.tail` is at least `1`). -/
def IsPosCF (l : List ℤ) : Prop :=
  l ≠ [] ∧ ∀ a ∈ l.tail, 1 ≤ a

theorem isPosCF_def (l : List ℤ) : IsPosCF l ↔ l ≠ [] ∧ ∀ a ∈ l.tail, 1 ≤ a := Iff.rfl

theorem isPosCF_ne_nil {l : List ℤ} (hl : IsPosCF l) : l ≠ [] := hl.1

theorem isPosCF_tail {l : List ℤ} (hl : IsPosCF l) : ∀ a ∈ l.tail, 1 ≤ a := hl.2

@[simp]
theorem isPosCF_singleton (a : ℤ) : IsPosCF [a] := ⟨List.cons_ne_nil a [], by simp⟩

theorem isPosCF_cons_iff {a : ℤ} {rest : List ℤ} :
    IsPosCF (a :: rest) ↔ ∀ x ∈ rest, 1 ≤ x := by
  simp [IsPosCF]

theorem isPosCF_append_singleton {l : List ℤ} {c : ℤ} (hl : IsPosCF l) (hc : 1 ≤ c) :
    IsPosCF (l ++ [c]) := by
  rcases l with _ | ⟨a, rest⟩
  · exact absurd rfl hl.1
  · rw [List.cons_append, isPosCF_cons_iff]
    intro x hx
    rcases List.mem_append.mp hx with hxr | hxc
    · exact (isPosCF_cons_iff.mp hl) x hxr
    · rw [List.mem_singleton.mp hxc]; exact hc

theorem isPosCF_dropLast {l : List ℤ} (hl : IsPosCF l) (hlen : 2 ≤ l.length) :
    IsPosCF l.dropLast := by
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest), isPosCF_cons_iff]
    intro x hx
    exact (isPosCF_cons_iff.mp hl) x (List.mem_of_mem_dropLast hx)

theorem isOddRegularCF_iff_odd_and_isPosCF {l : List ℤ} :
    GenContFract.IsOddRegularCF l ↔ Odd l.length ∧ IsPosCF l := by
  rcases l with _ | ⟨a, rest⟩
  · rw [GenContFract.isOddRegularCF_def, isPosCF_def]
    simp
  · rw [GenContFract.isOddRegularCF_def, isPosCF_cons_iff]
    refine ⟨fun ⟨ho, hp⟩ ↦ ⟨ho, fun x hx ↦ ?_⟩, fun ⟨ho, hp⟩ ↦ ⟨ho, fun i hi _ ↦ ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact hp (j + 1) (by simp; omega) (by omega)
    · rcases i with _ | j
      · omega
      · exact hp _ (List.getElem_mem (by simp at hi; omega))

/-- Parity-flipping map sending an odd-length positive continued fraction to its equivalent
even-length positive continued fraction via `[…, c - 1, 1]` or `[…, b + 1]`. -/
def evenOfOddPosCF : List ℤ → List ℤ
  | [] => []
  | [a] => [a - 1, 1]
  | [a, b] => [a, b]
  | [a, b, c] => if c = 1 then [a, b + 1] else [a, b, c - 1, 1]
  | [a, b, c, d] => [a, b, c, d]
  | a :: b :: c :: d :: e :: rest => a :: b :: evenOfOddPosCF (c :: d :: e :: rest)

/-- Parity-flipping map sending an even-length positive continued fraction to its equivalent
odd-length positive continued fraction via `[…, b, 1] ↦ […, b + 1]` and `[…, b] ↦ […, b - 1, 1]`.
-/
def oddOfEvenPosCF : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | [a, b] => if b = 1 then [a + 1] else [a, b - 1, 1]
  | [a, b, c] => [a, b, c]
  | a :: b :: c :: d :: rest => a :: b :: oddOfEvenPosCF (c :: d :: rest)

private lemma evalCF_cons_cons_of_ne_nil {K : Type*} [DivisionRing K] (a b : K) {xs : List K}
    (hxs : xs ≠ []) :
    GenContFract.evalCF (a :: b :: xs) = a + (b + (GenContFract.evalCF xs)⁻¹)⁻¹ := by
  rcases xs with _ | ⟨c, tl⟩
  · exact absurd rfl hxs
  · simp

private lemma evenOfOddPosCF_all_pos :
    ∀ {l : List ℤ}, Odd l.length → 3 ≤ l.length → (∀ x ∈ l, 1 ≤ x) →
      ∀ x ∈ evenOfOddPosCF l, 1 ≤ x
  | [], ho, _, _ => by rcases ho with ⟨k, hk⟩; simp at hk
  | [_], _, h3, _ => by simp at h3
  | [_, _], ho, _, _ => by rcases ho with ⟨k, hk⟩; simp at hk
  | [a, b, c], _, _, hpos => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    have hc : 1 ≤ c := hpos c (by simp)
    by_cases hc1 : c = 1
    · simp only [evenOfOddPosCF, hc1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> omega
    · simp only [evenOfOddPosCF, hc1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) <;> omega
  | [_, _, _, _], ho, _, _ => by rcases ho with ⟨k, hk⟩; simp at hk; omega
  | a :: b :: c :: d :: e :: rest, ho, _, hpos => by
    have htail_odd : Odd (c :: d :: e :: rest).length := by
      rcases ho with ⟨k, hk⟩
      exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have ih := evenOfOddPosCF_all_pos htail_odd (by simp)
      (fun x hx ↦ hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
    intro x hx
    rcases List.mem_cons.mp hx with hxa | hx1
    · rw [hxa]; exact hpos a (by simp)
    · rcases List.mem_cons.mp hx1 with hxb | hx2
      · rw [hxb]; exact hpos b (by simp)
      · exact ih x hx2

private lemma evenOfOddPosCF_spec :
    ∀ {l : List ℤ}, Odd l.length → IsPosCF l →
      Even (evenOfOddPosCF l).length ∧ 2 ≤ (evenOfOddPosCF l).length ∧
        IsPosCF (evenOfOddPosCF l) ∧
        GenContFract.evalCF ((evenOfOddPosCF l).map (Int.cast : ℤ → ℚ)) =
          GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) ∧
        oddOfEvenPosCF (evenOfOddPosCF l) = l
  | [], ho, _ => by rcases ho with ⟨k, hk⟩; simp at hk
  | [a], _, _ => by
    refine ⟨⟨1, rfl⟩, by simp [evenOfOddPosCF], ?_, ?_, ?_⟩
    · simp [evenOfOddPosCF, isPosCF_cons_iff]
    · simp [evenOfOddPosCF]
    · simp [evenOfOddPosCF, oddOfEvenPosCF]
  | [_, _], ho, _ => by rcases ho with ⟨k, hk⟩; simp at hk
  | [a, b, c], _, hl => by
    obtain ⟨hb, hc⟩ : 1 ≤ b ∧ 1 ≤ c := by
      have h := isPosCF_cons_iff.mp hl
      exact ⟨h b List.mem_cons_self, h c (by simp)⟩
    by_cases hc1 : c = 1
    · subst hc1
      refine ⟨⟨1, rfl⟩, by simp [evenOfOddPosCF], ?_, ?_, ?_⟩
      · simp [evenOfOddPosCF, isPosCF_cons_iff]; omega
      · simp only [evenOfOddPosCF, ↓reduceIte, List.map_cons, List.map_nil,
          GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton, Int.cast_add,
          Int.cast_one, inv_one]
      · have hne : b + 1 ≠ 1 := by omega
        simp [evenOfOddPosCF, oddOfEvenPosCF, hne]
    · refine ⟨⟨2, by simp [evenOfOddPosCF, hc1]⟩, by simp [evenOfOddPosCF, hc1], ?_, ?_, ?_⟩
      · simp only [evenOfOddPosCF, hc1, ↓reduceIte, isPosCF_cons_iff, List.mem_cons,
          List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl) <;> omega
      · simp only [evenOfOddPosCF, hc1, ↓reduceIte, List.map_cons, List.map_nil,
          GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton, Int.cast_sub,
          Int.cast_one, inv_one, sub_add_cancel]
      · simp [evenOfOddPosCF, oddOfEvenPosCF, hc1]
  | [_, _, _, _], ho, _ => by rcases ho with ⟨k, hk⟩; simp at hk; omega
  | a :: b :: c :: d :: e :: rest, ho, hl => by
    have htail_odd : Odd (c :: d :: e :: rest).length := by
      rcases ho with ⟨k, hk⟩
      exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have htail_all : ∀ x ∈ c :: d :: e :: rest, 1 ≤ x := fun x hx ↦
      (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem b hx)
    have htail_pos : IsPosCF (c :: d :: e :: rest) :=
      isPosCF_cons_iff.mpr fun x hx ↦ htail_all x (List.mem_cons_of_mem c hx)
    have hmem_even := evenOfOddPosCF_all_pos htail_odd (by simp) htail_all
    obtain ⟨hev, hlen2, _, heval, hinv⟩ := evenOfOddPosCF_spec htail_odd htail_pos
    have hcons : evenOfOddPosCF (a :: b :: c :: d :: e :: rest) =
        a :: b :: evenOfOddPosCF (c :: d :: e :: rest) := rfl
    have hne_even_raw : evenOfOddPosCF (c :: d :: e :: rest) ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    have hne_even : (evenOfOddPosCF (c :: d :: e :: rest)).map (Int.cast : ℤ → ℚ) ≠ [] := by
      simp [hne_even_raw]
    have hne_orig : ((c :: d :: e :: rest).map (Int.cast : ℤ → ℚ)) ≠ [] := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases hev with ⟨k, hk⟩
      exact ⟨k + 1, by rw [hcons, List.length_cons, List.length_cons, hk]; omega⟩
    · rw [hcons, List.length_cons, List.length_cons]; omega
    · rw [hcons, isPosCF_cons_iff]
      intro x hx
      rcases List.mem_cons.mp hx with hxb | hx'
      · rw [hxb]; exact (isPosCF_cons_iff.mp hl) b List.mem_cons_self
      · exact hmem_even x hx'
    · rw [hcons, List.map_cons, List.map_cons, evalCF_cons_cons_of_ne_nil _ _ hne_even,
        List.map_cons, List.map_cons, evalCF_cons_cons_of_ne_nil _ _ hne_orig, heval]
    · rw [hcons]
      cases he_eq : evenOfOddPosCF (c :: d :: e :: rest) with
      | nil => simp [he_eq] at hlen2
      | cons x xs =>
        cases xs with
        | nil => simp [he_eq] at hlen2
        | cons y zs => rw [oddOfEvenPosCF, ← he_eq, hinv]

private lemma oddOfEvenPosCF_all_pos :
    ∀ {l : List ℤ}, Even l.length → l ≠ [] → (∀ x ∈ l, 1 ≤ x) →
      ∀ x ∈ oddOfEvenPosCF l, 1 ≤ x
  | [], _, hne, _ => absurd rfl hne
  | [_], hev, _, _ => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | [a, b], _, _, hpos => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    by_cases hb1 : b = 1
    · simp only [oddOfEvenPosCF, hb1, ↓reduceIte, List.mem_singleton]
      rintro x rfl; omega
    · simp only [oddOfEvenPosCF, hb1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl) <;> omega
  | [_, _, _], hev, _, _ => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | a :: b :: c :: d :: rest, hev, _, hpos => by
    have htail_even : Even (c :: d :: rest).length := by
      rcases hev with ⟨k, hk⟩
      exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have ih := oddOfEvenPosCF_all_pos htail_even (List.cons_ne_nil c (d :: rest))
      (fun x hx ↦ hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
    intro x hx
    rcases List.mem_cons.mp hx with hxa | hx1
    · rw [hxa]; exact hpos a (by simp)
    · rcases List.mem_cons.mp hx1 with hxb | hx2
      · rw [hxb]; exact hpos b (by simp)
      · exact ih x hx2

private lemma oddOfEvenPosCF_spec :
    ∀ {l : List ℤ}, Even l.length → IsPosCF l →
      Odd (oddOfEvenPosCF l).length ∧ IsPosCF (oddOfEvenPosCF l) ∧
        GenContFract.evalCF ((oddOfEvenPosCF l).map (Int.cast : ℤ → ℚ)) =
          GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) ∧
        evenOfOddPosCF (oddOfEvenPosCF l) = l
  | [], _, hl => absurd rfl hl.1
  | [_], hev, _ => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | [a, b], _, hl => by
    have hb : 1 ≤ b := (isPosCF_cons_iff.mp hl) b List.mem_cons_self
    by_cases hb1 : b = 1
    · subst hb1
      refine ⟨⟨0, rfl⟩, ?_, ?_, ?_⟩
      · simp [oddOfEvenPosCF]
      · simp [oddOfEvenPosCF]
      · simp [oddOfEvenPosCF, evenOfOddPosCF]
    · refine ⟨⟨1, by simp [oddOfEvenPosCF, hb1]⟩, ?_, ?_, ?_⟩
      · simp only [oddOfEvenPosCF, hb1, ↓reduceIte, isPosCF_cons_iff, List.mem_cons,
          List.not_mem_nil, or_false]
        rintro x (rfl | rfl) <;> omega
      · simp only [oddOfEvenPosCF, hb1, ↓reduceIte, List.map_cons, List.map_nil,
          GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton, Int.cast_sub,
          Int.cast_one, inv_one, sub_add_cancel]
      · simp [oddOfEvenPosCF, evenOfOddPosCF, hb1]
  | [_, _, _], hev, _ => by rcases hev with ⟨k, hk⟩; simp at hk; omega
  | a :: b :: c :: d :: rest, hev, hl => by
    have htail_even : Even (c :: d :: rest).length := by
      rcases hev with ⟨k, hk⟩
      exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have htail_all : ∀ x ∈ c :: d :: rest, 1 ≤ x := fun x hx ↦
      (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem b hx)
    have htail_pos : IsPosCF (c :: d :: rest) :=
      isPosCF_cons_iff.mpr fun x hx ↦ htail_all x (List.mem_cons_of_mem c hx)
    have hmem_odd := oddOfEvenPosCF_all_pos htail_even (List.cons_ne_nil c _) htail_all
    obtain ⟨ho, _, heval, hinv⟩ := oddOfEvenPosCF_spec htail_even htail_pos
    have hcons : oddOfEvenPosCF (a :: b :: c :: d :: rest) =
        a :: b :: oddOfEvenPosCF (c :: d :: rest) := rfl
    have hne_odd_raw : oddOfEvenPosCF (c :: d :: rest) ≠ [] := fun hz ↦ by
      rcases ho with ⟨k, hk⟩; simp [hz] at hk
    have hne_odd : (oddOfEvenPosCF (c :: d :: rest)).map (Int.cast : ℤ → ℚ) ≠ [] := by
      simp [hne_odd_raw]
    have hne_orig : ((c :: d :: rest).map (Int.cast : ℤ → ℚ)) ≠ [] := by simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases ho with ⟨k, hk⟩
      exact ⟨k + 1, by rw [hcons, List.length_cons, List.length_cons, hk]; omega⟩
    · rw [hcons, isPosCF_cons_iff]
      intro x hx
      rcases List.mem_cons.mp hx with hxb | hx'
      · rw [hxb]; exact (isPosCF_cons_iff.mp hl) b List.mem_cons_self
      · exact hmem_odd x hx'
    · rw [hcons, List.map_cons, List.map_cons, evalCF_cons_cons_of_ne_nil _ _ hne_odd,
        List.map_cons, List.map_cons, evalCF_cons_cons_of_ne_nil _ _ hne_orig, heval]
    · rw [hcons]
      cases ho_eq : oddOfEvenPosCF (c :: d :: rest) with
      | nil => rcases ho with ⟨k, hk⟩; simp [ho_eq] at hk
      | cons x xs =>
        cases xs with
        | nil =>
          have hlen_cd : rest = [] ∧ d = 1 := by
            rcases rest with _ | ⟨e, tl⟩
            · refine ⟨rfl, ?_⟩
              by_contra hd1
              simp [oddOfEvenPosCF, hd1] at ho_eq
            · have hlen_e : Even (e :: tl).length := by
                rcases htail_even with ⟨k, hk⟩
                exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
              have hpo_e : IsPosCF (e :: tl) := isPosCF_cons_iff.mpr fun w hw ↦
                htail_all w (List.mem_cons_of_mem c
                  (List.mem_cons_of_mem d (List.mem_cons_of_mem e hw)))
              have ho_e := (oddOfEvenPosCF_spec hlen_e hpo_e).1
              have hne' : oddOfEvenPosCF (e :: tl) ≠ [] := fun hz ↦ by
                rcases ho_e with ⟨k, hk⟩; simp [hz] at hk
              have hcon4 : oddOfEvenPosCF (c :: d :: e :: tl) =
                  c :: d :: oddOfEvenPosCF (e :: tl) := by
                cases tl <;> simp [oddOfEvenPosCF]
              have hlen_l : (c :: d :: oddOfEvenPosCF (e :: tl)).length =
                  ([x] : List ℤ).length := congrArg List.length (hcon4.symm.trans ho_eq)
              simp only [List.length_cons, List.length_nil] at hlen_l
              omega
          rcases hlen_cd with ⟨rfl, rfl⟩
          have hc : 1 ≤ c := htail_all c (by simp)
          have hx_eq : x = c + 1 := by
            have : [x] = [c + 1] := by simpa [oddOfEvenPosCF] using ho_eq.symm
            exact (List.cons.inj this).1
          have hx1 : x ≠ 1 := by omega
          simp [evenOfOddPosCF, hx_eq, show c + 1 ≠ 1 by omega]
        | cons y ys =>
          cases ys with
          | nil => rcases ho with ⟨k, hk⟩; simp [ho_eq] at hk
          | cons z zs => rw [evenOfOddPosCF, ← ho_eq, hinv]

/-- Canonical even-length positive continued fraction expansion `[a₁, …, a₂ₘ]` (`m ≥ 1`) of a
rational number `r : ℚ`. -/
def evenRegularCF (r : ℚ) : List ℤ :=
  evenOfOddPosCF (GenContFract.oddRegularCF r)

theorem evenRegularCF_def (r : ℚ) :
    evenRegularCF r = evenOfOddPosCF (GenContFract.oddRegularCF r) := by rfl

theorem evenRegularCF_even (r : ℚ) : Even (evenRegularCF r).length := by
  obtain ⟨ho, hp⟩ :=
    isOddRegularCF_iff_odd_and_isPosCF.mp (GenContFract.isOddRegularCF_oddRegularCF r)
  exact (evenOfOddPosCF_spec ho hp).1

theorem evenRegularCF_length_ge_two (r : ℚ) : 2 ≤ (evenRegularCF r).length := by
  obtain ⟨ho, hp⟩ :=
    isOddRegularCF_iff_odd_and_isPosCF.mp (GenContFract.isOddRegularCF_oddRegularCF r)
  exact (evenOfOddPosCF_spec ho hp).2.1

theorem isPosCF_evenRegularCF (r : ℚ) : IsPosCF (evenRegularCF r) := by
  obtain ⟨ho, hp⟩ :=
    isOddRegularCF_iff_odd_and_isPosCF.mp (GenContFract.isOddRegularCF_oddRegularCF r)
  exact (evenOfOddPosCF_spec ho hp).2.2.1

@[simp]
theorem evalCF_evenRegularCF (r : ℚ) :
    GenContFract.evalCF ((evenRegularCF r).map (Int.cast : ℤ → ℚ)) = r := by
  obtain ⟨ho, hp⟩ :=
    isOddRegularCF_iff_odd_and_isPosCF.mp (GenContFract.isOddRegularCF_oddRegularCF r)
  rw [evenRegularCF_def, (evenOfOddPosCF_spec ho hp).2.2.2.1, GenContFract.evalCF_oddRegularCF]

/-- Uniqueness of even-length positive continued fraction expansions. -/
theorem evenPosCF_unique {l₁ l₂ : List ℤ} (he₁ : Even l₁.length) (hp₁ : IsPosCF l₁)
    (he₂ : Even l₂.length) (hp₂ : IsPosCF l₂)
    (heq : GenContFract.evalCF (l₁.map (Int.cast : ℤ → ℚ)) =
      GenContFract.evalCF (l₂.map (Int.cast : ℤ → ℚ))) : l₁ = l₂ := by
  obtain ⟨ho₁, hpo₁, hev₁, hinv₁⟩ := oddOfEvenPosCF_spec he₁ hp₁
  obtain ⟨ho₂, hpo₂, hev₂, hinv₂⟩ := oddOfEvenPosCF_spec he₂ hp₂
  have hodd := GenContFract.oddRegularCF_unique
    (isOddRegularCF_iff_odd_and_isPosCF.mpr ⟨ho₁, hpo₁⟩)
    (isOddRegularCF_iff_odd_and_isPosCF.mpr ⟨ho₂, hpo₂⟩) (by rw [hev₁, hev₂, heq])
  rw [← hinv₁, ← hinv₂, hodd]

theorem evenRegularCF_eq_iff {r : ℚ} {l : List ℤ} :
    evenRegularCF r = l ↔ Even l.length ∧ IsPosCF l ∧
      GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) = r :=
  ⟨fun h ↦ h ▸ ⟨evenRegularCF_even r, isPosCF_evenRegularCF r, evalCF_evenRegularCF r⟩,
   fun ⟨he, hp, hev⟩ ↦ evenPosCF_unique (evenRegularCF_even r) (isPosCF_evenRegularCF r) he hp
     (by rw [evalCF_evenRegularCF, hev])⟩

/-- Every rational number `r` has a unique even-length positive continued fraction expansion
`[a₁, …, a₂ₘ]` (`m ≥ 1`). -/
theorem evenPosCF_existsUnique (r : ℚ) :
    ∃! l : List ℤ, Even l.length ∧ IsPosCF l ∧
      GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) = r :=
  ⟨evenRegularCF r, ⟨evenRegularCF_even r, isPosCF_evenRegularCF r, evalCF_evenRegularCF r⟩,
   fun _ hl ↦ (evenRegularCF_eq_iff.mpr hl).symm⟩

/-- Uniqueness of odd-length positive continued fraction expansions. -/
theorem oddPosCF_unique {l₁ l₂ : List ℤ} (ho₁ : Odd l₁.length) (hp₁ : IsPosCF l₁)
    (ho₂ : Odd l₂.length) (hp₂ : IsPosCF l₂)
    (heq : GenContFract.evalCF (l₁.map (Int.cast : ℤ → ℚ)) =
      GenContFract.evalCF (l₂.map (Int.cast : ℤ → ℚ))) : l₁ = l₂ :=
  GenContFract.oddRegularCF_unique
    (isOddRegularCF_iff_odd_and_isPosCF.mpr ⟨ho₁, hp₁⟩)
    (isOddRegularCF_iff_odd_and_isPosCF.mpr ⟨ho₂, hp₂⟩) heq

/-- Every rational number `r` has a unique odd-length positive continued fraction expansion
`[b₁, …, b₂ₖ₊₁]` (`k ≥ 0`). -/
theorem oddPosCF_existsUnique (r : ℚ) :
    ∃! l : List ℤ, Odd l.length ∧ IsPosCF l ∧
      GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) = r :=
  ⟨GenContFract.oddRegularCF r,
   let ⟨ho, hp⟩ := isOddRegularCF_iff_odd_and_isPosCF.mp
     (GenContFract.isOddRegularCF_oddRegularCF r)
   ⟨ho, hp, GenContFract.evalCF_oddRegularCF r⟩,
   fun _ ⟨ho, hp, hev⟩ ↦ (GenContFract.oddRegularCF_eq_iff.mpr
     ⟨isOddRegularCF_iff_odd_and_isPosCF.mpr ⟨ho, hp⟩, hev⟩).symm⟩

/-! ### 2. Classical Transfer Matrices in `GL (Fin 2) ℤ` and `PGL(2, ℤ)` -/

/-- Classical elementary continued-fraction step matrix `[[a, 1], [1, 0]]` in `GL (Fin 2) ℤ`. -/
def simpStepMatrixGL (a : ℤ) : GL (Fin 2) ℤ where
  val := GenContFract.simpStepMatrix a
  inv := !![0, 1; 1, -a]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem coe_simpStepMatrixGL (a : ℤ) :
    (simpStepMatrixGL a : Matrix (Fin 2) (Fin 2) ℤ) = GenContFract.simpStepMatrix a := by rfl

@[simp]
theorem det_simpStepMatrixGL (a : ℤ) : (simpStepMatrixGL a).det = -1 := by
  ext; simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

theorem mk_simpStepMatrixGL (a : ℤ) :
    Matrix.ProjGenLinGroup.mk (simpStepMatrixGL a) =
      ModularGroup.pglT ^ a * ModularGroup.pglJ := by
  rw [ModularGroup.pglT_def, ModularGroup.pglJ_def, ← ModularGroup.mk_reflNegGL,
    ModularGroup.pglS_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ← map_zpow,
    Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ← map_mul, ← map_mul]
  congr 1; ext i j
  have hT : ((Matrix.SpecialLinearGroup.toGL (ModularGroup.T : SL(2, ℤ)) ^ a : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, a; 0, 1] := by
    rw [← map_zpow]; simpa [Matrix.SpecialLinearGroup.toGL] using ModularGroup.coe_T_zpow a
  have hS : ((Matrix.SpecialLinearGroup.toGL (ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := by
    simp [Matrix.SpecialLinearGroup.toGL, ModularGroup.coe_S]
  rw [Units.val_mul, Units.val_mul, coe_simpStepMatrixGL, hT, hS]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Ordered transfer matrix product `continuantMatrix l` lifted to `GL (Fin 2) ℤ`. -/
def continuantMatrixGL (l : List ℤ) : GL (Fin 2) ℤ :=
  (l.map simpStepMatrixGL).prod

theorem continuantMatrixGL_def (l : List ℤ) :
    continuantMatrixGL l = (l.map simpStepMatrixGL).prod := by rfl

@[simp] theorem continuantMatrixGL_nil : continuantMatrixGL [] = 1 := by rfl
@[simp] theorem continuantMatrixGL_cons (a : ℤ) (l : List ℤ) :
    continuantMatrixGL (a :: l) = simpStepMatrixGL a * continuantMatrixGL l := by
  simp [continuantMatrixGL_def]
@[simp] theorem continuantMatrixGL_append (l₁ l₂ : List ℤ) :
    continuantMatrixGL (l₁ ++ l₂) = continuantMatrixGL l₁ * continuantMatrixGL l₂ := by
  simp [continuantMatrixGL_def, List.prod_append]

@[simp]
theorem coe_continuantMatrixGL (l : List ℤ) :
    (continuantMatrixGL l : Matrix (Fin 2) (Fin 2) ℤ) = GenContFract.continuantMatrix l := by
  induction l with
  | nil => simp [continuantMatrixGL_nil]
  | cons a rest ih => simp [continuantMatrixGL_cons, ih]

@[simp]
theorem det_continuantMatrixGL (l : List ℤ) :
    (continuantMatrixGL l).det = (-1 : ℤˣ) ^ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih, pow_succ']

theorem mk_continuantMatrixGL (l : List ℤ) :
    Matrix.ProjGenLinGroup.mk (continuantMatrixGL l) =
      (l.map fun a ↦ ModularGroup.pglT ^ a * ModularGroup.pglJ).prod := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [mk_simpStepMatrixGL, ih]

/-- Classical transfer-matrix characterization for `[a₁, …, aₙ]` (`n ≥ 2`): identifies all four
entries of `GenContFract.continuantMatrix l`, denominator positivity, adjacent coprimality,
`evalCF` of `[a₁, …, aₙ]` and `[a₁, …, aₙ₋₁]`, and the projective action on `∞ : OnePoint ℚ`. -/
theorem continuantMatrix_posCF_spec (a₁ : ℤ) (mid : List ℤ) (aₙ : ℤ)
    (hmid : ∀ x ∈ mid, 1 ≤ x) (haₙ : 1 ≤ aₙ) :
    let l := a₁ :: (mid ++ [aₙ])
    let l' := a₁ :: mid
    let M := GenContFract.continuantMatrix l
    M 0 0 = GenContFract.continuant l ∧
      M 1 0 = GenContFract.continuant (mid ++ [aₙ]) ∧
      M 0 1 = GenContFract.continuant l' ∧
      M 1 1 = GenContFract.continuant mid ∧
      0 < M 1 0 ∧ 0 < M 1 1 ∧
      IsCoprime (M 0 0) (M 1 0) ∧ IsCoprime (M 0 1) (M 1 1) ∧
      GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) = (M 0 0 : ℚ) / (M 1 0 : ℚ) ∧
      GenContFract.evalCF (l'.map (Int.cast : ℤ → ℚ)) = (M 0 1 : ℚ) / (M 1 1 : ℚ) ∧
      ModularGroup.pgl2zToPGL2 ℚ (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) •
        (∞ : OnePoint ℚ) =
        ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : OnePoint ℚ) := by
  have htail : ∀ x ∈ mid ++ [aₙ], 1 ≤ x := fun x hx ↦ by
    rcases List.mem_append.mp hx with hxm | hxa
    · exact hmid x hxm
    · rw [List.mem_singleton.mp hxa]; exact haₙ
  have h00 : GenContFract.continuantMatrix (a₁ :: (mid ++ [aₙ])) 0 0 =
      GenContFract.continuant (a₁ :: (mid ++ [aₙ])) :=
    GenContFract.continuantMatrix_zero_zero _
  have h10 : GenContFract.continuantMatrix (a₁ :: (mid ++ [aₙ])) 1 0 =
      GenContFract.continuant (mid ++ [aₙ]) :=
    GenContFract.continuantMatrix_one_zero a₁ (mid ++ [aₙ])
  have h01 : GenContFract.continuantMatrix (a₁ :: (mid ++ [aₙ])) 0 1 =
      GenContFract.continuant (a₁ :: mid) := by
    rw [← List.cons_append, GenContFract.continuantMatrix_zero_one]
  have h11 : GenContFract.continuantMatrix (a₁ :: (mid ++ [aₙ])) 1 1 =
      GenContFract.continuant mid := by
    rw [← List.cons_append, GenContFract.continuantMatrix_one_one]
  have hpos10 : 0 < GenContFract.continuantMatrix (a₁ :: (mid ++ [aₙ])) 1 0 := by
    rw [h10]; exact GenContFract.continuant_pos htail
  have hev : GenContFract.evalCF ((a₁ :: (mid ++ [aₙ])).map (Int.cast : ℤ → ℚ)) =
      ((GenContFract.continuantMatrix (a₁ :: (mid ++ [aₙ])) 0 0 : ℤ) : ℚ) /
        ((GenContFract.continuantMatrix (a₁ :: (mid ++ [aₙ])) 1 0 : ℤ) : ℚ) := by
    rw [h00, h10]; exact GenContFract.evalCF_map_intCast_eq_continuant_div a₁ htail
  refine ⟨h00, h10, h01, h11, hpos10, ?_, ?_, ?_, hev, ?_, ?_⟩
  · rw [h11]; exact GenContFract.continuant_pos hmid
  · rw [h00, h10]; exact GenContFract.isCoprime_continuant_cons a₁ (mid ++ [aₙ])
  · rw [h01, h11]; exact GenContFract.isCoprime_continuant_cons a₁ mid
  · rw [h01, h11]; exact GenContFract.evalCF_map_intCast_eq_continuant_div a₁ hmid
  · have hne0 : ((GenContFract.continuantMatrix (a₁ :: (mid ++ [aₙ])) 1 0 : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast hpos10.ne'
    rw [ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.GeneralLinearGroup.map_apply, coe_continuantMatrixGL, eq_intCast, hne0,
      ↓reduceIte, hev]

theorem pgl2zToPGL2_continuantMatrixGL_smul_infty {l : List ℤ} (hl : IsPosCF l) :
    ModularGroup.pgl2zToPGL2 ℚ (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) •
      (∞ : OnePoint ℚ) =
      ((GenContFract.evalCF (l.map (Int.cast : ℤ → ℚ)) : ℚ) : OnePoint ℚ) := by
  rcases l with _ | ⟨a₁, rest⟩
  · exact absurd rfl hl.1
  · have hrest : ∀ x ∈ rest, 1 ≤ x := isPosCF_cons_iff.mp hl
    have hpos : 0 < GenContFract.continuant rest := GenContFract.continuant_pos hrest
    have hne0 : ((GenContFract.continuant rest : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.GeneralLinearGroup.map_apply, coe_continuantMatrixGL, eq_intCast,
      GenContFract.continuantMatrix_zero_zero, GenContFract.continuantMatrix_one_zero, hne0,
      ↓reduceIte, GenContFract.evalCF_map_intCast_eq_continuant_div a₁ hrest]

/-! ### 3. List Parity Splitting Helpers -/

/-- Splits an even-length list as `[]` or `p ++ [a, b]` with `Even p.length`. -/
theorem list_even_split {l : List ℤ} (hev : Even l.length) :
    l = [] ∨ ∃ p a b, Even p.length ∧ l = p ++ [a, b] := by
  rcases l.eq_nil_or_concat with rfl | ⟨q, b, hqb⟩
  · exact Or.inl rfl
  · rw [List.concat_eq_append] at hqb
    rcases q.eq_nil_or_concat with hq0 | ⟨p, a, hpa⟩
    · subst hq0 hqb; simp at hev
    · rw [List.concat_eq_append] at hpa
      refine Or.inr ⟨p, a, b, ?_, by rw [hqb, hpa, List.append_assoc]; rfl⟩
      rcases hev with ⟨k, hk⟩
      have hlen : l.length = p.length + 2 := by rw [hqb, hpa]; simp
      exact ⟨k - 1, by omega⟩

/-- Splits an odd-length list as `p ++ [a]` with `Even p.length`. -/
theorem list_odd_split {l : List ℤ} (ho : Odd l.length) :
    ∃ p a, Even p.length ∧ l = p ++ [a] := by
  rcases l.eq_nil_or_concat with rfl | ⟨p, a, hpa⟩
  · rcases ho with ⟨k, hk⟩; simp at hk
  · rw [List.concat_eq_append] at hpa
    refine ⟨p, a, ?_, hpa⟩
    rcases ho with ⟨k, hk⟩
    have hlen : l.length = p.length + 1 := by rw [hpa]; simp
    exact ⟨k, by omega⟩

/-- Dropping the last element of `p ++ [a]` recovers `p`. -/
theorem dropLast_append_singleton_eq {α : Type*} (p : List α) (a : α) :
    (p ++ [a]).dropLast = p := by
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil a []), List.dropLast_singleton,
    List.append_nil]

/-- An even-length prefix `p` of `a₁ :: a₂ :: tl` satisfying `a₁ :: a₂ :: tl = p ++ [c]` has
length at least `2`. -/
theorem length_ge_two_of_even_of_cons_cons {α : Type*} {a₁ a₂ : α} {tl p : List α} {c : α}
    (hp_ev : Even p.length) (hpa : a₁ :: a₂ :: tl = p ++ [c]) : 2 ≤ p.length := by
  rcases p with _ | ⟨_, _ | ⟨_, _⟩⟩
  · simp at hpa
  · rcases hp_ev with ⟨k, hk⟩; simp at hk; omega
  · simp

end Papers.arxiv_2503_02122
