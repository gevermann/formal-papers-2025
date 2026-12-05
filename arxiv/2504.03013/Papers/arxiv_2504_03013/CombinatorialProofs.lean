module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.CombinatorialRecurrence
public import Papers.arxiv_2504_03013.CombinatorialRecurrenceZero
public import Papers.arxiv_2504_03013.CombinatorialTilings
public import Papers.arxiv_2504_03013.CombinatorialWords
public import Papers.arxiv_2504_03013.CombinatorialPartitions
public import Papers.arxiv_2504_03013.CombinatorialBell
public import Papers.arxiv_2504_03013.WordAbsDiff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Proofs (Section 6 of arXiv:2504.03013)

This module publicly re-exports all combinatorial proofs from Section 6 of
`main.tex` (`arXiv:2504.03013`, lines 609–719):

- `CombinatorialRecurrence`: combinatorial proof of `\eqref{analtrec}` via `EndsWithArithProg`,
  `wordWeightJ`, `\eqref{wghtje2}`, and the `{1, -1, q}` weight-assignment pairing for
  `\eqref{wghtje3}`.
- `CombinatorialRecurrenceZero`: combinatorial proof of `\eqref{analtrecq=0}` via
  `EndsOnlyArithProg`, `\eqref{formofpi}`, and the sign-reversing involution on `SignedArithPair`,
  plus direct `Fin.snoc` subtraction proofs of Corollary 3.1 ($k = 3, 4, 5$, $s = 2$).
- `CombinatorialTilings`: combinatorial proofs of Corollary 3.4 via swap-before-first-`1`,
  strip-leading-`1`, `SquareDominoTiling`, the right-to-left greedy overlining bijection, and
  weakly decreasing words.
- `CombinatorialWords`: combinatorial proofs of Corollary 3.5 via marked-level and marked-ascent
  bijections together with both Fibonacci–Lucas convolution identities.
- `CombinatorialPartitions`: combinatorial proof of Corollary 4.2 via `MarkedPartitionAsc`.
- `CombinatorialBell`: combinatorial proof of formula `\eqref{s=2Qxy}` via exact non-initial
  subtraction and initial counts.
- Below: combinatorial proof of recurrence `\eqref{bnrec}` (lines 710–719) via $q$-colored words
  `ColoredAbsWord` ($\mathcal{A}_{n,k}'$) and middle-letter deletion, lifted to any `[CommRing R]`,
  and combinatorial proof of Corollary 2.5 (`\label{cor2}`, line 213) via `MarkedAscWord`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped Polynomial

/-! ## Proof 6: Combinatorial proof of recurrence `\eqref{bnrec}` (lines 710–719) -/

/-- The set $\mathcal{A}_{n,k}'$ of $q$-colored $k$-ary words of length $n$ in which the second
position of every occurrence of $a(a \pm s)$ receives one of $q$ colors. -/
abbrev ColoredAbsWord (k s n q : ℕ) :=
  Σ w : Word k n,
    ∀ i : Fin (n - 1),
      Int.natAbs (((w ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
        ((w ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s → Fin q

/-- For every natural number $q$, $|\mathcal{A}_{n,k}'| = b_n^{(k,s)}(q)$. -/
theorem card_coloredAbsWord_eq_wordAbsPoly (k s n q : ℕ) :
    Fintype.card (ColoredAbsWord k s n q) = wordAbsPoly ℕ k s n q := by
  rw [wordAbsPoly_def, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.card_pi, absDiffCount_def]
  have hterm : ∀ i : Fin (n - 1),
      Fintype.card (Int.natAbs (((w ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
        ((w ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s → Fin q) =
      if Int.natAbs (((w ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
        ((w ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s then q else 1 := by
    intro i
    split_ifs with h
    · rw [Fintype.card_congr
          { toFun := fun f ↦ f h
            invFun := fun a _ ↦ a
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl },
        Fintype.card_fin]
    · exact Fintype.card_eq_one_iff.mpr
        ⟨fun hp ↦ absurd hp h, fun f ↦ funext fun hp ↦ absurd hp h⟩
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Middle-interval letters $[k - s + 1, s]$ (0-indexed: $k - s \le a < s$), which admit no
letter at distance $s$ inside $\mathrm{Fin}\,k$ when $s + 1 \le k \le 2s$. -/
abbrev IsAbsMidLetter (k s : ℕ) (a : Fin k) : Prop :=
  k ≤ a.1 + s ∧ a.1 < s

private theorem absDiff_ne_of_isAbsMidLetter {k s : ℕ} {a b : Fin k}
    (ha : IsAbsMidLetter k s a) :
    Int.natAbs ((b.1 : ℤ) - (a.1 : ℤ)) ≠ s := by
  have hb := b.isLt
  omega

private theorem absDiff_ne_of_isAbsMidLetter_right {k s : ℕ} {a b : Fin k}
    (hb : IsAbsMidLetter k s b) :
    Int.natAbs ((b.1 : ℤ) - (a.1 : ℤ)) ≠ s := by
  have ha := a.isLt
  omega

private def absPartner {k s : ℕ} (_hk2 : k ≤ 2 * s) (a : Fin k) (_ha : ¬ IsAbsMidLetter k s a) :
    Fin k :=
  if h : a.1 + s < k then ⟨a.1 + s, h⟩ else ⟨a.1 - s, by omega⟩

private theorem absDiff_eq_iff_eq_absPartner {k s : ℕ} (hs : 1 ≤ s) (hk2 : k ≤ 2 * s)
    {a b : Fin k} (ha : ¬ IsAbsMidLetter k s a) :
    Int.natAbs ((b.1 : ℤ) - (a.1 : ℤ)) = s ↔ b = absPartner hk2 a ha := by
  unfold absPartner
  simp only [IsAbsMidLetter, not_and_or, not_le, not_lt] at ha
  split_ifs with hlo
  · constructor
    · intro h
      apply Fin.ext
      dsimp only
      have hb := b.isLt
      omega
    · rintro rfl
      dsimp only
      omega
  · constructor
    · intro h
      apply Fin.ext
      dsimp only
      have hb := b.isLt
      omega
    · rintro rfl
      dsimp only
      omega

private theorem card_isAbsMidLetter {k s : ℕ} (hk1 : s ≤ k) (hk2 : k ≤ 2 * s) :
    Fintype.card { a : Fin k // IsAbsMidLetter k s a } = 2 * s - k := by
  rw [Fintype.card_subtype]
  have hsub : s - (k - s) = 2 * s - k := by omega
  rw [← hsub, ← Nat.card_Ico (k - s) s]
  refine Finset.card_bij (fun a _ ↦ a.1)
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_Ico.mpr ⟨by omega, ha.2⟩)
    (fun a _ b _ h ↦ Fin.ext h)
    (fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsAbsMidLetter]
        omega, rfl⟩)

/-- Colored words of length `n + 1` whose final letter lies in $[k - s + 1, s]$. -/
abbrev ColoredAbsMidEnd (k s n q : ℕ) :=
  { x : ColoredAbsWord k s (n + 1) q // IsAbsMidLetter k s (x.1 ⟨n, Nat.lt_succ_self n⟩) }

/-- Colored words of length `n + 1` whose final letter lies outside $[k - s + 1, s]$. -/
abbrev ColoredAbsNonMidEnd (k s n q : ℕ) :=
  { x : ColoredAbsWord k s (n + 1) q // ¬ IsAbsMidLetter k s (x.1 ⟨n, Nat.lt_succ_self n⟩) }

/-- Middle-letter deletion bijection (Section 6, line 712): deleting the final letter of a word
in $\mathcal{A}_{n+1,k}'$ ending in $[k - s + 1, s]$ yields a bijection with
$\mathcal{A}_{n,k}' \times [k - s + 1, s]$. -/
def coloredAbsMidEndEquiv (k s n q : ℕ) :
    ColoredAbsMidEnd k s n q ≃
      ColoredAbsWord k s n q × { a : Fin k // IsAbsMidLetter k s a } where
  toFun x :=
    (⟨fun i ↦ x.1.1 ⟨i.1, by omega⟩,
      fun i hi ↦ x.1.2 ⟨i.1, by omega⟩ hi⟩,
     ⟨x.1.1 ⟨n, Nat.lt_succ_self n⟩, x.2⟩)
  invFun p :=
    let w : Word k (n + 1) :=
      fun j ↦ if h : j.1 < n then p.1.1 ⟨j.1, h⟩ else p.2.1
    ⟨⟨w, fun i hi ↦
        if hlt : i.1 + 1 < n then
          have hi' : Int.natAbs (((p.1.1 ⟨i.1 + 1, hlt⟩ : ℕ) : ℤ) -
              ((p.1.1 ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s := by
            have h0 : i.1 < n := by omega
            simpa only [w, hlt, h0, ↓reduceDIte] using hi
          p.1.2 ⟨i.1, by omega⟩ hi'
        else
          False.elim (by
            have hneq : ¬ (i.1 + 1 < n) := hlt
            have h0 : i.1 < n := by have := i.isLt; omega
            have hi' : Int.natAbs (((p.2.1 : ℕ) : ℤ) -
                ((p.1.1 ⟨i.1, h0⟩ : ℕ) : ℤ)) = s := by
              simpa only [w, hneq, h0, ↓reduceDIte] using hi
            exact absDiff_ne_of_isAbsMidLetter_right p.2.2 hi')⟩,
      by simp only [w, lt_irrefl, ↓reduceDIte]; exact p.2.2⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨w, c⟩, hmid⟩
    have hw_eq : (fun j : Fin (n + 1) ↦
        if h : j.1 < n then w ⟨j.1, by omega⟩ else w ⟨n, Nat.lt_succ_self n⟩) = w := by
      funext j
      by_cases hj : j.1 < n
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
        rw [hjeq]
    refine Sigma.ext hw_eq ?_
    have hc_heq : ∀ (w' : Word k (n + 1)) (hw' : w' = w)
        (c' : ∀ i : Fin n,
          Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s → Fin q),
        (∀ (i : Fin n) (hi : Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s),
          c' i hi = c i (by rw [← hw']; exact hi)) →
        HEq c' c := by
      rintro _ rfl c' hc'
      exact heq_of_eq (funext fun i ↦ funext fun hi ↦ hc' i hi)
    refine hc_heq _ hw_eq _ fun i hi ↦ ?_
    by_cases hlt : i.1 + 1 < n
    · simp only [hlt, ↓reduceDIte]; rfl
    · exfalso
      have h0 : i.1 < n := i.isLt
      have hi' : Int.natAbs (((w ⟨n, Nat.lt_succ_self n⟩ : ℕ) : ℤ) -
          ((w ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s := by
        simpa only [hlt, h0, ↓reduceDIte] using hi
      exact absDiff_ne_of_isAbsMidLetter_right hmid hi'
  right_inv p := by
    rcases p with ⟨⟨w, c⟩, ⟨a, ha⟩⟩
    refine Prod.ext ?_ (Subtype.ext (by simp))
    have hw_eq : (fun i : Fin n ↦
        if h : i.1 < n then w ⟨i.1, h⟩ else a) = w := by
      funext i; simp [i.isLt]
    refine Sigma.ext hw_eq ?_
    have hc_heq : ∀ (w' : Word k n) (hw' : w' = w)
        (c' : ∀ i : Fin (n - 1),
          Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s → Fin q),
        (∀ (i : Fin (n - 1)) (hi : Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s),
          c' i hi = c i (by rw [← hw']; exact hi)) →
        HEq c' c := by
      rintro _ rfl c' hc'
      exact heq_of_eq (funext fun i ↦ funext fun hi ↦ hc' i hi)
    refine hc_heq _ hw_eq _ fun i hi ↦ ?_
    have hlt : i.1 + 1 < n := by have := i.isLt; omega
    simp only [hlt, ↓reduceDIte]

private theorem card_coloredAbsMidEnd {k s n q : ℕ} (hk1 : s ≤ k) (hk2 : k ≤ 2 * s) :
    Fintype.card (ColoredAbsMidEnd k s n q) =
      (2 * s - k) * Fintype.card (ColoredAbsWord k s n q) := by
  rw [Fintype.card_congr (coloredAbsMidEndEquiv k s n q), Fintype.card_prod,
    card_isAbsMidLetter hk1 hk2, mul_comm]

private theorem card_coloredAbsNonMidEnd_add {k s n q : ℕ} (hk1 : s ≤ k) (hk2 : k ≤ 2 * s) :
    Fintype.card (ColoredAbsNonMidEnd k s n q) +
        (2 * s - k) * Fintype.card (ColoredAbsWord k s n q) =
      Fintype.card (ColoredAbsWord k s (n + 1) q) := by
  rw [← card_coloredAbsMidEnd hk1 hk2, add_comm, Fintype.card_subtype, Fintype.card_subtype,
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

private abbrev ColoredAbsLastUncolored (k s n q : ℕ) :=
  { x : ColoredAbsWord k s (n + 2) q //
    Int.natAbs (((x.1 ⟨n + 1, by omega⟩ : ℕ) : ℤ) -
      ((x.1 ⟨n, by omega⟩ : ℕ) : ℤ)) ≠ s }

private abbrev ColoredAbsLastColored (k s n q : ℕ) :=
  { x : ColoredAbsWord k s (n + 2) q //
    Int.natAbs (((x.1 ⟨n + 1, by omega⟩ : ℕ) : ℤ) -
      ((x.1 ⟨n, by omega⟩ : ℕ) : ℤ)) = s }

private def coloredAbsLastUncoloredEquiv (k s n q : ℕ) :
    ColoredAbsLastUncolored k s n q ≃
      Σ x : ColoredAbsWord k s (n + 1) q,
        { a : Fin k //
          Int.natAbs (((a : ℕ) : ℤ) - ((x.1 ⟨n, Nat.lt_succ_self n⟩ : ℕ) : ℤ)) ≠ s } where
  toFun x :=
    ⟨⟨fun i ↦ x.1.1 ⟨i.1, by omega⟩, fun i hi ↦ x.1.2 ⟨i.1, by omega⟩ hi⟩,
     ⟨x.1.1 ⟨n + 1, by omega⟩, x.2⟩⟩
  invFun p :=
    let w : Word k (n + 2) :=
      fun j ↦ if h : j.1 < n + 1 then p.1.1 ⟨j.1, h⟩ else p.2.1
    ⟨⟨w, fun i hi ↦
        if hlt : i.1 + 1 < n + 1 then
          have hi' : Int.natAbs (((p.1.1 ⟨i.1 + 1, hlt⟩ : ℕ) : ℤ) -
              ((p.1.1 ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s := by
            have h0 : i.1 < n + 1 := by omega
            simpa only [w, hlt, h0, ↓reduceDIte] using hi
          p.1.2 ⟨i.1, by omega⟩ hi'
        else
          False.elim (by
            have h0 : i.1 < n + 1 := i.isLt
            have heq : (⟨i.1, h0⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
              Fin.ext (by dsimp only; omega)
            have hi' : Int.natAbs (((p.2.1 : ℕ) : ℤ) -
                ((p.1.1 ⟨i.1, h0⟩ : ℕ) : ℤ)) = s := by
              simpa only [w, hlt, h0, ↓reduceDIte] using hi
            rw [heq] at hi'
            exact p.2.2 hi')⟩,
      by
        have hnot : ¬ (n + 1 < n + 1) := lt_irrefl _
        have h0 : n < n + 1 := Nat.lt_succ_self n
        simpa only [w, hnot, h0, ↓reduceDIte] using p.2.2⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨w, c⟩, hne⟩
    have hw_eq : (fun j : Fin (n + 2) ↦
        if h : j.1 < n + 1 then w ⟨j.1, by omega⟩ else w ⟨n + 1, by omega⟩) = w := by
      funext j
      by_cases hj : j.1 < n + 1
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        have hjeq : j = ⟨n + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
        rw [hjeq]
    refine Sigma.ext hw_eq ?_
    have hc_heq : ∀ (w' : Word k (n + 2)) (hw' : w' = w)
        (c' : ∀ i : Fin (n + 1),
          Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s → Fin q),
        (∀ (i : Fin (n + 1)) (hi : Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s),
          c' i hi = c i (by rw [← hw']; exact hi)) →
        HEq c' c := by
      rintro _ rfl c' hc'
      exact heq_of_eq (funext fun i ↦ funext fun hi ↦ hc' i hi)
    refine hc_heq _ hw_eq _ fun i hi ↦ ?_
    by_cases hlt : i.1 + 1 < n + 1
    · simp only [hlt, ↓reduceDIte]; rfl
    · exfalso
      have h0 : i.1 < n + 1 := i.isLt
      have hneq : i.1 = n := by omega
      have hi' : Int.natAbs (((w ⟨n + 1, by omega⟩ : ℕ) : ℤ) -
          ((w ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s := by
        simpa only [hlt, h0, ↓reduceDIte] using hi
      have hidx : (⟨i.1, by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩ := Fin.ext hneq
      rw [hidx] at hi'
      exact hne hi'
  right_inv p := by
    rcases p with ⟨⟨w, c⟩, ⟨a, ha⟩⟩
    have hw_eq : (fun i : Fin (n + 1) ↦
        if h : i.1 < n + 1 then w ⟨i.1, h⟩ else a) = w := by
      funext i; simp [i.isLt]
    have hx_eq : (⟨fun i : Fin (n + 1) ↦ if h : i.1 < n + 1 then w ⟨i.1, h⟩ else a,
        fun i hi ↦
          if hlt : i.1 + 1 < n + 1 then
            c ⟨i.1, by omega⟩ (by
              have h0 : i.1 < n + 1 := by omega
              simpa only [hlt, h0, ↓reduceDIte] using hi)
          else False.elim (by omega)⟩ : ColoredAbsWord k s (n + 1) q) = ⟨w, c⟩ := by
      refine Sigma.ext hw_eq ?_
      have hc_heq : ∀ (w' : Word k (n + 1)) (hw' : w' = w)
          (c' : ∀ i : Fin n,
            Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
              ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s → Fin q),
          (∀ (i : Fin n) (hi : Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
              ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s),
            c' i hi = c i (by rw [← hw']; exact hi)) →
          HEq c' c := by
        rintro _ rfl c' hc'
        exact heq_of_eq (funext fun i ↦ funext fun hi ↦ hc' i hi)
      refine hc_heq _ hw_eq _ fun i hi ↦ ?_
      have hlt : i.1 + 1 < n + 1 := by have := i.isLt; omega
      simp only [hlt, ↓reduceDIte]; rfl
    refine Sigma.ext hx_eq ?_
    have hsub_heq : ∀ (x₁ x₂ : ColoredAbsWord k s (n + 1) q) (hx : x₁ = x₂)
        (b₁ : { a : Fin k //
          Int.natAbs (((a : ℕ) : ℤ) - ((x₁.1 ⟨n, Nat.lt_succ_self n⟩ : ℕ) : ℤ)) ≠ s })
        (b₂ : { a : Fin k //
          Int.natAbs (((a : ℕ) : ℤ) - ((x₂.1 ⟨n, Nat.lt_succ_self n⟩ : ℕ) : ℤ)) ≠ s }),
        b₁.1 = b₂.1 → HEq b₁ b₂ := by
      rintro _ _ rfl b₁ b₂ h; exact heq_of_eq (Subtype.ext h)
    refine hsub_heq _ _ hx_eq _ _ ?_
    simp

private def coloredAbsLastColoredEquiv {k s n q : ℕ} (hs : 1 ≤ s) (hk2 : k ≤ 2 * s) :
    ColoredAbsLastColored k s n q ≃ ColoredAbsNonMidEnd k s n q × Fin q where
  toFun x :=
    (⟨⟨fun i ↦ x.1.1 ⟨i.1, by omega⟩, fun i hi ↦ x.1.2 ⟨i.1, by omega⟩ hi⟩,
      fun hmid ↦ absDiff_ne_of_isAbsMidLetter hmid x.2⟩,
     x.1.2 ⟨n, Nat.lt_succ_self n⟩ x.2)
  invFun p :=
    let partner := absPartner hk2 (p.1.1.1 ⟨n, Nat.lt_succ_self n⟩) p.1.2
    let w : Word k (n + 2) :=
      fun j ↦ if h : j.1 < n + 1 then p.1.1.1 ⟨j.1, h⟩ else partner
    ⟨⟨w, fun i hi ↦
        if hlt : i.1 + 1 < n + 1 then
          have hi' : Int.natAbs (((p.1.1.1 ⟨i.1 + 1, hlt⟩ : ℕ) : ℤ) -
              ((p.1.1.1 ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s := by
            have h0 : i.1 < n + 1 := by omega
            simpa only [w, hlt, h0, ↓reduceDIte] using hi
          p.1.1.2 ⟨i.1, by omega⟩ hi'
        else p.2⟩,
      by
        have hnot : ¬ (n + 1 < n + 1) := lt_irrefl _
        have h0 : n < n + 1 := Nat.lt_succ_self n
        simp only [w, hnot, h0, ↓reduceDIte]
        exact (absDiff_eq_iff_eq_absPartner hs hk2 p.1.2).mpr rfl⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨w, c⟩, heq⟩
    have hnonmid : ¬ IsAbsMidLetter k s (w ⟨n, by omega⟩) :=
      fun hmid ↦ absDiff_ne_of_isAbsMidLetter hmid heq
    have hpart : w ⟨n + 1, by omega⟩ = absPartner hk2 (w ⟨n, by omega⟩) hnonmid :=
      (absDiff_eq_iff_eq_absPartner hs hk2 hnonmid).mp heq
    have hw_eq : (fun j : Fin (n + 2) ↦
        if h : j.1 < n + 1 then w ⟨j.1, by omega⟩
        else absPartner hk2 (w ⟨n, by omega⟩) hnonmid) = w := by
      funext j
      by_cases hj : j.1 < n + 1
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        have hjeq : j = ⟨n + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
        rw [hjeq, hpart]
    refine Sigma.ext hw_eq ?_
    have hc_heq : ∀ (w' : Word k (n + 2)) (hw' : w' = w)
        (c' : ∀ i : Fin (n + 1),
          Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s → Fin q),
        (∀ (i : Fin (n + 1)) (hi : Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s),
          c' i hi = c i (by rw [← hw']; exact hi)) →
        HEq c' c := by
      rintro _ rfl c' hc'
      exact heq_of_eq (funext fun i ↦ funext fun hi ↦ hc' i hi)
    refine hc_heq _ hw_eq _ fun i hi ↦ ?_
    by_cases hlt : i.1 + 1 < n + 1
    · simp only [hlt, ↓reduceDIte]; rfl
    · simp only [hlt, ↓reduceDIte]
      have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      subst hieq
      rfl
  right_inv p := by
    rcases p with ⟨⟨⟨w, c⟩, hnm⟩, col⟩
    refine Prod.ext ?_ (by simp)
    apply Subtype.ext
    have hw_eq : (fun i : Fin (n + 1) ↦
        if h : i.1 < n + 1 then w ⟨i.1, h⟩ else absPartner hk2 (w ⟨n, Nat.lt_succ_self n⟩) hnm) =
        w := by
      funext i; simp [i.isLt]
    refine Sigma.ext hw_eq ?_
    have hc_heq : ∀ (w' : Word k (n + 1)) (hw' : w' = w)
        (c' : ∀ i : Fin n,
          Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s → Fin q),
        (∀ (i : Fin n) (hi : Int.natAbs (((w' ⟨i.1 + 1, by omega⟩ : ℕ) : ℤ) -
            ((w' ⟨i.1, by omega⟩ : ℕ) : ℤ)) = s),
          c' i hi = c i (by rw [← hw']; exact hi)) →
        HEq c' c := by
      rintro _ rfl c' hc'
      exact heq_of_eq (funext fun i ↦ funext fun hi ↦ hc' i hi)
    refine hc_heq _ hw_eq _ fun i hi ↦ ?_
    have hlt : i.1 + 1 < n + 1 := by have := i.isLt; omega
    simp only [hlt, ↓reduceDIte]; rfl

/-- Combinatorial recurrence on `ColoredAbsWord` ($\mathcal{A}_{n,k}'$) for all $q \in \mathbb{N}$
when $s + 1 \le k \le 2s$ (Section 6, lines 712–718). -/
theorem card_coloredAbsWord_recurrence {k s n q : ℕ} (hs : 1 ≤ s) (hk1 : s + 1 ≤ k)
    (hk2 : k ≤ 2 * s) :
    Fintype.card (ColoredAbsWord k s (n + 2) q) +
        q * (2 * s - k) * Fintype.card (ColoredAbsWord k s n q) =
      (k - 1 + q) * Fintype.card (ColoredAbsWord k s (n + 1) q) +
        (2 * s - k) * Fintype.card (ColoredAbsWord k s n q) := by
  have hsplit : Fintype.card (ColoredAbsWord k s (n + 2) q) =
      Fintype.card (ColoredAbsLastColored k s n q) +
        Fintype.card (ColoredAbsLastUncolored k s n q) := by
    rw [Fintype.card_subtype, Fintype.card_subtype,
      Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hcol : Fintype.card (ColoredAbsLastColored k s n q) =
      q * Fintype.card (ColoredAbsNonMidEnd k s n q) := by
    rw [Fintype.card_congr (coloredAbsLastColoredEquiv hs hk2), Fintype.card_prod,
      Fintype.card_fin, mul_comm]
  have huncol : Fintype.card (ColoredAbsLastUncolored k s n q) =
      k * Fintype.card (ColoredAbsMidEnd k s n q) +
        (k - 1) * Fintype.card (ColoredAbsNonMidEnd k s n q) := by
    rw [Fintype.card_congr (coloredAbsLastUncoloredEquiv k s n q), Fintype.card_sigma]
    have hterm : ∀ x : ColoredAbsWord k s (n + 1) q,
        Fintype.card { a : Fin k //
          Int.natAbs (((a : ℕ) : ℤ) - ((x.1 ⟨n, Nat.lt_succ_self n⟩ : ℕ) : ℤ)) ≠ s } =
        if IsAbsMidLetter k s (x.1 ⟨n, Nat.lt_succ_self n⟩) then k else k - 1 := by
      intro x
      split_ifs with hmid
      · rw [Fintype.card_subtype]
        have hall : (Finset.univ.filter fun a : Fin k ↦
            Int.natAbs (((a : ℕ) : ℤ) - ((x.1 ⟨n, Nat.lt_succ_self n⟩ : ℕ) : ℤ)) ≠ s) =
            Finset.univ := by
          ext a
          simp [absDiff_ne_of_isAbsMidLetter hmid]
        rw [hall, Finset.card_univ, Fintype.card_fin]
      · rw [Fintype.card_subtype]
        have herase : (Finset.univ.filter fun a : Fin k ↦
            Int.natAbs (((a : ℕ) : ℤ) - ((x.1 ⟨n, Nat.lt_succ_self n⟩ : ℕ) : ℤ)) ≠ s) =
            Finset.univ.erase (absPartner hk2 (x.1 ⟨n, Nat.lt_succ_self n⟩) hmid) := by
          ext a
          simp [absDiff_eq_iff_eq_absPartner hs hk2 hmid]
        rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      ← Fintype.card_subtype, ← Fintype.card_subtype, mul_comm _ k, mul_comm _ (k - 1)]
  have hmid := card_coloredAbsMidEnd (k := k) (s := s) (n := n) (q := q) (by omega) hk2
  have hnonmid := card_coloredAbsNonMidEnd_add (k := k) (s := s) (n := n) (q := q) (by omega) hk2
  rw [hsplit, hcol, huncol, hmid]
  have hkpos : 1 ≤ k := by omega
  have hstep : k * ((2 * s - k) * Fintype.card (ColoredAbsWord k s n q)) =
      (k - 1) * ((2 * s - k) * Fintype.card (ColoredAbsWord k s n q)) +
        (2 * s - k) * Fintype.card (ColoredAbsWord k s n q) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hkpos]
  have hcalc :
      q * Fintype.card (ColoredAbsNonMidEnd k s n q) +
        (k * ((2 * s - k) * Fintype.card (ColoredAbsWord k s n q)) +
          (k - 1) * Fintype.card (ColoredAbsNonMidEnd k s n q)) +
        q * (2 * s - k) * Fintype.card (ColoredAbsWord k s n q) =
      (k - 1 + q) * (Fintype.card (ColoredAbsNonMidEnd k s n q) +
          (2 * s - k) * Fintype.card (ColoredAbsWord k s n q)) +
        (2 * s - k) * Fintype.card (ColoredAbsWord k s n q) := by
    rw [hstep]
    ring
  rw [hcalc, hnonmid]

private theorem eval_wordAbsPoly_X (k s n q : ℕ) :
    Polynomial.eval (q : ℤ) (wordAbsPoly ℤ[X] k s n Polynomial.X) =
      (wordAbsPoly ℕ k s n q : ℤ) := by
  rw [wordAbsPoly_def, wordAbsPoly_def, ← Polynomial.coe_evalRingHom, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp

private theorem eval₂_wordAbsPoly_X {R : Type*} [CommRing R] (k s n : ℕ) (q : R) :
    Polynomial.eval₂ (Int.castRingHom R) q (wordAbsPoly ℤ[X] k s n Polynomial.X) =
      wordAbsPoly R k s n q := by
  rw [wordAbsPoly_def, wordAbsPoly_def, ← Polynomial.coe_eval₂RingHom, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp

/-- Combinatorial proof of recurrence `\eqref{bnrec}` (Section 6, lines 710–719) over any
commutative ring `R`: for $s \ge 1$ and $s + 1 \le k \le 2s$,
$b_{n+2}(q) = (k - 1 + q) b_{n+1}(q) + (1 - q)(2s - k) b_n(q)$. -/
theorem wordAbsPoly_recurrence_comb {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) (hk1 : s + 1 ≤ k) (hk2 : k ≤ 2 * s) (n : ℕ) (q : R) :
    wordAbsPoly R k s (n + 2) q =
      ((k : R) - 1 + q) * wordAbsPoly R k s (n + 1) q +
        (1 - q) * (2 * (s : R) - (k : R)) * wordAbsPoly R k s n q := by
  let P : ℤ[X] :=
    wordAbsPoly ℤ[X] k s (n + 2) Polynomial.X -
      (((k : ℤ[X]) - 1 + Polynomial.X) * wordAbsPoly ℤ[X] k s (n + 1) Polynomial.X +
        (1 - Polynomial.X) * (2 * (s : ℤ[X]) - (k : ℤ[X])) *
          wordAbsPoly ℤ[X] k s n Polynomial.X)
  have hP_eval : ∀ m : ℕ, Polynomial.eval (m : ℤ) P = 0 := by
    intro m
    have hnat := card_coloredAbsWord_recurrence (k := k) (s := s) (n := n) (q := m) hs hk1 hk2
    rw [card_coloredAbsWord_eq_wordAbsPoly, card_coloredAbsWord_eq_wordAbsPoly,
      card_coloredAbsWord_eq_wordAbsPoly] at hnat
    have hZ : (wordAbsPoly ℕ k s (n + 2) m : ℤ) +
        (m : ℤ) * ((2 * s - k : ℕ) : ℤ) * (wordAbsPoly ℕ k s n m : ℤ) =
        ((k - 1 + m : ℕ) : ℤ) * (wordAbsPoly ℕ k s (n + 1) m : ℤ) +
          ((2 * s - k : ℕ) : ℤ) * (wordAbsPoly ℕ k s n m : ℤ) := by
      exact_mod_cast hnat
    have hsub1 : ((2 * s - k : ℕ) : ℤ) = 2 * (s : ℤ) - (k : ℤ) := by omega
    have hsub2 : ((k - 1 + m : ℕ) : ℤ) = (k : ℤ) - 1 + (m : ℤ) := by omega
    rw [hsub1, hsub2] at hZ
    dsimp only [P]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_natCast, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X,
      eval_wordAbsPoly_X]
    linarith
  have hP_zero : P = 0 := by
    by_contra hne
    have hinf : Set.Infinite { x : ℤ | Polynomial.IsRoot P x } :=
      Set.infinite_of_injective_forall_mem (fun a b h ↦ Int.ofNat.inj h)
        (fun m ↦ hP_eval m)
    exact hinf (P.roots.toFinset.finite_toSet.subset fun x hx ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hx)
  have heval := congrArg (Polynomial.eval₂ (Int.castRingHom R) q) hP_zero
  dsimp only [P] at heval
  rw [Polynomial.eval₂_zero, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_natCast, Polynomial.eval₂_natCast, Polynomial.eval₂_one,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_X,
    eval₂_wordAbsPoly_X, eval₂_wordAbsPoly_X, eval₂_wordAbsPoly_X] at heval
  exact sub_eq_zero.mp heval

/-! ## Combinatorial proof of Corollary 2.5 (`\label{cor2}`, `main.tex` line 213) -/

/-- Marked occurrences of $a(a+s)$ in $k$-ary words of length $n$: pairs $(w, i)$ with
$w \in \mathcal{A}_{n,k}$ and $i \in \mathrm{Fin}\,(n - 1)$ satisfying $w_{i+1} = w_i + s$. -/
abbrev MarkedAscWord (k s n : ℕ) : Type :=
  { p : Word k n × Fin (n - 1) //
    (p.1 ⟨p.2.1 + 1, by omega⟩ : ℕ) = (p.1 ⟨p.2.1, by omega⟩ : ℕ) + s }

private def markedAscWordInsert {k s n : ℕ} (i : Fin (n - 1)) (u : Word k (n - 2))
    (a : Fin (k - s)) : Word k n :=
  fun j ↦
    if h1 : j.1 < i.1 then u ⟨j.1, by have := i.isLt; omega⟩
    else if h2 : j.1 = i.1 then ⟨a.1, by have := a.isLt; omega⟩
    else if h3 : j.1 = i.1 + 1 then ⟨a.1 + s, by have := a.isLt; omega⟩
    else u ⟨j.1 - 2, by have := j.isLt; have := i.isLt; omega⟩

/-- Marked-word bijection (`main.tex` line 213): deleting the marked pair $a(a+s)$ at index
$i \in \mathrm{Fin}\,(n - 1)$ yields a bijection with
$\mathrm{Fin}\,(n - 1) \times \mathcal{A}_{n-2,k} \times [k - s]$. -/
def markedAscWordEquiv (k s n : ℕ) :
    MarkedAscWord k s n ≃ Fin (n - 1) × Word k (n - 2) × Fin (k - s) where
  toFun p :=
    (p.1.2,
     fun j ↦ if j.1 < p.1.2.1 then p.1.1 ⟨j.1, by have := p.1.2.isLt; omega⟩
             else p.1.1 ⟨j.1 + 2, by have := p.1.2.isLt; omega⟩,
     ⟨(p.1.1 ⟨p.1.2.1, by omega⟩ : ℕ), by
       have hlt := (p.1.1 ⟨p.1.2.1 + 1, by omega⟩).isLt
       have heq := p.2
       omega⟩)
  invFun q :=
    ⟨(markedAscWordInsert q.1 q.2.1 q.2.2, q.1), by
      dsimp only [markedAscWordInsert]
      have h1 : ¬ (q.1.1 + 1 < q.1.1) := by omega
      have h2 : ¬ (q.1.1 + 1 = q.1.1) := by omega
      have h1' : ¬ (q.1.1 < q.1.1) := lt_irrefl _
      simp only [h1, h2, h1', ↓reduceDIte]⟩
  left_inv p := by
    apply Subtype.ext
    ext j
    · dsimp only [markedAscWordInsert]
      by_cases hj1 : j.1 < p.1.2.1
      · simp [hj1]
      · by_cases hj2 : j.1 = p.1.2.1
        · have hlt : ¬ (p.1.2.1 < p.1.2.1) := lt_irrefl _
          simp only [hj2, hlt, ↓reduceDIte]
          exact congrArg (fun idx ↦ (p.1.1 idx : ℕ)) (Fin.ext hj2.symm)
        · by_cases hj3 : j.1 = p.1.2.1 + 1
          · have h1 : ¬ (p.1.2.1 + 1 < p.1.2.1) := by omega
            have h2 : ¬ (p.1.2.1 + 1 = p.1.2.1) := by omega
            simp only [hj3, h1, h2, ↓reduceDIte]
            rw [← p.2]
            exact congrArg (fun idx ↦ (p.1.1 idx : ℕ)) (Fin.ext hj3.symm)
          · have hnot : ¬ (j.1 - 2 < p.1.2.1) := by omega
            simp only [hj1, hj2, hj3, ↓reduceDIte, hnot, ↓reduceIte]
            exact congrArg (fun idx ↦ (p.1.1 idx : ℕ)) (Fin.ext (by dsimp only; omega))
    · rfl
  right_inv q := by
    rcases q with ⟨i, u, a⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext j
      dsimp only [markedAscWordInsert]
      by_cases hj : j.1 < i.1
      · simp only [hj, ↓reduceDIte, ↓reduceIte]
      · have h1 : ¬ (j.1 + 2 < i.1) := by omega
        have h2 : ¬ (j.1 + 2 = i.1) := by omega
        have h3 : ¬ (j.1 + 2 = i.1 + 1) := by omega
        simp only [hj, ↓reduceIte, h1, h2, h3, ↓reduceDIte]
        congr 1
    · apply Fin.ext
      dsimp only [markedAscWordInsert]
      have h1 : ¬ (i.1 < i.1) := lt_irrefl _
      simp only [h1, ↓reduceDIte]

/-- Total occurrences of $a(a+s)$ in $\mathcal{A}_{n,k}$ equal
`Fintype.card (MarkedAscWord k s n)`. -/
theorem totalAscDiff_eq_card_marked (k s n : ℕ) :
    totalAscDiff k s n = Fintype.card (MarkedAscWord k s n) := by
  rw [totalAscDiff_def, Fintype.card_subtype]
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter fun p : Word k n × Fin (n - 1) ↦
      (p.1 ⟨p.2.1 + 1, by omega⟩ : ℕ) = (p.1 ⟨p.2.1, by omega⟩ : ℕ) + s)
    (Finset.univ : Finset (Word k n))
    (fun p ↦ p.1)
  have hfilt : (Finset.univ.filter fun p : Word k n × Fin (n - 1) ↦
        (p.1 ⟨p.2.1 + 1, by omega⟩ : ℕ) = (p.1 ⟨p.2.1, by omega⟩ : ℕ) + s).filter
        (fun p ↦ p.1 ∈ (Finset.univ : Finset (Word k n))) =
      Finset.univ.filter fun p : Word k n × Fin (n - 1) ↦
        (p.1 ⟨p.2.1 + 1, by omega⟩ : ℕ) = (p.1 ⟨p.2.1, by omega⟩ : ℕ) + s := by
    ext p
    simp
  rw [hfilt] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ascDiffCount_def]
  refine Finset.card_bij (fun i _ ↦ (w, i))
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi, trivial⟩)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hp.2.symm rfl⟩
      rw [← hp.2]
      exact hp.1)

/-- Combinatorial proof of Corollary 2.5 (`\label{cor2}`, `main.tex` line 213):
for $n \ge 1$, the total number of occurrences of $a(a+s)$ across all $k$-ary words of length $n$
is $(k - s)(n - 1)k^{n-2}$. -/
theorem totalAscDiff_eq_comb {k s n : ℕ} (hn : 1 ≤ n) :
    totalAscDiff k s n = (k - s) * (n - 1) * k ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [totalAscDiff_eq_card_marked, Fintype.card_congr (markedAscWordEquiv k s (m + 1)),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

end Papers.arxiv_2504_03013
