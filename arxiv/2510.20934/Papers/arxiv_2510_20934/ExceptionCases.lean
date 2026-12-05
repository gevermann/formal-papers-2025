module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.Defs

import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.Push

/-!
# Six-Term Zero-Sum Classification and Rearrangement Lemmas for $P(3)$ Exceptions

This module proves the six-element multiset zero-sum classification and three-term splitting
lemmas underlying the complete classification of $P(3)$ exceptions for symmetric lacunary spectra
$A_{\lambda, q}$ with constant $> 3$, under standard Lean axioms:

- **Sign/magnitude multiset decompositions**: `multiset_exists_max` and
  `no_canceling_pair_of_distinct_rep3`.
- **Six-term zero-sum classification**: `six_sum_zero_classify` proves that any six-element
  multiset in $A_{\lambda, q}$ summing to zero without opposite-canceling pairs arises (up to a
  global sign $s \in \{\pm 1\}$) from one of the two exceptional lacunary equations.
- **Three-plus-three multiset splittings**: `split_rep3_six` enumerates the four ways to partition
  $\{a, b, b, b, c, d\}$ into two threefold representations of $D$.

## Main declarations

- `Papers.arxiv_2510_20934.multiset_exists_max`,
  `Papers.arxiv_2510_20934.no_canceling_pair_of_distinct_rep3`,
  `Papers.arxiv_2510_20934.six_sum_zero_classify`,
  `Papers.arxiv_2510_20934.split_rep3_six`.

## Source correspondence

Formalizes the proof casework of `SFE.tex` (`arXiv:2510.20934v1`),
`\label{P3exceptions}` / `\label{DescriptionOfExceptions}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

private lemma multiset_sum_map_mul (s : ℤ) (T : Multiset ℤ) :
    (T.map (s * ·)).sum = s * T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih, Int.mul_add]

private lemma multiset_split_five {α : Type*} {R U : Multiset α} {b c d : α}
    (hcard : R.card = 2) (hsum : R + U = {b, b, b, c, d}) :
    (R = {b, b} ∧ U = {b, c, d}) ∨ (R = {b, c} ∧ U = {b, b, d}) ∨
    (R = {b, d} ∧ U = {b, b, c}) ∨ (R = {c, d} ∧ U = {b, b, b}) := by
  classical
  rcases Multiset.card_eq_two.mp hcard with ⟨x, y, rfl⟩
  have h1 : ∀ {u v w₁ w₂ w₃ : α}, ({x, y} : Multiset α) = {u, v} →
      ({b, b, b, c, d} : Multiset α) = {u, v} + {w₁, w₂, w₃} →
      ({x, y} : Multiset α) = {u, v} ∧ U = {w₁, w₂, w₃} := by
    intro u v w₁ w₂ w₃ hxy h5
    exact ⟨hxy, add_left_cancel (a := ({u, v} : Multiset α)) (by rw [← hxy, hsum, h5, hxy])⟩
  have hxc : x = b ∨ x = c ∨ x = d := by
    have hx : x ∈ ({b, b, b, c, d} : Multiset α) := hsum ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx; tauto
  rcases hxc with rfl | rfl | rfl
  · have hyc : y = x ∨ y = c ∨ y = d := by
      have : y ::ₘ U = {x, x, c, d} := (Multiset.cons_inj_right x).mp (by
        simpa [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add] using hsum)
      have hy : y ∈ ({x, x, c, d} : Multiset α) := this ▸ Multiset.mem_cons_self y U
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy; tauto
    rcases hyc with rfl | rfl | rfl
    · refine Or.inl (h1 rfl ?_)
      ext z; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
    · refine Or.inr (Or.inl (h1 rfl ?_))
      ext z; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    · refine Or.inr (Or.inr (Or.inl (h1 rfl ?_)))
      ext z; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · have hyc : y = b ∨ y = d := by
      have h5 : ({b, b, b, x, d} : Multiset α) = x ::ₘ {b, b, b, d} := by
        ext z; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
      have : y ::ₘ U = {b, b, b, d} := (Multiset.cons_inj_right x).mp (by
        rw [h5] at hsum; simpa [Multiset.insert_eq_cons, Multiset.cons_add,
          Multiset.singleton_add] using hsum)
      have hy : y ∈ ({b, b, b, d} : Multiset α) := this ▸ Multiset.mem_cons_self y U
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy; tauto
    rcases hyc with rfl | rfl
    · exact Or.inr (Or.inl (h1 (Multiset.pair_comm x y) (by
        ext z; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton])))
    · refine Or.inr (Or.inr (Or.inr (h1 rfl ?_))); ext z
      simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · have hyc : y = b ∨ y = c := by
      have h5 : ({b, b, b, c, x} : Multiset α) = x ::ₘ {b, b, b, c} := by
        ext z; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
      have : y ::ₘ U = {b, b, b, c} := (Multiset.cons_inj_right x).mp (by
        rw [h5] at hsum; simpa [Multiset.insert_eq_cons, Multiset.cons_add,
          Multiset.singleton_add] using hsum)
      have hy : y ∈ ({b, b, b, c} : Multiset α) := this ▸ Multiset.mem_cons_self y U
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy; tauto
    rcases hyc with rfl | rfl
    · refine Or.inr (Or.inr (Or.inl (h1 (Multiset.pair_comm x y) ?_))); ext z
      simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
    · refine Or.inr (Or.inr (Or.inr (h1 (Multiset.pair_comm x y) ?_))); ext z
      simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega

/-- Every nonempty multiset attains the maximum of any natural-valued weight function `f`. -/
theorem multiset_exists_max {α : Type*} (f : α → ℕ) {S : Multiset α} (hS : S ≠ 0) :
    ∃ z ∈ S, ∀ x ∈ S, f x ≤ f z := by
  induction S using Multiset.induction_on with
  | empty => exact absurd rfl hS
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun x hx ↦ by
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx; rw [hx]⟩
    · rcases ih ht with ⟨z, hz, hmax⟩
      by_cases hle : f a ≤ f z
      · exact ⟨z, Multiset.mem_cons_of_mem hz, fun x hx ↦
          (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ hle) (hmax x)⟩
      · exact ⟨a, Multiset.mem_cons_self a t, fun x hx ↦
          (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ le_rfl)
            (fun h ↦ (hmax x h).trans (by omega))⟩

private lemma multiset_sign_split (S : Multiset ℤ) :
    S = ((S.filter (0 < ·)).map Int.natAbs).map (fun n : ℕ ↦ (n : ℤ)) +
        ((S.filter (· < 0)).map Int.natAbs).map (fun n : ℕ ↦ -(n : ℤ)) + S.filter (· = 0) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rcases lt_trichotomy a 0 with hneg | rfl | hpos
    · have ha : -(a.natAbs : ℤ) = a := by omega
      rw [Multiset.filter_cons_of_neg (p := (0 < ·)) t (by omega),
        Multiset.filter_cons_of_pos (p := (· < 0)) t hneg,
        Multiset.filter_cons_of_neg (p := (· = 0)) t (by omega), Multiset.map_cons,
        Multiset.map_cons, ha]
      conv_lhs => rw [ih]
      simp only [Multiset.add_cons, Multiset.cons_add]
    · rw [Multiset.filter_cons_of_neg (p := (0 < ·)) t (by omega),
        Multiset.filter_cons_of_neg (p := (· < 0)) t (by omega),
        Multiset.filter_cons_of_pos (p := (· = 0)) t rfl]
      conv_lhs => rw [ih]
      simp only [Multiset.add_cons]
    · have ha : (a.natAbs : ℤ) = a := by omega
      rw [Multiset.filter_cons_of_pos (p := (0 < ·)) t hpos,
        Multiset.filter_cons_of_neg (p := (· < 0)) t (by omega),
        Multiset.filter_cons_of_neg (p := (· = 0)) t (by omega), Multiset.map_cons,
        Multiset.map_cons, ha]
      conv_lhs => rw [ih]
      simp only [Multiset.cons_add]

private lemma multiset_nat_sum_le_card_mul {Q : Multiset ℕ} {M : ℕ} (hM : ∀ x ∈ Q, x ≤ M) :
    Q.sum ≤ Q.card * M := by
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    have ha := hM a (Multiset.mem_cons_self a t)
    have ht := ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
    have := Nat.add_one_mul t.card M; omega

private lemma multiset_nat_three_mul_sum_lt {Q : Multiset ℕ} {M : ℕ} (hQ : Q ≠ 0)
    (hM : ∀ x ∈ Q, 3 * x < M) : 3 * Q.sum < Q.card * M := by
  induction Q using Multiset.induction_on with
  | empty => exact absurd rfl hQ
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    have ha := hM a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht; simp; omega
    · have := ih ht fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
      have := Nat.add_one_mul t.card M; omega

/-- If $T_1 \neq T_2$ are distinct threefold representations of $D \notin A_{\lambda, q}$, then
$T_1 + (-T_2)$ contains no opposite-canceling pair $\{a, -a\}$. -/
theorem no_canceling_pair_of_distinct_rep3 {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {D : ℤ} {T₁ T₂ : Multiset ℤ} (hT₁ : T₁ ∈ rep3 (lacunarySpec lam) D)
    (hT₂ : T₂ ∈ rep3 (lacunarySpec lam) D) (hne : T₁ ≠ T₂) (hD : D ∉ lacunarySpec lam) :
    ∀ a b : ℤ, ({a, b} : Multiset ℤ) ≤ T₁ + T₂.map (-·) → a + b ≠ 0 := by
  rcases mem_rep3.mp hT₁ with ⟨hT₁card, hT₁mem, hT₁sum⟩
  rcases mem_rep3.mp hT₂ with ⟨hT₂card, hT₂mem, hT₂sum⟩
  intro a b hle hab; have hb : b = -a := by omega
  subst hb; rcases Multiset.le_iff_exists_add.mp hle with ⟨R, hR⟩
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add] at hR
  have hrep2_eq : ∀ {c : ℤ} {P₁ P₂ : Multiset ℤ}, T₁ = c ::ₘ P₁ → T₂ = c ::ₘ P₂ → False := by
    intro c P₁ P₂ hc₁ hc₂
    have hP₁ : P₁ ∈ rep2 (lacunarySpec lam) (D - c) := mem_rep2.mpr
      ⟨by have := hT₁card; rw [hc₁, Multiset.card_cons] at this; omega,
       fun x hx ↦ hT₁mem x (hc₁ ▸ Multiset.mem_cons_of_mem hx),
       by have := hT₁sum; rw [hc₁, Multiset.sum_cons] at this; omega⟩
    have hP₂ : P₂ ∈ rep2 (lacunarySpec lam) (D - c) := mem_rep2.mpr
      ⟨by have := hT₂card; rw [hc₂, Multiset.card_cons] at this; omega,
       fun x hx ↦ hT₂mem x (hc₂ ▸ Multiset.mem_cons_of_mem hx),
       by have := hT₂sum; rw [hc₂, Multiset.sum_cons] at this; omega⟩
    have hDc : D - c ≠ 0 := fun h0 ↦ hD (by
      have hcA := hT₁mem c (hc₁ ▸ Multiset.mem_cons_self c P₁); rwa [show D = c by omega])
    rcases (isP2Point_iff.mp (isP2Set_iff.mp (isP2Set_lacunarySpec hlam) (D - c)
      (rep2_nonempty_iff_mem_sumset2.mp ⟨P₁, hP₁⟩))).2 with huniq | htriv
    · rcases isUniqueP2Point_iff.mp huniq with ⟨_, _, huniq⟩
      exact hne (by rw [hc₁, hc₂, (huniq P₁ hP₁).trans (huniq P₂ hP₂).symm])
    · exact hDc (isTrivialP2Point_iff.mp htriv).1
  have hcancel_in : ∀ {T : Multiset ℤ} {c : ℤ}, T ∈ rep3 (lacunarySpec lam) D →
      ({c, -c} : Multiset ℤ) ≤ T → False := by
    intro T c hT hcT
    rcases mem_rep3.mp hT with ⟨hcard, hmem, hsum⟩
    rcases Multiset.le_iff_exists_add.mp hcT with ⟨U, hU⟩
    have hU1 : U.card = 1 := by
      rw [hU, Multiset.card_add] at hcard; simp [Multiset.insert_eq_cons] at hcard; omega
    rcases Multiset.card_eq_one.mp hU1 with ⟨w, rfl⟩
    have hwD : w = D := by
      rw [hU, Multiset.sum_add] at hsum; simp [Multiset.insert_eq_cons] at hsum; omega
    exact hD (hwD ▸ hmem w (hU ▸ by simp))
  rcases Multiset.mem_add.mp (hR ▸ Multiset.mem_cons_self a _) with ha₁ | ha₂
  · rcases Multiset.exists_cons_of_mem ha₁ with ⟨P₁, hP₁⟩
    rw [hP₁, Multiset.cons_add] at hR
    have hR' : P₁ + T₂.map (-·) = (-a) ::ₘ R := (Multiset.cons_inj_right a).mp hR
    rcases Multiset.mem_add.mp (hR' ▸ Multiset.mem_cons_self (-a) R) with hna₁ | hna₂
    · rcases Multiset.exists_cons_of_mem hna₁ with ⟨U, hU⟩
      exact hcancel_in (c := a) hT₁ (Multiset.le_iff_exists_add.mpr ⟨U, by
        rw [hP₁, hU]; simp [Multiset.insert_eq_cons]⟩)
    · rcases Multiset.mem_map.mp hna₂ with ⟨y, hy₂, hyneg⟩
      have hya : y = a := by omega
      subst hya; rcases Multiset.exists_cons_of_mem hy₂ with ⟨P₂, hP₂⟩; exact hrep2_eq hP₁ hP₂
  · rcases Multiset.mem_map.mp ha₂ with ⟨y, hy₂, hyneg⟩
    have hya : y = -a := by omega
    subst hya; rcases Multiset.exists_cons_of_mem hy₂ with ⟨P₂, hP₂⟩
    rw [hP₂, Multiset.map_cons, neg_neg, Multiset.add_cons] at hR
    have hR' : T₁ + P₂.map (-·) = (-a) ::ₘ R := (Multiset.cons_inj_right a).mp hR
    rcases Multiset.mem_add.mp (hR' ▸ Multiset.mem_cons_self (-a) R) with hna₁ | hna₂
    · rcases Multiset.exists_cons_of_mem hna₁ with ⟨P₁, hP₁⟩; exact hrep2_eq hP₁ hP₂
    · rcases Multiset.mem_map.mp hna₂ with ⟨z, hz₂, hzneg⟩
      have hza : z = a := by omega
      subst hza; rcases Multiset.exists_cons_of_mem hz₂ with ⟨U, hU⟩
      exact hcancel_in (c := z) hT₂ (Multiset.le_iff_exists_add.mpr ⟨U, by
        rw [hP₂, hU]; simp [Multiset.insert_eq_cons, Multiset.cons_swap]⟩)

private lemma six_pos_neg_classify {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {P Q : Multiset ℕ} {Z : Multiset ℤ} (hcards : P.card + Q.card + Z.card = 6)
    (hZrep : Z = Multiset.replicate Z.card 0) (hZcard : Z.card ≤ 1) (hPQsum : P.sum = Q.sum)
    (hPmem : ∀ u ∈ P, ∃ i, 1 ≤ i ∧ u = lam i) (hQmem : ∀ v ∈ Q, ∃ i, 1 ≤ i ∧ v = lam i)
    (hdisj : ∀ u ∈ P, u ∉ Q) {a : ℕ} (ha1 : 1 ≤ a) (hlam_a_P : lam a ∈ P)
    (hmaxP : ∀ v ∈ Q, v ≤ lam a) :
    ∃ n m k : ℕ, 1 ≤ n ∧
      ((lam m ≤ lam k ∧ lam k ≤ lam n ∧ 0 < lam k ∧ lam (n + 1) = 3 * lam n + lam m + lam k ∧
          P.map (fun r : ℕ ↦ (r : ℤ)) + Q.map (fun r : ℕ ↦ -(r : ℤ)) + Z =
            {(lam (n + 1) : ℤ), -(lam n : ℤ), -(lam n : ℤ), -(lam n : ℤ),
              -(lam m : ℤ), -(lam k : ℤ)}) ∨
       (lam m < lam k ∧ lam k ≤ lam n ∧ lam (n + 1) + lam m = 3 * lam n + lam k ∧
          P.map (fun r : ℕ ↦ (r : ℤ)) + Q.map (fun r : ℕ ↦ -(r : ℤ)) + Z =
            {(lam (n + 1) : ℤ), (lam m : ℤ), -(lam n : ℤ), -(lam n : ℤ),
              -(lam n : ℤ), -(lam k : ℤ)})) := by
  rcases isLacunaryThree_iff.mp hlam with ⟨hlam0, _, hlam3⟩
  have hQne : Q ≠ 0 := fun h0 ↦ by
    have hP0 : P.sum = 0 := by rw [hPQsum, h0]; simp
    rcases Multiset.exists_cons_of_mem hlam_a_P with ⟨P₁, hP₁⟩
    have := pos_of_isLacunaryThree hlam ha1; rw [hP₁, Multiset.sum_cons] at hP0; omega
  rcases multiset_exists_max id hQne with ⟨qmax, hqmaxQ, hqmax_le⟩
  rcases hQmem qmax hqmaxQ with ⟨n, hn1, rfl⟩
  have hmono := strictMono_of_isLacunaryThree hlam
  have hna : n < a := hmono.lt_iff_lt.mp (by
    have := hmaxP (lam n) hqmaxQ
    have : lam n ≠ lam a := fun heq ↦ hdisj (lam a) hlam_a_P (heq ▸ hqmaxQ); omega)
  rcases Multiset.exists_cons_of_mem hlam_a_P with ⟨P', hP'⟩
  have hQcard5 : Q.card ≤ 5 := by have := congrArg Multiset.card hP'; simp at this; omega
  have hlama_le_Qsum : lam a ≤ Q.sum := by rw [← hPQsum, hP', Multiset.sum_cons]; omega
  have hQsum_le : Q.sum ≤ Q.card * lam n := multiset_nat_sum_le_card_mul hqmax_le
  have ha_eq : a = n + 1 := by
    by_contra hne; have := nine_mul_lt_of_add_one_lt hlam (show n + 1 < a by omega)
    have := Nat.mul_le_mul_right (lam n) hQcard5; omega
  subst ha_eq; have h3n := hlam3 n hn1
  have hQcard4 : 4 ≤ Q.card := by
    by_contra hlt; have := Nat.mul_le_mul_right (lam n) (show Q.card ≤ 3 by omega); omega
  let Qtop := Q.filter (· = lam n); let Qrest := Q.filter (· ≠ lam n)
  have hQsplit : Qtop + Qrest = Q := Multiset.filter_add_not (· = lam n) Q
  have hQtop_rep : Qtop = Multiset.replicate Qtop.card (lam n) :=
    Multiset.eq_replicate_card.mpr fun x hx ↦ (Multiset.mem_filter.mp hx).2
  have hQtop_ge3 : 3 ≤ Qtop.card := by
    by_contra hlt
    have hcs : Qtop.card + Qrest.card = Q.card := by rw [← Multiset.card_add, hQsplit]
    have hQrest_lt : 3 * Qrest.sum < Qrest.card * lam n :=
      multiset_nat_three_mul_sum_lt (fun h0 ↦ by rw [h0] at hcs; simp at hcs; omega) fun y hy ↦ by
        rcases Multiset.mem_filter.mp hy with ⟨hyQ, hyne⟩; rcases hQmem y hyQ with ⟨r, _, rfl⟩
        have hle : lam r ≤ lam n := hqmax_le (lam r) hyQ
        exact three_mul_lt_of_lt hlam (hmono.lt_iff_lt.mp (by omega))
    have hQtop_sum : Qtop.sum = Qtop.card * lam n := by
      conv_lhs => rw [hQtop_rep]; rw [Multiset.sum_replicate, Nat.nsmul_eq_mul]
    have hQsum_eq : Q.sum = Qtop.sum + Qrest.sum := by rw [← Multiset.sum_add, hQsplit]
    have := Nat.mul_le_mul_right (lam n) (show 3 * Qtop.card + Qrest.card ≤ 9 by omega)
    rw [Nat.add_mul, Nat.mul_assoc] at this; omega
  have h3leQ : Multiset.replicate 3 (lam n) ≤ Q :=
    ((Multiset.replicate_le_replicate (lam n)).mpr hQtop_ge3).trans
      (hQtop_rep ▸ Multiset.filter_le _ _)
  rcases Multiset.le_iff_exists_add.mp h3leQ with ⟨Q', hQ'⟩
  have hcards' : P'.card + Q'.card + Z.card = 2 := by
    have h1 := congrArg Multiset.card hP'; have h2 := congrArg Multiset.card hQ'
    simp at h1 h2; omega
  have hsum' : lam (n + 1) + P'.sum = 3 * lam n + Q'.sum := by
    have h1 : P.sum = lam (n + 1) + P'.sum := by rw [hP', Multiset.sum_cons]
    have h2 : Q.sum = 3 * lam n + Q'.sum := by
      rw [hQ', Multiset.sum_add, Multiset.sum_replicate, Nat.nsmul_eq_mul]
    omega
  have hQ'card1 : 1 ≤ Q'.card := by
    by_contra h0; have hQ'0 : Q' = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hQ'0] at hsum'; simp at hsum'; omega
  by_cases hP'0 : P'.card = 0
  · have hP'empty : P' = 0 := Multiset.card_eq_zero.mp hP'0; subst hP'empty
    by_cases hZ0 : Z.card = 0
    · have hZempty := Multiset.card_eq_zero.mp hZ0
      rcases Multiset.card_eq_two.mp (show Q'.card = 2 by omega) with ⟨u, v, hQ'uv⟩
      have huQ : u ∈ Q := hQ' ▸ Multiset.mem_add.mpr (Or.inr (hQ'uv ▸ by simp))
      have hvQ : v ∈ Q := hQ' ▸ Multiset.mem_add.mpr (Or.inr (hQ'uv ▸ by simp))
      rcases hQmem u huQ with ⟨i, hi1, rfl⟩; rcases hQmem v hvQ with ⟨j, hj1, rfl⟩
      have hQ'sum : Q'.sum = lam i + lam j := by rw [hQ'uv]; simp [Multiset.insert_eq_cons]
      have heqS : P.map (fun r : ℕ ↦ (r : ℤ)) + Q.map (fun r : ℕ ↦ -(r : ℤ)) + Z =
          {(lam (n + 1) : ℤ), -(lam n : ℤ), -(lam n : ℤ), -(lam n : ℤ),
            -(lam i : ℤ), -(lam j : ℤ)} := by
        rw [hP', hQ', hQ'uv, hZempty]; ext z
        simp [Multiset.insert_eq_cons, Multiset.replicate_succ, Multiset.count_cons,
          Multiset.count_singleton]; omega
      rcases le_total (lam i) (lam j) with hij | hji
      · exact ⟨n, i, j, hn1, Or.inl ⟨hij, hqmax_le _ hvQ, pos_of_isLacunaryThree hlam hj1,
          by simp at hsum'; omega, heqS⟩⟩
      · refine ⟨n, j, i, hn1, Or.inl ⟨hji, hqmax_le _ huQ, pos_of_isLacunaryThree hlam hi1,
          by simp at hsum'; omega, ?_⟩⟩
        rw [heqS]; ext z
        simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
    · have hZ1 : Z = {0} := by rw [hZrep, show Z.card = 1 by omega]; rfl
      rcases Multiset.card_eq_one.mp (show Q'.card = 1 by omega) with ⟨v, hQ'v⟩
      have hvQ : v ∈ Q := hQ' ▸ Multiset.mem_add.mpr (Or.inr (hQ'v ▸ by simp))
      rcases hQmem v hvQ with ⟨k, hk1, rfl⟩
      have hQ'sum : Q'.sum = lam k := by rw [hQ'v]; simp
      refine ⟨n, 0, k, hn1, Or.inl ⟨by rw [hlam0]; exact Nat.zero_le _, hqmax_le _ hvQ,
        pos_of_isLacunaryThree hlam hk1, by simp [hlam0] at hsum' ⊢; omega, ?_⟩⟩
      rw [hP', hQ', hQ'v, hZ1, hlam0]; ext z
      simp [Multiset.insert_eq_cons, Multiset.replicate_succ, Multiset.count_cons,
        Multiset.count_singleton]; omega
  · have hZempty := Multiset.card_eq_zero.mp (show Z.card = 0 by omega)
    rcases Multiset.card_eq_one.mp (show P'.card = 1 by omega) with ⟨u, hP'u⟩
    rcases Multiset.card_eq_one.mp (show Q'.card = 1 by omega) with ⟨v, hQ'v⟩
    have huP : u ∈ P := hP' ▸ Multiset.mem_cons_of_mem (hP'u ▸ Multiset.mem_singleton_self u)
    have hvQ : v ∈ Q := hQ' ▸ Multiset.mem_add.mpr (Or.inr (hQ'v ▸ by simp))
    rcases hPmem u huP with ⟨m, _, rfl⟩; rcases hQmem v hvQ with ⟨k, _, rfl⟩
    have hP'sum : P'.sum = lam m := by rw [hP'u]; simp
    have hQ'sum : Q'.sum = lam k := by rw [hQ'v]; simp
    refine ⟨n, m, k, hn1, Or.inr ⟨by omega, hqmax_le _ hvQ, by omega, ?_⟩⟩
    rw [hP', hP'u, hQ', hQ'v, hZempty]; ext z
    simp [Multiset.insert_eq_cons, Multiset.replicate_succ, Multiset.count_cons,
      Multiset.count_singleton]; omega

/-- Classification of six-element zero-sum multisets in $A_{\lambda, q}$ without opposite-canceling
pairs into the two exceptional lacunary relations. -/
theorem six_sum_zero_classify {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S : Multiset ℤ} (hcard : S.card = 6) (hmem : ∀ x ∈ S, x ∈ lacunarySpec lam)
    (hsum : S.sum = 0) (hnocanc : ∀ a b : ℤ, ({a, b} : Multiset ℤ) ≤ S → a + b ≠ 0) :
    ∃ n m k : ℕ, ∃ s : ℤ, 1 ≤ n ∧ (s = 1 ∨ s = -1) ∧
      ((lam m ≤ lam k ∧ lam k ≤ lam n ∧ 0 < lam k ∧ lam (n + 1) = 3 * lam n + lam m + lam k ∧
          S.map (s * ·) = {(lam (n + 1) : ℤ), -(lam n : ℤ), -(lam n : ℤ),
            -(lam n : ℤ), -(lam m : ℤ), -(lam k : ℤ)}) ∨
       (lam m < lam k ∧ lam k ≤ lam n ∧ lam (n + 1) + lam m = 3 * lam n + lam k ∧
          S.map (s * ·) = {(lam (n + 1) : ℤ), (lam m : ℤ), -(lam n : ℤ),
            -(lam n : ℤ), -(lam n : ℤ), -(lam k : ℤ)})) := by
  have hlam0 := (isLacunaryThree_iff.mp hlam).1
  have hSne : S ≠ 0 := fun h0 ↦ by rw [h0] at hcard; simp at hcard
  rcases multiset_exists_max Int.natAbs hSne with ⟨z, hz, hzmax⟩
  have hz0 : z ≠ 0 := fun h0 ↦ by
    subst h0
    have hSrep : S = Multiset.replicate 6 0 := by
      rw [← hcard]; exact Multiset.eq_replicate_card.mpr fun x hx ↦
        Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hzmax x hx))
    exact hnocanc 0 0 (by rw [hSrep]; simp [Multiset.replicate_succ, Multiset.insert_eq_cons]) rfl
  let s : ℤ := if 0 < z then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
  have hss : ∀ x : ℤ, s * (s * x) = x := fun x ↦ by rcases hs with h | h <;> simp [h]
  let S' := S.map (s * ·)
  have hS'mem : ∀ x ∈ S', x ∈ lacunarySpec lam := fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases hs with h | h
    · simpa [h] using hmem y hy
    · simpa [h] using neg_mem_lacunarySpec (hmem y hy)
  have hS'sum : S'.sum = 0 := by
    rw [show S' = S.map (s * ·) from rfl, multiset_sum_map_mul, hsum, Int.mul_zero]
  have hS'nocanc : ∀ a b : ℤ, ({a, b} : Multiset ℤ) ≤ S' → a + b ≠ 0 := by
    intro a b hle hab; rcases Multiset.le_iff_exists_add.mp hle with ⟨U, hU⟩
    have hmap : S = S'.map (s * ·) := by
      simp only [S', Multiset.map_map]; rw [show ((s * ·) ∘ (s * ·)) = id from funext hss]; simp
    exact hnocanc (s * a) (s * b) (by
      rw [hmap, hU]
      exact Multiset.le_iff_exists_add.mpr ⟨U.map (s * ·), by simp [Multiset.insert_eq_cons]⟩)
      (by rw [← Int.mul_add, hab, Int.mul_zero])
  let P := (S'.filter (0 < ·)).map Int.natAbs; let Q := (S'.filter (· < 0)).map Int.natAbs
  let Z := S'.filter (· = 0)
  have hsplit : S' = P.map (fun n : ℕ ↦ (n : ℤ)) + Q.map (fun n : ℕ ↦ -(n : ℤ)) + Z :=
    multiset_sign_split S'
  have hcards : P.card + Q.card + Z.card = 6 := by
    have := congrArg Multiset.card hsplit
    simp only [S', Multiset.card_map, hcard, Multiset.card_add] at this; omega
  have hZrep : Z = Multiset.replicate Z.card 0 :=
    Multiset.eq_replicate_card.mpr fun x hx ↦ (Multiset.mem_filter.mp hx).2
  have hZcard : Z.card ≤ 1 := by
    by_contra hgt
    have hleZ : ({0, 0} : Multiset ℤ) ≤ Z := by
      rw [hZrep]; simpa [Multiset.replicate_succ, Multiset.insert_eq_cons] using
        (Multiset.replicate_le_replicate (0 : ℤ)).mpr (show 2 ≤ Z.card by omega)
    exact hS'nocanc 0 0 (hleZ.trans (Multiset.filter_le _ _)) rfl
  have hPQsum : P.sum = Q.sum := by
    have h1 : ∀ T : Multiset ℕ, (T.map (fun n : ℕ ↦ (n : ℤ))).sum = T.sum := fun T ↦ by
      induction T using Multiset.induction_on with | empty => simp | cons a t ih => simp [ih]
    have h2 : ∀ T : Multiset ℕ, (T.map (fun n : ℕ ↦ -(n : ℤ))).sum = -(T.sum : ℤ) := fun T ↦ by
      induction T using Multiset.induction_on with | empty => simp | cons a t ih => simp [ih]; omega
    have hsumZ : Z.sum = 0 := by rw [hZrep, Multiset.sum_replicate]; simp
    have := congrArg Multiset.sum hsplit
    rw [hS'sum, Multiset.sum_add, Multiset.sum_add, h1, h2, hsumZ] at this; omega
  have hNZ : ∀ {p : ℤ → Prop} [DecidablePred p], (∀ x, p x → x ≠ 0) →
      ∀ u ∈ (S'.filter p).map Int.natAbs, ∃ i, 1 ≤ i ∧ u = lam i := by
    intro p _ hp u hu; rcases Multiset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Multiset.mem_filter.mp hx with ⟨hxS, hxp⟩
    rcases natAbs_mem_range_of_mem_lacunarySpec (hS'mem x hxS) with ⟨i, hi⟩
    refine ⟨i, ?_, hi.symm⟩; by_contra h0; have hi0 : i = 0 := by omega
    have := hp x hxp; subst hi0; rw [hlam0] at hi; omega
  have hPmem := hNZ (p := (0 < ·)) (fun _ h ↦ by omega)
  have hQmem := hNZ (p := (· < 0)) (fun _ h ↦ by omega)
  have hdisj : ∀ u ∈ P, u ∉ Q := fun u huP huQ ↦ by
    rcases Multiset.exists_cons_of_mem huP with ⟨P₁, hP₁⟩
    rcases Multiset.exists_cons_of_mem huQ with ⟨Q₁, hQ₁⟩
    refine hS'nocanc u (-u) (by
      rw [hsplit, hP₁, hQ₁]; refine Multiset.le_iff_exists_add.mpr
        ⟨P₁.map (fun n : ℕ ↦ (n : ℤ)) + Q₁.map (fun n : ℕ ↦ -(n : ℤ)) + Z, ?_⟩
      ext w; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_add]; omega)
      (by omega)
  have hz'P : (s * z).natAbs ∈ P := Multiset.mem_map.mpr
    ⟨s * z, Multiset.mem_filter.mpr
      ⟨Multiset.mem_map_of_mem _ hz, by dsimp [s]; split_ifs <;> omega⟩, rfl⟩
  rcases hPmem _ hz'P with ⟨a, ha1, haz'⟩
  have hmaxP : ∀ v ∈ Q, v ≤ lam a := fun v hv ↦ by
    rcases Multiset.mem_map.mp hv with ⟨x, hx, rfl⟩
    rcases Multiset.mem_map.mp (Multiset.mem_filter.mp hx).1 with ⟨y, hy, rfl⟩
    have h1 : (s * y).natAbs = y.natAbs := by rcases hs with h | h <;> simp [h]
    have h2 : (s * z).natAbs = z.natAbs := by rcases hs with h | h <;> simp [h]
    have := hzmax y hy; omega
  rcases six_pos_neg_classify hlam hcards hZrep hZcard hPQsum hPmem hQmem hdisj ha1
      (haz' ▸ hz'P) hmaxP with ⟨n, m, k, hn1, hres⟩
  exact ⟨n, m, k, s, hn1, hs, by simpa [← hsplit, S'] using hres⟩

/-- Enumeration of the four possible partitions of a six-element multiset $\{a, b, b, b, c, d\}$
into two threefold representations $T_1, T_2 \in \mathrm{rep}_3(A_{\lambda, q}, D)$. -/
theorem split_rep3_six {lam : ℕ → ℕ} {D s a b c d : ℤ} {T₁ T₂ : Multiset ℤ}
    (hs : s = 1 ∨ s = -1) (hT₁ : T₁ ∈ rep3 (lacunarySpec lam) D)
    (hT₂ : T₂ ∈ rep3 (lacunarySpec lam) D)
    (hSeq : (T₁ + T₂.map (-·)).map (s * ·) = {a, b, b, b, c, d}) :
    ∃ s' : ℤ, (s' = 1 ∨ s' = -1) ∧
      (({s' * a, s' * b, s' * b} ∈ rep3 (lacunarySpec lam) D ∧
        {-(s' * b), -(s' * c), -(s' * d)} ∈ rep3 (lacunarySpec lam) D) ∨
       ({s' * a, s' * b, s' * c} ∈ rep3 (lacunarySpec lam) D ∧
        {-(s' * b), -(s' * b), -(s' * d)} ∈ rep3 (lacunarySpec lam) D) ∨
       ({s' * a, s' * b, s' * d} ∈ rep3 (lacunarySpec lam) D ∧
        {-(s' * b), -(s' * b), -(s' * c)} ∈ rep3 (lacunarySpec lam) D) ∨
       ({s' * a, s' * c, s' * d} ∈ rep3 (lacunarySpec lam) D ∧
        {-(s' * b), -(s' * b), -(s' * b)} ∈ rep3 (lacunarySpec lam) D)) := by
  have hfrom : ∀ {s' : ℤ} {U₁ U₂ : Multiset ℤ}, (s' = 1 ∨ s' = -1) →
      U₁ ∈ rep3 (lacunarySpec lam) D → U₂ ∈ rep3 (lacunarySpec lam) D →
      U₁.map (s' * ·) + U₂.map ((-s') * ·) = {a, b, b, b, c, d} → a ∈ U₁.map (s' * ·) →
      (({s' * a, s' * b, s' * b} ∈ rep3 (lacunarySpec lam) D ∧
        {-(s' * b), -(s' * c), -(s' * d)} ∈ rep3 (lacunarySpec lam) D) ∨
       ({s' * a, s' * b, s' * c} ∈ rep3 (lacunarySpec lam) D ∧
        {-(s' * b), -(s' * b), -(s' * d)} ∈ rep3 (lacunarySpec lam) D) ∨
       ({s' * a, s' * b, s' * d} ∈ rep3 (lacunarySpec lam) D ∧
        {-(s' * b), -(s' * b), -(s' * c)} ∈ rep3 (lacunarySpec lam) D) ∨
       ({s' * a, s' * c, s' * d} ∈ rep3 (lacunarySpec lam) D ∧
        {-(s' * b), -(s' * b), -(s' * b)} ∈ rep3 (lacunarySpec lam) D)) := by
    intro s' U₁ U₂ hs' hU₁ hU₂ hUsum haU₁
    have hU₁card := (mem_rep3.mp hU₁).1
    rcases Multiset.exists_cons_of_mem haU₁ with ⟨R, hR⟩
    have hRcard : R.card = 2 := by have := congrArg Multiset.card hR; simp [hU₁card] at this; omega
    have hRU : R + U₂.map ((-s') * ·) = {b, b, b, c, d} := by
      rw [hR, Multiset.cons_add] at hUsum; exact (Multiset.cons_inj_right a).mp hUsum
    have hinv : ∀ {t : ℤ} (ht : t = 1 ∨ t = -1) (V : Multiset ℤ), V = (V.map (t * ·)).map (t * ·) :=
      fun ht V ↦ by
        simp only [Multiset.map_map]
        rw [show ((_ * ·) ∘ (_ * ·)) = id from funext fun x ↦ by rcases ht with h | h <;> simp [h]]
        simp
    have hinv₁ := hinv hs' U₁
    have hinv₂ := hinv (show -s' = 1 ∨ -s' = -1 by rcases hs' with h | h <;> simp [h]) U₂
    rcases multiset_split_five hRcard hRU with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [hinv₁, hR, h1] at hU₁; rw [hinv₂, h2] at hU₂
      simpa [Multiset.insert_eq_cons, neg_mul] using And.intro hU₁ hU₂
    · right; left; rw [hinv₁, hR, h1] at hU₁; rw [hinv₂, h2] at hU₂
      simpa [Multiset.insert_eq_cons, neg_mul] using And.intro hU₁ hU₂
    · right; right; left; rw [hinv₁, hR, h1] at hU₁; rw [hinv₂, h2] at hU₂
      simpa [Multiset.insert_eq_cons, neg_mul] using And.intro hU₁ hU₂
    · right; right; right; rw [hinv₁, hR, h1] at hU₁; rw [hinv₂, h2] at hU₂
      simpa [Multiset.insert_eq_cons, neg_mul] using And.intro hU₁ hU₂
  have hsum12 : T₁.map (s * ·) + T₂.map ((-s) * ·) = {a, b, b, b, c, d} := by
    have : (T₂.map (-·)).map (s * ·) = T₂.map ((-s) * ·) := by
      simp only [Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ ↦ by dsimp; rw [mul_neg, neg_mul]
    rwa [Multiset.map_add, this] at hSeq
  rcases Multiset.mem_add.mp (show a ∈ T₁.map (s * ·) + T₂.map ((-s) * ·) from hsum12 ▸ by simp)
    with ha₁ | ha₂
  · exact ⟨s, hs, hfrom hs hT₁ hT₂ hsum12 ha₁⟩
  · refine ⟨-s, by rcases hs with h | h <;> simp [h],
      hfrom (by rcases hs with h | h <;> simp [h]) hT₂ hT₁ ?_ ha₂⟩
    rwa [neg_neg, add_comm]

end Papers.arxiv_2510_20934
