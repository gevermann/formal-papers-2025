module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Barrese, Jennifer Elder, Pamela E.
   Harris, Anthony Simpson, "Enumerating Flat Fubini Rankings", arXiv:2504.06466,
   https://arxiv.org/abs/2504.06466. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import Papers.arxiv_2504_06466.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enumeration of Fubini Rankings and Cayley's Formula

Total enumeration of the set $\mathrm{FR}_n$ of Fubini rankings on `n` competitors in
*Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`, Section 1):

- **Smallest rank existence (`exists_zero_rank_of_isFubiniRanking`)**: every nonempty Fubini
  ranking attains rank `0` (1-indexed rank `1`).
- **Ordered Bell enumeration (`card_fubiniRankings_eq_orderedBell`)**: `(fubiniRankings n).card =
  Nat.orderedBell n`, with `(fubiniRankings 3).card = 13`.
- **Cayley's formula (`card_fubiniRankings_eq_cayley`)**:
  `|\mathrm{FR}_n| = \sum_{k=0}^n \sum_{j=0}^k (-1)^{k-j} \binom{k}{j} j^n`.

## Main declarations

- `Papers.«arxiv-2504.06466».exists_zero_rank_of_isFubiniRanking`,
  `Papers.«arxiv-2504.06466».card_fubiniRankings_eq_orderedBell`,
  `Papers.«arxiv-2504.06466».card_fubiniRankings_three`,
  `Papers.«arxiv-2504.06466».card_fubiniRankings_eq_cayley`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 1,
`\label{fubini numbers}` and $\mathrm{FR}_3$).

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Total enumeration of Fubini rankings and Cayley's formula -/

section OrderedBell

/-- Every Fubini ranking on `n ≥ 1` competitors assigns 0-indexed rank `0` (1-indexed rank `1`) to
at least one competitor. -/
theorem exists_zero_rank_of_isFubiniRanking {n : ℕ} (hn : 1 ≤ n) {r : Fin n → Fin n}
    (hr : IsFubiniRanking r) : ∃ p : Fin n, (r p : ℕ) = 0 := by
  by_contra hnone
  push Not at hnone
  have hex : ∃ m : ℕ, ∃ hm : m < n, ∃ p : Fin n, r p = ⟨m, hm⟩ :=
    ⟨(r ⟨0, hn⟩).1, (r ⟨0, hn⟩).2, ⟨0, hn⟩, rfl⟩
  let m := Nat.find hex
  obtain ⟨hm, p, hp⟩ := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hrp : (r p : ℕ) = m := by rw [hp]
    exact hnone p (hrp.trans hm0)
  have hzero : (Finset.univ.filter fun q : Fin n ↦ r q < ⟨m, hm⟩).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ hlt
    have hq_lt : (r q : ℕ) < m := Fin.lt_def.mp hlt
    exact Nat.find_min hex hq_lt ⟨(r q).2, q, rfl⟩
  have hcard := (isFubiniRanking_def r).mp hr ⟨m, hm⟩ ⟨p, hp⟩
  rw [hzero] at hcard
  exact hm_ne (by simpa using hcard.symm)

private def minRankSubset {n : ℕ} (r : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun p ↦ (r p : ℕ) = 0

private noncomputable def complEquiv {n : ℕ} (S : Finset (Fin n)) :
    Fin (n - S.card) ≃ {p : Fin n // p ∉ S} :=
  (Fintype.equivFinOfCardEq (α := {p : Fin n // p ∉ S}) (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin])).symm

private noncomputable def shiftDownRanking {n : ℕ} (S : Finset (Fin n)) (r : Fin n → Fin n)
    (hS : ∀ p : Fin n, p ∉ S → S.card ≤ (r p : ℕ)) :
    Fin (n - S.card) → Fin (n - S.card) :=
  fun i ↦
    let q := complEquiv S i
    ⟨(r q.1 : ℕ) - S.card, by
      have hge := hS q.1 q.2
      have hlt := (r q.1).isLt
      omega⟩

private theorem shiftDownRanking_val {n : ℕ} (S : Finset (Fin n)) (r : Fin n → Fin n)
    (hS : ∀ p : Fin n, p ∉ S → S.card ≤ (r p : ℕ)) (i : Fin (n - S.card)) :
    (shiftDownRanking S r hS i : ℕ) = (r (complEquiv S i).1 : ℕ) - S.card := rfl

private theorem isFubiniRanking_shiftDown {n : ℕ} {r : Fin n → Fin n} (hr : IsFubiniRanking r) :
    ∀ p : Fin n, p ∉ minRankSubset r → (minRankSubset r).card ≤ (r p : ℕ) := by
  intro p hp
  simp only [minRankSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hrpos : 0 < (r p : ℕ) := Nat.pos_of_ne_zero hp
  have hsub : minRankSubset r ⊆ Finset.univ.filter fun q : Fin n ↦ r q < r p := by
    intro q hq
    simp only [minRankSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact Fin.lt_def.mpr (by omega)
  have hcard := Finset.card_le_card hsub
  rw [(isFubiniRanking_def r).mp hr (r p) ⟨p, rfl⟩] at hcard
  exact hcard

private theorem isFubiniRanking_shiftDown_aux {n : ℕ} {r : Fin n → Fin n}
    (hr : IsFubiniRanking r) (S : Finset (Fin n)) (hS_eq : minRankSubset r = S)
    (hS : ∀ p : Fin n, p ∉ S → S.card ≤ (r p : ℕ)) :
    IsFubiniRanking (shiftDownRanking S r hS) := by
  rw [isFubiniRanking_def]
  intro i ⟨q, hq⟩
  have hq_not : (complEquiv S q).1 ∉ S := (complEquiv S q).2
  have hq_ge : S.card ≤ (r (complEquiv S q).1 : ℕ) := hS (complEquiv S q).1 hq_not
  have hval : (i : ℕ) + S.card = (r (complEquiv S q).1 : ℕ) := by
    have hq' := congrArg Fin.val hq
    rw [shiftDownRanking_val] at hq'
    omega
  have hcard_r := (isFubiniRanking_def r).mp hr (r (complEquiv S q).1) ⟨(complEquiv S q).1, rfl⟩
  have hsub_S : S ⊆ Finset.univ.filter fun p : Fin n ↦ r p < r (complEquiv S q).1 := by
    intro p hp
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
    have hp0 : (r p : ℕ) = 0 := by
      have hp' : p ∈ minRankSubset r := hS_eq ▸ hp
      simpa [minRankSubset] using hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  have he_inj : Function.Injective (fun a : Fin (n - S.card) ↦ (complEquiv S a).1) :=
    fun a b hab ↦ (complEquiv S).injective (Subtype.ext hab)
  have hmap :
      (Finset.univ.filter fun a : Fin (n - S.card) ↦ shiftDownRanking S r hS a < i).map
        ⟨fun a ↦ (complEquiv S a).1, he_inj⟩ =
        (Finset.univ.filter fun p : Fin n ↦ r p < r (complEquiv S q).1) \ S := by
    ext p
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_sdiff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha_not : (complEquiv S a).1 ∉ S := (complEquiv S a).2
      have ha_ge : S.card ≤ (r (complEquiv S a).1 : ℕ) := hS (complEquiv S a).1 ha_not
      have ha_lt : (shiftDownRanking S r hS a : ℕ) < (i : ℕ) := Fin.lt_def.mp ha
      rw [shiftDownRanking_val] at ha_lt
      exact ⟨Fin.lt_def.mpr (by omega), ha_not⟩
    · rintro ⟨hp_lt, hp_not⟩
      have happ : ((complEquiv S) ((complEquiv S).symm ⟨p, hp_not⟩)).1 = p :=
        congrArg Subtype.val ((complEquiv S).apply_symm_apply ⟨p, hp_not⟩)
      refine ⟨(complEquiv S).symm ⟨p, hp_not⟩, Fin.lt_def.mpr ?_, happ⟩
      have hp_ge := hS p hp_not
      have hlt_val : (r p : ℕ) < (r (complEquiv S q).1 : ℕ) := Fin.lt_def.mp hp_lt
      rw [shiftDownRanking_val, happ]
      omega
  have hcard_map :
      (Finset.univ.filter fun a : Fin (n - S.card) ↦ shiftDownRanking S r hS a < i).card =
        ((Finset.univ.filter fun p : Fin n ↦ r p < r (complEquiv S q).1) \ S).card := by
    rw [← hmap, Finset.card_map]
  rw [Finset.card_sdiff_of_subset hsub_S, hcard_r] at hcard_map
  omega

private theorem isFubiniRanking_shiftDown_isFubini {n : ℕ} {r : Fin n → Fin n}
    (hr : IsFubiniRanking r) :
    IsFubiniRanking (shiftDownRanking (minRankSubset r) r (isFubiniRanking_shiftDown hr)) :=
  isFubiniRanking_shiftDown_aux hr (minRankSubset r) rfl (isFubiniRanking_shiftDown hr)

private noncomputable def liftFromSubset {n : ℕ} (S : Finset (Fin n))
    (t : Fin (n - S.card) → Fin (n - S.card)) : Fin n → Fin n :=
  fun p ↦
    if hp : p ∈ S then ⟨0, by
      have : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
      have : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
      omega⟩
    else
      let a := (complEquiv S).symm ⟨p, hp⟩
      ⟨(t a : ℕ) + S.card, by
        have hlt := (t a).isLt
        omega⟩

private theorem liftFromSubset_val_of_mem {n : ℕ} (S : Finset (Fin n))
    (t : Fin (n - S.card) → Fin (n - S.card)) {p : Fin n} (hp : p ∈ S) :
    (liftFromSubset S t p : ℕ) = 0 := by
  dsimp [liftFromSubset]
  simp [hp]

private theorem liftFromSubset_val_of_not_mem {n : ℕ} (S : Finset (Fin n))
    (t : Fin (n - S.card) → Fin (n - S.card)) {p : Fin n} (hp : p ∉ S) :
    (liftFromSubset S t p : ℕ) = (t ((complEquiv S).symm ⟨p, hp⟩) : ℕ) + S.card := by
  dsimp [liftFromSubset]
  simp [hp]

private theorem isFubiniRanking_liftFromSubset {n : ℕ} {S : Finset (Fin n)} (hSne : S.Nonempty)
    {t : Fin (n - S.card) → Fin (n - S.card)} (ht : IsFubiniRanking t) :
    IsFubiniRanking (liftFromSubset S t) := by
  rw [isFubiniRanking_def]
  intro i ⟨p₀, hp₀⟩
  by_cases hp₀S : p₀ ∈ S
  · have hi0 : (i : ℕ) = 0 := by
      rw [← hp₀, liftFromSubset_val_of_mem S t hp₀S]
    rw [hi0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hlt
    have hlt' : (liftFromSubset S t p : ℕ) < 0 := by
      have := Fin.lt_def.mp hlt
      omega
    omega
  · let a₀ := (complEquiv S).symm ⟨p₀, hp₀S⟩
    have ha₀ : (t a₀ : ℕ) + S.card = (i : ℕ) := by
      have h1 := congrArg Fin.val hp₀
      rw [liftFromSubset_val_of_not_mem S t hp₀S] at h1
      exact h1
    have hcard_t := (isFubiniRanking_def t).mp ht (t a₀) ⟨a₀, rfl⟩
    have hS_sub : S ⊆ Finset.univ.filter fun p : Fin n ↦ liftFromSubset S t p < i := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      rw [liftFromSubset_val_of_mem S t hp]
      have hpos : 0 < S.card := Finset.card_pos.mpr hSne
      omega
    have he_inj : Function.Injective (fun a : Fin (n - S.card) ↦ (complEquiv S a).1) :=
      fun a b hab ↦ (complEquiv S).injective (Subtype.ext hab)
    have hmap :
        (Finset.univ.filter fun a : Fin (n - S.card) ↦ t a < t a₀).map
          ⟨fun a ↦ (complEquiv S a).1, he_inj⟩ =
          (Finset.univ.filter fun p : Fin n ↦ liftFromSubset S t p < i) \ S := by
      ext p
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_sdiff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hpS : (complEquiv S a).1 ∉ S := (complEquiv S a).2
        refine ⟨Fin.lt_def.mpr ?_, hpS⟩
        rw [liftFromSubset_val_of_not_mem S t hpS]
        have heq : (complEquiv S).symm ⟨(complEquiv S a).1, hpS⟩ = a :=
          (complEquiv S).symm_apply_apply a
        change (t ((complEquiv S).symm ⟨(complEquiv S a).1, hpS⟩) : ℕ) + S.card < (i : ℕ)
        rw [heq]
        have ha' : (t a : ℕ) < (t a₀ : ℕ) := Fin.lt_def.mp ha
        omega
      · rintro ⟨hp_lt, hpS⟩
        have happ : ((complEquiv S) ((complEquiv S).symm ⟨p, hpS⟩)).1 = p :=
          congrArg Subtype.val ((complEquiv S).apply_symm_apply ⟨p, hpS⟩)
        refine ⟨(complEquiv S).symm ⟨p, hpS⟩, Fin.lt_def.mpr ?_, happ⟩
        have hp_lt' : (liftFromSubset S t p : ℕ) < (i : ℕ) := Fin.lt_def.mp hp_lt
        rw [liftFromSubset_val_of_not_mem S t hpS] at hp_lt'
        omega
    have hcard_sdiff := Finset.card_sdiff_of_subset hS_sub
    rw [← hmap, Finset.card_map, hcard_t] at hcard_sdiff
    have hle_S : S.card ≤ (Finset.univ.filter fun p : Fin n ↦ liftFromSubset S t p < i).card :=
      Finset.card_le_card hS_sub
    omega

private theorem minRankSubset_liftFromSubset {n : ℕ} {S : Finset (Fin n)} (hSne : S.Nonempty)
    {t : Fin (n - S.card) → Fin (n - S.card)} :
    minRankSubset (liftFromSubset S t) = S := by
  ext p
  simp only [minRankSubset, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hp : p ∈ S
  · simp [hp, liftFromSubset_val_of_mem S t hp]
  · have hpos : 0 < S.card := Finset.card_pos.mpr hSne
    rw [liftFromSubset_val_of_not_mem S t hp]
    constructor
    · intro h0; omega
    · intro hmem; exact absurd hmem hp

private theorem shiftDownRanking_liftFromSubset {n : ℕ} {S : Finset (Fin n)}
    {t : Fin (n - S.card) → Fin (n - S.card)}
    (hS : ∀ p : Fin n, p ∉ S → S.card ≤ (liftFromSubset S t p : ℕ)) :
    shiftDownRanking S (liftFromSubset S t) hS = t := by
  funext a
  ext
  rw [shiftDownRanking_val, liftFromSubset_val_of_not_mem S t (complEquiv S a).2]
  have heq : (complEquiv S).symm ⟨(complEquiv S a).1, (complEquiv S a).2⟩ = a :=
    (complEquiv S).symm_apply_apply a
  rw [heq]
  omega

private theorem liftFromSubset_shiftDownRanking_aux {n : ℕ} {r : Fin n → Fin n}
    (S : Finset (Fin n)) (hS_eq : minRankSubset r = S)
    (hS : ∀ p : Fin n, p ∉ S → S.card ≤ (r p : ℕ)) :
    liftFromSubset S (shiftDownRanking S r hS) = r := by
  funext p
  ext
  by_cases hp : p ∈ S
  · rw [liftFromSubset_val_of_mem S _ hp]
    have hp' : p ∈ minRankSubset r := hS_eq ▸ hp
    simp only [minRankSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    exact hp'.symm
  · rw [liftFromSubset_val_of_not_mem S _ hp, shiftDownRanking_val]
    have happ : ((complEquiv S) ((complEquiv S).symm ⟨p, hp⟩)).1 = p :=
      congrArg Subtype.val ((complEquiv S).apply_symm_apply ⟨p, hp⟩)
    rw [happ]
    have hgp := hS p hp
    omega

private theorem liftFromSubset_shiftDownRanking {n : ℕ} {r : Fin n → Fin n}
    (hr : IsFubiniRanking r) :
    liftFromSubset (minRankSubset r)
      (shiftDownRanking (minRankSubset r) r (isFubiniRanking_shiftDown hr)) = r :=
  liftFromSubset_shiftDownRanking_aux (minRankSubset r) rfl (isFubiniRanking_shiftDown hr)

private theorem sigma_shiftDown_liftFromSubset {n : ℕ} {S : Finset (Fin n)} (hSne : S.Nonempty)
    {t : Fin (n - S.card) → Fin (n - S.card)}
    (hS' : ∀ p : Fin n, p ∉ minRankSubset (liftFromSubset S t) →
      (minRankSubset (liftFromSubset S t)).card ≤ (liftFromSubset S t p : ℕ)) :
    (⟨minRankSubset (liftFromSubset S t),
      shiftDownRanking (minRankSubset (liftFromSubset S t)) (liftFromSubset S t) hS'⟩ :
        Σ U : Finset (Fin n), Fin (n - U.card) → Fin (n - U.card)) = ⟨S, t⟩ := by
  have hmin : minRankSubset (liftFromSubset S t) = S := minRankSubset_liftFromSubset hSne (t := t)
  have hS : ∀ p : Fin n, p ∉ S → S.card ≤ (liftFromSubset S t p : ℕ) := by
    intro p hp
    have := hS' p (by rwa [hmin])
    rwa [hmin] at this
  have h1 :
      (⟨minRankSubset (liftFromSubset S t),
        shiftDownRanking (minRankSubset (liftFromSubset S t)) (liftFromSubset S t) hS'⟩ :
          Σ U : Finset (Fin n), Fin (n - U.card) → Fin (n - U.card)) =
        ⟨S, shiftDownRanking S (liftFromSubset S t) hS⟩ := by
    generalize minRankSubset (liftFromSubset S t) = U at hmin hS' ⊢
    subst hmin
    rfl
  exact h1.trans (congrArg (Sigma.mk S) (shiftDownRanking_liftFromSubset hS))

/-- The number of Fubini rankings on `n` competitors equals the `n`-th ordered Bell number
`Nat.orderedBell n`. -/
theorem card_fubiniRankings_eq_orderedBell (n : ℕ) :
    (fubiniRankings n).card = Nat.orderedBell n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hu : fubiniRankings 0 = Finset.univ := by
        ext r
        simp only [mem_fubiniRankings, Finset.mem_univ, iff_true, isFubiniRanking_def]
        intro i
        exact Fin.elim0 i
      rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_pos m
      let dom := (Finset.univ.filter (Finset.Nonempty : Finset (Fin (m + 1)) → Prop)).sigma
        fun S ↦ fubiniRankings (m + 1 - S.card)
      have hbij : (fubiniRankings (m + 1)).card = dom.card := by
        refine Finset.card_bij
          (fun r hr ↦ ⟨minRankSubset r, shiftDownRanking (minRankSubset r) r
            (isFubiniRanking_shiftDown (mem_fubiniRankings.mp hr))⟩) ?_ ?_ ?_
        · intro r hr
          have hr' := mem_fubiniRankings.mp hr
          obtain ⟨p, hp⟩ := exists_zero_rank_of_isFubiniRanking hn hr'
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, ?_⟩⟩,
            mem_fubiniRankings.mpr (isFubiniRanking_shiftDown_isFubini hr')⟩
          simpa [minRankSubset] using hp
        · intro r₁ hr₁ r₂ hr₂ heq
          have hr₁' := mem_fubiniRankings.mp hr₁
          have hr₂' := mem_fubiniRankings.mp hr₂
          have hS : minRankSubset r₁ = minRankSubset r₂ := congrArg Sigma.fst heq
          have hsh :
              HEq (shiftDownRanking (minRankSubset r₁) r₁ (isFubiniRanking_shiftDown hr₁'))
                (shiftDownRanking (minRankSubset r₂) r₂ (isFubiniRanking_shiftDown hr₂')) :=
            (Sigma.ext_iff.mp heq).2
          have h1 := liftFromSubset_shiftDownRanking hr₁'
          have h2 := liftFromSubset_shiftDownRanking hr₂'
          rw [← h1, ← h2]
          congr 1
        · rintro ⟨S, t⟩ hmem
          dsimp [dom] at hmem
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          obtain ⟨hSne, ht⟩ := hmem
          have ht' := mem_fubiniRankings.mp ht
          refine ⟨liftFromSubset S t,
            mem_fubiniRankings.mpr (isFubiniRanking_liftFromSubset hSne ht'), ?_⟩
          exact sigma_shiftDown_liftFromSubset hSne
            (isFubiniRanking_shiftDown (isFubiniRanking_liftFromSubset hSne ht'))
      rw [hbij]
      dsimp [dom]
      rw [Finset.card_sigma]
      have hsub_ih :
          ∀ S ∈ Finset.univ.filter (Finset.Nonempty : Finset (Fin (m + 1)) → Prop),
            (fubiniRankings (m + 1 - S.card)).card = Nat.orderedBell (m + 1 - S.card) := by
        intro S hS
        have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
        have hpos : 0 < S.card := Finset.card_pos.mpr hSne
        exact ih (m + 1 - S.card) (by omega)
      rw [Finset.sum_congr rfl hsub_ih]
      have hgroup :
          ∑ S ∈ Finset.univ.filter (Finset.Nonempty : Finset (Fin (m + 1)) → Prop),
            Nat.orderedBell (m + 1 - S.card) =
              ∑ j ∈ Finset.Icc 1 (m + 1), (m + 1).choose j * Nat.orderedBell (m + 1 - j) := by
        have hpart := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (Finset.Nonempty : Finset (Fin (m + 1)) → Prop))
          (t := Finset.Icc 1 (m + 1))
          (g := fun S : Finset (Fin (m + 1)) ↦ S.card)
          (f := fun S : Finset (Fin (m + 1)) ↦ Nat.orderedBell (m + 1 - S.card))
          fun S hS ↦ by
            have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
            exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hSne,
              S.card_le_univ.trans_eq (Fintype.card_fin _)⟩
        rw [← hpart]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hconst :
            ∑ x ∈ (Finset.univ.filter (Finset.Nonempty : Finset (Fin (m + 1)) → Prop)).filter
                (fun S ↦ S.card = j), Nat.orderedBell (m + 1 - x.card) =
              ((Finset.univ.filter (Finset.Nonempty : Finset (Fin (m + 1)) → Prop)).filter
                (fun S ↦ S.card = j)).card * Nat.orderedBell (m + 1 - j) := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
        rw [hconst]
        congr 1
        have hpow :
            ((Finset.univ.filter (Finset.Nonempty : Finset (Fin (m + 1)) → Prop)).filter
                (fun S ↦ S.card = j)) =
              Finset.powersetCard j (Finset.univ : Finset (Fin (m + 1))) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ, Finset.nonempty_iff_ne_empty]
          constructor
          · rintro ⟨_, hcard⟩
            exact hcard
          · intro hcard
            exact ⟨by intro h0; subst h0; simp at hcard; omega, hcard⟩
        rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hgroup, ← Nat.orderedBell_eq_sum_Icc (m + 1) hn]

/-- Evaluation on `n = 3`: $|\mathrm{FR}_3| = 13$. -/
theorem card_fubiniRankings_three : (fubiniRankings 3).card = 13 := by
  rw [card_fubiniRankings_eq_orderedBell, Nat.orderedBell_three]

private theorem choose_alt_sum_eq_ite (k m : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j.choose m : ℤ) =
      if k = m then 1 else 0 := by
  by_cases hmk : m ≤ k
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
    have hsplit :
        Finset.range (k + 1) = Finset.range m ∪ Finset.Ico m (k + 1) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m (k + 1)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero :
        ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j.choose m : ℤ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero]
    rw [hzero, zero_add]
    have hreindex :
        ∑ j ∈ Finset.Ico m (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j.choose m : ℤ) =
          (k.choose m : ℤ) *
            ∑ t ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - t) * (d.choose t : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun j ↦ j - m) (fun t ↦ m + t) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro t ht
        have := Finset.mem_range.mp ht
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j hj
        obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hj
        omega
      · intro t _
        omega
      · intro j hj
        obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hj
        have hkm : k - j = d - (j - m) := by omega
        have hmul : k.choose j * j.choose m = k.choose m * d.choose (j - m) := by
          have h1' := Nat.choose_mul (n := k) (k := j) (s := m) h1
          have hd' : k - m = d := by omega
          simpa [hd', Nat.mul_comm] using h1'
        rw [hkm]
        have hmulz : (k.choose j : ℤ) * (j.choose m : ℤ) =
            (k.choose m : ℤ) * (d.choose (j - m) : ℤ) := by
          exact_mod_cast hmul
        calc
          (-1 : ℤ) ^ (d - (j - m)) * (k.choose j : ℤ) * (j.choose m : ℤ)
              = (-1 : ℤ) ^ (d - (j - m)) * ((k.choose j : ℤ) * (j.choose m : ℤ)) := by ring
          _ = (-1 : ℤ) ^ (d - (j - m)) * ((k.choose m : ℤ) * (d.choose (j - m) : ℤ)) := by
              rw [hmulz]
          _ = (k.choose m : ℤ) * ((-1 : ℤ) ^ (d - (j - m)) * (d.choose (j - m) : ℤ)) := by ring
    rw [hreindex]
    by_cases hd0 : d = 0
    · subst hd0
      have hkm : k = m := by omega
      simp [hkm]
    · have hne : k ≠ m := by omega
      simp only [hne, ↓reduceIte]
      have halt : ∑ t ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - t) * (d.choose t : ℤ) = 0 := by
        calc
          ∑ t ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d - t) * (d.choose t : ℤ)
              = ∑ t ∈ Finset.range (d + 1), (1 : ℤ) ^ t * (-1 : ℤ) ^ (d - t) * (d.choose t : ℤ) :=
                Finset.sum_congr rfl fun t _ ↦ by ring
          _ = ((1 : ℤ) + (-1)) ^ d := (add_pow 1 (-1) d).symm
          _ = 0 := by simp [hd0]
      rw [halt, mul_zero]
  · have hne : k ≠ m := by omega
    simp only [hne, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjlt : j < m := by have := Finset.mem_range.mp hj; omega
      rw [Nat.choose_eq_zero_of_lt hjlt, Nat.cast_zero, mul_zero]

/-- Cayley's alternating-sum formula for Fubini rankings (`\label{fubini numbers}`):
`|\mathrm{FR}_n| = \sum_{k=0}^n \sum_{j=0}^k (-1)^{k-j} \binom{k}{j} j^n`. -/
theorem card_fubiniRankings_eq_cayley (n : ℕ) :
    ((fubiniRankings n).card : ℤ) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n := by
  rw [card_fubiniRankings_eq_orderedBell, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow :
      ∀ j : ℕ, (j : ℤ) ^ n =
        ∑ m ∈ Finset.range (n + 1),
          (n.stirlingSecond m : ℤ) * (m.factorial : ℤ) * (j.choose m : ℤ) := by
    intro j
    have hnat := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial j n
    have hz : (j : ℤ) ^ n =
        ∑ m ∈ Finset.range (n + 1), (n.stirlingSecond m : ℤ) * (j.descFactorial m : ℤ) := by
      exact_mod_cast hnat
    rw [hz]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdesc : j.descFactorial m = m.factorial * j.choose m :=
      Nat.descFactorial_eq_factorial_mul_choose j m
    rw [hdesc]
    push_cast
    ring
  simp_rw [hpow]
  have hinner :
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) *
          ∑ m ∈ Finset.range (n + 1),
            (n.stirlingSecond m : ℤ) * (m.factorial : ℤ) * (j.choose m : ℤ) =
        ∑ m ∈ Finset.range (n + 1), (n.stirlingSecond m : ℤ) * (m.factorial : ℤ) *
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j.choose m : ℤ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hinner]
  simp_rw [choose_alt_sum_eq_ite]
  have hite :
      ∑ m ∈ Finset.range (n + 1),
          (n.stirlingSecond m : ℤ) * (m.factorial : ℤ) * (if k = m then (1 : ℤ) else 0) =
        if k ∈ Finset.range (n + 1) then
          (n.stirlingSecond k : ℤ) * (k.factorial : ℤ)
        else 0 := by
    simp_rw [mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq (Finset.range (n + 1)) k fun m ↦
      (n.stirlingSecond m : ℤ) * (m.factorial : ℤ)
  rw [hite]
  simp only [hk, ↓reduceIte]
  ring

end OrderedBell

end Papers.arxiv_2504_06466
