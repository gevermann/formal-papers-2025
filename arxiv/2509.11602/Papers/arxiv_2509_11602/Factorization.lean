module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.CS2ICS
public import Papers.arxiv_2509_11602.FactorizationBackward

import Mathlib.Tactic.Linarith

/-!
# ICS-Factorization Characterization (Lemma 4) and Bidirectional Scheme Bound

This module combines `FactorizationForward`, `FactorizationBackward`, and `CS2ICS` to establish:

* **Lemma 4 (`lemma_ics_factorization_and_reference_structure`)**:
  `IsICSFactorization T F ↔ HasValidReferenceStructure T F` (`main.tex:385-443`).
* **Exact size identity (`smallestICSSize_eq_min_factorization_cost`)**:
  For every nonempty string `T`, `ĉ(T) = min (|F| + #(Type-C) + σ(T) - 1)` over all valid
  reference structures on factorizations of `T` (`main.tex:377-378`).
* **Bidirectional macro scheme bound (`main.tex:78,132,657`)**:
  `b(T) ≤ ĉ(T) ≤ 9 * c(T)`.

## Main results

* `Papers.arxiv_2509_11602.lemma_ics_factorization_and_reference_structure`: Lemma 4.
* `Papers.arxiv_2509_11602.smallestICSSize_eq_min_factorization_cost`: exact minimization
  characterization of `ĉ(T)`.
* `Papers.arxiv_2509_11602.bidirectionalScheme_of_validRefStructure`: every valid reference
  structure induces a bidirectional macro scheme of size `|F|`.
* `Papers.arxiv_2509_11602.smallestBidirectionalSize_le_smallestICSSize`: `b(T) ≤ ĉ(T)`.
* `Papers.arxiv_2509_11602.smallestBidirectionalSize_le_nine_mul`: `b(T) ≤ 9 * c(T)`.
-/

public section

namespace Papers.arxiv_2509_11602

section Lemma4

variable {α : Type*}

/-- **Lemma 4 (`lemma:ics_factorization_and_reference_structure`)** (`main.tex:385-443`):
A list of strings `F` is a valid ICS-factorization of `T` if and only if it admits a valid
reference structure satisfying conditions (i)–(iv). -/
theorem lemma_ics_factorization_and_reference_structure (T : List α) (F : List (List α)) :
    IsICSFactorization T F ↔ HasValidReferenceStructure T F := by
  classical
  rw [isICSFactorization_iff, hasValidReferenceStructure_iff]
  constructor
  · rintro ⟨G, hD, hint, rfl⟩
    obtain ⟨S, _⟩ := validRefStructure_of_ics hD hint
    exact ⟨S⟩
  · rintro ⟨S⟩
    obtain ⟨G, hD, hint, hF, _⟩ := ics_of_validRefStructure S
    exact ⟨G, hD, hint, hF⟩

/-- Exact minimization formula for the smallest internal collage system size `ĉ(T)`
(`main.tex:377-378`, `main.tex:642-643`):
for every nonempty string `T`, `ĉ(T) = min (|F| + #(Type-C) + σ(T) - 1)` over all valid reference
structures on factorizations of `T`. -/
theorem smallestICSSize_eq_min_factorization_cost [DecidableEq α] {T : List α} (hT : T ≠ []) :
    smallestICSSize T =
      sInf { m : ℕ | ∃ F, ∃ S : ValidReferenceStructure T F,
        m = F.length + S.numTypeC + T.toFinset.card - 1 } := by
  set M := { m : ℕ | ∃ F, ∃ S : ValidReferenceStructure T F,
    m = F.length + S.numTypeC + T.toFinset.card - 1 }
  obtain ⟨G₀, hsz₀, hD₀, hint₀⟩ := exists_internal_smallest hT
  obtain ⟨S₀, htr₀⟩ := validRefStructure_of_ics hD₀ hint₀
  have hne : M.Nonempty := ⟨_, G₀.icsFactorization, S₀, rfl⟩
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro m ⟨F, S, rfl⟩
    obtain ⟨G, hD, hint, _, _, _, hsz⟩ := ics_of_validRefStructure S
    rw [← hsz]
    exact smallestICSSize_le hD hint
  · refine le_trans (Nat.sInf_le ⟨G₀.icsFactorization, S₀, rfl⟩) ?_
    have hadd := G₀.prop_ics_leaves_add hint₀
    have hflen : G₀.icsFactorization.length = G₀.grammarTree.leafCount := by
      rw [G₀.icsFactorization_eq_leafStrings, ParseTree.length_leafStrings]
    have hatom : T.toFinset.card ≤ G₀.numAtomic := by
      rw [← CollageSystem.alphabetSize_eq]
      exact CollageSystem.alphabetSize_le_numAtomic hD₀
    rw [← hsz₀]; omega

end Lemma4

/-! ### Bidirectional Macro Scheme Bound `b(T) ≤ ĉ(T) ≤ 9 c(T)` -/

section BidirectionalBound

variable {α : Type*}

private def factorIndexOf (F : List (List α)) (p : ℕ) : ℕ :=
  ((List.range F.length).filter (fun k => decide (factorStarts F k ≤ p))).foldl max 0

private theorem factorIndexOf_spec {F : List (List α)} {k : ℕ} (hk : k < F.length) {p : ℕ}
    (hp1 : factorStarts F k ≤ p) (hp2 : p < factorStarts F (k + 1)) :
    factorIndexOf F p = k := by
  unfold factorIndexOf
  set L := (List.range F.length).filter (fun j => decide (factorStarts F j ≤ p))
  obtain ⟨_, hmem, hmax⟩ := foldl_max_spec L 0
  have hmem_L : ∀ j, j ∈ L ↔ j < F.length ∧ factorStarts F j ≤ p := by
    intro j; simp [L]
  have hk_le : k ≤ L.foldl max 0 := hmax k ((hmem_L k).mpr ⟨hk, hp1⟩)
  have hle_k : L.foldl max 0 ≤ k := by
    rcases hmem with h0 | hm
    · omega
    · obtain ⟨_, hj_le⟩ := (hmem_L _).mp hm
      by_contra hgt; push Not at hgt
      have hge := factorStarts_le_of_le (F := F) (by omega : k + 1 ≤ L.foldl max 0)
      omega
  omega

/-- Every valid reference structure on a factorization `F` of `T` yields a bidirectional macro
scheme for `T` of size `|F|` (`main.tex:78,132,657`). -/
theorem bidirectionalScheme_of_validRefStructure {T : List α} {F : List (List α)}
    (S : ValidReferenceStructure T F) :
    ∃ B : BidirectionalScheme α T, B.phrases.length = F.length := by
  have hfac := (isFactorization_iff T F).mp S.isFac
  set h := F.length
  let mkPhrase (k : Fin h) : BidirectionalPhrase α :=
    if h1 : F[k.1].length = 1 then
      .literal (F[k.1][0]'(by omega))
    else
      match S.ref k with
      | .typeA i _ => .copy (factorStarts F i) F[k.1].length
      | .typeB i _ => .copy (factorStarts F i) F[k.1].length
      | .typeC i _ b => .copy (factorStarts F i + b) F[k.1].length
  let phrases : List (BidirectionalPhrase α) := (List.finRange h).map mkPhrase
  have hplen : phrases.length = h := by simp [phrases]
  have hp_get : ∀ i : Fin phrases.length,
      phrases[i.1] = mkPhrase ⟨i.1, by omega⟩ := by
    intro i; simp [phrases]
  let rankFn (p : ℕ) : ℕ :=
    let k := factorIndexOf F p
    if hk : k < h then S.depth ⟨k, hk⟩ * (T.length + 1) + p else 0
  have hrank_at : ∀ (k : Fin h) {p : ℕ},
      factorStarts F k.1 ≤ p → p < factorStarts F (k.1 + 1) →
      rankFn p = S.depth k * (T.length + 1) + p := by
    intro k p hp1 hp2
    dsimp only [rankFn]
    rw [factorIndexOf_spec k.2 hp1 hp2]
    simp only [k.2, ↓reduceDIte]
    rfl
  have hexists_factor : ∀ {i j p : ℕ}, i ≤ j → j < h →
      factorStarts F i ≤ p → p < factorStarts F (j + 1) →
      ∃ t : Fin h, i ≤ t.1 ∧ t.1 ≤ j ∧ factorStarts F t.1 ≤ p ∧ p < factorStarts F (t.1 + 1) := by
    intro i j p hij hj hp1 hp2
    set L := (List.range h).filter (fun k => decide (factorStarts F k ≤ p))
    have hL : ∀ x, x ∈ L ↔ x < h ∧ factorStarts F x ≤ p := by intro x; simp [L]
    obtain ⟨_, hmem, hmax⟩ := foldl_max_spec L 0
    set t := L.foldl max 0
    have hi_le : i ≤ t := hmax i ((hL i).mpr ⟨by omega, hp1⟩)
    have ht_lt : t < h ∧ factorStarts F t ≤ p := by
      rcases hmem with h0 | hm
      · have hi0 : i = 0 := by omega
        subst hi0; exact ⟨by omega, by rw [h0]; exact hp1⟩
      · exact (hL t).mp hm
    have ht_le_j : t ≤ j := by
      by_contra hgt; push Not at hgt
      have hge := factorStarts_le_of_le (F := F) (by omega : j + 1 ≤ t)
      omega
    have hp_lt_succ : p < factorStarts F (t + 1) := by
      by_contra hge; push Not at hge
      have hlt_h : t + 1 < h := by
        by_contra hge'; push Not at hge'
        have h1 : t + 1 = h := by omega
        have h2 : factorStarts F (j + 1) ≤ factorStarts F h :=
          factorStarts_le_of_le (by omega)
        rw [h1] at hge; omega
      have hle := hmax (t + 1) ((hL (t + 1)).mpr ⟨hlt_h, hge⟩)
      omega
    exact ⟨⟨t, ht_lt.1⟩, hi_le, ht_le_j, ht_lt.2, hp_lt_succ⟩
  refine ⟨{
    phrases := phrases
    starts := fun i => factorStarts F i.1
    start_zero := factorStarts_zero F
    start_last := by
      dsimp only; rw [hplen, factorStarts_eq_length S.isFac le_rfl]
    start_step := by
      intro i
      dsimp only
      have hi : i.1 < h := by omega
      rw [factorStarts_succ hi, hp_get i]
      dsimp only [mkPhrase]
      split_ifs with h1
      · simp [h1]
      · cases S.ref ⟨i.1, hi⟩ <;> simp
    phrase_valid := by
      intro i
      dsimp only
      have hi : i.1 < h := by omega
      have hne : F[i.1] ≠ [] := hfac.2.2 _ (List.getElem_mem hi)
      have hpos : 0 < F[i.1].length := List.length_pos_iff.mpr hne
      rw [hp_get i]
      dsimp only [mkPhrase]
      split_ifs with h1
      · dsimp only
        rw [← h1, ← factorStarts_succ hi, slice_factorStarts_single S.isFac hi]
        apply List.ext_getElem
        · simp [h1]
        · intro j hj1 hj2
          have hj0 : j = 0 := by simpa using hj2
          subst hj0; rfl
      · have hgt : 1 < F[i.1].length := by omega
        have hv := S.ref_valid ⟨i.1, hi⟩ hgt
        cases hr : S.ref ⟨i.1, hi⟩ with
        | typeA a b =>
          rw [hr] at hv; dsimp only at hv ⊢
          have hfa_le : factorStarts F a ≤ factorStarts F (b + 1) :=
            factorStarts_le_of_le (by omega)
          have hfb_le : factorStarts F (b + 1) ≤ T.length := by
            rw [← factorStarts_eq_length S.isFac le_rfl]; exact factorStarts_le_of_le (by omega)
          have hlen_ab : factorStarts F a + F[i.1].length = factorStarts F (b + 1) := by
            have := congrArg List.length hv.2.2
            rw [length_slice hfb_le] at this; omega
          refine ⟨hpos, by omega, ?_⟩
          rw [← factorStarts_succ hi, slice_factorStarts_single S.isFac hi, hlen_ab, hv.2.2]
        | typeB a r =>
          rw [hr] at hv; dsimp only at hv ⊢
          have hsa_lt : factorStarts F a < factorStarts F i.1 :=
            factorStarts_strictMono S.isFac (by omega) (by omega)
          have hsi1_le : factorStarts F (i.1 + 1) ≤ T.length := by
            rw [← factorStarts_eq_length S.isFac le_rfl]; exact factorStarts_le_of_le (by omega)
          have hsi_add : factorStarts F i.1 + F[i.1].length = factorStarts F (i.1 + 1) :=
            (factorStarts_succ hi).symm
          have hper_pos : 0 < factorStarts F i.1 - factorStarts F a := by omega
          have hlen_u : (slice T (factorStarts F a) (factorStarts F i.1)).length =
              factorStarts F i.1 - factorStarts F a :=
            length_slice (le_trans (factorStarts_le_of_le (by omega)) hsi1_le)
          have hlen_F : F[i.1].length = (r - 1) * (factorStarts F i.1 - factorStarts F a) := by
            rw [hv.2.2.2, length_repeatStr, hlen_u]
          have hdiv : (factorStarts F i.1 - factorStarts F a) ∣ F[i.1].length :=
            ⟨r - 1, by rw [hlen_F, mul_comm]⟩
          have hq : F[i.1].length / (factorStarts F i.1 - factorStarts F a) = r - 1 := by
            rw [hlen_F, Nat.mul_div_cancel _ hper_pos]
          have hrep_slice : slice T (factorStarts F i.1) (factorStarts F i.1 + F[i.1].length) =
              repeatStr (slice T (factorStarts F a) (factorStarts F i.1))
                (F[i.1].length / (factorStarts F i.1 - factorStarts F a)) := by
            rw [hq, hsi_add, slice_factorStarts_single S.isFac hi, hv.2.2.2]
          have hov := (slice_eq_repeatStr_iff_overlap hsa_lt hdiv (by omega)).mp hrep_slice
          exact ⟨hpos, by omega, hov.symm⟩
        | typeC a b off =>
          rw [hr] at hv; dsimp only at hv ⊢
          have hfb_le : factorStarts F (b + 1) ≤ T.length := by
            rw [← factorStarts_eq_length S.isFac le_rfl]; exact factorStarts_le_of_le (by omega)
          have hfa_le : factorStarts F a ≤ factorStarts F (b + 1) :=
            factorStarts_le_of_le (by omega)
          refine ⟨hpos, by omega, ?_⟩
          rw [← factorStarts_succ hi, slice_factorStarts_single S.isFac hi]
          conv_lhs => rw [hv.2.2.2.2]
          rw [slice_slice hv.2.2.2.1, Nat.add_assoc]
    rank := rankFn
    rank_strict := by
      intro i src len hcopy off hoff
      have hi : i.1 < h := by omega
      rw [hp_get i] at hcopy
      dsimp only [mkPhrase] at hcopy
      by_cases h1 : F[i.1].length = 1
      · simp only [h1, ↓reduceDIte] at hcopy; cases hcopy
      · simp only [h1, ↓reduceDIte] at hcopy
        have hpos : 0 < F[i.1].length :=
          List.length_pos_of_ne_nil (hfac.2.2 _ (List.getElem_mem hi))
        have hgt : 1 < F[i.1].length := by omega
        have hv := S.ref_valid ⟨i.1, hi⟩ hgt
        have hlen_eq : len = F[i.1].length := by
          cases hr : S.ref ⟨i.1, hi⟩ <;> rw [hr] at hcopy <;>
            simp only [BidirectionalPhrase.copy.injEq] at hcopy <;> exact hcopy.2.symm
        have htarget_lt : factorStarts F i.1 + off < factorStarts F (i.1 + 1) := by
          rw [factorStarts_succ hi]; omega
        have hrank_tgt : rankFn (factorStarts F i.1 + off) =
            S.depth ⟨i.1, hi⟩ * (T.length + 1) + (factorStarts F i.1 + off) :=
          hrank_at ⟨i.1, hi⟩ (Nat.le_add_right _ _) htarget_lt
        rw [hrank_tgt]
        cases hr : S.ref ⟨i.1, hi⟩ with
        | typeA a b =>
          rw [hr] at hcopy hv; dsimp only at hv
          injection hcopy with hsrc hlen; subst hsrc hlen
          have hfb_le : factorStarts F (b + 1) ≤ T.length := by
            rw [← factorStarts_eq_length S.isFac le_rfl]; exact factorStarts_le_of_le (by omega)
          have hlen_ab : factorStarts F a + F[i.1].length = factorStarts F (b + 1) := by
            have := congrArg List.length hv.2.2
            rw [length_slice hfb_le] at this
            have := factorStarts_le_of_le (F := F) (by omega : a ≤ b + 1); omega
          obtain ⟨t, ht1, ht2, hp1, hp2⟩ :=
            hexists_factor (p := factorStarts F a + off) hv.1 (by omega)
              (Nat.le_add_right _ _) (by omega)
          rw [hrank_at t hp1 hp2]
          have hdp := S.depth_gt ⟨i.1, hi⟩ hgt t (by simp [hr]; omega)
            (by simp [hr]; omega)
          have hmul : (S.depth t + 1) * (T.length + 1) ≤ S.depth ⟨i.1, hi⟩ * (T.length + 1) :=
            Nat.mul_le_mul_right (T.length + 1) hdp
          rw [Nat.add_mul, one_mul] at hmul; omega
        | typeB a r =>
          rw [hr] at hcopy hv; dsimp only at hv
          injection hcopy with hsrc hlen; subst hsrc hlen
          have hsa_lt : factorStarts F a < factorStarts F i.1 :=
            factorStarts_strictMono S.isFac (by omega) (by omega)
          by_cases hlt_i : factorStarts F a + off < factorStarts F i.1
          · have hi_sub : i.1 - 1 + 1 = i.1 := by omega
            obtain ⟨t, ht1, ht2, hp1, hp2⟩ :=
              hexists_factor hv.2.1 (by omega) (Nat.le_add_right _ _) (by rw [hi_sub]; exact hlt_i)
            rw [hrank_at t hp1 hp2]
            have hdp := S.depth_gt ⟨i.1, hi⟩ hgt t (by simp [hr]; omega)
              (by simp [hr]; omega)
            have hmul : (S.depth t + 1) * (T.length + 1) ≤ S.depth ⟨i.1, hi⟩ * (T.length + 1) :=
              Nat.mul_le_mul_right (T.length + 1) hdp
            have hsi_le : factorStarts F i.1 ≤ T.length := by
              rw [← factorStarts_eq_length S.isFac le_rfl]; exact factorStarts_le_of_le (by omega)
            rw [Nat.add_mul, one_mul] at hmul; omega
          · rw [hrank_at ⟨i.1, hi⟩ (p := factorStarts F a + off)
              (by dsimp; omega) (by dsimp; omega)]
            omega
        | typeC a b c =>
          rw [hr] at hcopy hv; dsimp only at hv
          injection hcopy with hsrc hlen; subst hsrc hlen
          have hfb_le : factorStarts F (b + 1) ≤ T.length := by
            rw [← factorStarts_eq_length S.isFac le_rfl]; exact factorStarts_le_of_le (by omega)
          have hfa_le : factorStarts F a ≤ factorStarts F (b + 1) :=
            factorStarts_le_of_le (by omega)
          obtain ⟨t, ht1, ht2, hp1, hp2⟩ :=
            hexists_factor (p := factorStarts F a + c + off) hv.1 hv.2.1 (by omega) (by omega)
          rw [hrank_at t hp1 hp2]
          have hdp := S.depth_gt ⟨i.1, hi⟩ hgt t (by simp [hr]; omega)
            (by simp [hr]; omega)
          have hmul : (S.depth t + 1) * (T.length + 1) ≤ S.depth ⟨i.1, hi⟩ * (T.length + 1) :=
            Nat.mul_le_mul_right (T.length + 1) hdp
          rw [Nat.add_mul, one_mul] at hmul; omega
  }, hplen⟩

/-- `b(T) ≤ ĉ(T)` for every string `T` (`main.tex:78,132`). -/
theorem smallestBidirectionalSize_le_smallestICSSize (T : List α) :
    smallestBidirectionalSize T ≤ smallestICSSize T := by
  by_cases hT : T = []
  · subst hT
    let B0 : BidirectionalScheme α [] :=
      { phrases := []
        starts := fun _ => 0
        start_zero := rfl
        start_last := rfl
        start_step := fun i => Fin.elim0 i
        phrase_valid := fun i => Fin.elim0 i
        rank := fun _ => 0
        rank_strict := fun i => Fin.elim0 i }
    have h0 : smallestBidirectionalSize ([] : List α) ≤ 0 := smallestBidirectionalSize_le B0
    omega
  · classical
    obtain ⟨G, hsz, hD, hint⟩ := exists_internal_smallest hT
    obtain ⟨S, _⟩ := validRefStructure_of_ics hD hint
    obtain ⟨B, hBlen⟩ := bidirectionalScheme_of_validRefStructure S
    have hble : smallestBidirectionalSize T ≤ G.icsFactorization.length := by
      rw [← hBlen]; exact smallestBidirectionalSize_le B
    have hadd := G.prop_ics_leaves_add hint
    have hflen : G.icsFactorization.length = G.grammarTree.leafCount := by
      rw [G.icsFactorization_eq_leafStrings, ParseTree.length_leafStrings]
    have hatom : 1 ≤ G.numAtomic := by
      have hpos : 0 < T.toFinset.card :=
        Finset.card_pos.mpr (by
          cases hTe : T with
          | nil => exact False.elim (hT hTe)
          | cons a _ => exact ⟨a, by simp⟩)
      have := CollageSystem.alphabetSize_le_numAtomic hD
      rw [CollageSystem.alphabetSize_eq] at this; omega
    rw [← hsz]; omega

/-- Corollary of Theorem 3 (`main.tex:132,657`): `b(T) ≤ 9 * c(T)` for every string `T`. -/
theorem smallestBidirectionalSize_le_nine_mul (T : List α) :
    smallestBidirectionalSize T ≤ 9 * smallestCollageSize T :=
  le_trans (smallestBidirectionalSize_le_smallestICSSize T) (smallestICSSize_le_nine_mul T)

end BidirectionalBound

end Papers.arxiv_2509_11602
