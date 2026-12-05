module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savinien Kreczman, Sébastien Labbé, Manon
   Stipulanti, "Positionality of Dumont--Thomas numeration systems for integers",
   arXiv:2503.04487, https://arxiv.org/abs/2503.04487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_04487/README.md.
-/
public import Papers.arxiv_2503_04487.Bertrand
public import Papers.arxiv_2503_04487.Simplification

import Mathlib.Tactic.FinCases

/-!
# Fabre's Theorem and the Weak Parry Characterization for Dumont–Thomas Systems

This module formalizes Fabre's unified equality theorem between Fabre-like Dumont–Thomas numeration
systems and Bertrand numeration systems under the weak Parry condition, Fabre's substitutions
`μ_β`, `μ_β'`, and the trivial Fabre substitution, the realization of all Parry–Bertrand numeration
systems as Dumont–Thomas systems, the complete equivalence between Bertrand/Parry–Bertrand
characterization and the weak lexicographic Parry condition, and the benchmark positional
Fabre-like system (`a ↦ aab, b ↦ aaaa`) that is not a Bertrand system, all proved under standard
Lean axioms following Kreczman, Labbé, and Stipulanti (`arXiv:2503.04487`).

## Main declarations

* **Fabre's theorem for `fabreLikeSubst`**: `one_le_fabreLikeDigits_zero`,
  `bertrandWeights_fabreLikeDigits_eq_length_iterWord`,
  `evalPosNat_bertrandWeights_dtRepNat_fabreLikeSubst`, `isPositionalNat_fabreLikeSubst`,
  `dtRepNat_fabreLikeSubst_eq_greedyRep_of_satisfiesWeakParry`.
* **Fabre substitutions and Parry–Bertrand realization**:
  `fabreBetaSubst`, `fabreLikeDigits_fabreBetaSubst`,
  `dtRepNat_fabreBetaSubst_eq_canonicalBertrandRep`, `fabreModifiedBetaSubst`,
  `fabreLikeDigits_fabreModifiedBetaSubst`,
  `dtRepNat_fabreModifiedBetaSubst_eq_nonCanonicalBertrandRep`, `trivialFabreSubst`,
  `fabreLikeDigits_trivialFabreSubst`, `dtRepNat_trivialFabreSubst_eq_trivialBertrandRep`,
  `exists_fabreLike_dtRepNat_eq_of_isParryBertrandSystem`,
  `exists_isFabreLike_dtRepNat_eq_of_isParryBertrandSystem`.
* **Equivalence with the weak Parry condition**: `dtRepNat_fabreLikeSubst_iterWord_pred`,
  `not_lex_map_range_dtRepNat_fabreLikeSubst`,
  `satisfiesWeakParry_of_dtRepNat_fabreLikeSubst_eq_greedyRep`,
  `isParryBertrandSystem_dtRepNat_fabreLikeSubst_of_satisfiesWeakParry`,
  `isBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry`,
  `isParryBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry`, `fabreSpineLetter`,
  `fabreSpineDigits`, `IsFabreLike.isBertrandSystem_dtRepNat_iff_satisfiesWeakParry`,
  `IsFabreLike.isParryBertrandSystem_dtRepNat_iff_satisfiesWeakParry`.
* **Non-Bertrand benchmark**: `dmnsNotBertrandSubst`, `dmnsNotBertrandFixedPoint`,
  `bertrandWeights_dmnsNotBertrand_values`, `dtRepNat_dmnsNotBertrand_nine`,
  `greedyRep_dmnsNotBertrand_nine`, `not_satisfiesWeakParry_dmnsNotBertrand`,
  `isPositionalNat_dtRepNat_dmnsNotBertrand`, `not_isBertrandSystem_dtRepNat_dmnsNotBertrand`.

## Source correspondence

Corresponds to `paper-long.tex` (Section 3.3, lines 1604–1696):
* Fabre's substitution `\label{eq: substitution beta}` and `\cite[Theorem 2]{Fabre-1995}`
  (lines 1604–1613): `fabreBetaSubst`, `bertrandWeights_fabreLikeDigits_eq_length_iterWord`,
  `dtRepNat_fabreLikeSubst_eq_greedyRep_of_satisfiesWeakParry`,
  `dtRepNat_fabreBetaSubst_eq_canonicalBertrandRep`.
* `\label{prop: Bertrand-implique-DTFabrelike}` (lines 1633–1645):
  `fabreModifiedBetaSubst`, `trivialFabreSubst`,
  `exists_fabreLike_dtRepNat_eq_of_isParryBertrandSystem`,
  `exists_isFabreLike_dtRepNat_eq_of_isParryBertrandSystem`.
* `\label{ex: DMNS not Bertrand}` (lines 1650–1655):
  `dmnsNotBertrandSubst`, `bertrandWeights_dmnsNotBertrand_values`,
  `dtRepNat_dmnsNotBertrand_nine`, `greedyRep_dmnsNotBertrand_nine`,
  `not_satisfiesWeakParry_dmnsNotBertrand`, `not_isBertrandSystem_dtRepNat_dmnsNotBertrand`,
  `isPositionalNat_dtRepNat_dmnsNotBertrand`.
* `\label{pro: equivalence with Parry condition}` and `\label{eq: parry-condition-db*}`
  (lines 1664–1695): `isBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry`,
  `isParryBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry`,
  `IsFabreLike.isBertrandSystem_dtRepNat_iff_satisfiesWeakParry`,
  `IsFabreLike.isParryBertrandSystem_dtRepNat_iff_satisfiesWeakParry`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04487

/-! ### 1. Fabre's Unified Theorem for `fabreLikeSubst` -/

section FabreSubst

/-- When `0 < d ⟨0, hn⟩`, the initial digit of `fabreLikeDigits n hn k d` is at least `1`. -/
theorem one_le_fabreLikeDigits_zero {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) : 1 ≤ fabreLikeDigits n hn k d 0 := by
  rw [fabreLikeDigits_of_lt n hn k d (by omega : 0 < n)]; exact hd₀

/-- The Bertrand weight sequence of `fabreLikeDigits n hn k d` coincides with the iterated-word
lengths `|μ^i(0)|` of `fabreLikeSubst n hn k d`. -/
theorem bertrandWeights_fabreLikeDigits_eq_length_iterWord (n : ℕ) (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (i : ℕ) :
    bertrandWeights (fabreLikeDigits n hn k d) i =
      ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ i).length := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [bertrandWeights_succ, length_iterWord_fabreLikeSubst_succ]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih (i - j.1) (by omega)]

private lemma map_range_succ_shiftSeq (d : ℕ → ℕ) (m t : ℕ) :
    (List.range (t + 1)).map (shiftSeq m d) =
      d m :: (List.range t).map (shiftSeq (m + 1) d) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [shiftSeq_apply, Nat.add_zero]
  congr 1; apply List.map_congr_left; intro j _
  simp [Function.comp, shiftSeq_apply, Nat.add_assoc, Nat.add_comm 1 j]

private lemma drop_map_range (f : ℕ → ℕ) (i m : ℕ) :
    ((List.range m).map f).drop i = (List.range (m - i)).map (shiftSeq i f) := by
  induction i generalizing f m with
  | zero => simp [shiftSeq_zero]
  | succ i ih =>
    cases m with
    | zero => simp
    | succ t =>
      have hmap : (List.range (t + 1)).map f = f 0 :: (List.range t).map (shiftSeq 1 f) := by
        simpa [shiftSeq_zero] using map_range_succ_shiftSeq f 0 t
      rw [hmap, List.drop_succ_cons, ih (shiftSeq 1 f) t, Nat.succ_sub_succ_eq_sub,
        ← shiftSeq_add, Nat.add_comm 1 i]

private lemma length_expand_pow_replicate_fabreLikeSubst (n : ℕ) (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (t r : ℕ) :
    (((fabreLikeSubst n hn k d).pow t).expand (List.replicate r ⟨0, hn⟩)).length =
      r * bertrandWeights (fabreLikeDigits n hn k d) t := by
  induction r with
  | zero => simp
  | succ r ihr =>
    rw [List.replicate_succ, WordMorphism.expand_cons, List.length_append,
      ← WordMorphism.iterWord_eq_mapLetter_pow,
      ← bertrandWeights_fabreLikeDigits_eq_length_iterWord, ihr, Nat.succ_mul]
    omega

private lemma length_iterWord_fabreLikeChain_eq_evalPosNat (n : ℕ) (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (t m : ℕ) :
    ((fabreLikeSubst n hn k d).iterWord (fabreLikeChain n hn k m) t).length =
      evalPosNat (bertrandWeights (fabreLikeDigits n hn k d))
        ((List.range t).map (shiftSeq m (fabreLikeDigits n hn k d))) + 1 := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    rw [iterWord_add (fabreLikeSubst n hn k d) _ t 1, WordMorphism.iterWord_one,
      fabreLikeSubst_mapLetter, WordMorphism.expand_append, WordMorphism.expand_singleton,
      ← WordMorphism.iterWord_eq_mapLetter_pow, List.length_append,
      length_expand_pow_replicate_fabreLikeSubst, ← fabreLikeChain_succ n hn k m,
      ← fabreLikeDigits_def n hn k d m, ih (m + 1), map_range_succ_shiftSeq, evalPosNat_cons,
      List.length_map, List.length_range]
    omega

private lemma length_iterWord_fabreLikeSubst_eq_evalPosNat (n : ℕ) (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (c : Fin n) (t : ℕ) :
    ((fabreLikeSubst n hn k d).iterWord c t).length =
      evalPosNat (bertrandWeights (fabreLikeDigits n hn k d))
        ((List.range t).map (shiftSeq c.1 (fabreLikeDigits n hn k d))) + 1 := by
  simpa only [fabreLikeChain_of_lt n hn k c.isLt] using
    length_iterWord_fabreLikeChain_eq_evalPosNat n hn k d t c.1

private lemma length_admissibleEval_fabreLikeSubst_eq_evalPosNat (n : ℕ) (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) {c : Fin n} {seq : List (List (Fin n) × Fin n)}
    (hseq : IsLetterAdmissible (fabreLikeSubst n hn k d) c seq) :
    (admissibleEval (fabreLikeSubst n hn k d) seq).length =
      evalPosNat (bertrandWeights (fabreLikeDigits n hn k d)) (admissibleDigits seq) := by
  induction seq using List.reverseRecOn generalizing c with
  | nil => simp
  | append_singleton init p ih =>
    obtain ⟨m, b⟩ := p
    rw [isLetterAdmissible_append_singleton] at hseq
    obtain ⟨hpref, hinit⟩ := hseq
    have hm_len : m.length ≤ d c := by
      have hle := hpref.length_le
      simp only [fabreLikeSubst_mapLetter, List.length_append, List.length_replicate,
        List.length_singleton] at hle; omega
    have hm_rep : m = List.replicate m.length ⟨0, hn⟩ := by
      rcases hpref with ⟨s, hs⟩
      have ht := congrArg (List.take m.length) hs
      rw [List.append_assoc, List.take_left' rfl, fabreLikeSubst_mapLetter,
        List.take_append_of_le_length (by simp [hm_len]), List.take_replicate,
        Nat.min_eq_left hm_len] at ht
      exact ht
    have hexp_len : (((fabreLikeSubst n hn k d).pow init.length).expand m).length =
        m.length * bertrandWeights (fabreLikeDigits n hn k d) init.length := by
      conv_lhs => rw [hm_rep]
      exact length_expand_pow_replicate_fabreLikeSubst n hn k d init.length m.length
    rw [admissibleEval_append_singleton, List.length_append, hexp_len, ih hinit,
      admissibleDigits_append_singleton, evalPosNat_cons, length_admissibleDigits]

/-- Positional evaluation of `dtRepNat` for any `fabreLikeSubst` with `bertrandWeights` recovers
every natural number `N` (even without the weak Parry condition). -/
theorem evalPosNat_bertrandWeights_dtRepNat_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) (N : ℕ) :
    evalPosNat (bertrandWeights (fabreLikeDigits n hn k d))
      (dtRepNat (fabreLikeSubst n hn k d) (isSubstitution_fabreLikeSubst hn k d hd₀) ⟨0, hn⟩
        (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0 N) = N := by
  by_cases hN : N = 0
  · subst hN; simp
  · obtain ⟨seq, hadm, _, heval, _, hrep⟩ := dtRepNat_eq_admissibleDigits
      (isSubstitution_fabreLikeSubst hn k d hd₀)
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) hu hu0 (by omega : 1 ≤ N)
    rw [hrep, ← length_admissibleEval_fabreLikeSubst_eq_evalPosNat n hn k d hadm, ← heval,
      List.length_infPrefix]

/-- Every Dumont–Thomas numeration system over `ℕ` associated with `fabreLikeSubst n hn k d`
(`0 < d ⟨0, hn⟩`) is positional over `ℕ`. -/
theorem isPositionalNat_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) {u : ℕ → Fin n} (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u)
    (hu0 : u 0 = ⟨0, hn⟩) :
    IsPositionalNat (dtRepNat (fabreLikeSubst n hn k d) (isSubstitution_fabreLikeSubst hn k d hd₀)
      ⟨0, hn⟩ (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0) :=
  ⟨⟨maxSubstDigit _ (isSubstitution_fabreLikeSubst hn k d hd₀),
    dtRepNat_digit_le (isSubstitution_fabreLikeSubst hn k d hd₀)
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) hu hu0⟩,
    bertrandWeights (fabreLikeDigits n hn k d),
    evalPosNat_bertrandWeights_dtRepNat_fabreLikeSubst hn k d hd₀ hu hu0⟩

/-- Fabre's unified theorem: for `μ = fabreLikeSubst n hn k d` with `0 < d ⟨0, hn⟩`, if
`d_seq = fabreLikeDigits n hn k d` satisfies the weak Parry condition, then the Dumont–Thomas
numeration system associated with `μ` coincides with `greedyRep (bertrandWeights d_seq) _`. -/
theorem dtRepNat_fabreLikeSubst_eq_greedyRep_of_satisfiesWeakParry {n : ℕ} (hn : 1 ≤ n)
    (k : Fin n) (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩)
    (hw : SatisfiesWeakParry (fabreLikeDigits n hn k d))
    {u : ℕ → Fin n} (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) :
    dtRepNat (fabreLikeSubst n hn k d) (isSubstitution_fabreLikeSubst hn k d hd₀) ⟨0, hn⟩
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0 =
      greedyRep (bertrandWeights (fabreLikeDigits n hn k d))
        (isWeightSeq_bertrandWeights (one_le_fabreLikeDigits_zero hn k d hd₀)) := by
  have hU := isWeightSeq_bertrandWeights (one_le_fabreLikeDigits_zero hn k d hd₀)
  funext N
  by_cases hN : N = 0
  · subst hN; simp
  · obtain ⟨seq, hadm, htop, heval, _, hrep⟩ := dtRepNat_eq_admissibleDigits
      (isSubstitution_fabreLikeSubst hn k d hd₀)
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) hu hu0 (by omega : 1 ≤ N)
    rw [hrep]
    refine (eq_greedyRep_iff hU).2 ⟨?_, ?_, ?_⟩
    · rw [← length_admissibleEval_fabreLikeSubst_eq_evalPosNat n hn k d hadm, ← heval,
        List.length_infPrefix]
    · intro tail hcons
      cases seq using List.reverseRecOn with
      | nil => exact htop rfl
      | append_singleton init p =>
        rw [admissibleTopWord_append_singleton] at htop
        rw [admissibleDigits_append_singleton, List.cons.injEq] at hcons
        exact htop (List.length_eq_zero_iff.1 hcons.1)
    · intro s hs
      rw [length_admissibleDigits] at hs ⊢
      let t := seq.length - s
      let bot := seq.take t; let top := seq.drop t
      have hsplit : bot ++ top = seq := List.take_append_drop t seq
      have htop_len : top.length = s := by simp [top, t]; omega
      have hbot_len : bot.length = t := by simp [bot, t]
      have hdrop_eq : (admissibleDigits seq).drop s = admissibleDigits bot := by
        rw [← hsplit, admissibleDigits_append,
          List.drop_left' (by rw [length_admissibleDigits, htop_len])]
      obtain ⟨_, hadm_bot⟩ :=
        (isLetterAdmissible_append (fabreLikeSubst n hn k d) ⟨0, hn⟩ bot top).1 (hsplit ▸ hadm)
      rw [hdrop_eq, ← length_admissibleEval_fabreLikeSubst_eq_evalPosNat n hn k d hadm_bot]
      have hlt1 := admissibleEval_length_lt_iterWord (fabreLikeSubst n hn k d)
        (admissibleHeadLetter ⟨0, hn⟩ top) hadm_bot
      rw [hbot_len, length_iterWord_fabreLikeSubst_eq_evalPosNat] at hlt1
      exact lt_of_lt_of_le hlt1 (evalPosNat_map_range_shiftSeq_bertrandWeights_le hw t
        (admissibleHeadLetter ⟨0, hn⟩ top).1)

end FabreSubst

/-! ### 2. Fabre's Substitution `μ_β` and Parry–Bertrand Realization -/

section ParryBertrandRealization

private lemma fabreLikeDigits_eq_of_ultimatelyPeriodic {f : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m)
    (hper : ∀ k : ℕ, n ≤ k → f (k + m) = f k) :
    fabreLikeDigits (n + m) (by omega) ⟨n, by omega⟩ (fun i ↦ f i.1) = f := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < n + m
    · exact fabreLikeDigits_of_lt (n + m) (by omega) ⟨n, by omega⟩ (fun i ↦ f i.1) hk
    · have hk' : n ≤ k - m := by omega
      have hsplit : k = (k - m) + ((n + m) - n) := by omega
      calc fabreLikeDigits (n + m) (by omega) ⟨n, by omega⟩ (fun i ↦ f i.1) k
          = fabreLikeDigits (n + m) (by omega) ⟨n, by omega⟩ (fun i ↦ f i.1)
              ((k - m) + ((n + m) - n)) := by rw [← hsplit]
        _ = fabreLikeDigits (n + m) (by omega) ⟨n, by omega⟩ (fun i ↦ f i.1) (k - m) :=
              fabreLikeDigits_add_sub (n + m) (by omega) ⟨n, by omega⟩ _ hk'
        _ = f (k - m) := ih (k - m) (by omega)
        _ = f ((k - m) + m) := (hper (k - m) hk').symm
        _ = f k := by congr 1; omega

/-- Fabre's substitution `μ_β` on `Fin (n + m)` associated with a real base `β` whose
quasi-greedy expansion `quasiGreedyBetaOne β` has preperiod `n` and period `m ≥ 1`. -/
noncomputable def fabreBetaSubst (β : ℝ) (n m : ℕ) (hm : 1 ≤ m) : WordMorphism (Fin (n + m)) :=
  fabreLikeSubst (n + m) (by omega) ⟨n, by omega⟩ (fun i ↦ quasiGreedyBetaOne β i.1)

/-- Definitional unfolding of `fabreBetaSubst`. -/
theorem fabreBetaSubst_def (β : ℝ) (n m : ℕ) (hm : 1 ≤ m) :
    fabreBetaSubst β n m hm =
      fabreLikeSubst (n + m) (by omega) ⟨n, by omega⟩ (fun i ↦ quasiGreedyBetaOne β i.1) := rfl

/-- When `quasiGreedyBetaOne β` has preperiod `n` and period `m ≥ 1`, its `fabreLikeDigits`
sequence recovers `quasiGreedyBetaOne β`. -/
theorem fabreLikeDigits_fabreBetaSubst {β : ℝ} {n m : ℕ} (hm : 1 ≤ m)
    (hper : ∀ k : ℕ, n ≤ k → quasiGreedyBetaOne β (k + m) = quasiGreedyBetaOne β k) :
    fabreLikeDigits (n + m) (by omega) ⟨n, by omega⟩ (fun i ↦ quasiGreedyBetaOne β i.1) =
      quasiGreedyBetaOne β :=
  fabreLikeDigits_eq_of_ultimatelyPeriodic hm hper

/-- Fabre's theorem for `fabreBetaSubst`: when `β > 1` and `quasiGreedyBetaOne β` has preperiod `n`
and period `m ≥ 1`, the Dumont–Thomas numeration system associated with `fabreBetaSubst β n m hm`
equals `canonicalBertrandRep β hβ`. -/
theorem dtRepNat_fabreBetaSubst_eq_canonicalBertrandRep {β : ℝ} (hβ : 1 < β) {n m : ℕ}
    (hm : 1 ≤ m)
    (hper : ∀ k : ℕ, n ≤ k → quasiGreedyBetaOne β (k + m) = quasiGreedyBetaOne β k)
    {u : ℕ → Fin (n + m)} (hu : IsRightFixedPt (fabreBetaSubst β n m hm) u)
    (hu0 : u 0 = ⟨0, by omega⟩) :
    dtRepNat (fabreBetaSubst β n m hm)
      (isSubstitution_fabreLikeSubst (by omega) ⟨n, by omega⟩
        (fun i ↦ quasiGreedyBetaOne β i.1) (one_le_quasiGreedyBetaOne_zero hβ))
      ⟨0, by omega⟩
      (isGrowingLetter_fabreLikeSubst_zero (by omega) ⟨n, by omega⟩
        (fun i ↦ quasiGreedyBetaOne β i.1) (one_le_quasiGreedyBetaOne_zero hβ))
      u hu hu0 = canonicalBertrandRep β hβ := by
  have hdig := fabreLikeDigits_fabreBetaSubst hm hper
  have hw : SatisfiesWeakParry
      (fabreLikeDigits (n + m) (by omega) ⟨n, by omega⟩ (fun i ↦ quasiGreedyBetaOne β i.1)) := by
    rw [hdig]; exact satisfiesWeakParry_quasiGreedyBetaOne hβ
  refine (dtRepNat_fabreLikeSubst_eq_greedyRep_of_satisfiesWeakParry (by omega) ⟨n, by omega⟩
    (fun i ↦ quasiGreedyBetaOne β i.1) (one_le_quasiGreedyBetaOne_zero hβ) hw hu hu0).trans ?_
  exact greedyRep_congr _ _ (congrArg bertrandWeights hdig)

/-- Modified Fabre substitution `μ_β'` on `Fin (ℓ + 1)` associated with a simple Parry number `β`
whose Rényi expansion `renyiBetaOne β` vanishes from index `ℓ` onward. -/
noncomputable def fabreModifiedBetaSubst (β : ℝ) (ℓ : ℕ) : WordMorphism (Fin (ℓ + 1)) :=
  fabreLikeSubst (ℓ + 1) (by omega) ⟨ℓ, by omega⟩ (fun i ↦ renyiBetaOne β i.1)

/-- Definitional unfolding of `fabreModifiedBetaSubst`. -/
theorem fabreModifiedBetaSubst_def (β : ℝ) (ℓ : ℕ) :
    fabreModifiedBetaSubst β ℓ =
      fabreLikeSubst (ℓ + 1) (by omega) ⟨ℓ, by omega⟩ (fun i ↦ renyiBetaOne β i.1) := rfl

/-- When `renyiBetaOne β` vanishes from index `ℓ` onward, the `fabreLikeDigits` sequence of
`fabreModifiedBetaSubst β ℓ` equals `renyiBetaOne β`. -/
theorem fabreLikeDigits_fabreModifiedBetaSubst {β : ℝ} {ℓ : ℕ}
    (htail : ∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0) :
    fabreLikeDigits (ℓ + 1) (by omega) ⟨ℓ, by omega⟩ (fun i ↦ renyiBetaOne β i.1) =
      renyiBetaOne β :=
  fabreLikeDigits_eq_of_ultimatelyPeriodic (m := 1) le_rfl fun k hk ↦ by
    rw [htail (k + 1) (by omega), htail k hk]

/-- When `β > 1` has Rényi expansion vanishing from index `ℓ` onward, the Dumont–Thomas numeration
system associated with `fabreModifiedBetaSubst β ℓ` equals `nonCanonicalBertrandRep β hβ`. -/
theorem dtRepNat_fabreModifiedBetaSubst_eq_nonCanonicalBertrandRep {β : ℝ} (hβ : 1 < β) {ℓ : ℕ}
    (htail : ∀ k : ℕ, ℓ ≤ k → renyiBetaOne β k = 0) {u : ℕ → Fin (ℓ + 1)}
    (hu : IsRightFixedPt (fabreModifiedBetaSubst β ℓ) u) (hu0 : u 0 = ⟨0, by omega⟩) :
    dtRepNat (fabreModifiedBetaSubst β ℓ)
      (isSubstitution_fabreLikeSubst (by omega) ⟨ℓ, by omega⟩
        (fun i ↦ renyiBetaOne β i.1) (one_le_renyiBetaOne_zero hβ))
      ⟨0, by omega⟩
      (isGrowingLetter_fabreLikeSubst_zero (by omega) ⟨ℓ, by omega⟩
        (fun i ↦ renyiBetaOne β i.1) (one_le_renyiBetaOne_zero hβ))
      u hu hu0 = nonCanonicalBertrandRep β hβ := by
  have hdig := fabreLikeDigits_fabreModifiedBetaSubst htail
  have hw : SatisfiesWeakParry
      (fabreLikeDigits (ℓ + 1) (by omega) ⟨ℓ, by omega⟩ (fun i ↦ renyiBetaOne β i.1)) := by
    rw [hdig]; exact (satisfiesStrictParry_renyiBetaOne hβ).satisfiesWeakParry
  refine (dtRepNat_fabreLikeSubst_eq_greedyRep_of_satisfiesWeakParry (by omega) ⟨ℓ, by omega⟩
    (fun i ↦ renyiBetaOne β i.1) (one_le_renyiBetaOne_zero hβ) hw hu hu0).trans ?_
  exact greedyRep_congr _ _ (congrArg bertrandWeights hdig)

/-- Fabre-like substitution `0 ↦ [0, 1], 1 ↦ [1]` (`a ↦ ab, b ↦ b`) realizing the trivial Bertrand
numeration system. -/
def trivialFabreSubst : WordMorphism (Fin 2) :=
  fabreLikeSubst 2 (by decide) ⟨1, by decide⟩ ![1, 0]

/-- Definitional unfolding of `trivialFabreSubst`. -/
theorem trivialFabreSubst_def :
    trivialFabreSubst = fabreLikeSubst 2 (by decide) ⟨1, by decide⟩ ![1, 0] := rfl

/-- The prefix-multiplicity digit sequence of `trivialFabreSubst` is `10^ω` (`oneZeroSeq`). -/
theorem fabreLikeDigits_trivialFabreSubst :
    fabreLikeDigits 2 (by decide) ⟨1, by decide⟩ ![1, 0] = oneZeroSeq := by
  have hvec : (![1, 0] : Fin 2 → ℕ) = fun i : Fin 2 ↦ oneZeroSeq i.1 := by
    funext i; fin_cases i <;> rfl
  rw [hvec]
  exact fabreLikeDigits_eq_of_ultimatelyPeriodic (n := 1) (m := 1) le_rfl fun k hk ↦ by
    rw [oneZeroSeq_of_ne_zero (by omega), oneZeroSeq_of_ne_zero (by omega)]

/-- The Dumont–Thomas numeration system associated with `trivialFabreSubst` coincides with
`trivialBertrandRep`. -/
theorem dtRepNat_trivialFabreSubst_eq_trivialBertrandRep {u : ℕ → Fin 2}
    (hu : IsRightFixedPt trivialFabreSubst u) (hu0 : u 0 = 0) :
    dtRepNat trivialFabreSubst
      (isSubstitution_fabreLikeSubst (by decide) ⟨1, by decide⟩ ![1, 0] (by decide))
      0
      (isGrowingLetter_fabreLikeSubst_zero (by decide) ⟨1, by decide⟩ ![1, 0] (by decide))
      u hu hu0 = trivialBertrandRep := by
  have hw : SatisfiesWeakParry (fabreLikeDigits 2 (by decide) ⟨1, by decide⟩ ![1, 0]) := by
    rw [fabreLikeDigits_trivialFabreSubst]; exact satisfiesWeakParry_oneZeroSeq
  refine (dtRepNat_fabreLikeSubst_eq_greedyRep_of_satisfiesWeakParry (by decide) ⟨1, by decide⟩
    ![1, 0] (by decide) hw hu hu0).trans ?_
  rw [trivialBertrandRep_eq]
  exact greedyRep_congr _ _ (congrArg bertrandWeights fabreLikeDigits_trivialFabreSubst)

/-- Every Bertrand numeration system associated with a Parry number (canonical for a Parry number,
non-canonical for a simple Parry number, or trivial) coincides with the Dumont–Thomas numeration
system of a canonical `fabreLikeSubst`. -/
theorem exists_fabreLike_dtRepNat_eq_of_isParryBertrandSystem {rep : ℕ → List ℕ}
    (h : IsParryBertrandSystem rep) :
    ∃ (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩)
      (u : ℕ → Fin n) (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u)
      (hu0 : u 0 = ⟨0, hn⟩),
      rep = dtRepNat (fabreLikeSubst n hn k d) (isSubstitution_fabreLikeSubst hn k d hd₀)
        ⟨0, hn⟩ (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0 := by
  rcases h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ | rfl
  · obtain ⟨n, m, hm, hper⟩ := eventuallyPeriodic_quasiGreedyBetaOne_of_isParryNumber hβ
    have hn1 : 1 ≤ n + m := by omega
    let d : Fin (n + m) → ℕ := fun i ↦ quasiGreedyBetaOne β i.1
    have hd₀ : 0 < d ⟨0, hn1⟩ := one_le_quasiGreedyBetaOne_zero hβ.1
    have hprol := isProlongable_fabreLikeSubst_zero hn1 ⟨n, by omega⟩ d hd₀
    exact ⟨n + m, hn1, ⟨n, by omega⟩, d, hd₀, _,
      (isNonerasing_fabreLikeSubst (n + m) hn1 ⟨n, by omega⟩ d).isRightFixedPt_fixedPoint hprol,
      WordMorphism.fixedPoint_zero hprol,
      (dtRepNat_fabreBetaSubst_eq_canonicalBertrandRep hβ.1 hm hper _ _).symm⟩
  · obtain ⟨ℓ, _, htail⟩ := hβ.2
    have hn1 : 1 ≤ ℓ + 1 := by omega
    let d : Fin (ℓ + 1) → ℕ := fun i ↦ renyiBetaOne β i.1
    have hd₀ : 0 < d ⟨0, hn1⟩ := one_le_renyiBetaOne_zero hβ.1
    have hprol := isProlongable_fabreLikeSubst_zero hn1 ⟨ℓ, by omega⟩ d hd₀
    exact ⟨ℓ + 1, hn1, ⟨ℓ, by omega⟩, d, hd₀, _,
      (isNonerasing_fabreLikeSubst (ℓ + 1) hn1 ⟨ℓ, by omega⟩ d).isRightFixedPt_fixedPoint hprol,
      WordMorphism.fixedPoint_zero hprol,
      (dtRepNat_fabreModifiedBetaSubst_eq_nonCanonicalBertrandRep hβ.1 htail _ _).symm⟩
  · have hprol := isProlongable_fabreLikeSubst_zero (n := 2) (by decide) ⟨1, by decide⟩ ![1, 0]
      (by decide)
    exact ⟨2, by decide, ⟨1, by decide⟩, ![1, 0], by decide, _,
      (isNonerasing_fabreLikeSubst 2 (by decide) ⟨1, by decide⟩ ![1, 0]).isRightFixedPt_fixedPoint
        hprol, WordMorphism.fixedPoint_zero hprol,
      (dtRepNat_trivialFabreSubst_eq_trivialBertrandRep _ _).symm⟩

/-- Existential `IsFabreLike` formulation: every Bertrand numeration system associated with a Parry
number is equal to the Dumont–Thomas numeration system of some Fabre-like substitution. -/
theorem exists_isFabreLike_dtRepNat_eq_of_isParryBertrandSystem {rep : ℕ → List ℕ}
    (h : IsParryBertrandSystem rep) :
    ∃ (A : Type) (μ : WordMorphism A) (a : A) (hfab : IsFabreLike μ a)
      (u : ℕ → A) (hu : IsRightFixedPt μ u) (hu0 : u 0 = a),
      rep = dtRepNat μ hfab.isSubstitution a hfab.isGrowingLetter u hu hu0 := by
  obtain ⟨n, hn, k, d, hd₀, u, hu, hu0, hrep⟩ :=
    exists_fabreLike_dtRepNat_eq_of_isParryBertrandSystem h
  exact ⟨Fin n, fabreLikeSubst n hn k d, ⟨0, hn⟩, isFabreLike_fabreLikeSubst hn k d hd₀,
    u, hu, hu0, hrep⟩

end ParryBertrandRealization

/-! ### 3. Equivalence with the Weak Parry Condition and Non-Bertrand Benchmark -/

section WeakParryEquivalence

private def fabreMaxSeq (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (r : ℕ) :
    ℕ → List (List (Fin n) × Fin n)
  | 0 => []
  | t + 1 =>
    fabreMaxSeq n hn k d (r + 1) t ++
      [(List.replicate (fabreLikeDigits n hn k d r) ⟨0, hn⟩, fabreLikeChain n hn k (r + 1))]

private lemma fabreMaxSeq_spec (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (r t : ℕ) :
    let μ := fabreLikeSubst n hn k d
    let seq := fabreMaxSeq n hn k d r t
    seq.length = t ∧
      IsLetterAdmissible μ (fabreLikeChain n hn k r) seq ∧
      admissibleDigits seq = (List.range t).map (shiftSeq r (fabreLikeDigits n hn k d)) ∧
      admissibleEval μ seq ++ [fabreLikeChain n hn k (r + t)] =
        μ.iterWord (fabreLikeChain n hn k r) t := by
  induction t generalizing r with
  | zero => simp [fabreMaxSeq]
  | succ t ih =>
    obtain ⟨ih_len, ih_adm, ih_dig, ih_eval⟩ := ih (r + 1)
    refine ⟨by simp [fabreMaxSeq, ih_len], ?_, ?_, ?_⟩
    · simp only [fabreMaxSeq, isLetterAdmissible_append_singleton]
      exact ⟨by simp [fabreLikeSubst_mapLetter, fabreLikeDigits_def, fabreLikeChain_succ], ih_adm⟩
    · simp only [fabreMaxSeq, admissibleDigits_append_singleton, List.length_replicate, ih_dig,
        map_range_succ_shiftSeq]
    · simp only [fabreMaxSeq, admissibleEval_append_singleton, ih_len, List.append_assoc]
      rw [show r + (t + 1) = r + 1 + t by omega, ih_eval,
        iterWord_add (fabreLikeSubst n hn k d) _ t 1, WordMorphism.iterWord_one]
      rw [WordMorphism.iterWord_eq_mapLetter_pow, ← WordMorphism.expand_singleton
        ((fabreLikeSubst n hn k d).pow t), ← WordMorphism.expand_append]
      rfl

/-- In `dtRepNat` for `fabreLikeSubst n hn k d`, the integer `|μ^j(0)| - 1` is represented by the
digit prefix `[d_0, ..., d_{j-1}]` for every `j : ℕ`. -/
theorem dtRepNat_fabreLikeSubst_iterWord_pred {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ)
    (hd₀ : 0 < d ⟨0, hn⟩) {u : ℕ → Fin n} (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u)
    (hu0 : u 0 = ⟨0, hn⟩) (j : ℕ) :
    dtRepNat (fabreLikeSubst n hn k d) (isSubstitution_fabreLikeSubst hn k d hd₀) ⟨0, hn⟩
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0
      (((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ j).length - 1) =
      (List.range j).map (fabreLikeDigits n hn k d) := by
  cases j with
  | zero => simp
  | succ m =>
    obtain ⟨_, hadm, hdig, heval⟩ := fabreMaxSeq_spec n hn k d 0 (m + 1)
    simp only [fabreLikeChain_zero, shiftSeq_zero, Nat.zero_add] at hadm hdig heval
    let seq := fabreMaxSeq n hn k d 0 (m + 1)
    have htop : admissibleTopWord seq ≠ [] := by
      simp only [seq, fabreMaxSeq, admissibleTopWord_append_singleton, ne_eq,
        List.replicate_eq_nil_iff]
      have h0 := one_le_fabreLikeDigits_zero hn k d hd₀; omega
    have hlen_eval : (admissibleEval (fabreLikeSubst n hn k d) seq).length =
        ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1)).length - 1 := by
      have hc := congrArg List.length heval
      simp only [List.length_append, List.length_singleton] at hc
      change (admissibleEval (fabreLikeSubst n hn k d) seq).length + 1 =
        ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1)).length at hc
      omega
    have hM1 : 1 ≤ ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1)).length - 1 := by
      have h1 := (bertrandWeights_fabreLikeDigits_eq_length_iterWord n hn k d (m + 1)).symm
      have hge := (isWeightSeq_bertrandWeights
        (one_le_fabreLikeDigits_zero hn k d hd₀)).add_one_le (m + 1)
      omega
    have hu1 : IsRightPeriodicPt (fabreLikeSubst n hn k d) 1 u :=
      isRightFixedPt_iff_isRightPeriodicPt_one.1 hu
    have hinf_full : List.infPrefix u
        ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1)).length =
        (fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1) := by
      simpa only [Function.iterate_zero_apply] using
        hu1.infPrefix_iterWord_of_modEq (isNonerasing_fabreLikeSubst n hn k d) hu0
          (k := m + 1) (r := 0) Nat.modEq_one
    have hinf : List.infPrefix u
        (((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1)).length - 1) =
        admissibleEval (fabreLikeSubst n hn k d) seq := by
      have ht := congrArg
        (List.take (((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ (m + 1)).length - 1))
        (hinf_full.trans heval.symm)
      rw [List.infPrefix_take, Nat.min_eq_left (by omega), List.take_left' hlen_eval] at ht
      exact ht
    obtain ⟨_, _, _, _, huniq, hrep⟩ := dtRepNat_eq_admissibleDigits
      (isSubstitution_fabreLikeSubst hn k d hd₀)
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) hu hu0 hM1
    rw [hrep, ← huniq seq hadm htop hinf, hdig]

private lemma not_lex_map_range_admissibleDigits_fabreLikeChain (n : ℕ) (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (r : ℕ) {seq : List (List (Fin n) × Fin n)}
    (hseq : IsLetterAdmissible (fabreLikeSubst n hn k d) (fabreLikeChain n hn k r) seq) :
    ¬ List.Lex (· < ·)
      ((List.range seq.length).map (shiftSeq r (fabreLikeDigits n hn k d)))
      (admissibleDigits seq) := by
  induction seq using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton init p ih =>
    obtain ⟨m, b⟩ := p
    rw [isLetterAdmissible_append_singleton] at hseq
    obtain ⟨hpref, hinit⟩ := hseq
    have hm_le : m.length ≤ fabreLikeDigits n hn k d r := by
      have hle := hpref.length_le
      simp only [fabreLikeSubst_mapLetter, List.length_append, List.length_replicate,
        List.length_singleton, ← fabreLikeDigits_def n hn k d r] at hle
      omega
    simp only [List.length_append, List.length_singleton, map_range_succ_shiftSeq,
      admissibleDigits_append_singleton]
    rcases lt_or_eq_of_le hm_le with hlt | heq
    · intro hlex
      have hhead := List.head!_le_of_lt _ _ hlex (by simp)
      simp only [List.head!_cons] at hhead
      omega
    · have hb_eq : b = fabreLikeChain n hn k (r + 1) := by
        have hg := hpref.getElem (by simp : m.length < (m ++ [b]).length)
        rw [List.getElem_append_right le_rfl] at hg
        simp only [Nat.sub_self, List.getElem_singleton, fabreLikeSubst_mapLetter] at hg
        have hge : (List.replicate (d (fabreLikeChain n hn k r)) (⟨0, hn⟩ : Fin n)).length ≤
            m.length := by
          rw [List.length_replicate, heq, fabreLikeDigits_def]
        rw [List.getElem_append_right hge] at hg
        have hsub : m.length -
            (List.replicate (d (fabreLikeChain n hn k r)) (⟨0, hn⟩ : Fin n)).length = 0 := by
          rw [List.length_replicate, heq, fabreLikeDigits_def]; omega
        simp only [hsub, List.getElem_singleton] at hg
        exact hg
      rw [heq, List.lex_cons_iff]
      rw [hb_eq] at hinit
      exact ih (r + 1) hinit

/-- For `fabreLikeSubst n hn k d`, `[d_0, ..., d_{j-1}]` is lexicographically at least every
representation of length `j` in `dtRepNat`. -/
theorem not_lex_map_range_dtRepNat_fabreLikeSubst {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩)
    {N j : ℕ} (hlen : (dtRepNat (fabreLikeSubst n hn k d)
      (isSubstitution_fabreLikeSubst hn k d hd₀) ⟨0, hn⟩
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0 N).length = j) :
    ¬ List.Lex (· < ·) ((List.range j).map (fabreLikeDigits n hn k d))
      (dtRepNat (fabreLikeSubst n hn k d) (isSubstitution_fabreLikeSubst hn k d hd₀) ⟨0, hn⟩
        (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0 N) := by
  by_cases hN : N = 0
  · subst hN; simp only [dtRepNat_zero, List.length_nil] at hlen ⊢; subst hlen; simp
  · obtain ⟨seq, hadm, _, _, _, hrep⟩ := dtRepNat_eq_admissibleDigits
      (isSubstitution_fabreLikeSubst hn k d hd₀)
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) hu hu0 (by omega : 1 ≤ N)
    rw [hrep] at hlen ⊢; rw [length_admissibleDigits] at hlen; subst hlen
    simpa [shiftSeq_zero] using not_lex_map_range_admissibleDigits_fabreLikeChain n hn k d 0 hadm

/-- Forward necessity (strong greedy form): if the Dumont–Thomas numeration system of
`fabreLikeSubst n hn k d` coincides with `greedyRep V hV` for any weight sequence `(V, hV)`, then
`fabreLikeDigits n hn k d` satisfies the weak Parry condition. -/
theorem satisfiesWeakParry_of_dtRepNat_fabreLikeSubst_eq_greedyRep {n : ℕ} (hn : 1 ≤ n)
    (k : Fin n) (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩) {u : ℕ → Fin n}
    (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩)
    {V : ℕ → ℕ} (hV : IsWeightSeq V)
    (hrep_eq : dtRepNat (fabreLikeSubst n hn k d) (isSubstitution_fabreLikeSubst hn k d hd₀)
      ⟨0, hn⟩ (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0 = greedyRep V hV) :
    SatisfiesWeakParry (fabreLikeDigits n hn k d) := by
  let d_seq := fabreLikeDigits n hn k d
  intro i hi
  by_contra hnot_le
  obtain ⟨r, hjr, hdr⟩ := toLex_lt_iff.mp (lt_of_not_ge hnot_le)
  let m := r + 1
  have hm1 : 1 ≤ m := by omega
  let j := i + m
  have hwm_mem : (List.range m).map d_seq ∈ Set.range (greedyRep V hV) := by
    rw [← hrep_eq]; exact ⟨_, dtRepNat_fabreLikeSubst_iterWord_pred hn k d hd₀ hu hu0 m⟩
  have hwm_max : ∀ N : ℕ, (greedyRep V hV N).length = m →
      ¬ List.Lex (· < ·) ((List.range m).map d_seq) (greedyRep V hV N) := by
    intro N hlenN; rw [← hrep_eq] at hlenN ⊢
    exact not_lex_map_range_dtRepNat_fabreLikeSubst hn k d hd₀ hu hu0 hlenN
  have hwm_eq_g : (List.range m).map d_seq = greedyRep V hV (V m - 1) :=
    eq_greedyRep_pred_of_lex_max hV hm1 hwm_mem (by simp) hwm_max
  let N₁ := ((fabreLikeSubst n hn k d).iterWord ⟨0, hn⟩ j).length - 1
  have hwj_eq : greedyRep V hV N₁ = (List.range j).map d_seq := by
    rw [← hrep_eq]; exact dtRepNat_fabreLikeSubst_iterWord_pred hn k d hd₀ hu hu0 j
  have hi_lt_j : i < (greedyRep V hV N₁).length := by rw [hwj_eq]; simp [j]; omega
  have hlen_sub : (greedyRep V hV N₁).length - i = m := by rw [hwj_eq]; simp [j]
  have hnot_lex := not_lex_greedyRep_pred_drop hV hm1 N₁ i hi_lt_j hlen_sub
  rw [← hwm_eq_g, hwj_eq, drop_map_range, show j - i = m by omega] at hnot_lex
  have hlex_true : List.Lex (· < ·) ((List.range m).map d_seq)
      ((List.range m).map (shiftSeq i d_seq)) := by
    dsimp only [m]
    rw [List.range_succ, List.map_append, List.map_singleton, List.map_append, List.map_singleton,
      List.map_congr_left fun s hs ↦ hjr s (List.mem_range.1 hs)]
    exact List.Lex.append_left (· < ·) (List.Lex.rel hdr) _
  exact hnot_lex hlex_true

/-- Backward sufficiency: if `fabreLikeDigits n hn k d` (`0 < d ⟨0, hn⟩`) satisfies the weak Parry
condition, then the Dumont–Thomas numeration system of `fabreLikeSubst n hn k d` is a
Parry–Bertrand numeration system. -/
theorem isParryBertrandSystem_dtRepNat_fabreLikeSubst_of_satisfiesWeakParry {n : ℕ} (hn : 1 ≤ n)
    (k : Fin n) (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩)
    (hw : SatisfiesWeakParry (fabreLikeDigits n hn k d))
    {u : ℕ → Fin n} (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) :
    IsParryBertrandSystem (dtRepNat (fabreLikeSubst n hn k d)
      (isSubstitution_fabreLikeSubst hn k d hd₀) ⟨0, hn⟩
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0) := by
  have hd0_seq := one_le_fabreLikeDigits_zero hn k d hd₀
  have hult : ∃ n₀ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ q : ℕ, n₀ ≤ q → fabreLikeDigits n hn k d (q + m₀) = fabreLikeDigits n hn k d q :=
    ⟨k.1, n - k.1, by have := k.isLt; omega, fun _ hq ↦ fabreLikeDigits_add_sub n hn k d hq⟩
  have hfabre := dtRepNat_fabreLikeSubst_eq_greedyRep_of_satisfiesWeakParry hn k d hd₀ hw hu hu0
  rcases weakParry_ultimatelyPeriodic_classification hd0_seq hw hult with
      hone | ⟨β, ⟨hs, hr⟩, _⟩ | ⟨β, ⟨hp, _, _, hqg⟩, _⟩ | ⟨β, ⟨hs, hqg⟩, _⟩
  · refine .inr (.inr ?_); rw [hfabre, trivialBertrandRep_eq]
    exact greedyRep_congr _ _ (congrArg bertrandWeights hone)
  · refine .inr (.inl ⟨β, hs, ?_⟩); rw [hfabre, nonCanonicalBertrandRep_def]
    exact greedyRep_congr _ _ (congrArg bertrandWeights hr.symm)
  · refine .inl ⟨β, hp, ?_⟩; rw [hfabre, canonicalBertrandRep_def]
    exact greedyRep_congr _ _ (congrArg bertrandWeights hqg.symm)
  · refine .inl ⟨β, hs.isParryNumber, ?_⟩; rw [hfabre, canonicalBertrandRep_def]
    exact greedyRep_congr _ _ (congrArg bertrandWeights hqg.symm)

/-- Equivalence with the weak Parry condition for `IsBertrandSystem`: the Dumont–Thomas numeration
system of `fabreLikeSubst n hn k d` (`0 < d ⟨0, hn⟩`) equals a Bertrand numeration system if and
only if `fabreLikeDigits n hn k d` satisfies the weak Parry condition. -/
theorem isBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry {n : ℕ} (hn : 1 ≤ n)
    (k : Fin n) (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩)
    {u : ℕ → Fin n} (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) :
    IsBertrandSystem (dtRepNat (fabreLikeSubst n hn k d)
      (isSubstitution_fabreLikeSubst hn k d hd₀) ⟨0, hn⟩
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0) ↔
      SatisfiesWeakParry (fabreLikeDigits n hn k d) := by
  refine ⟨fun h ↦ ?_, fun hw ↦
    (isParryBertrandSystem_dtRepNat_fabreLikeSubst_of_satisfiesWeakParry hn k d hd₀ hw
      hu hu0).isBertrandSystem⟩
  rcases h with ⟨β, hβ, heq⟩ | ⟨β, hβ, heq⟩ | heq <;>
    exact satisfiesWeakParry_of_dtRepNat_fabreLikeSubst_eq_greedyRep hn k d hd₀ hu hu0 _ heq

/-- Equivalence with the weak Parry condition for `IsParryBertrandSystem`: the Dumont–Thomas
numeration system of `fabreLikeSubst n hn k d` (`0 < d ⟨0, hn⟩`) equals a Parry–Bertrand numeration
system if and only if `fabreLikeDigits n hn k d` satisfies the weak Parry condition. -/
theorem isParryBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry {n : ℕ} (hn : 1 ≤ n)
    (k : Fin n) (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩)
    {u : ℕ → Fin n} (hu : IsRightFixedPt (fabreLikeSubst n hn k d) u) (hu0 : u 0 = ⟨0, hn⟩) :
    IsParryBertrandSystem (dtRepNat (fabreLikeSubst n hn k d)
      (isSubstitution_fabreLikeSubst hn k d hd₀) ⟨0, hn⟩
      (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) u hu hu0) ↔
      SatisfiesWeakParry (fabreLikeDigits n hn k d) :=
  ⟨fun h ↦ (isBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry hn k d hd₀ hu hu0).1
    h.isBertrandSystem,
    fun hw ↦ isParryBertrandSystem_dtRepNat_fabreLikeSubst_of_satisfiesWeakParry hn k d hd₀ hw
      hu hu0⟩

private lemma exists_isLetterAdmissible_of_treeNode_isSome {B : Type*} (ν : WordMorphism B)
    (b : B) (w : List ℕ) (hw : (treeNode ν b w).isSome) :
    ∃ seq : List (List B × B),
      IsLetterAdmissible ν b seq ∧ admissibleDigits seq = w ∧
        (∀ d₀ tail, w = d₀ :: tail → d₀ ≠ 0 → admissibleTopWord seq ≠ []) := by
  induction w generalizing b with
  | nil => exact ⟨[], trivial, rfl, by simp⟩
  | cons d₀ tail ih =>
    simp only [treeNode_cons, Option.isSome_iff_exists, Option.bind_eq_some_iff] at hw
    obtain ⟨_, c, hd₀_eq, htail_eq⟩ := hw
    obtain ⟨hd₀_lt, rfl⟩ := List.getElem?_eq_some_iff.1 hd₀_eq
    obtain ⟨init, hinit_adm, hinit_dig, _⟩ := ih _ (Option.isSome_iff_exists.2 ⟨_, htail_eq⟩)
    let m := (ν.mapLetter b).take d₀
    have hm_len : m.length = d₀ := List.length_take_of_le hd₀_lt.le
    have hpref : m ++ [(ν.mapLetter b)[d₀]] <+: ν.mapLetter b := by
      have htake : (ν.mapLetter b).take (d₀ + 1) = m ++ [(ν.mapLetter b)[d₀]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hd₀_lt, Option.toList_some]
      rw [← htake]; exact List.take_prefix _ _
    refine ⟨init ++ [(m, (ν.mapLetter b)[d₀])],
      (isLetterAdmissible_append_singleton _ _ _ _ _).2 ⟨hpref, hinit_adm⟩,
      by simp [hm_len, hinit_dig], ?_⟩
    intro d' _ hcons hd'_ne
    rcases List.cons.inj hcons with ⟨rfl, _⟩
    rw [admissibleTopWord_append_singleton]; dsimp only
    intro hnil; rw [hnil, List.length_nil] at hm_len; exact hd'_ne hm_len.symm

private lemma dtRepNat_eq_of_treeSameShape {A B : Type*} {μ : WordMorphism A} {a : A}
    {ν : WordMorphism B} {b : B} (hshape : TreeSameShape μ a ν b)
    (hμ : IsSubstitution μ) (ha : IsGrowingLetter μ a)
    {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a)
    (hν : IsSubstitution ν) (hb : IsGrowingLetter ν b)
    {v : ℕ → B} (hv : IsRightFixedPt ν v) (hv0 : v 0 = b) :
    dtRepNat μ hμ a ha u hu hu0 = dtRepNat ν hν b hb v hv hv0 := by
  funext N
  by_cases hN : N = 0
  · subst hN; simp
  · obtain ⟨seq, hadm, htop, heval, _, hrep⟩ :=
      dtRepNat_eq_admissibleDigits hμ ha hu hu0 (by omega : 1 ≤ N)
    let w := admissibleDigits seq
    have hw_some_μ : (treeNode μ a w).isSome := by rw [treeNode_admissibleDigits hadm]; simp
    have hw_some_ν : (treeNode ν b w).isSome := (hshape w).1 hw_some_μ
    have hcol_ν : treeColumn ν b w = N :=
      (hshape.treeColumn_eq w).symm.trans
        (by rw [treeColumn_admissibleDigits hadm, ← heval, List.length_infPrefix])
    obtain ⟨seq', hadm', hdig', htop_imp⟩ :=
      exists_isLetterAdmissible_of_treeNode_isSome ν b w hw_some_ν
    have htop' : admissibleTopWord seq' ≠ [] := by
      cases seq using List.reverseRecOn with
      | nil => exact absurd rfl htop
      | append_singleton init p =>
        rw [admissibleTopWord_append_singleton] at htop
        exact htop_imp p.1.length (admissibleDigits init)
          (admissibleDigits_append_singleton init p)
          (fun h0 ↦ htop (List.length_eq_zero_iff.1 h0))
    have hlen_eval' : (admissibleEval ν seq').length = N := by
      rw [← treeColumn_admissibleDigits hadm', hdig', hcol_ν]
    have hN_lt : N < (ν.iterWord b seq'.length).length :=
      hlen_eval' ▸ admissibleEval_length_lt_iterWord ν b hadm'
    have hv1 : IsRightPeriodicPt ν 1 v := isRightFixedPt_iff_isRightPeriodicPt_one.1 hv
    have hinf_full : List.infPrefix v (ν.iterWord b seq'.length).length =
        ν.iterWord b seq'.length := by
      simpa only [Function.iterate_zero_apply] using
        hv1.infPrefix_iterWord_of_modEq hν.isNonerasing hv0 (k := seq'.length) (r := 0)
          Nat.modEq_one
    obtain ⟨s, hs⟩ := admissibleEval_append_singleton_prefix_iterWord ν b seq' hadm'
    have hinf' : List.infPrefix v N = admissibleEval ν seq' := by
      have ht := congrArg (List.take N) (hinf_full.trans hs.symm)
      rw [List.infPrefix_take, Nat.min_eq_left hN_lt.le, List.append_assoc,
        List.take_left' hlen_eval'] at ht
      exact ht
    obtain ⟨_, _, _, _, huniq', hrep'⟩ :=
      dtRepNat_eq_admissibleDigits hν hb hv hv0 (by omega : 1 ≤ N)
    rw [hrep, hrep', ← huniq' seq' hadm' htop' hinf', hdig']

/-- Sequence of final letters along the spine starting at seed `a` for a nonerasing morphism `μ`. -/
def fabreSpineLetter {A : Type*} (μ : WordMorphism A) (hμ : IsNonerasing μ) (a : A) : ℕ → A
  | 0 => a
  | m + 1 => (μ.mapLetter (fabreSpineLetter μ hμ a m)).getLast (hμ _)

/-- Intrinsic prefix-multiplicity digit sequence `m ↦ |μ(a_m)| - 1` along the final-letter spine
starting at seed `a` for a nonerasing morphism `μ`. -/
def fabreSpineDigits {A : Type*} (μ : WordMorphism A) (hμ : IsNonerasing μ) (a : A) (m : ℕ) : ℕ :=
  (μ.mapLetter (fabreSpineLetter μ hμ a m)).length - 1

/-- Definitional unfolding of `fabreSpineDigits`. -/
theorem fabreSpineDigits_def {A : Type*} (μ : WordMorphism A) (hμ : IsNonerasing μ) (a : A)
    (m : ℕ) :
    fabreSpineDigits μ hμ a m = (μ.mapLetter (fabreSpineLetter μ hμ a m)).length - 1 := rfl

private lemma fabreSpineDigits_reindex_fabreLikeSubst {A : Type*} {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n ≃ A) (k : Fin n) (d : Fin n → ℕ) :
    fabreSpineDigits ((fabreLikeSubst n hn k d).reindex e)
      ((isNonerasing_fabreLikeSubst n hn k d).reindex e) (e ⟨0, hn⟩) =
      fabreLikeDigits n hn k d := by
  let μ := (fabreLikeSubst n hn k d).reindex e
  have hne : IsNonerasing μ := (isNonerasing_fabreLikeSubst n hn k d).reindex e
  have hspine : ∀ m : ℕ, fabreSpineLetter μ hne (e ⟨0, hn⟩) m = e (fabreLikeChain n hn k m) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [fabreSpineLetter, fabreLikeChain_succ]
      have hmap : μ.mapLetter (fabreSpineLetter μ hne (e ⟨0, hn⟩) m) =
          (List.replicate (d (fabreLikeChain n hn k m)) (e ⟨0, hn⟩)) ++
            [e (fabreLikeNext n hn k (fabreLikeChain n hn k m))] := by
        rw [ih, WordMorphism.reindex_mapLetter, e.symm_apply_apply, fabreLikeSubst_mapLetter,
          List.map_append, List.map_replicate, List.map_singleton]
      have hlast := congrArg List.getLast? hmap
      rw [List.getLast?_eq_some_getLast (hne _), List.getLast?_concat] at hlast
      exact Option.some.inj hlast
  funext m
  rw [fabreSpineDigits_def, hspine m, WordMorphism.reindex_mapLetter, e.symm_apply_apply,
    List.length_map, fabreLikeSubst_mapLetter, List.length_append, List.length_replicate,
    List.length_singleton, Nat.add_sub_cancel]
  exact (fabreLikeDigits_def n hn k d m).symm

private lemma IsFabreLike.exists_dtRepNat_eq_fabreLikeSubst {A : Type*} {μ : WordMorphism A}
    {a : A} (hfab : IsFabreLike μ a) {u : ℕ → A} (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) :
    ∃ (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ℕ) (hd₀ : 0 < d ⟨0, hn⟩)
      (v : ℕ → Fin n) (hv : IsRightFixedPt (fabreLikeSubst n hn k d) v) (hv0 : v 0 = ⟨0, hn⟩),
      dtRepNat μ hfab.isSubstitution a hfab.isGrowingLetter u hu hu0 =
        dtRepNat (fabreLikeSubst n hn k d) (isSubstitution_fabreLikeSubst hn k d hd₀) ⟨0, hn⟩
          (isGrowingLetter_fabreLikeSubst_zero hn k d hd₀) v hv hv0 ∧
      fabreSpineDigits μ hfab.isSubstitution.isNonerasing a = fabreLikeDigits n hn k d := by
  obtain ⟨n, hn, e, k, d, hd₀, rfl, rfl⟩ := hfab
  have hprol := isProlongable_fabreLikeSubst_zero hn k d hd₀
  refine ⟨n, hn, k, d, hd₀, _,
    (isNonerasing_fabreLikeSubst n hn k d).isRightFixedPt_fixedPoint hprol,
    WordMorphism.fixedPoint_zero hprol,
    dtRepNat_eq_of_treeSameShape (treeSameShape_reindex e _ ⟨0, hn⟩) _ _ hu hu0 _ _ _ _,
    fabreSpineDigits_reindex_fabreLikeSubst hn e k d⟩

/-- General `IsFabreLike` equivalence with the weak Parry condition (`IsBertrandSystem` form): for
any Fabre-like substitution `(μ, a)` and right-infinite fixed point `u` starting at `a`, the
associated Dumont–Thomas numeration system over `ℕ` is a Bertrand numeration system if and only if
its spine prefix-multiplicity sequence `fabreSpineDigits` satisfies the weak Parry condition. -/
theorem IsFabreLike.isBertrandSystem_dtRepNat_iff_satisfiesWeakParry {A : Type*}
    {μ : WordMorphism A} {a : A} (hfab : IsFabreLike μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) :
    IsBertrandSystem (dtRepNat μ hfab.isSubstitution a hfab.isGrowingLetter u hu hu0) ↔
      SatisfiesWeakParry (fabreSpineDigits μ hfab.isSubstitution.isNonerasing a) := by
  obtain ⟨n, hn, k, d, hd₀, v, hv, hv0, hrep_eq, hdig⟩ :=
    hfab.exists_dtRepNat_eq_fabreLikeSubst hu hu0
  rw [hrep_eq, hdig]
  exact isBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry hn k d hd₀ hv hv0

/-- General `IsFabreLike` equivalence with the weak Parry condition (`IsParryBertrandSystem` form):
for any Fabre-like substitution `(μ, a)` and right-infinite fixed point `u` starting at `a`, the
associated Dumont–Thomas numeration system over `ℕ` is a Parry–Bertrand numeration system if and
only if its spine prefix-multiplicity sequence `fabreSpineDigits` satisfies the weak Parry
condition. -/
theorem IsFabreLike.isParryBertrandSystem_dtRepNat_iff_satisfiesWeakParry {A : Type*}
    {μ : WordMorphism A} {a : A} (hfab : IsFabreLike μ a) {u : ℕ → A}
    (hu : IsRightFixedPt μ u) (hu0 : u 0 = a) :
    IsParryBertrandSystem (dtRepNat μ hfab.isSubstitution a hfab.isGrowingLetter u hu hu0) ↔
      SatisfiesWeakParry (fabreSpineDigits μ hfab.isSubstitution.isNonerasing a) := by
  obtain ⟨n, hn, k, d, hd₀, v, hv, hv0, hrep_eq, hdig⟩ :=
    hfab.exists_dtRepNat_eq_fabreLikeSubst hu hu0
  rw [hrep_eq, hdig]
  exact isParryBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry hn k d hd₀ hv hv0

/-! ### Benchmark: Positional Fabre-Like Dumont–Thomas System That Is Not Bertrand -/

/-- Counterexample Fabre-like substitution `0 ↦ [0, 0, 1], 1 ↦ [0, 0, 0, 0]` (`a ↦ aab, b ↦ aaaa`)
whose Dumont–Thomas numeration system over `ℕ` is positional with initial weights `1, 3, 10, 32`
yet is not equal to any Bertrand numeration system. -/
def dmnsNotBertrandSubst : WordMorphism (Fin 2) :=
  fabreLikeSubst 2 (by decide) ⟨0, by decide⟩ ![2, 3]

/-- Definitional unfolding of `dmnsNotBertrandSubst`. -/
theorem dmnsNotBertrandSubst_def :
    dmnsNotBertrandSubst = fabreLikeSubst 2 (by decide) ⟨0, by decide⟩ ![2, 3] := rfl

/-- Image of `0` (`a`) under `dmnsNotBertrandSubst` is `[0, 0, 1]` (`aab`). -/
@[simp, grind =] theorem dmnsNotBertrandSubst_mapLetter_zero :
    dmnsNotBertrandSubst.mapLetter 0 = [0, 0, 1] := rfl

/-- Image of `1` (`b`) under `dmnsNotBertrandSubst` is `[0, 0, 0, 0]` (`aaaa`). -/
@[simp, grind =] theorem dmnsNotBertrandSubst_mapLetter_one :
    dmnsNotBertrandSubst.mapLetter 1 = [0, 0, 0, 0] := rfl

/-- Right-infinite fixed point of `dmnsNotBertrandSubst` starting at `0`. -/
noncomputable def dmnsNotBertrandFixedPoint : ℕ → Fin 2 :=
  dmnsNotBertrandSubst.fixedPoint
    (isProlongable_fabreLikeSubst_zero (by decide) ⟨0, by decide⟩ ![2, 3] (by decide))

/-- `dmnsNotBertrandFixedPoint` is a right-infinite fixed point of `dmnsNotBertrandSubst`. -/
theorem isRightFixedPt_dmnsNotBertrandFixedPoint :
    IsRightFixedPt dmnsNotBertrandSubst dmnsNotBertrandFixedPoint :=
  (isNonerasing_fabreLikeSubst 2 (by decide) ⟨0, by decide⟩ ![2, 3]).isRightFixedPt_fixedPoint _

/-- `dmnsNotBertrandFixedPoint` starts at `0`. -/
@[simp] theorem dmnsNotBertrandFixedPoint_zero : dmnsNotBertrandFixedPoint 0 = 0 :=
  WordMorphism.fixedPoint_zero _

/-- The weight sequence of `dmnsNotBertrandSubst` starts with `1, 3, 10, 32`. -/
theorem bertrandWeights_dmnsNotBertrand_values :
    let U := bertrandWeights (fabreLikeDigits 2 (by decide) ⟨0, by decide⟩ ![2, 3])
    U 0 = 1 ∧ U 1 = 3 ∧ U 2 = 10 ∧ U 3 = 32 := by
  simp only [bertrandWeights_fabreLikeDigits_eq_length_iterWord]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- In the Dumont–Thomas numeration system of `dmnsNotBertrandSubst`, `9` is represented by
`[2, 3]`. -/
theorem dtRepNat_dmnsNotBertrand_nine :
    dtRepNat dmnsNotBertrandSubst
      (isSubstitution_fabreLikeSubst (by decide) ⟨0, by decide⟩ ![2, 3] (by decide))
      0
      (isGrowingLetter_fabreLikeSubst_zero (by decide) ⟨0, by decide⟩ ![2, 3] (by decide))
      dmnsNotBertrandFixedPoint isRightFixedPt_dmnsNotBertrandFixedPoint
      dmnsNotBertrandFixedPoint_zero 9 = [2, 3] := by
  have hpred := dtRepNat_fabreLikeSubst_iterWord_pred (n := 2) (by decide) ⟨0, by decide⟩ ![2, 3]
    (by decide) isRightFixedPt_dmnsNotBertrandFixedPoint dmnsNotBertrandFixedPoint_zero 2
  have h9 :
      ((fabreLikeSubst 2 (by decide) ⟨0, by decide⟩ ![2, 3]).iterWord ⟨0, by decide⟩ 2).length -
        1 = 9 := by decide
  have hrhs : (List.range 2).map (fabreLikeDigits 2 (by decide) ⟨0, by decide⟩ ![2, 3]) =
      [2, 3] := by decide
  rw [h9, hrhs] at hpred
  exact hpred

/-- Under greedy extraction with the weight sequence `1, 3, 10, 32, ...` of `dmnsNotBertrandSubst`,
`9` is represented by `[3, 0]` rather than `[2, 3]`. -/
theorem greedyRep_dmnsNotBertrand_nine :
    greedyRep (bertrandWeights (fabreLikeDigits 2 (by decide) ⟨0, by decide⟩ ![2, 3]))
      (isWeightSeq_bertrandWeights (by decide)) 9 = [3, 0] := by
  rcases bertrandWeights_dmnsNotBertrand_values with ⟨h0, h1, h2, _⟩
  rw [greedyRep_eq_greedyDigits _ (k := 1) (n := 9) (by rw [h1]; decide)
    (by change 9 < bertrandWeights _ 2; rw [h2]; decide)]
  simp only [greedyDigits_succ, greedyDigits_zero]
  rw [h1, h0]

/-- The digit sequence `(23)^ω` of `dmnsNotBertrandSubst` violates the weak Parry condition. -/
theorem not_satisfiesWeakParry_dmnsNotBertrand :
    ¬ SatisfiesWeakParry (fabreLikeDigits 2 (by decide) ⟨0, by decide⟩ ![2, 3]) := by
  intro hw
  have hle := Pi.apply_le_of_toLex (hw 1 le_rfl) (i := 0) (by simp)
  have h0 : fabreLikeDigits 2 (by decide) ⟨0, by decide⟩ ![2, 3] 0 = 2 := by decide
  have h1 : shiftSeq 1 (fabreLikeDigits 2 (by decide) ⟨0, by decide⟩ ![2, 3]) 0 = 3 := by decide
  change shiftSeq 1 (fabreLikeDigits 2 (by decide) ⟨0, by decide⟩ ![2, 3]) 0 ≤
    fabreLikeDigits 2 (by decide) ⟨0, by decide⟩ ![2, 3] 0 at hle
  omega

/-- The Dumont–Thomas numeration system of `dmnsNotBertrandSubst` is positional over `ℕ`. -/
theorem isPositionalNat_dtRepNat_dmnsNotBertrand :
    IsPositionalNat (dtRepNat dmnsNotBertrandSubst
      (isSubstitution_fabreLikeSubst (by decide) ⟨0, by decide⟩ ![2, 3] (by decide))
      0
      (isGrowingLetter_fabreLikeSubst_zero (by decide) ⟨0, by decide⟩ ![2, 3] (by decide))
      dmnsNotBertrandFixedPoint isRightFixedPt_dmnsNotBertrandFixedPoint
      dmnsNotBertrandFixedPoint_zero) :=
  isPositionalNat_fabreLikeSubst (by decide) ⟨0, by decide⟩ ![2, 3] (by decide)
    isRightFixedPt_dmnsNotBertrandFixedPoint dmnsNotBertrandFixedPoint_zero

/-- The Dumont–Thomas numeration system of `dmnsNotBertrandSubst` is not equal to any Bertrand
numeration system. -/
theorem not_isBertrandSystem_dtRepNat_dmnsNotBertrand :
    ¬ IsBertrandSystem (dtRepNat dmnsNotBertrandSubst
      (isSubstitution_fabreLikeSubst (by decide) ⟨0, by decide⟩ ![2, 3] (by decide))
      0
      (isGrowingLetter_fabreLikeSubst_zero (by decide) ⟨0, by decide⟩ ![2, 3] (by decide))
      dmnsNotBertrandFixedPoint isRightFixedPt_dmnsNotBertrandFixedPoint
      dmnsNotBertrandFixedPoint_zero) :=
  mt (isBertrandSystem_dtRepNat_fabreLikeSubst_iff_satisfiesWeakParry (by decide) ⟨0, by decide⟩
    ![2, 3] (by decide) isRightFixedPt_dmnsNotBertrandFixedPoint dmnsNotBertrandFixedPoint_zero).1
    not_satisfiesWeakParry_dmnsNotBertrand

end WeakParryEquivalence

end Papers.arxiv_2503_04487
