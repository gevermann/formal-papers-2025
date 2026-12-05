module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Keppeler, Malin Sjodahl, Bernanda
   Telalovic, "An $N$-independent tensor decomposition for SU($N$)", arXiv:2507.22981 (v1),
   https://arxiv.org/abs/2507.22981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22981.AppendixA
public import Papers.arxiv_2507_22981.PairOrdExamples

/-!
# Worked Examples and Algorithm 5 Step-4 Counterexample for Pair-by-Pair Multiplication

This module implements verified executable walk enumerators (`pairPairTableauxFin`,
`pairPairRanksFin`) for Algorithm 5, proves the worked examples in Section 6 (eqs. 6.1–6.2) of
*An $N$-independent tensor decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan
Keppeler, Malin Sjodahl, and Bernanda Telalovic, and records a concrete counterexample
(`alg5_step4_shift_counterexample`) demonstrating why Algorithm 5 Step 4 must shift the transition
rank `transMinRank` rather than the accumulated `N_min` (`T.bar.minRank`).

## Main declarations

* `Papers.arxiv_2507_22981.pairPairTableauxFin`, `pairPairRanksFin`,
  `pairPairMultiplicity_ofPartList`: verified executable enumerator for `PairPairTableau`.
* `Papers.arxiv_2507_22981.pairPair_example_box`: worked example from Section 6, eq. (6.1).
* `Papers.arxiv_2507_22981.pairPair_example_two_one`: worked example from Section 6, eq. (6.2)
  and $N = 3$ specialization.
* `Papers.arxiv_2507_22981.alg5_step4_shift_counterexample`: Case-1 erratum counterexample
  for Algorithm 5 Step 4 (`main.tex:1755`) on `P = ([1], [1, 1])`, `R = ([2, 1], [1])` at `N = 3`.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`), Section 6:
  - Eq. `\label{eq:pair_mult_guess_example}` (6.1): `pairPair_example_box`.
  - Eq. (6.2) (`main.tex:1764–1814` & `precomputed_pairs.sty:229–591`): `pairPair_example_two_one`.
  - Algorithm 5 Step 4 (`\label{alg:pair_multiplication}`, `main.tex:1755`):
    `alg5_step4_shift_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` and `alg5_step4_shift_counterexample`.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

/-! ### Executable walk enumerator for Algorithm 5 -/

private def barColWordFin' {K : ℕ} (st : Fin (K + 1) → List ℕ × List ℕ) : List ℕ :=
  ((List.range ((st (Fin.last K)).1.getD 0 0)).reverse.flatMap fun c ↦
    (List.range (st (Fin.last K)).1.length).flatMap fun r ↦
      (List.finRange K).flatMap fun m : Fin K ↦
        if (st m.castSucc).1.getD r 0 ≤ c ∧ c < (st m.succ).1.getD r 0
        then [K - m.1] else []) ++
  ((List.range ((st 0).2.getD 0 0)).flatMap fun c' ↦
    (List.range (st 0).2.length).reverse.flatMap fun i ↦
      (List.finRange K).flatMap fun m : Fin K ↦
        if (st m.succ).2.getD i 0 ≤ c' ∧ c' < (st m.castSucc).2.getD i 0
        then [K - m.1] else [])

private def barMinRankFin' {K : ℕ} (st : Fin (K + 1) → List ℕ × List ℕ) : ℕ :=
  ((List.finRange K).map fun m ↦ (st m.succ).1.length + (st m.castSucc).2.length).foldr max
    ((st 0).1.length + (st 0).2.length)

private def ordColWordFin' {K : ℕ} (st : Fin (K + 1) → List ℕ × List ℕ) : List ℕ :=
  let b0 := (st 0).1; let oK := (st (Fin.last K)).2; let W0 := b0.getD 0 0
  ((List.range W0).flatMap fun c ↦ (List.range b0.length).flatMap fun r ↦
    (List.finRange K).flatMap fun m : Fin K ↦
      if W0 - (st m.castSucc).1.getD r 0 ≤ c ∧ c < W0 - (st m.succ).1.getD r 0
      then [m.1 + 1] else []) ++
  ((List.range (oK.getD 0 0)).flatMap fun c' ↦ (List.range oK.length).reverse.flatMap fun i ↦
    (List.finRange K).flatMap fun m : Fin K ↦
      if (st m.castSucc).2.getD i 0 ≤ c' ∧ c' < (st m.succ).2.getD i 0
      then [m.1 + 1] else [])

private def ordMinRankFin' {K : ℕ} (st : Fin (K + 1) → List ℕ × List ℕ) : ℕ :=
  ((List.finRange K).map fun m ↦ (st m.castSucc).1.length + (st m.succ).2.length).foldr max
    ((st 0).1.length + (st 0).2.length)

private def stepBarList' (ck : ℕ) (p : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  (partLists (p.1.sum + ck) (p.1.headD 0 + 1)).flatMap fun b' ↦
    ((partLists p.2.length (p.2.headD 0)).filter fun o' ↦
      b'.sum + p.2.sum == p.1.sum + o'.sum + ck &&
        isVertStripBool b' p.1 (b'.sum - p.1.sum) &&
        isVertStripBool p.2 o' (p.2.sum - o'.sum)).map (b', ·)

private def stepOrdList' (ck : ℕ) (p : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  (partLists p.1.length (p.1.headD 0)).flatMap fun b' ↦
    ((partLists (p.2.sum + ck) (p.2.headD 0 + 1)).filter fun o' ↦
      o'.sum + p.1.sum == p.2.sum + b'.sum + ck &&
        isVertStripBool p.1 b' (p.1.sum - b'.sum) &&
        isVertStripBool o' p.2 (o'.sum - p.2.sum)).map (b', ·)

private theorem nodup_stepBarList' (ck : ℕ) (p : List ℕ × List ℕ) :
    (stepBarList' ck p).Nodup :=
  List.nodup_flatMap.mpr
    ⟨fun _ _ ↦ ((nodup_partLists _ _).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2,
     (nodup_partLists _ _).imp fun hne _ h1 h2 ↦ by
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
       exact hne (Prod.mk.inj heq).1.symm⟩

private theorem nodup_stepOrdList' (ck : ℕ) (p : List ℕ × List ℕ) :
    (stepOrdList' ck p).Nodup :=
  List.nodup_flatMap.mpr
    ⟨fun _ _ ↦ ((nodup_partLists _ _).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2,
     (nodup_partLists _ _).imp fun hne _ h1 h2 ↦ by
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
       exact hne (Prod.mk.inj heq).1.symm⟩

private def rawBarWalkFin (b0 o0 rb : List ℕ) : ∀ k : ℕ, List (Fin (k + 1) → List ℕ × List ℕ)
  | 0 => [fun _ ↦ (b0, o0)]
  | k + 1 =>
    let ck := (rb.filter fun x ↦ decide (rb.headD 0 - 1 - k < x)).length
    (rawBarWalkFin b0 o0 rb k).flatMap fun st ↦
      (stepBarList' ck (st (Fin.last k))).map (Fin.snoc st)

private def rawOrdWalkFin (b0 o0 ro : List ℕ) : ∀ k : ℕ, List (Fin (k + 1) → List ℕ × List ℕ)
  | 0 => [fun _ ↦ (b0, o0)]
  | k + 1 =>
    let ck := (ro.filter fun x ↦ decide (k < x)).length
    (rawOrdWalkFin b0 o0 ro k).flatMap fun st ↦
      (stepOrdList' ck (st (Fin.last k))).map (Fin.snoc st)

private theorem nodup_rawBarWalkFin (b0 o0 rb : List ℕ) :
    ∀ k : ℕ, (rawBarWalkFin b0 o0 rb k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => List.nodup_flatMap.mpr
      ⟨fun _ _ ↦ (nodup_stepBarList' _ _).map fun _ _ h ↦ by
         simpa using congrFun h (Fin.last (k + 1)),
       (nodup_rawBarWalkFin b0 o0 rb k).imp fun hne _ h1 h2 ↦ by
         obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
         exact hne (funext fun s ↦ by simpa using (congrFun heq s.castSucc).symm)⟩

private theorem nodup_rawOrdWalkFin (b0 o0 ro : List ℕ) :
    ∀ k : ℕ, (rawOrdWalkFin b0 o0 ro k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => List.nodup_flatMap.mpr
      ⟨fun _ _ ↦ (nodup_stepOrdList' _ _).map fun _ _ h ↦ by
         simpa using congrFun h (Fin.last (k + 1)),
       (nodup_rawOrdWalkFin b0 o0 ro k).imp fun hne _ h1 h2 ↦ by
         obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
         exact hne (funext fun s ↦ by simpa using (congrFun heq s.castSucc).symm)⟩

/-- Executable enumerator of pair-by-barred walks for partition lists `(b0, o0)` and `rb`. -/
def barWalkFin (b0 o0 rb : List ℕ) : List (Fin (rb.headD 0 + 1) → List ℕ × List ℕ) :=
  (rawBarWalkFin b0 o0 rb (rb.headD 0)).filter fun st ↦
    decide (IsAdmissibleSeq (barColWordFin' st))

/-- Executable enumerator of pair-by-ordinary walks for partition lists `(b0, o0)` and `ro`. -/
def ordWalkFin (b0 o0 ro : List ℕ) : List (Fin (ro.headD 0 + 1) → List ℕ × List ℕ) :=
  (rawOrdWalkFin b0 o0 ro (ro.headD 0)).filter fun st ↦
    decide (IsAdmissibleSeq (ordColWordFin' st))

/-- Executable left-of-bar segment of the linking sequence on partition lists. -/
def linkingLeftFin (b_prev b_mid b_after1 : List ℕ) : List ℕ :=
  (List.range b_mid.length).flatMap fun r ↦
    let hasBar1 := b_prev.getD r 0 < b_mid.getD r 0
    let hasOne := b_after1.getD r 0 < b_mid.getD r 0
    if hasBar1 ∧ hasOne then [1]
    else if ¬ hasBar1 ∧ ¬ hasOne then [0]
    else []

/-- Executable right-of-bar segment of the linking sequence on partition lists. -/
def linkingRightFin (o_prev o_mid o_after1 : List ℕ) : List ℕ :=
  (List.range (max o_prev.length o_after1.length)).reverse.flatMap fun i ↦
    let hasBar1 := o_mid.getD i 0 < o_prev.getD i 0
    let hasOne := o_mid.getD i 0 < o_after1.getD i 0
    if hasBar1 ∧ hasOne then [1]
    else if ¬ hasBar1 ∧ ¬ hasOne then [0]
    else []

/-- Executable transition intrinsic rank `b_mid.length + max o_prev.length o_after1.length`. -/
def transMinRankFin (o_prev b_mid o_after1 : List ℕ) : ℕ :=
  b_mid.length + max o_prev.length o_after1.length

/-- Executable minimum `0`-shift required at the bar of `(L | R)`. -/
def linkingMinShiftFin (L R : List ℕ) : ℕ :=
  ((List.range (R.length + 1)).map fun n ↦
    (R.take n).count 1 - (R.take n).count 0 - (L.count 0 - L.count 1)).foldr max 0

/-- Decidable check for `Dominates 0 1 w` on `List ℕ`. -/
def dominatesZeroOneBool (w : List ℕ) : Bool :=
  (List.range (w.length + 1)).all fun n ↦ decide ((w.take n).count 1 ≤ (w.take n).count 0)

/-- Executable left-of-bar linking admissibility predicate for a pair-by-pair walk. -/
def pairPairLinkingAdmissibleBool (rb ro : List ℕ)
    (stb : Fin (rb.headD 0 + 1) → List ℕ × List ℕ)
    (sto : Fin (ro.headD 0 + 1) → List ℕ × List ℕ) : Bool :=
  if h : 0 < rb.headD 0 ∧ 0 < ro.headD 0 then
    let P_prev := stb ⟨rb.headD 0 - 1, Nat.lt_succ_of_lt (Nat.sub_lt h.1 Nat.one_pos)⟩
    let P_mid := stb (Fin.last (rb.headD 0))
    let P_after1 := sto ⟨1, Nat.succ_lt_succ h.2⟩
    dominatesZeroOneBool (linkingLeftFin P_prev.1 P_mid.1 P_after1.1)
  else true

/-- Executable enumerator of all valid `PairPairTableau` partition-list chains. -/
def pairPairTableauxFin (b0 o0 rb ro : List ℕ) :
    List ((Fin (rb.headD 0 + 1) → List ℕ × List ℕ) ×
      (Fin (ro.headD 0 + 1) → List ℕ × List ℕ)) :=
  (barWalkFin b0 o0 rb).flatMap fun stb ↦
    let mid := stb (Fin.last (rb.headD 0))
    ((ordWalkFin mid.1 mid.2 ro).filter fun sto ↦
      pairPairLinkingAdmissibleBool rb ro stb sto).map (stb, ·)

/-- Executable repaired minimum rank $N_{\min}$ of a pair-by-pair walk. -/
def pairPairMinRankFin (rb ro : List ℕ)
    (p : (Fin (rb.headD 0 + 1) → List ℕ × List ℕ) ×
      (Fin (ro.headD 0 + 1) → List ℕ × List ℕ)) : ℕ :=
  if h : 0 < rb.headD 0 ∧ 0 < ro.headD 0 then
    let P_prev := p.1 ⟨rb.headD 0 - 1, Nat.lt_succ_of_lt (Nat.sub_lt h.1 Nat.one_pos)⟩
    let P_mid := p.1 (Fin.last (rb.headD 0))
    let P_after1 := p.2 ⟨1, Nat.succ_lt_succ h.2⟩
    let L := linkingLeftFin P_prev.1 P_mid.1 P_after1.1
    let R_link := linkingRightFin P_prev.2 P_mid.2 P_after1.2
    max (barMinRankFin' p.1) (max (ordMinRankFin' p.2)
      (transMinRankFin P_prev.2 P_mid.1 P_after1.2 + linkingMinShiftFin L R_link))
  else
    max (barMinRankFin' p.1) (ordMinRankFin' p.2)

/-- Minimum ranks $N_{\min}$ of valid `PairPairTableau` chains ending at `(bQ, oQ)`. -/
def pairPairRanksFin (b0 o0 rb ro bQ oQ : List ℕ) : List ℕ :=
  (pairPairTableauxFin b0 o0 rb ro).filterMap fun p ↦
    if p.2 (Fin.last (ro.headD 0)) = (bQ, oQ) then some (pairPairMinRankFin rb ro p) else none

private theorem nodup_pairPairTableauxFin (b0 o0 rb ro : List ℕ) :
    (pairPairTableauxFin b0 o0 rb ro).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun stb _ ↦ ?_, ?_⟩
  · exact ((List.Nodup.filter _ (nodup_rawOrdWalkFin _ _ _ _)).filter _).map fun _ _ h ↦
      (Prod.mk.inj h).2
  · exact (List.Nodup.filter _ (nodup_rawBarWalkFin _ _ _ _)).imp fun hne _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
      exact hne (Prod.mk.inj heq).1.symm

private theorem foldr_max_map_eq_sup' {α : Type*} [DecidableEq α] (f : α → ℕ) (b : ℕ)
    (l : List α) : (l.map f).foldr max b = l.toFinset.sup f ⊔ b := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih,
      sup_assoc]

private theorem getElem?_getD_rowLens' (μ : YoungDiagram) (i : ℕ) :
    μ.rowLens[i]?.getD 0 = μ.rowLen i := by
  rw [← List.getD_eq_getElem?_getD, μ.getD_rowLens]

private theorem dominatesZeroOneBool_eq_true_iff {w : List ℕ} :
    dominatesZeroOneBool w = true ↔ Dominates 0 1 w := by
  rw [dominates_iff, dominatesZeroOneBool]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h p hp ↦ List.prefix_iff_eq_take.mp hp ▸ h p.length (Nat.lt_succ_of_le hp.length_le),
    fun h n _ ↦ h (w.take n) (List.take_prefix n w)⟩

private theorem mem_rawBarWalkFin_iff {b0 o0 rb : List ℕ} (hb0 : IsPartList b0)
    (ho0 : IsPartList o0) :
    ∀ {k : ℕ} {st : Fin (k + 1) → List ℕ × List ℕ},
      st ∈ rawBarWalkFin b0 o0 rb k ↔
        st 0 = (b0, o0) ∧ (∀ s, IsPartList (st s).1 ∧ IsPartList (st s).2) ∧
        ∀ m : Fin k, let p := st m.castSucc; let q := st m.succ
          q.1.sum + p.2.sum = p.1.sum + q.2.sum +
            (rb.filter fun x ↦ decide (rb.headD 0 - 1 - m.1 < x)).length ∧
          isVertStripBool q.1 p.1 (q.1.sum - p.1.sum) = true ∧
          isVertStripBool p.2 q.2 (p.2.sum - q.2.sum) = true
  | 0, st => by
    simp only [rawBarWalkFin, List.mem_singleton, IsEmpty.forall_iff, and_true]
    refine ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ ↦ ⟨hb0, ho0⟩⟩, fun ⟨h0, _⟩ ↦ funext fun s ↦ ?_⟩
    rw [show s = 0 by ext; omega, h0]
  | k + 1, st => by
    simp only [rawBarWalkFin, List.mem_flatMap, List.mem_map]
    refine ⟨?_, fun ⟨h0, hpart, hstep⟩ ↦ ?_⟩
    · rintro ⟨st₀, hst₀, nxt, hnxt, rfl⟩
      obtain ⟨h0, hpart, hstep⟩ := (mem_rawBarWalkFin_iff hb0 ho0).mp hst₀
      simp only [stepBarList', List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq] at hnxt
      rcases hnxt with ⟨b', hb', o', ⟨ho', ⟨hsum, hvb⟩, hvo⟩, rfl⟩
      refine ⟨by simpa using h0, Fin.lastCases ?_ (fun s ↦ by simpa using hpart s),
        Fin.lastCases ?_ fun m ↦ ?_⟩
      · simp only [Fin.snoc_last]
        exact ⟨(mem_partLists_iff.mp hb').1, (mem_partLists_iff.mp ho').1⟩
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
        exact ⟨hsum, hvb, hvo⟩
      · simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.val_castSucc]; exact hstep m
    · refine ⟨Fin.init st, (mem_rawBarWalkFin_iff hb0 ho0).mpr
        ⟨by simpa [Fin.init] using h0, fun s ↦ hpart s.castSucc, fun m ↦ ?_⟩,
        st (Fin.last (k + 1)), ?_, Fin.snoc_init_self st⟩
      · simpa [Fin.init, Fin.castSucc_succ] using hstep m.castSucc
      have hs := hstep (Fin.last k)
      have hsl : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
      rw [hsl, Fin.val_last] at hs
      simp only [Fin.init]
      obtain ⟨hb_p, ho_p⟩ := hpart (Fin.last k).castSucc
      obtain ⟨hb_q, ho_q⟩ := hpart (Fin.last (k + 1))
      obtain ⟨hsum, hvb, hvo⟩ := hs
      have hvb' := hvb; have hvo' := hvo
      rw [← rowLens_ofPartList hb_q, ← rowLens_ofPartList hb_p] at hvb'
      rw [← rowLens_ofPartList ho_p, ← rowLens_ofPartList ho_q] at hvo'
      have hs_b := (isVertStripBool_eq_true_iff.mp hvb').1
      have hs_o := (isVertStripBool_eq_true_iff.mp hvo').1
      simp only [stepBarList', List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq]
      refine ⟨(st (Fin.last (k + 1))).1, mem_partLists_iff.mpr ⟨hb_q, ?_, ?_⟩,
        (st (Fin.last (k + 1))).2, ⟨mem_partLists_iff.mpr ⟨ho_q, ?_, ?_⟩,
          ⟨hsum, hvb⟩, hvo⟩, rfl⟩
      · have hl := (length_and_headD_le_sum hb_q.2).1
        have ho_le : (st (Fin.last (k + 1))).2.sum ≤ (st (Fin.last k).castSucc).2.sum := by
          rw [← rowLens_ofPartList ho_q, ← rowLens_ofPartList ho_p, sum_rowLens, sum_rowLens]
          exact Finset.card_le_card hs_o.le
        omega
      · rw [← rowLens_ofPartList hb_q, ← rowLens_ofPartList hb_p, headD_rowLens, headD_rowLens]
        exact hs_b.rowLen_le_succ 0
      · rw [← rowLens_ofPartList ho_q, ← rowLens_ofPartList ho_p, YoungDiagram.length_rowLens,
          YoungDiagram.length_rowLens]; exact YoungDiagram.colLen_le_of_le hs_o.le 0
      · rw [← rowLens_ofPartList ho_q, ← rowLens_ofPartList ho_p, headD_rowLens, headD_rowLens]
        exact YoungDiagram.rowLen_le_of_le hs_o.le 0

private theorem mem_rawOrdWalkFin_iff {b0 o0 ro : List ℕ} (hb0 : IsPartList b0)
    (ho0 : IsPartList o0) :
    ∀ {k : ℕ} {st : Fin (k + 1) → List ℕ × List ℕ},
      st ∈ rawOrdWalkFin b0 o0 ro k ↔
        st 0 = (b0, o0) ∧ (∀ s, IsPartList (st s).1 ∧ IsPartList (st s).2) ∧
        ∀ m : Fin k, let p := st m.castSucc; let q := st m.succ
          q.2.sum + p.1.sum = p.2.sum + q.1.sum + (ro.filter fun x ↦ decide (m.1 < x)).length ∧
          isVertStripBool p.1 q.1 (p.1.sum - q.1.sum) = true ∧
          isVertStripBool q.2 p.2 (q.2.sum - p.2.sum) = true
  | 0, st => by
    simp only [rawOrdWalkFin, List.mem_singleton, IsEmpty.forall_iff, and_true]
    refine ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ ↦ ⟨hb0, ho0⟩⟩, fun ⟨h0, _⟩ ↦ funext fun s ↦ ?_⟩
    rw [show s = 0 by ext; omega, h0]
  | k + 1, st => by
    simp only [rawOrdWalkFin, List.mem_flatMap, List.mem_map]
    refine ⟨?_, fun ⟨h0, hpart, hstep⟩ ↦ ?_⟩
    · rintro ⟨st₀, hst₀, nxt, hnxt, rfl⟩
      obtain ⟨h0, hpart, hstep⟩ := (mem_rawOrdWalkFin_iff hb0 ho0).mp hst₀
      simp only [stepOrdList', List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq] at hnxt
      rcases hnxt with ⟨b', hb', o', ⟨ho', ⟨hsum, hvb⟩, hvo⟩, rfl⟩
      refine ⟨by simpa using h0, Fin.lastCases ?_ (fun s ↦ by simpa using hpart s),
        Fin.lastCases ?_ fun m ↦ ?_⟩
      · simp only [Fin.snoc_last]
        exact ⟨(mem_partLists_iff.mp hb').1, (mem_partLists_iff.mp ho').1⟩
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
        exact ⟨hsum, hvb, hvo⟩
      · simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.val_castSucc]; exact hstep m
    · refine ⟨Fin.init st, (mem_rawOrdWalkFin_iff hb0 ho0).mpr
        ⟨by simpa [Fin.init] using h0, fun s ↦ hpart s.castSucc, fun m ↦ ?_⟩,
        st (Fin.last (k + 1)), ?_, Fin.snoc_init_self st⟩
      · simpa [Fin.init, Fin.castSucc_succ] using hstep m.castSucc
      have hs := hstep (Fin.last k)
      have hsl : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
      rw [hsl, Fin.val_last] at hs
      simp only [Fin.init]
      obtain ⟨hb_p, ho_p⟩ := hpart (Fin.last k).castSucc
      obtain ⟨hb_q, ho_q⟩ := hpart (Fin.last (k + 1))
      obtain ⟨hsum, hvb, hvo⟩ := hs
      have hvb' := hvb; have hvo' := hvo
      rw [← rowLens_ofPartList hb_p, ← rowLens_ofPartList hb_q] at hvb'
      rw [← rowLens_ofPartList ho_q, ← rowLens_ofPartList ho_p] at hvo'
      have hs_b := (isVertStripBool_eq_true_iff.mp hvb').1
      have hs_o := (isVertStripBool_eq_true_iff.mp hvo').1
      simp only [stepOrdList', List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq]
      refine ⟨(st (Fin.last (k + 1))).1, mem_partLists_iff.mpr ⟨hb_q, ?_, ?_⟩,
        (st (Fin.last (k + 1))).2, ⟨mem_partLists_iff.mpr ⟨ho_q, ?_, ?_⟩,
          ⟨hsum, hvb⟩, hvo⟩, rfl⟩
      · rw [← rowLens_ofPartList hb_q, ← rowLens_ofPartList hb_p, YoungDiagram.length_rowLens,
          YoungDiagram.length_rowLens]; exact YoungDiagram.colLen_le_of_le hs_b.le 0
      · rw [← rowLens_ofPartList hb_q, ← rowLens_ofPartList hb_p, headD_rowLens, headD_rowLens]
        exact YoungDiagram.rowLen_le_of_le hs_b.le 0
      · have hl := (length_and_headD_le_sum ho_q.2).1
        have hb_le : (st (Fin.last (k + 1))).1.sum ≤ (st (Fin.last k).castSucc).1.sum := by
          rw [← rowLens_ofPartList hb_q, ← rowLens_ofPartList hb_p, sum_rowLens, sum_rowLens]
          exact Finset.card_le_card hs_b.le
        omega
      · rw [← rowLens_ofPartList ho_q, ← rowLens_ofPartList ho_p, headD_rowLens, headD_rowLens]
        exact hs_o.rowLen_le_succ 0

private theorem cast_barWalkFin {K₁ K₂ : ℕ} (h : K₁ = K₂)
    (st : Fin (K₁ + 1) → List ℕ × List ℕ) (b0 o0 rb : List ℕ) :
    let st' := st ∘ Fin.cast (congrArg (· + 1) h.symm)
    (st' ∈ rawBarWalkFin b0 o0 rb K₂ ↔ st ∈ rawBarWalkFin b0 o0 rb K₁) ∧
      barColWordFin' st' = barColWordFin' st ∧
      barMinRankFin' st' = barMinRankFin' st ∧
      st' (Fin.last K₂) = st (Fin.last K₁) := by
  subst h; exact ⟨Iff.rfl, rfl, rfl, rfl⟩

private theorem cast_ordWalkFin {K₁ K₂ : ℕ} (h : K₁ = K₂)
    (st : Fin (K₁ + 1) → List ℕ × List ℕ) (b0 o0 ro : List ℕ) :
    let st' := st ∘ Fin.cast (congrArg (· + 1) h.symm)
    (st' ∈ rawOrdWalkFin b0 o0 ro K₂ ↔ st ∈ rawOrdWalkFin b0 o0 ro K₁) ∧
      ordColWordFin' st' = ordColWordFin' st ∧
      ordMinRankFin' st' = ordMinRankFin' st ∧
      st' (Fin.last K₂) = st (Fin.last K₁) := by
  subst h; exact ⟨Iff.rfl, rfl, rfl, rfl⟩

private theorem length_filter_pairPairRanksFin (b0 o0 rb ro bQ oQ : List ℕ) (N : ℕ) :
    ((pairPairTableauxFin b0 o0 rb ro).filter fun p ↦
      decide (pairPairMinRankFin rb ro p ≤ N ∧ p.2 (Fin.last (ro.headD 0)) = (bQ, oQ))).length =
    ((pairPairRanksFin b0 o0 rb ro bQ oQ).filter fun r ↦ decide (r ≤ N)).length := by
  rw [pairPairRanksFin]
  simp_rw [Bool.decide_and]
  induction pairPairTableauxFin b0 o0 rb ro with
  | nil => rfl
  | cons p rest ih =>
    by_cases h1 : p.2 (Fin.last (ro.headD 0)) = (bQ, oQ) <;>
      by_cases h2 : pairPairMinRankFin rb ro p ≤ N <;>
      simp [h1, h2, ih]

private theorem linkingLeftFin_eq_rowLens (P_prev P_mid P_after1 : YoungDiagramPair) :
    linkingLeftFin P_prev.barred.rowLens P_mid.barred.rowLens P_after1.barred.rowLens =
      linkingLeft P_prev P_mid P_after1 := by
  rw [linkingLeft_def, transBarHeight_def, ← YoungDiagram.length_rowLens, linkingLeftFin]
  refine List.flatMap_congr fun r _ ↦ ?_
  rw [linkBarRow_def, ← P_prev.barred.getD_rowLens, ← P_mid.barred.getD_rowLens,
    ← P_after1.barred.getD_rowLens]

private theorem linkingRightFin_eq_rowLens (P_prev P_mid P_after1 : YoungDiagramPair) :
    linkingRightFin P_prev.ordinary.rowLens P_mid.ordinary.rowLens P_after1.ordinary.rowLens =
      linkingRight P_prev P_mid P_after1 := by
  rw [linkingRight_def, transOrdHeight_def, ← YoungDiagram.length_rowLens,
    ← YoungDiagram.length_rowLens, linkingRightFin]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [linkOrdRow_def, ← P_prev.ordinary.getD_rowLens, ← P_mid.ordinary.getD_rowLens,
    ← P_after1.ordinary.getD_rowLens]

private theorem transMinRankFin_eq_rowLens (P_prev P_mid P_after1 : YoungDiagramPair) :
    transMinRankFin P_prev.ordinary.rowLens P_mid.barred.rowLens P_after1.ordinary.rowLens =
      transMinRank P_prev P_mid P_after1 := by
  rw [transMinRankFin, transMinRank_def, transBarHeight_def, transOrdHeight_def,
    YoungDiagram.length_rowLens, YoungDiagram.length_rowLens, YoungDiagram.length_rowLens]

private theorem pairPair_mk_eq' {P R : YoungDiagramPair}
    {b₁ b₂ : PairBarTableau P R.barred} (hb : b₁ = b₂)
    {o₁ : PairOrdTableau b₁.finalPair R.ordinary} {o₂ : PairOrdTableau b₂.finalPair R.ordinary}
    (ho : o₁.steps = o₂.steps) (l₁ l₂) :
    ({ bar := b₁, ord := o₁, linking_admissible := l₁ } : PairPairTableau P R) =
      { bar := b₂, ord := o₂, linking_admissible := l₂ } := by
  subst hb
  exact PairPairTableau.ext rfl (heq_of_eq (PairOrdTableau.ext ho))

private noncomputable def pairPairWalkEquiv {b0 o0 rb ro : List ℕ}
    (hb0 : IsPartList b0) (ho0 : IsPartList o0) (hrb : IsPartList rb) (hro : IsPartList ro) :
    PairPairTableau ⟨ofPartList b0, ofPartList o0⟩ ⟨ofPartList rb, ofPartList ro⟩ ≃
      {p // p ∈ pairPairTableauxFin b0 o0 rb ro} := by
  set P : YoungDiagramPair := ⟨ofPartList b0, ofPartList o0⟩
  set R : YoungDiagramPair := ⟨ofPartList rb, ofPartList ro⟩
  set Kb := rb.headD 0; set Ko := ro.headD 0
  have hKb : R.barred.rowLen 0 = Kb := by rw [← headD_rowLens, rowLens_ofPartList hrb]
  have hKo : R.ordinary.rowLen 0 = Ko := by rw [← headD_rowLens, rowLens_ofPartList hro]
  have hR_bar_col : ∀ m : Fin (R.barred.rowLen 0),
      R.barred.colLen (R.barred.rowLen 0 - 1 - (m : ℕ)) =
        (rb.filter fun x ↦ decide (rb.headD 0 - 1 - m.1 < x)).length := fun m ↦ by
    have hsub : R.barred.rowLen 0 - 1 - (m : ℕ) = rb.headD 0 - 1 - (m : ℕ) :=
      congrArg (· - 1 - (m : ℕ)) hKb
    rw [colLen_eq_length_filter_rowLens, rowLens_ofPartList hrb, hsub]
  have hR_ord_col : ∀ m : Fin (R.ordinary.rowLen 0),
      R.ordinary.colLen m = (ro.filter fun x ↦ decide (m.1 < x)).length := fun m ↦ by
    rw [colLen_eq_length_filter_rowLens, rowLens_ofPartList hro]
  let stbOf : (Fin (R.barred.rowLen 0 + 1) → YoungDiagramPair) → Fin (Kb + 1) → List ℕ × List ℕ :=
    fun steps ↦ (fun s ↦ ((steps s).barred.rowLens, (steps s).ordinary.rowLens)) ∘
      Fin.cast (congrArg (· + 1) hKb.symm)
  let stoOf : (Fin (R.ordinary.rowLen 0 + 1) → YoungDiagramPair) → Fin (Ko + 1) → List ℕ × List ℕ :=
    fun steps ↦ (fun s ↦ ((steps s).barred.rowLens, (steps s).ordinary.rowLens)) ∘
      Fin.cast (congrArg (· + 1) hKo.symm)
  let fwd : PairPairTableau P R → {p // p ∈ pairPairTableauxFin b0 o0 rb ro} := fun T ↦
    ⟨(stbOf T.bar.steps, stoOf T.ord.steps), by
      let stb₀ : Fin (R.barred.rowLen 0 + 1) → List ℕ × List ℕ :=
        fun s ↦ ((T.bar.steps s).barred.rowLens, (T.bar.steps s).ordinary.rowLens)
      let sto₀ : Fin (R.ordinary.rowLen 0 + 1) → List ℕ × List ℕ :=
        fun s ↦ ((T.ord.steps s).barred.rowLens, (T.ord.steps s).ordinary.rowLens)
      obtain ⟨hraw_b, hword_b, _, hlast_b⟩ := cast_barWalkFin hKb stb₀ b0 o0 rb
      have hmid_eq : stbOf T.bar.steps (Fin.last Kb) =
          (T.bar.finalPair.barred.rowLens, T.bar.finalPair.ordinary.rowLens) := by
        dsimp only [stbOf]
        rw [hlast_b, PairBarTableau.finalPair_def]
      obtain ⟨hraw_o, hword_o, _, _⟩ :=
        cast_ordWalkFin hKo sto₀ T.bar.finalPair.barred.rowLens T.bar.finalPair.ordinary.rowLens ro
      have hwb : barColWordFin' stb₀ =
          pairBarColWord (fun m : Fin (R.barred.rowLen 0) ↦ R.barred.rowLen 0 - (m : ℕ))
            T.bar.steps := by
        simp [barColWordFin', pairBarColWord_def, stb₀, getElem?_getD_rowLens']
      have hwo : ordColWordFin' sto₀ =
          pairOrdColWord (fun m : Fin (R.ordinary.rowLen 0) ↦ (m : ℕ) + 1) T.ord.steps := by
        simp [ordColWordFin', pairOrdColWord_def, sto₀, getElem?_getD_rowLens']
      have hmem_b : stbOf T.bar.steps ∈ barWalkFin b0 o0 rb := by
        simp only [barWalkFin, List.mem_filter, decide_eq_true_eq]
        dsimp only [stbOf]
        rw [hraw_b, hword_b, hwb]
        refine ⟨(mem_rawBarWalkFin_iff hb0 ho0).mpr ⟨?_, fun s ↦ ⟨isPartList_rowLens _,
          isPartList_rowLens _⟩, fun m ↦ ?_⟩, T.bar.admissible⟩
        · simp [stb₀, T.bar.steps_zero, P, rowLens_ofPartList hb0, rowLens_ofPartList ho0]
        · simp only [stb₀, sum_rowLens]
          have hcs := T.bar.card_step m; rw [hR_bar_col m] at hcs
          have hb_le : (T.bar.steps m.castSucc).barred.card ≤ (T.bar.steps m.succ).barred.card :=
            Finset.card_le_card (T.bar.barred_strip m).le
          have ho_le : (T.bar.steps m.succ).ordinary.card ≤
              (T.bar.steps m.castSucc).ordinary.card :=
            Finset.card_le_card (T.bar.ordinary_strip m).le
          exact ⟨hcs, isVertStripBool_eq_true_iff.mpr ⟨T.bar.barred_strip m, by omega⟩,
            isVertStripBool_eq_true_iff.mpr ⟨T.bar.ordinary_strip m, by omega⟩⟩
      have hmem_o : stoOf T.ord.steps ∈
          ordWalkFin (stbOf T.bar.steps (Fin.last Kb)).1
            (stbOf T.bar.steps (Fin.last Kb)).2 ro := by
        rw [hmid_eq]
        simp only [ordWalkFin, List.mem_filter, decide_eq_true_eq]
        dsimp only [stoOf]
        rw [hraw_o, hword_o, hwo]
        refine ⟨(mem_rawOrdWalkFin_iff (isPartList_rowLens _) (isPartList_rowLens _)).mpr
          ⟨?_, fun s ↦ ⟨isPartList_rowLens _, isPartList_rowLens _⟩, fun m ↦ ?_⟩,
          T.ord.admissible⟩
        · simp [sto₀, T.ord.steps_zero]
        · simp only [sto₀, sum_rowLens, ← hR_ord_col m]
          have hcs := T.ord.card_step m
          have hb_le : (T.ord.steps m.succ).barred.card ≤ (T.ord.steps m.castSucc).barred.card :=
            Finset.card_le_card (T.ord.barred_strip m).le
          have ho_le : (T.ord.steps m.castSucc).ordinary.card ≤
              (T.ord.steps m.succ).ordinary.card :=
            Finset.card_le_card (T.ord.ordinary_strip m).le
          exact ⟨hcs, isVertStripBool_eq_true_iff.mpr ⟨T.ord.barred_strip m, by omega⟩,
            isVertStripBool_eq_true_iff.mpr ⟨T.ord.ordinary_strip m, by omega⟩⟩
      have hlink_adm : pairPairLinkingAdmissibleBool rb ro (stbOf T.bar.steps) (stoOf T.ord.steps) =
          true := by
        rw [pairPairLinkingAdmissibleBool]
        split_ifs with hpos
        · have hb : 0 < R.barred.rowLen 0 := hKb ▸ hpos.1
          have ho : 0 < R.ordinary.rowLen 0 := hKo ▸ hpos.2
          have hprev : (stbOf T.bar.steps
              ⟨Kb - 1, Nat.lt_succ_of_lt (Nat.sub_lt hpos.1 Nat.one_pos)⟩).1 =
              (T.bar.steps (Fin.castSucc
                ⟨R.barred.rowLen 0 - 1, Nat.sub_lt hb Nat.one_pos⟩)).barred.rowLens := by
            dsimp only [stbOf, Function.comp_apply]
            have hi : Fin.cast (congrArg (· + 1) hKb.symm)
                ⟨Kb - 1, Nat.lt_succ_of_lt (Nat.sub_lt hpos.1 Nat.one_pos)⟩ =
                Fin.castSucc ⟨R.barred.rowLen 0 - 1, Nat.sub_lt hb Nat.one_pos⟩ :=
              Fin.ext (by simp [hKb])
            rw [hi]
          have hmid : (stbOf T.bar.steps (Fin.last Kb)).1 = T.bar.finalPair.barred.rowLens :=
            congrArg Prod.fst hmid_eq
          have hafter : (stoOf T.ord.steps ⟨1, Nat.succ_lt_succ hpos.2⟩).1 =
              (T.ord.steps ⟨1, Nat.succ_lt_succ ho⟩).barred.rowLens := by
            dsimp only [stoOf, Function.comp_apply]
            have hi : Fin.cast (congrArg (· + 1) hKo.symm) ⟨1, Nat.succ_lt_succ hpos.2⟩ =
                ⟨1, Nat.succ_lt_succ ho⟩ := Fin.ext rfl
            rw [hi]
          dsimp only
          rw [hprev, hmid, hafter, linkingLeftFin_eq_rowLens, dominatesZeroOneBool_eq_true_iff]
          exact T.linking_admissible hb ho
        · rfl
      rw [pairPairTableauxFin, List.mem_flatMap]
      refine ⟨stbOf T.bar.steps, hmem_b, ?_⟩
      rw [List.mem_map]
      exact ⟨stoOf T.ord.steps, List.mem_filter.mpr ⟨hmem_o, hlink_adm⟩, rfl⟩⟩
  refine Equiv.ofBijective fwd ⟨fun T₁ T₂ heq ↦ ?_, fun ⟨⟨stb', sto'⟩, hmem⟩ ↦ ?_⟩
  · obtain ⟨hb_eq, ho_eq⟩ := Prod.ext_iff.mp (congrArg Subtype.val heq)
    have hbar : T₁.bar = T₂.bar := PairBarTableau.ext <| funext fun s ↦ by
      have hs := congrFun hb_eq (Fin.cast (congrArg (· + 1) hKb) s)
      simp only [fwd, stbOf, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at hs
      ext1
      · rw [← ofPartList_rowLens (T₁.bar.steps s).barred, (Prod.mk.inj hs).1, ofPartList_rowLens]
      · rw [← ofPartList_rowLens (T₁.bar.steps s).ordinary, (Prod.mk.inj hs).2, ofPartList_rowLens]
    exact pairPair_mk_eq' hbar (funext fun t ↦ by
      have ht := congrFun ho_eq (Fin.cast (congrArg (· + 1) hKo) t)
      simp only [fwd, stoOf, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at ht
      ext1
      · rw [← ofPartList_rowLens (T₁.ord.steps t).barred, (Prod.mk.inj ht).1, ofPartList_rowLens]
      · rw [← ofPartList_rowLens (T₁.ord.steps t).ordinary, (Prod.mk.inj ht).2, ofPartList_rowLens])
      _ T₂.linking_admissible
  · rw [pairPairTableauxFin, List.mem_flatMap] at hmem
    rcases hmem with ⟨stb, hmem_b, hmem_o⟩
    rw [List.mem_map] at hmem_o
    rcases hmem_o with ⟨sto, hmem_o, hpair_eq⟩
    obtain ⟨hmem_o, hlink_adm⟩ := List.mem_filter.mp hmem_o
    let stb₀ : Fin (R.barred.rowLen 0 + 1) → List ℕ × List ℕ :=
      stb ∘ Fin.cast (congrArg (· + 1) hKb)
    have hstb_eq : stb = stb₀ ∘ Fin.cast (congrArg (· + 1) hKb.symm) :=
      funext fun s ↦ by simp [stb₀]
    obtain ⟨hraw_b, hword_b, _, hlast_b⟩ := cast_barWalkFin hKb stb₀ b0 o0 rb
    simp only [barWalkFin, List.mem_filter, decide_eq_true_eq] at hmem_b
    rw [hstb_eq, hraw_b, hword_b] at hmem_b
    obtain ⟨h0_b, hpart_b, hstep_b⟩ := (mem_rawBarWalkFin_iff hb0 ho0).mp hmem_b.1
    let steps_b : Fin (R.barred.rowLen 0 + 1) → YoungDiagramPair := fun s ↦
      ⟨ofPartList (stb₀ s).1, ofPartList (stb₀ s).2⟩
    have hstb₀_eq : (fun s ↦ ((steps_b s).barred.rowLens, (steps_b s).ordinary.rowLens)) = stb₀ :=
      funext fun s ↦ Prod.ext (rowLens_ofPartList (hpart_b s).1) (rowLens_ofPartList (hpart_b s).2)
    have h0P : steps_b 0 = P := by simp [steps_b, h0_b, P]
    let b : PairBarTableau P R.barred :=
      { steps := steps_b
        steps_zero := h0P
        barred_strip := fun m ↦ by
          have hvb := (hstep_b m).2.1
          rw [← rowLens_ofPartList (hpart_b m.succ).1,
            ← rowLens_ofPartList (hpart_b m.castSucc).1] at hvb
          exact (isVertStripBool_eq_true_iff.mp hvb).1
        ordinary_strip := fun m ↦ by
          have hvo := (hstep_b m).2.2
          rw [← rowLens_ofPartList (hpart_b m.castSucc).2,
            ← rowLens_ofPartList (hpart_b m.succ).2] at hvo
          exact (isVertStripBool_eq_true_iff.mp hvo).1
        card_step := fun m ↦ by
          have hsum := (hstep_b m).1
          dsimp only [steps_b]
          rw [hR_bar_col m, ← sum_rowLens, ← sum_rowLens, ← sum_rowLens, ← sum_rowLens,
            rowLens_ofPartList (hpart_b m.succ).1, rowLens_ofPartList (hpart_b m.castSucc).2,
            rowLens_ofPartList (hpart_b m.castSucc).1, rowLens_ofPartList (hpart_b m.succ).2]
          exact hsum
        admissible := by
          have hw0 : pairBarColWord (fun m : Fin (R.barred.rowLen 0) ↦ R.barred.rowLen 0 - (m : ℕ))
              steps_b = barColWordFin' stb₀ := by
            rw [← hstb₀_eq]; simp [barColWordFin', pairBarColWord_def, getElem?_getD_rowLens']
          rw [hw0]; exact hmem_b.2 }
    have hmid_last : stb (Fin.last Kb) =
        (b.finalPair.barred.rowLens, b.finalPair.ordinary.rowLens) := by
      rw [hstb_eq, hlast_b, PairBarTableau.finalPair_def]
      exact (congrFun hstb₀_eq (Fin.last (R.barred.rowLen 0))).symm
    let sto₀ : Fin (R.ordinary.rowLen 0 + 1) → List ℕ × List ℕ :=
      sto ∘ Fin.cast (congrArg (· + 1) hKo)
    have hsto_eq : sto = sto₀ ∘ Fin.cast (congrArg (· + 1) hKo.symm) :=
      funext fun s ↦ by simp [sto₀]
    obtain ⟨hraw_o, hword_o, _, _⟩ :=
      cast_ordWalkFin hKo sto₀ b.finalPair.barred.rowLens b.finalPair.ordinary.rowLens ro
    simp only [ordWalkFin, List.mem_filter, decide_eq_true_eq] at hmem_o
    rw [hmid_last, hsto_eq, hraw_o, hword_o] at hmem_o
    obtain ⟨h0_o, hpart_o, hstep_o⟩ :=
      (mem_rawOrdWalkFin_iff (isPartList_rowLens _) (isPartList_rowLens _)).mp hmem_o.1
    let steps_o : Fin (R.ordinary.rowLen 0 + 1) → YoungDiagramPair := fun s ↦
      ⟨ofPartList (sto₀ s).1, ofPartList (sto₀ s).2⟩
    have hsto₀_eq : (fun s ↦ ((steps_o s).barred.rowLens, (steps_o s).ordinary.rowLens)) = sto₀ :=
      funext fun s ↦ Prod.ext (rowLens_ofPartList (hpart_o s).1) (rowLens_ofPartList (hpart_o s).2)
    have h0_mid : steps_o 0 = b.finalPair := by
      ext1 <;> simp [steps_o, h0_o]
    let o : PairOrdTableau b.finalPair R.ordinary :=
      { steps := steps_o
        steps_zero := h0_mid
        barred_strip := fun m ↦ by
          have hvb := (hstep_o m).2.1
          rw [← rowLens_ofPartList (hpart_o m.castSucc).1,
            ← rowLens_ofPartList (hpart_o m.succ).1] at hvb
          exact (isVertStripBool_eq_true_iff.mp hvb).1
        ordinary_strip := fun m ↦ by
          have hvo := (hstep_o m).2.2
          rw [← rowLens_ofPartList (hpart_o m.succ).2,
            ← rowLens_ofPartList (hpart_o m.castSucc).2] at hvo
          exact (isVertStripBool_eq_true_iff.mp hvo).1
        card_step := fun m ↦ by
          have hsum := (hstep_o m).1
          dsimp only [steps_o]
          rw [hR_ord_col m, ← sum_rowLens, ← sum_rowLens, ← sum_rowLens, ← sum_rowLens,
            rowLens_ofPartList (hpart_o m.succ).2, rowLens_ofPartList (hpart_o m.castSucc).1,
            rowLens_ofPartList (hpart_o m.castSucc).2, rowLens_ofPartList (hpart_o m.succ).1]
          exact hsum
        admissible := by
          have hw0 : pairOrdColWord (fun m : Fin (R.ordinary.rowLen 0) ↦ (m : ℕ) + 1)
              steps_o = ordColWordFin' sto₀ := by
            rw [← hsto₀_eq]; simp [ordColWordFin', pairOrdColWord_def, getElem?_getD_rowLens']
          rw [hw0]; exact hmem_o.2 }
    have hlink_T : ∀ (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0),
        Dominates 0 1 (linkingLeft
          (b.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1, Nat.sub_lt hb Nat.one_pos⟩))
          b.finalPair (o.steps ⟨1, Nat.succ_lt_succ ho⟩)) := fun hb ho ↦ by
      have hpos : 0 < rb.headD 0 ∧ 0 < ro.headD 0 :=
        ⟨by change 0 < Kb; rw [← hKb]; exact hb, by change 0 < Ko; rw [← hKo]; exact ho⟩
      rw [pairPairLinkingAdmissibleBool, dite_eq_left_of_eq_true (eq_true hpos)] at hlink_adm
      have hprev : (stb ⟨Kb - 1, Nat.lt_succ_of_lt (Nat.sub_lt hpos.1 Nat.one_pos)⟩).1 =
          (b.steps (Fin.castSucc
            ⟨R.barred.rowLen 0 - 1, Nat.sub_lt hb Nat.one_pos⟩)).barred.rowLens := by
        rw [hstb_eq]; dsimp only [Function.comp_apply, b]; rw [← hstb₀_eq]
        have hi : Fin.cast (congrArg (· + 1) hKb.symm)
            ⟨Kb - 1, Nat.lt_succ_of_lt (Nat.sub_lt hpos.1 Nat.one_pos)⟩ =
            Fin.castSucc ⟨R.barred.rowLen 0 - 1, Nat.sub_lt hb Nat.one_pos⟩ :=
          Fin.ext (by simp [hKb])
        rw [hi]
      have hmid : (stb (Fin.last Kb)).1 = b.finalPair.barred.rowLens := congrArg Prod.fst hmid_last
      have hafter : (sto ⟨1, Nat.succ_lt_succ hpos.2⟩).1 =
          (o.steps ⟨1, Nat.succ_lt_succ ho⟩).barred.rowLens := by
        rw [hsto_eq]; dsimp only [Function.comp_apply, o]; rw [← hsto₀_eq]
        have hi : Fin.cast (congrArg (· + 1) hKo.symm) ⟨1, Nat.succ_lt_succ hpos.2⟩ =
            ⟨1, Nat.succ_lt_succ ho⟩ := Fin.ext rfl
        rw [hi]
      dsimp only at hlink_adm
      rw [hprev, hmid, hafter, linkingLeftFin_eq_rowLens, dominatesZeroOneBool_eq_true_iff]
        at hlink_adm
      exact hlink_adm
    refine ⟨{ bar := b, ord := o, linking_admissible := hlink_T }, Subtype.ext ?_⟩
    change (stbOf b.steps, stoOf o.steps) = (stb', sto')
    rw [← hpair_eq]
    exact Prod.ext (by dsimp only [stbOf, b]; rw [hstb₀_eq, ← hstb_eq])
      (by dsimp only [stoOf, o]; rw [hsto₀_eq, ← hsto_eq])

private theorem pairPairWalkEquiv_stats {b0 o0 rb ro : List ℕ}
    (hb0 : IsPartList b0) (ho0 : IsPartList o0) (hrb : IsPartList rb) (hro : IsPartList ro)
    (T : PairPairTableau ⟨ofPartList b0, ofPartList o0⟩ ⟨ofPartList rb, ofPartList ro⟩) :
    let p := (pairPairWalkEquiv hb0 ho0 hrb hro T).1
    barMinRankFin' p.1 = T.bar.minRank ∧
      ordMinRankFin' p.2 = T.ord.minRank ∧
      pairPairMinRankFin rb ro p = T.minRank ∧
      p.2 (Fin.last (ro.headD 0)) = (T.finalPair.barred.rowLens, T.finalPair.ordinary.rowLens) := by
  let R : YoungDiagramPair := ⟨ofPartList rb, ofPartList ro⟩
  have hKb : R.barred.rowLen 0 = rb.headD 0 := by rw [← headD_rowLens, rowLens_ofPartList hrb]
  have hKo : R.ordinary.rowLen 0 = ro.headD 0 := by rw [← headD_rowLens, rowLens_ofPartList hro]
  let stb₀ : Fin (R.barred.rowLen 0 + 1) → List ℕ × List ℕ :=
    fun s ↦ ((T.bar.steps s).barred.rowLens, (T.bar.steps s).ordinary.rowLens)
  let sto₀ : Fin (R.ordinary.rowLen 0 + 1) → List ℕ × List ℕ :=
    fun s ↦ ((T.ord.steps s).barred.rowLens, (T.ord.steps s).ordinary.rowLens)
  obtain ⟨_, _, hmin_b, _⟩ := cast_barWalkFin hKb stb₀ b0 o0 rb
  obtain ⟨_, _, hmin_o, hlast_o⟩ :=
    cast_ordWalkFin hKo sto₀ T.bar.finalPair.barred.rowLens T.bar.finalPair.ordinary.rowLens ro
  have hbm : barMinRankFin' (pairPairWalkEquiv hb0 ho0 hrb hro T).1.1 = T.bar.minRank := by
    change barMinRankFin' (stb₀ ∘ Fin.cast (congrArg (· + 1) hKb.symm)) = T.bar.minRank
    rw [hmin_b, barMinRankFin', foldr_max_map_eq_sup', List.toFinset_finRange]
    simp [PairBarTableau.minRank_def, stb₀, T.bar.steps_zero, YoungDiagramPair.minRank_def]
    rfl
  have hom : ordMinRankFin' (pairPairWalkEquiv hb0 ho0 hrb hro T).1.2 = T.ord.minRank := by
    change ordMinRankFin' (sto₀ ∘ Fin.cast (congrArg (· + 1) hKo.symm)) = T.ord.minRank
    rw [hmin_o, ordMinRankFin', foldr_max_map_eq_sup', List.toFinset_finRange]
    simp [PairOrdTableau.minRank_def, sto₀, T.ord.steps_zero, YoungDiagramPair.minRank_def]
    rfl
  have hlast : (pairPairWalkEquiv hb0 ho0 hrb hro T).1.2 (Fin.last (ro.headD 0)) =
      (T.finalPair.barred.rowLens, T.finalPair.ordinary.rowLens) := by
    change (sto₀ ∘ Fin.cast (congrArg (· + 1) hKo.symm)) (Fin.last (ro.headD 0)) = _
    rw [hlast_o, PairPairTableau.finalPair_def, PairOrdTableau.finalPair_def]
  refine ⟨hbm, hom, ?_, hlast⟩
  rw [pairPairMinRankFin, PairPairTableau.minRank_def]
  by_cases hpos : 0 < rb.headD 0 ∧ 0 < ro.headD 0
  · have hpos' : 0 < R.barred.rowLen 0 ∧ 0 < R.ordinary.rowLen 0 := ⟨hKb ▸ hpos.1, hKo ▸ hpos.2⟩
    rw [dite_eq_left_of_eq_true (eq_true hpos), dite_eq_left_of_eq_true (eq_true hpos')]
    dsimp only
    rw [hbm, hom]
    have hi_b : Fin.cast (congrArg (· + 1) hKb.symm)
        ⟨rb.headD 0 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hpos.1 Nat.one_pos)⟩ =
        Fin.castSucc ⟨R.barred.rowLen 0 - 1, Nat.sub_lt hpos'.1 Nat.one_pos⟩ :=
      Fin.ext (by simp [hKb])
    have hi_o : Fin.cast (congrArg (· + 1) hKo.symm) ⟨1, Nat.succ_lt_succ hpos.2⟩ =
        ⟨1, Nat.succ_lt_succ hpos'.2⟩ := Fin.ext rfl
    have hprev1 : ((pairPairWalkEquiv hb0 ho0 hrb hro T).1.1
        ⟨rb.headD 0 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hpos.1 Nat.one_pos)⟩).1 =
        (T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1,
          Nat.sub_lt hpos'.1 Nat.one_pos⟩)).barred.rowLens := by
      change (stb₀ _).1 = _; rw [hi_b]
    have hprev2 : ((pairPairWalkEquiv hb0 ho0 hrb hro T).1.1
        ⟨rb.headD 0 - 1, Nat.lt_succ_of_lt (Nat.sub_lt hpos.1 Nat.one_pos)⟩).2 =
        (T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1,
          Nat.sub_lt hpos'.1 Nat.one_pos⟩)).ordinary.rowLens := by
      change (stb₀ _).2 = _; rw [hi_b]
    have hmid1 : ((pairPairWalkEquiv hb0 ho0 hrb hro T).1.1 (Fin.last (rb.headD 0))).1 =
        T.bar.finalPair.barred.rowLens := by
      obtain ⟨_, _, _, hlast_b⟩ := cast_barWalkFin hKb stb₀ b0 o0 rb
      change ((stb₀ ∘ Fin.cast (congrArg (· + 1) hKb.symm)) (Fin.last (rb.headD 0))).1 = _
      rw [hlast_b, PairBarTableau.finalPair_def]
    have hmid2 : ((pairPairWalkEquiv hb0 ho0 hrb hro T).1.1 (Fin.last (rb.headD 0))).2 =
        T.bar.finalPair.ordinary.rowLens := by
      obtain ⟨_, _, _, hlast_b⟩ := cast_barWalkFin hKb stb₀ b0 o0 rb
      change ((stb₀ ∘ Fin.cast (congrArg (· + 1) hKb.symm)) (Fin.last (rb.headD 0))).2 = _
      rw [hlast_b, PairBarTableau.finalPair_def]
    have ha1 : ((pairPairWalkEquiv hb0 ho0 hrb hro T).1.2 ⟨1, Nat.succ_lt_succ hpos.2⟩).1 =
        (T.ord.steps ⟨1, Nat.succ_lt_succ hpos'.2⟩).barred.rowLens := by
      change (sto₀ _).1 = _; rw [hi_o]
    have ha2 : ((pairPairWalkEquiv hb0 ho0 hrb hro T).1.2 ⟨1, Nat.succ_lt_succ hpos.2⟩).2 =
        (T.ord.steps ⟨1, Nat.succ_lt_succ hpos'.2⟩).ordinary.rowLens := by
      change (sto₀ _).2 = _; rw [hi_o]
    rw [hprev1, hprev2, hmid1, hmid2, ha1, ha2, linkingLeftFin_eq_rowLens,
      linkingRightFin_eq_rowLens, transMinRankFin_eq_rowLens, linkingMinShiftFin,
      linkingMinShift_def]
  · have hpos' : ¬ (0 < R.barred.rowLen 0 ∧ 0 < R.ordinary.rowLen 0) := fun h ↦
      hpos ⟨hKb ▸ h.1, hKo ▸ h.2⟩
    rw [dite_eq_right_of_eq_false (eq_false hpos), dite_eq_right_of_eq_false (eq_false hpos'),
      hbm, hom]

/-- Computable evaluation of `pairPairMultiplicity` on concrete partition lists for all `N`. -/
theorem pairPairMultiplicity_ofPartList {b0 o0 rb ro bQ oQ : List ℕ}
    (hb0 : IsPartList b0) (ho0 : IsPartList o0) (hrb : IsPartList rb) (hro : IsPartList ro)
    (hbQ : IsPartList bQ) (hoQ : IsPartList oQ) (N : ℕ) :
    pairPairMultiplicity ⟨ofPartList b0, ofPartList o0⟩ ⟨ofPartList rb, ofPartList ro⟩
      ⟨ofPartList bQ, ofPartList oQ⟩ N =
      ((pairPairRanksFin b0 o0 rb ro bQ oQ).filter fun r ↦ decide (r ≤ N)).length := by
  let P : YoungDiagramPair := ⟨ofPartList b0, ofPartList o0⟩
  let R : YoungDiagramPair := ⟨ofPartList rb, ofPartList ro⟩
  let Q : YoungDiagramPair := ⟨ofPartList bQ, ofPartList oQ⟩
  let L := (pairPairTableauxFin b0 o0 rb ro).filter fun p ↦
    decide (pairPairMinRankFin rb ro p ≤ N ∧ p.2 (Fin.last (ro.headD 0)) = (bQ, oQ))
  rw [← length_filter_pairPairRanksFin]
  have hnodup : L.Nodup := List.Nodup.filter _ (nodup_pairPairTableauxFin b0 o0 rb ro)
  have hcard_L : Nat.card {p // p ∈ L} = L.length := by
    have hbij : Function.Bijective
        (fun i : Fin L.length ↦ (⟨L[i.1], List.getElem_mem i.2⟩ : {p // p ∈ L})) :=
      ⟨fun _ _ hij ↦ Fin.ext (hnodup.getElem_inj_iff.mp (congrArg Subtype.val hij)),
       fun ⟨_, hp⟩ ↦ let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp; ⟨⟨i, hi⟩, Subtype.ext heq⟩⟩
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm.trans (Nat.card_fin L.length)
  rw [pairPairMultiplicity_def, ← hcard_L]
  let eqv := pairPairWalkEquiv hb0 ho0 hrb hro
  let fwd : {T : PairPairTableau P R // T.minRank ≤ N ∧ T.finalPair = Q} → {p // p ∈ L} :=
    fun ⟨T, hTN, hfin⟩ ↦ ⟨(eqv T).1, by
      have ⟨_, _, hmin, hlast⟩ := pairPairWalkEquiv_stats hb0 ho0 hrb hro T
      simp only [L, List.mem_filter, decide_eq_true_eq]
      refine ⟨(eqv T).2, hmin.symm ▸ hTN, ?_⟩
      rw [hlast, hfin]
      exact Prod.ext (rowLens_ofPartList hbQ) (rowLens_ofPartList hoQ)⟩
  refine Nat.card_congr (Equiv.ofBijective fwd ⟨fun ⟨T₁, _, _⟩ ⟨T₂, _, _⟩ heq ↦ ?_, ?_⟩)
  · have hval : (eqv T₁).1 = (eqv T₂).1 := congrArg (fun x : {p // p ∈ L} ↦ x.1) heq
    exact Subtype.ext (eqv.injective (Subtype.ext hval))
  · rintro ⟨p, hp⟩
    simp only [L, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨T, hTp⟩ := eqv.surjective ⟨p, hp.1⟩
    have ⟨_, _, hmin, hlast⟩ := pairPairWalkEquiv_stats hb0 ho0 hrb hro T
    have hp_val : (eqv T).1 = p := congrArg Subtype.val hTp
    have hTN : T.minRank ≤ N := by rw [← hmin, hp_val]; exact hp.2.1
    have hfin : T.finalPair = Q := by
      have hrl : (T.finalPair.barred.rowLens, T.finalPair.ordinary.rowLens) = (bQ, oQ) := by
        rw [← hlast, hp_val]; exact hp.2.2
      ext1
      · rw [← ofPartList_rowLens T.finalPair.barred, (Prod.mk.inj hrl).1]
      · rw [← ofPartList_rowLens T.finalPair.ordinary, (Prod.mk.inj hrl).2]
    exact ⟨⟨T, hTN, hfin⟩, Subtype.ext hp_val⟩

/-! ### Worked examples from Section 6 (`eqs. 6.1–6.2`) -/

private theorem weylDimension_three_ofPartList' {w : List ℕ} (hw : IsPartList w) :
    (weylDimension (weightOfShape 3 (ofPartList w)) : ℚ) =
      ((w.getD 0 0 : ℚ) - w.getD 1 0 + 1) * ((w.getD 0 0 : ℚ) - w.getD 2 0 + 2) *
        ((w.getD 1 0 : ℚ) - w.getD 2 0 + 1) / 2 := by
  rw [weylDimension_eq_prod_prod_div, Fin.prod_univ_three]
  have h0 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Ioi (2 : Fin 3) = ∅ := by decide
  rw [h0, h1, h2]; simp [weightOfShape_apply, rowLen_ofPartList hw]; ring

private theorem pairDim3_eval {b o w : List ℕ} (hb : IsPartList b) (ho : IsPartList o)
    (hw : IsPartList w) (hmin : b.length + o.length ≤ 3)
    (hto : (((List.range 3).all fun i ↦
      decide (b.headD 0 - b.getD (3 - 1 - i) 0 + o.getD i 0 = w.getD i 0)) &&
      decide (w.length ≤ 3)) = true) :
    (⟨ofPartList b, ofPartList o⟩ : YoungDiagramPair).pairDimension 3 =
      ((w.getD 0 0 : ℚ) - w.getD 1 0 + 1) * ((w.getD 0 0 : ℚ) - w.getD 2 0 + 2) *
        ((w.getD 1 0 : ℚ) - w.getD 2 0 + 1) / 2 := by
  change (⟨ofPartList _, ofPartList _⟩ : YoungDiagramPair).pairDimension (3 : ℕ) = _
  rw [YoungDiagramPair.pairDimension_eq_weylDimension_toYoungDiagram _
    ((minRank_ofPartList hb ho).trans_le hmin), toYoungDiagram_ofPartList_eq hb ho hw hto,
    weylDimension_three_ofPartList' hw]

private theorem linkingMinShiftFin_eq (L R : List ℕ) :
    linkingMinShiftFin L R = linkingMinShift L R := by
  rw [linkingMinShift_def]; rfl

private theorem recoverPair31_ofPartList_eq {w b o : List ℕ} (hw : IsPartList w)
    (hb : IsPartList b) (ho : IsPartList o)
    (h : (((List.range 3).all fun i ↦
      decide (1 - w.getD (3 - 1 - i) 0 = b.getD i 0 ∧ w.getD i 0 - 1 = o.getD i 0)) &&
      decide (b.length ≤ 3) && decide (o.length ≤ 3)) = true) :
    recoverPair 3 1 (ofPartList w) = ⟨ofPartList b, ofPartList o⟩ := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, hlen_b⟩, hlen_o⟩
  ext1 <;> apply YoungDiagram.rowLen_injective <;> ext i
  · by_cases hi : i < 3
    · rw [rowLen_barred_recoverPair, ite_eq_left hi, rowLen_ofPartList hw, rowLen_ofPartList hb]
      exact (h1 i hi).1
    · rw [rowLen_barred_recoverPair, ite_eq_right hi, rowLen_ofPartList hb,
        List.getD_eq_default _ _ (hlen_b.trans (not_lt.mp hi))]
  · by_cases hi : i < 3
    · rw [rowLen_ordinary_recoverPair, ite_eq_left hi, rowLen_ofPartList hw, rowLen_ofPartList ho]
      exact (h1 i hi).2
    · rw [rowLen_ordinary_recoverPair, ite_eq_right hi, rowLen_ofPartList ho,
        List.getD_eq_default _ _ (hlen_o.trans (not_lt.mp hi))]

/-- Worked example `(1) ⊗ (bar(1), (1))` (Section 6, eq. 6.1): `3` valid semitableau pairs
(`1_2 (1)`, `1_2 (bar(1), (2))`, `1_3 (bar(1), (1, 1))`), rejection of the `(1 | 0)`
`\delsplitbox{1}{1}` candidate `([1], [1]) → ([1], [1]) → ([], [1])`, and the `N = 3` tensor
decomposition `3 ⊗ 8 = 3 ⊕ 15 ⊕ 6` on both dimensions and `SU(3)` Weyl characters. -/
theorem pairPair_example_box :
    let P : YoungDiagramPair := ⟨⊥, ofPartList [1]⟩
    let R : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1]⟩
    let P_prev : YoungDiagramPair := ⟨⊥, ofPartList [1]⟩
    let P_mid_bad : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1]⟩
    let P_after_bad : YoungDiagramPair := ⟨⊥, ofPartList [1]⟩
    let P_mid_good : YoungDiagramPair := YoungDiagramPair.trivial
    (pairPairTableauxFin [] [1] [1] [1]).length = 3 ∧
      linkingLeft P_prev P_mid_bad P_after_bad = [1] ∧
      linkingRight P_prev P_mid_bad P_after_bad = [0] ∧
      ¬ Dominates 0 1 (linkingLeft P_prev P_mid_bad P_after_bad) ∧
      linkingLeft P_prev P_mid_good P_after_bad = [] ∧
      linkingRight P_prev P_mid_good P_after_bad = [1] ∧
      linkingMinShift (linkingLeft P_prev P_mid_good P_after_bad)
        (linkingRight P_prev P_mid_good P_after_bad) = 1 ∧
      (∀ N, pairPairMultiplicity P R ⟨⊥, ofPartList [1]⟩ N = if 2 ≤ N then 1 else 0) ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [1], ofPartList [2]⟩ N =
        if 2 ≤ N then 1 else 0) ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [1], ofPartList [1, 1]⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      P.pairDimension 3 = 3 ∧ R.pairDimension 3 = 8 ∧
      (⟨ofPartList [1], ofPartList [2]⟩ : YoungDiagramPair).pairDimension 3 = 15 ∧
      (⟨ofPartList [1], ofPartList [1, 1]⟩ : YoungDiagramPair).pairDimension 3 = 6 ∧
      (∀ (hP : P.minRank ≤ 3) (hR : R.minRank ≤ 3) (V : Matrix.specialUnitaryGroup (Fin 3) ℂ),
        specialUnitaryWeylChar 3 (P.toDominantWeight 3 hP) V *
          specialUnitaryWeylChar 3 (R.toDominantWeight 3 hR) V =
        specialUnitaryWeylChar 3 (weightOfShape 3 (ofPartList [1])) V +
          specialUnitaryWeylChar 3 (weightOfShape 3 (ofPartList [3, 1])) V +
          specialUnitaryWeylChar 3 (weightOfShape 3 (ofPartList [2, 2])) V) := by
  dsimp only
  have hbot : (⊥ : YoungDiagram) = ofPartList [] := ofPartList_nil.symm
  have hp0 : IsPartList ([] : List ℕ) := by decide
  have hp1 : IsPartList [1] := by decide
  have h_rl0 : (⊥ : YoungDiagram).rowLens = [] := by rw [hbot, rowLens_ofPartList hp0]
  have h_rl1 : (ofPartList [1]).rowLens = [1] := rowLens_ofPartList hp1
  have hl_bad : linkingLeft ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩
      ⟨⊥, ofPartList [1]⟩ = [1] := by
    rw [← linkingLeftFin_eq_rowLens]; dsimp only; rw [h_rl0, h_rl1]; decide
  have hr_bad : linkingRight ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩
      ⟨⊥, ofPartList [1]⟩ = [0] := by
    rw [← linkingRightFin_eq_rowLens]; dsimp only; rw [h_rl1]; decide
  have hl_good : linkingLeft ⟨⊥, ofPartList [1]⟩ YoungDiagramPair.trivial
      ⟨⊥, ofPartList [1]⟩ = [] := by
    rw [← linkingLeftFin_eq_rowLens]
    simp only [YoungDiagramPair.barred_trivial, h_rl0]
    decide
  have hr_good : linkingRight ⟨⊥, ofPartList [1]⟩ YoungDiagramPair.trivial
      ⟨⊥, ofPartList [1]⟩ = [1] := by
    rw [← linkingRightFin_eq_rowLens]
    simp only [YoungDiagramPair.ordinary_trivial, h_rl0, h_rl1]
    decide
  refine ⟨by decide, hl_bad, hr_bad, by rw [hl_bad]; decide, hl_good, hr_good, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl_good, hr_good, linkingMinShift_def]; decide
  · intro N
    rw [hbot, pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairPairRanksFin [] [1] [1] [1] [] [1] = [2])]
    by_cases h : 2 ≤ N <;> simp [h]
  · intro N
    rw [hbot, pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairPairRanksFin [] [1] [1] [1] [1] [2] = [2])]
    by_cases h : 2 ≤ N <;> simp [h]
  · intro N
    rw [hbot, pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairPairRanksFin [] [1] [1] [1] [1] [1, 1] = [3])]
    by_cases h : 3 ≤ N <;> simp [h]
  · rw [hbot, pairDim3_eval (w := [1]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [pairDim3_eval (w := [2, 1]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [pairDim3_eval (w := [3, 1]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [pairDim3_eval (w := [2, 2]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · intro hP hR V
    rw [specialUnitaryWeylChar_mul_eq_sum_pairPairMultiplicity hP hR V]
    let q1 : YoungDiagramPair := ⟨⊥, ofPartList [1]⟩
    let q2 : YoungDiagramPair := ⟨ofPartList [1], ofPartList [2]⟩
    let q3 : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1, 1]⟩
    have hm1 : pairPairMultiplicity ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩ q1 3 =
        1 := by
      dsimp only [q1]; rw [hbot, pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
      decide
    have hm2 : pairPairMultiplicity ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩ q2 3 =
        1 := by
      dsimp only [q2]; rw [hbot, pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
      decide
    have hm3 : pairPairMultiplicity ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩ q3 3 =
        1 := by
      dsimp only [q3]; rw [hbot, pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
      decide
    have hsup : pairPairActiveSupport ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩ 3 =
        {q1, q2, q3} := by
      ext Q
      rw [mem_pairPairActiveSupport]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hpos
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hn1, hn2, hn3⟩
        have hQ : Q.minRank ≤ 3 := by
          have hpos' := hpos
          rw [pairPairMultiplicity_def] at hpos'
          obtain ⟨T, hTN, rfl⟩ := (Nat.card_pos_iff.mp hpos').1
          exact T.finalPair_minRank_le.trans hTN
        have hcard := pairPairMultiplicity_eq_natCard_lrTableau hP hR hQ
        have hW : Q.barred.rowLen 0 ≤ 0 + 1 := by
          by_contra hgt
          have hfalse : ¬ Q.barred.rowLen 0 ≤
              (⟨⊥, ofPartList [1]⟩ : YoungDiagramPair).barred.rowLen 0 +
                (⟨ofPartList [1], ofPartList [1]⟩ : YoungDiagramPair).barred.rowLen 0 := by
            simpa [rowLen_ofPartList (w := [1]) (by decide)] using hgt
          rw [ite_eq_right hfalse] at hcard
          omega
        have htrue : Q.barred.rowLen 0 ≤
            (⟨⊥, ofPartList [1]⟩ : YoungDiagramPair).barred.rowLen 0 +
              (⟨ofPartList [1], ofPartList [1]⟩ : YoungDiagramPair).barred.rowLen 0 := by
          simpa [rowLen_ofPartList (w := [1]) (by decide)] using hW
        rw [ite_eq_left htrue] at hcard
        have hfix : (fixedPairDiagram 3 1 Q).card = (ofPartList [1]).card +
            (ofPartList [2, 1]).card := by
          have hpos' : 0 < Nat.card (LRTableau
              ((⟨⊥, ofPartList [1]⟩ : YoungDiagramPair).toYoungDiagram 3)
              (fixedPairDiagram 3
                ((⟨⊥, ofPartList [1]⟩ : YoungDiagramPair).barred.rowLen 0 +
                  (⟨ofPartList [1], ofPartList [1]⟩ : YoungDiagramPair).barred.rowLen 0) Q)
              ((⟨ofPartList [1], ofPartList [1]⟩ : YoungDiagramPair).toYoungDiagram 3)) := by
            rw [← hcard]; exact hpos
          obtain ⟨L⟩ := (Nat.card_pos_iff.mp hpos').1
          have hP3 : (⟨⊥, ofPartList [1]⟩ : YoungDiagramPair).toYoungDiagram 3 = ofPartList [1] :=
            hbot ▸ toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
          have hR3 : (⟨ofPartList [1], ofPartList [1]⟩ : YoungDiagramPair).toYoungDiagram 3 =
              ofPartList [2, 1] :=
            toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
          have hW1 : (⟨⊥, ofPartList [1]⟩ : YoungDiagramPair).barred.rowLen 0 +
              (⟨ofPartList [1], ofPartList [1]⟩ : YoungDiagramPair).barred.rowLen 0 = 1 := by
            simp [rowLen_ofPartList (w := [1]) (by decide)]
          rw [hP3, hR3, hW1] at L
          exact L.card_eq
        have hcards : (fixedPairDiagram 3 1 Q).card = 4 := by
          rw [hfix, ← sum_rowLens, ← sum_rowLens, rowLens_ofPartList (by decide),
            rowLens_ofPartList (by decide)]; decide
        have hQ_fix : fixedPairDiagram 3 1 Q ∈
            [ofPartList [2, 1, 1], ofPartList [3, 1], ofPartList [2, 2]] := by
          have hl : (fixedPairDiagram 3 1 Q).rowLens ∈ partLists 3 4 := mem_partLists_iff.mpr
            ⟨isPartList_rowLens _,
             by rw [YoungDiagram.length_rowLens]; exact colLen_zero_fixedPairDiagram_le 3 1 Q,
             by have := length_and_headD_le_sum (fixedPairDiagram 3 1 Q).pos_of_mem_rowLens
                rw [sum_rowLens, hcards] at this; exact this.2⟩
          have hsum4 : (fixedPairDiagram 3 1 Q).rowLens.sum = 4 := by rw [sum_rowLens, hcards]
          have hfilt : ((partLists 3 4).filter fun w ↦ decide (w.sum = 4)).all
              (fun w ↦ decide (w ∈ [[2, 1, 1], [3, 1], [2, 2], [4]])) = true := by decide
          have hcand : (fixedPairDiagram 3 1 Q).rowLens ∈ [[2, 1, 1], [3, 1], [2, 2], [4]] :=
            decide_eq_true_eq.mp (List.all_eq_true.mp hfilt _
              (List.mem_filter.mpr ⟨hl, decide_eq_true hsum4⟩))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand ⊢
          rcases hcand with h | h | h | h
          · left; rw [← ofPartList_rowLens (fixedPairDiagram 3 1 Q), h]
          · right; left; rw [← ofPartList_rowLens (fixedPairDiagram 3 1 Q), h]
          · right; right; rw [← ofPartList_rowLens (fixedPairDiagram 3 1 Q), h]
          · exfalso
            have hQr : Q = ⟨ofPartList [1, 1], ofPartList [3]⟩ := by
              have hrl : fixedPairDiagram 3 1 Q = ofPartList [4] := by
                rw [← ofPartList_rowLens (fixedPairDiagram 3 1 Q), h]
              rw [← recoverPair_fixedPairDiagram hQ hW, hrl]
              exact recoverPair31_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
            have hz : pairPairMultiplicity ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩
                ⟨ofPartList [1, 1], ofPartList [3]⟩ 3 = 0 := by
              rw [hbot, pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)]
              decide
            rw [← hQr] at hz; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ_fix
        rcases hQ_fix with h | h | h
        · have : Q = q1 := by
            dsimp only [q1]
            rw [hbot, ← recoverPair_fixedPairDiagram hQ hW, h]
            exact recoverPair31_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
          exact hn1 this
        · have : Q = q2 := by
            dsimp only [q2]
            rw [← recoverPair_fixedPairDiagram hQ hW, h]
            exact recoverPair31_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
          exact hn2 this
        · have : Q = q3 := by
            dsimp only [q3]
            rw [← recoverPair_fixedPairDiagram hQ hW, h]
            exact recoverPair31_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
          exact hn3 this
      · rintro (rfl | rfl | rfl)
        · rw [hm1]; exact Nat.one_pos
        · rw [hm2]; exact Nat.one_pos
        · rw [hm3]; exact Nat.one_pos
    have hq1_3 : q1.minRank ≤ 3 := by
      dsimp only [q1]; rw [hbot, minRank_ofPartList (by decide) (by decide)]; decide
    have hq2_3 : q2.minRank ≤ 3 := by
      dsimp only [q2]; rw [minRank_ofPartList (by decide) (by decide)]; decide
    have hq3_3 : q3.minRank ≤ 3 := by
      dsimp only [q3]; rw [minRank_ofPartList (by decide) (by decide)]; decide
    have h12 : q1 ≠ q2 := fun h ↦ by
      have hr := congrArg (fun x : YoungDiagramPair ↦ x.barred.rowLen 0) h
      simp [q1, q2, rowLen_ofPartList (w := [1]) (by decide)] at hr
    have h13 : q1 ≠ q3 := fun h ↦ by
      have hr := congrArg (fun x : YoungDiagramPair ↦ x.barred.rowLen 0) h
      simp [q1, q3, rowLen_ofPartList (w := [1]) (by decide)] at hr
    have h23 : q2 ≠ q3 := fun h ↦ by
      have hr := congrArg (fun x : YoungDiagramPair ↦ x.ordinary.rowLen 0) h
      simp [q2, q3, rowLen_ofPartList (w := [2]) (by decide),
        rowLen_ofPartList (w := [1, 1]) (by decide)] at hr
    have hsum_eq :
        (∑ Q ∈ (pairPairActiveSupport ⟨⊥, ofPartList [1]⟩
            ⟨ofPartList [1], ofPartList [1]⟩ 3).attach,
          (pairPairMultiplicity ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩ Q.1 3 : ℂ) *
            specialUnitaryWeylChar 3
              (Q.1.toDominantWeight 3 (minRank_le_of_mem_pairPairActiveSupport Q.2)) V) =
        ∑ Q ∈ (pairPairActiveSupport ⟨⊥, ofPartList [1]⟩
            ⟨ofPartList [1], ofPartList [1]⟩ 3).attach,
          (if hQ : Q.1.minRank ≤ 3 then
            (pairPairMultiplicity ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩ Q.1 3 : ℂ) *
              specialUnitaryWeylChar 3 (Q.1.toDominantWeight 3 hQ) V
          else 0) := by
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      split_ifs with hQ
      · rfl
      · exact absurd (minRank_le_of_mem_pairPairActiveSupport Q.2) hQ
    rw [hsum_eq, Finset.sum_attach (pairPairActiveSupport ⟨⊥, ofPartList [1]⟩
        ⟨ofPartList [1], ofPartList [1]⟩ 3) (fun Q ↦
      if hQ : Q.minRank ≤ 3 then
        (pairPairMultiplicity ⟨⊥, ofPartList [1]⟩ ⟨ofPartList [1], ofPartList [1]⟩ Q 3 : ℂ) *
          specialUnitaryWeylChar 3 (Q.toDominantWeight 3 hQ) V
      else 0), hsup, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton,
      dite_eq_left hq1_3, dite_eq_left hq2_3, dite_eq_left hq3_3, hm1, hm2, hm3]
    simp only [Nat.cast_one, one_mul]
    have hq1_yd : q1.toYoungDiagram 3 = ofPartList [1] := by
      dsimp only [q1]; rw [hbot]
      exact toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
    have hq2_yd : q2.toYoungDiagram 3 = ofPartList [3, 1] :=
      toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
    have hq3_yd : q3.toYoungDiagram 3 = ofPartList [2, 2] :=
      toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
    rw [← YoungDiagramPair.specialUnitaryWeylChar_toYoungDiagram q1 hq1_3,
      ← YoungDiagramPair.specialUnitaryWeylChar_toYoungDiagram q2 hq2_3,
      ← YoungDiagramPair.specialUnitaryWeylChar_toYoungDiagram q3 hq3_3,
      hq1_yd, hq2_yd, hq3_yd, add_assoc]

/-- Worked example `((1), (1)) ⊗ ((1, 1), (2))` (Section 6, eq. 6.2 & `precomputed_pairs.sty`):
`4` barred-step pairs, `9` valid semitableau pairs, linking sequence `(| 1)` bumping `N_min` from
`2` to `3` on the third intermediate term `((2), (1))`, exact general-`N` multiplicities across all
`8` distinct output pairs, and the `N = 3` dimension balance `8 * 10 = 10 + 8 + 27 + 35`. -/
theorem pairPair_example_two_one :
    let P : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1]⟩
    let R : YoungDiagramPair := ⟨ofPartList [1, 1], ofPartList [2]⟩
    let P_prev : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1]⟩
    let P_mid : YoungDiagramPair := ⟨ofPartList [2], ⊥⟩
    let P_after1 : YoungDiagramPair := ⟨ofPartList [2], ofPartList [1]⟩
    (barWalkFin [1] [1] [1, 1]).length = 4 ∧
      (pairPairTableauxFin [1] [1] [1, 1] [2]).length = 9 ∧
      transMinRank P_prev P_mid P_after1 = 2 ∧
      linkingLeft P_prev P_mid P_after1 = [] ∧
      linkingRight P_prev P_mid P_after1 = [1] ∧
      linkingMinShift (linkingLeft P_prev P_mid P_after1) (linkingRight P_prev P_mid P_after1) =
        1 ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [1, 1], ofPartList [2]⟩ N =
        (if 3 ≤ N then 1 else 0) + (if 4 ≤ N then 1 else 0)) ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [1], ofPartList [1]⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [2], ofPartList [2]⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [1, 1, 1], ofPartList [3]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [1, 1, 1], ofPartList [2, 1]⟩ N =
        if 5 ≤ N then 1 else 0) ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [1, 1], ofPartList [1, 1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [2, 1], ofPartList [3]⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      (∀ N, pairPairMultiplicity P R ⟨ofPartList [2, 1], ofPartList [2, 1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      P.pairDimension 3 = 8 ∧ R.pairDimension 3 = 10 ∧
      (⟨ofPartList [1, 1], ofPartList [2]⟩ : YoungDiagramPair).pairDimension 3 = 10 ∧
      (⟨ofPartList [1], ofPartList [1]⟩ : YoungDiagramPair).pairDimension 3 = 8 ∧
      (⟨ofPartList [2], ofPartList [2]⟩ : YoungDiagramPair).pairDimension 3 = 27 ∧
      (⟨ofPartList [2, 1], ofPartList [3]⟩ : YoungDiagramPair).pairDimension 3 = 35 := by
  dsimp only
  have hbot : (⊥ : YoungDiagram) = ofPartList [] := ofPartList_nil.symm
  have hp0 : IsPartList ([] : List ℕ) := by decide
  have hp1 : IsPartList [1] := by decide
  have hp2 : IsPartList [2] := by decide
  have h_rl0 : (⊥ : YoungDiagram).rowLens = [] := by rw [hbot, rowLens_ofPartList hp0]
  have h_rl1 : (ofPartList [1]).rowLens = [1] := rowLens_ofPartList hp1
  have h_rl2 : (ofPartList [2]).rowLens = [2] := rowLens_ofPartList hp2
  have htm : transMinRank ⟨ofPartList [1], ofPartList [1]⟩ ⟨ofPartList [2], ⊥⟩
      ⟨ofPartList [2], ofPartList [1]⟩ = 2 := by
    rw [← transMinRankFin_eq_rowLens]; dsimp only; rw [h_rl1, h_rl2]; decide
  have hl : linkingLeft ⟨ofPartList [1], ofPartList [1]⟩ ⟨ofPartList [2], ⊥⟩
      ⟨ofPartList [2], ofPartList [1]⟩ = [] := by
    rw [← linkingLeftFin_eq_rowLens]; dsimp only; rw [h_rl1, h_rl2]; decide
  have hr : linkingRight ⟨ofPartList [1], ofPartList [1]⟩ ⟨ofPartList [2], ⊥⟩
      ⟨ofPartList [2], ofPartList [1]⟩ = [1] := by
    rw [← linkingRightFin_eq_rowLens]; dsimp only; rw [h_rl0, h_rl1]; decide
  refine ⟨by decide, by decide, htm, hl, hr, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl, hr, linkingMinShift_def]; decide
  · intro N; rw [pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
      (by decide : pairPairRanksFin [1] [1] [1, 1] [2] [1, 1] [2] = [3, 4])]
    by_cases h3 : 3 ≤ N <;> by_cases h4 : 4 ≤ N <;> simp [h3, h4]
  · intro N; rw [pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairPairRanksFin [1] [1] [1, 1] [2] [1] [1] = [3])]
    by_cases h : 3 ≤ N <;> simp [h]
  · intro N; rw [pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairPairRanksFin [1] [1] [1, 1] [2] [2] [2] = [3])]
    by_cases h : 3 ≤ N <;> simp [h]
  · intro N; rw [pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
      (by decide : pairPairRanksFin [1] [1] [1, 1] [2] [1, 1, 1] [3] = [4])]
    by_cases h : 4 ≤ N <;> simp [h]
  · intro N; rw [pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
      (by decide : pairPairRanksFin [1] [1] [1, 1] [2] [1, 1, 1] [2, 1] = [5])]
    by_cases h : 5 ≤ N <;> simp [h]
  · intro N; rw [pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
      (by decide : pairPairRanksFin [1] [1] [1, 1] [2] [1, 1] [1, 1] = [4])]
    by_cases h : 4 ≤ N <;> simp [h]
  · intro N; rw [pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairPairRanksFin [1] [1] [1, 1] [2] [2, 1] [3] = [3])]
    by_cases h : 3 ≤ N <;> simp [h]
  · intro N; rw [pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
      (by decide : pairPairRanksFin [1] [1] [1, 1] [2] [2, 1] [2, 1] = [4])]
    by_cases h : 4 ≤ N <;> simp [h]
  · rw [pairDim3_eval (w := [2, 1]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [pairDim3_eval (w := [3]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [pairDim3_eval (w := [3]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [pairDim3_eval (w := [2, 1]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [pairDim3_eval (w := [4, 2]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [pairDim3_eval (w := [5, 1]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num

/-! ### Case-1 Erratum Counterexample for Algorithm 5 Step 4 (`main.tex:1755`) -/

/-- **Counterexample to the literal Algorithm 5 Step-4 shift rule (`main.tex:1755`)**:
for `P = ([1], [1, 1])`, `R = ([2, 1], [1])`, `Q = ([2], [1])`, and `N = 3`, every semitableau pair
`T : PairPairTableau P R` producing `Q` satisfies `T.bar.minRank + linkingMinShift ≥ 4` (so the
literal Step-4 instruction adding `linkingMinShift` to the current `N_min = T.bar.minRank` excludes
every candidate for `Q` at `N = 3`), whereas the unique `N = 3`-valid semitableau pair has
`T.bar.minRank = 3`, `transMinRank = 2`, and linking sequence `(| 1)` (`linkingMinShift = 1`).
By contrast, the repaired Step-4 threshold `T.minRank = 3` keeps `Q`, matching both
`pairPairMultiplicity P R Q 3 = 1` and the `SU(3)` Littlewood–Richardson coefficient for
`[2, 2] ⊗ [3, 1] → [4, 3, 1]`. -/
theorem alg5_step4_shift_counterexample :
    let P : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1, 1]⟩
    let R : YoungDiagramPair := ⟨ofPartList [2, 1], ofPartList [1]⟩
    let Q : YoungDiagramPair := ⟨ofPartList [2], ofPartList [1]⟩
    P.minRank = 3 ∧ R.minRank = 3 ∧ Q.minRank = 2 ∧
      (∀ T : PairPairTableau P R, T.finalPair = Q →
        ∃ (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0),
          let P_prev := T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1,
            Nat.sub_lt hb Nat.one_pos⟩)
          let P_mid := T.bar.finalPair
          let P_after1 := T.ord.steps ⟨1, Nat.succ_lt_succ ho⟩
          4 ≤ T.bar.minRank + linkingMinShift (linkingLeft P_prev P_mid P_after1)
            (linkingRight P_prev P_mid P_after1)) ∧
      (∀ T : PairPairTableau P R, T.minRank ≤ 3 → T.finalPair = Q →
        ∃ (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0),
          let P_prev := T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1,
            Nat.sub_lt hb Nat.one_pos⟩)
          let P_mid := T.bar.finalPair
          let P_after1 := T.ord.steps ⟨1, Nat.succ_lt_succ ho⟩
          T.bar.minRank = 3 ∧
            transMinRank P_prev P_mid P_after1 = 2 ∧
            linkingLeft P_prev P_mid P_after1 = [] ∧
            linkingRight P_prev P_mid P_after1 = [1] ∧
            linkingMinShift (linkingLeft P_prev P_mid P_after1)
              (linkingRight P_prev P_mid P_after1) = 1 ∧
            T.minRank = 3) ∧
      pairPairMultiplicity P R Q 3 = 1 ∧
      P.toYoungDiagram 3 = ofPartList [2, 2] ∧
      R.toYoungDiagram 3 = ofPartList [3, 1] ∧
      fixedPairDiagram 3 3 Q = ofPartList [4, 3, 1] ∧
      Nat.card (LRTableau (P.toYoungDiagram 3) (fixedPairDiagram 3 3 Q)
        (R.toYoungDiagram 3)) = 1 := by
  dsimp only
  let P : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1, 1]⟩
  let R : YoungDiagramPair := ⟨ofPartList [2, 1], ofPartList [1]⟩
  let Q : YoungDiagramPair := ⟨ofPartList [2], ofPartList [1]⟩
  have hP3 : P.minRank = 3 := by rw [minRank_ofPartList (by decide) (by decide)]; decide
  have hR3 : R.minRank = 3 := by rw [minRank_ofPartList (by decide) (by decide)]; decide
  have hQ2 : Q.minRank = 2 := by rw [minRank_ofPartList (by decide) (by decide)]; decide
  have hQ3 : Q.minRank ≤ 3 := by omega
  have hb : 0 < R.barred.rowLen 0 := by rw [rowLen_ofPartList (by decide)]; decide
  have ho : 0 < R.ordinary.rowLen 0 := by rw [rowLen_ofPartList (by decide)]; decide
  have hKb : R.barred.rowLen 0 = [2, 1].headD 0 := by
    rw [← headD_rowLens, rowLens_ofPartList (by decide)]
  have hKo : R.ordinary.rowLen 0 = [1].headD 0 := by
    rw [← headD_rowLens, rowLens_ofPartList (by decide)]
  have hmult : pairPairMultiplicity P R Q 3 = 1 := by
    rw [pairPairMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    decide
  have hP_yd : P.toYoungDiagram 3 = ofPartList [2, 2] :=
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  have hR_yd : R.toYoungDiagram 3 = ofPartList [3, 1] :=
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  have hQ_yd : fixedPairDiagram 3 3 Q = ofPartList [4, 3, 1] :=
    fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  have hlr : Nat.card (LRTableau (P.toYoungDiagram 3) (fixedPairDiagram 3 3 Q)
      (R.toYoungDiagram 3)) = 1 := by
    have hcard := pairPairMultiplicity_eq_natCard_lrTableau (P := P) (R := R) (Q := Q) (N := 3)
      (le_of_eq hP3) (le_of_eq hR3) hQ3
    have hW : Q.barred.rowLen 0 ≤ P.barred.rowLen 0 + R.barred.rowLen 0 := by
      simp [P, R, Q, rowLen_ofPartList (w := [2]) (by decide),
        rowLen_ofPartList (w := [1]) (by decide), rowLen_ofPartList (w := [2, 1]) (by decide)]
    rw [ite_eq_left hW, hmult] at hcard
    change 1 = Nat.card (LRTableau (P.toYoungDiagram 3)
      (fixedPairDiagram 3 (P.barred.rowLen 0 + R.barred.rowLen 0) Q) (R.toYoungDiagram 3)) at hcard
    have hWb : P.barred.rowLen 0 + R.barred.rowLen 0 = 3 := by
      simp [P, R, rowLen_ofPartList (w := [1]) (by decide),
        rowLen_ofPartList (w := [2, 1]) (by decide)]
    rw [hWb] at hcard; exact hcard.symm
  let eqv := pairPairWalkEquiv (b0 := [1]) (o0 := [1, 1]) (rb := [2, 1]) (ro := [1])
    (by decide) (by decide) (by decide) (by decide)
  let filt := (pairPairTableauxFin [1] [1, 1] [2, 1] [1]).filter fun p ↦
    decide (p.2 (Fin.last ([1].headD 0)) = ([2], [1]))
  have hall_lit : (filt.all fun p ↦
      decide (4 ≤ barMinRankFin' p.1 + linkingMinShiftFin
        (linkingLeftFin (p.1 ⟨1, by decide⟩).1 (p.1 (Fin.last 2)).1 (p.2 ⟨1, by decide⟩).1)
        (linkingRightFin (p.1 ⟨1, by decide⟩).2 (p.1 (Fin.last 2)).2 (p.2 ⟨1, by decide⟩).2))) =
      true := by decide
  have hall_rep : (filt.all fun p ↦
      !decide (pairPairMinRankFin [2, 1] [1] p ≤ 3) ||
      (decide (barMinRankFin' p.1 = 3) &&
       decide (pairPairMinRankFin [2, 1] [1] p = 3) &&
       decide (transMinRankFin (p.1 ⟨1, by decide⟩).2 (p.1 (Fin.last 2)).1
         (p.2 ⟨1, by decide⟩).2 = 2) &&
       decide (linkingLeftFin (p.1 ⟨1, by decide⟩).1 (p.1 (Fin.last 2)).1
         (p.2 ⟨1, by decide⟩).1 = []) &&
       decide (linkingRightFin (p.1 ⟨1, by decide⟩).2 (p.1 (Fin.last 2)).2
         (p.2 ⟨1, by decide⟩).2 = [1]) &&
       decide (linkingMinShiftFin [] [1] = 1))) = true := by decide
  have hwalk_rel : ∀ T : PairPairTableau P R, T.finalPair = Q →
      let P_prev := T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1,
        Nat.sub_lt hb Nat.one_pos⟩)
      let P_mid := T.bar.finalPair
      let P_after1 := T.ord.steps ⟨1, Nat.succ_lt_succ ho⟩
      (eqv T).1 ∈ filt ∧
        barMinRankFin' (eqv T).1.1 = T.bar.minRank ∧
        pairPairMinRankFin [2, 1] [1] (eqv T).1 = T.minRank ∧
        ((eqv T).1.1 ⟨1, by decide⟩).1 = P_prev.barred.rowLens ∧
        ((eqv T).1.1 ⟨1, by decide⟩).2 = P_prev.ordinary.rowLens ∧
        ((eqv T).1.1 (Fin.last 2)).1 = P_mid.barred.rowLens ∧
        ((eqv T).1.1 (Fin.last 2)).2 = P_mid.ordinary.rowLens ∧
        ((eqv T).1.2 ⟨1, by decide⟩).1 = P_after1.barred.rowLens ∧
        ((eqv T).1.2 ⟨1, by decide⟩).2 = P_after1.ordinary.rowLens := fun T hfin ↦ by
    obtain ⟨hbm, _, hmin, hlast⟩ := pairPairWalkEquiv_stats (b0 := [1]) (o0 := [1, 1])
      (rb := [2, 1]) (ro := [1]) (by decide) (by decide) (by decide) (by decide) T
    have hlastQ : (eqv T).1.2 (Fin.last ([1].headD 0)) = ([2], [1]) := by
      rw [hlast, hfin]
      exact Prod.ext (rowLens_ofPartList (by decide)) (rowLens_ofPartList (by decide))
    have hmem_filt : (eqv T).1 ∈ filt := List.mem_filter.mpr ⟨(eqv T).2, decide_eq_true hlastQ⟩
    have hprev1 : ((eqv T).1.1 ⟨1, by decide⟩).1 =
        (T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1,
          Nat.sub_lt hb Nat.one_pos⟩)).barred.rowLens :=
      congrArg (fun idx ↦ (T.bar.steps idx).barred.rowLens)
        (Fin.ext (by change (1 : ℕ) = R.barred.rowLen 0 - 1; rw [hKb]; decide))
    have hprev2 : ((eqv T).1.1 ⟨1, by decide⟩).2 =
        (T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1,
          Nat.sub_lt hb Nat.one_pos⟩)).ordinary.rowLens :=
      congrArg (fun idx ↦ (T.bar.steps idx).ordinary.rowLens)
        (Fin.ext (by change (1 : ℕ) = R.barred.rowLen 0 - 1; rw [hKb]; decide))
    have hmid1 : ((eqv T).1.1 (Fin.last 2)).1 = T.bar.finalPair.barred.rowLens := by
      rw [PairBarTableau.finalPair_def]
      exact congrArg (fun idx ↦ (T.bar.steps idx).barred.rowLens)
        (Fin.ext (by change (2 : ℕ) = R.barred.rowLen 0; rw [hKb]; decide))
    have hmid2 : ((eqv T).1.1 (Fin.last 2)).2 = T.bar.finalPair.ordinary.rowLens := by
      rw [PairBarTableau.finalPair_def]
      exact congrArg (fun idx ↦ (T.bar.steps idx).ordinary.rowLens)
        (Fin.ext (by change (2 : ℕ) = R.barred.rowLen 0; rw [hKb]; decide))
    have hafter1 : ((eqv T).1.2 ⟨1, by decide⟩).1 =
        (T.ord.steps ⟨1, Nat.succ_lt_succ ho⟩).barred.rowLens :=
      congrArg (fun idx ↦ (T.ord.steps idx).barred.rowLens) (Fin.ext rfl)
    have hafter2 : ((eqv T).1.2 ⟨1, by decide⟩).2 =
        (T.ord.steps ⟨1, Nat.succ_lt_succ ho⟩).ordinary.rowLens :=
      congrArg (fun idx ↦ (T.ord.steps idx).ordinary.rowLens) (Fin.ext rfl)
    exact ⟨hmem_filt, hbm, hmin, hprev1, hprev2, hmid1, hmid2, hafter1, hafter2⟩
  refine ⟨hP3, hR3, hQ2, fun T hfin ↦ ?_, fun T hT3 hfin ↦ ?_, hmult, hP_yd, hR_yd, hQ_yd, hlr⟩
  · refine ⟨hb, ho, ?_⟩
    obtain ⟨hmem_filt, hbm, _, hprev1, hprev2, hmid1, hmid2, hafter1, hafter2⟩ :=
      hwalk_rel T hfin
    have hchk := decide_eq_true_eq.mp (List.all_eq_true.mp hall_lit _ hmem_filt)
    rw [hbm, hprev1, hprev2, hmid1, hmid2, hafter1, hafter2, linkingLeftFin_eq_rowLens,
      linkingRightFin_eq_rowLens, linkingMinShiftFin_eq] at hchk
    dsimp only [R] at hchk
    exact hchk
  · refine ⟨hb, ho, ?_⟩
    obtain ⟨hmem_filt, hbm, hmin, hprev1, hprev2, hmid1, hmid2, hafter1, hafter2⟩ :=
      hwalk_rel T hfin
    have hchk := List.all_eq_true.mp hall_rep _ hmem_filt
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not,
      decide_eq_true_eq] at hchk
    rcases hchk with hgt | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩
    · exact absurd (hmin.trans_le hT3) hgt
    · rw [hbm] at h1; rw [hmin] at h2
      rw [hprev2, hmid1, hafter2, transMinRankFin_eq_rowLens] at h3
      rw [hprev1, hmid1, hafter1, linkingLeftFin_eq_rowLens] at h4
      rw [hprev2, hmid2, hafter2, linkingRightFin_eq_rowLens] at h5
      dsimp only [R] at h1 h2 h3 h4 h5
      refine ⟨h1, h3, h4, h5, ?_, h2⟩
      rw [h4, h5, linkingMinShift_def]; decide

end Papers.arxiv_2507_22981

