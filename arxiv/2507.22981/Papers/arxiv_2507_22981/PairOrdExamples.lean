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

public import Papers.arxiv_2507_22981.PairDimension
public import Papers.arxiv_2507_22981.PairOrdMultiplication

/-!
# Worked Examples for Pair-by-Ordinary Multiplication

This module implements verified executable walk enumerators (`pairOrdTableauxFin`,
`pairOrdRanksFin`) and proves all worked examples from Section 5.1 of *An $N$-independent
tensor decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan Keppeler, Malin
Sjodahl, and Bernanda Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.pairOrdColWordFin`, `pairOrdMinRankFin`, `pairOrdTableauxFin`,
  `pairOrdRanksFin`, `pairOrdMultiplicity_ofPartList`: verified executable enumerator for
  pair-by-ordinary semitableau chains.
* `Papers.arxiv_2507_22981.pairOrd_example_box`, `pairOrd_example_one_one`,
  `pairOrd_example_two_one`, `pairOrd_example_two_one_rank_three`: worked examples from
  Section 5.1 (eqs. 5.1–5.7).

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`), Section 5.1:
  - Eq. `\label{eq:pair times box}`: `pairOrd_example_box`.
  - Eqs. `\label{eq:pair_times_11}`–(5.4): `pairOrd_example_one_one`.
  - Eqs. `\label{eq:pair_diagram_mult_example}`–`\label{eq:pair_diagram_mult_example_2}`:
    `pairOrd_example_two_one`.
  - Eq. `\label{eq:pair_diagram_mult_example_N3}`: `pairOrd_example_two_one_rank_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

/-! ### Executable walk enumerator and worked examples -/

/-- Executable column reading word of a partition-list step chain. -/
def pairOrdColWordFin {K : ℕ} (st : Fin (K + 1) → List ℕ × List ℕ) : List ℕ :=
  let b0 := (st 0).1; let oK := (st (Fin.last K)).2; let W0 := b0.getD 0 0
  ((List.range W0).flatMap fun c ↦ (List.range b0.length).flatMap fun r ↦
    (List.finRange K).flatMap fun m : Fin K ↦
      if W0 - (st m.castSucc).1.getD r 0 ≤ c ∧ c < W0 - (st m.succ).1.getD r 0
      then [m.1 + 1] else []) ++
  ((List.range (oK.getD 0 0)).flatMap fun c' ↦ (List.range oK.length).reverse.flatMap fun i ↦
    (List.finRange K).flatMap fun m : Fin K ↦
      if (st m.castSucc).2.getD i 0 ≤ c' ∧ c' < (st m.succ).2.getD i 0
      then [m.1 + 1] else [])

/-- Executable minimum rank $N_{\min}$ of a partition-list step chain. -/
def pairOrdMinRankFin {K : ℕ} (st : Fin (K + 1) → List ℕ × List ℕ) : ℕ :=
  ((List.finRange K).map fun m ↦ (st m.castSucc).1.length + (st m.succ).2.length).foldr max
    ((st 0).1.length + (st 0).2.length)

private theorem foldr_max_map_eq_sup {α : Type*} [DecidableEq α] (f : α → ℕ) (b : ℕ)
    (l : List α) : (l.map f).foldr max b = l.toFinset.sup f ⊔ b := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih,
      sup_assoc]

private theorem getElem?_getD_rowLens (μ : YoungDiagram) (i : ℕ) :
    μ.rowLens[i]?.getD 0 = μ.rowLen i := by
  rw [← List.getD_eq_getElem?_getD, μ.getD_rowLens]

private def stepPairOrdList (ck : ℕ) (p : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  (partLists p.1.length (p.1.headD 0)).flatMap fun b' ↦
    ((partLists (p.2.sum + ck) (p.2.headD 0 + 1)).filter fun o' ↦
      o'.sum + p.1.sum == p.2.sum + b'.sum + ck &&
        isVertStripBool p.1 b' (p.1.sum - b'.sum) &&
        isVertStripBool o' p.2 (o'.sum - p.2.sum)).map (b', ·)

private theorem nodup_stepPairOrdList (ck : ℕ) (p : List ℕ × List ℕ) :
    (stepPairOrdList ck p).Nodup :=
  List.nodup_flatMap.mpr
    ⟨fun _ _ ↦ ((nodup_partLists _ _).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2,
     (nodup_partLists _ _).imp fun hne _ h1 h2 ↦ by
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
       exact hne (Prod.mk.inj heq).1.symm⟩

private def rawPairOrdFin (b0 o0 m0 : List ℕ) : ∀ k : ℕ, List (Fin (k + 1) → List ℕ × List ℕ)
  | 0 => [fun _ ↦ (b0, o0)]
  | k + 1 =>
    let ck := (m0.filter fun x ↦ decide (k < x)).length
    (rawPairOrdFin b0 o0 m0 k).flatMap fun st ↦
      (stepPairOrdList ck (st (Fin.last k))).map (Fin.snoc st)

private theorem nodup_rawPairOrdFin (b0 o0 m0 : List ℕ) :
    ∀ k : ℕ, (rawPairOrdFin b0 o0 m0 k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => List.nodup_flatMap.mpr
      ⟨fun _ _ ↦ (nodup_stepPairOrdList _ _).map fun _ _ h ↦ by
         simpa using congrFun h (Fin.last (k + 1)),
       (nodup_rawPairOrdFin b0 o0 m0 k).imp fun hne _ h1 h2 ↦ by
         obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
         exact hne (funext fun s ↦ by simpa using (congrFun heq s.castSucc).symm)⟩

/-- Executable enumerator of all valid `PairOrdTableau` partition-list chains. -/
def pairOrdTableauxFin (b0 o0 m0 : List ℕ) : List (Fin (m0.headD 0 + 1) → List ℕ × List ℕ) :=
  (rawPairOrdFin b0 o0 m0 (m0.headD 0)).filter fun st ↦
    decide (IsAdmissibleSeq (pairOrdColWordFin st))

/-- Minimum ranks $N_{\min}$ of valid `PairOrdTableau` chains ending at `(bQ, oQ)`. -/
def pairOrdRanksFin (b0 o0 m0 bQ oQ : List ℕ) : List ℕ :=
  (pairOrdTableauxFin b0 o0 m0).filterMap fun st ↦
    if st (Fin.last (m0.headD 0)) = (bQ, oQ) then some (pairOrdMinRankFin st) else none

private theorem mem_rawPairOrdFin_iff {b0 o0 m0 : List ℕ} (hb0 : IsPartList b0)
    (ho0 : IsPartList o0) :
    ∀ {k : ℕ} {st : Fin (k + 1) → List ℕ × List ℕ},
      st ∈ rawPairOrdFin b0 o0 m0 k ↔
        st 0 = (b0, o0) ∧ (∀ s, IsPartList (st s).1 ∧ IsPartList (st s).2) ∧
        ∀ m : Fin k, let p := st m.castSucc; let q := st m.succ
          q.2.sum + p.1.sum = p.2.sum + q.1.sum + (m0.filter fun x ↦ decide (m.1 < x)).length ∧
          isVertStripBool p.1 q.1 (p.1.sum - q.1.sum) = true ∧
          isVertStripBool q.2 p.2 (q.2.sum - p.2.sum) = true
  | 0, st => by
    simp only [rawPairOrdFin, List.mem_singleton, IsEmpty.forall_iff, and_true]
    refine ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ ↦ ⟨hb0, ho0⟩⟩, fun ⟨h0, _⟩ ↦ funext fun s ↦ ?_⟩
    rw [show s = 0 by ext; omega, h0]
  | k + 1, st => by
    simp only [rawPairOrdFin, List.mem_flatMap, List.mem_map]
    refine ⟨?_, fun ⟨h0, hpart, hstep⟩ ↦ ?_⟩
    · rintro ⟨st₀, hst₀, nxt, hnxt, rfl⟩
      obtain ⟨h0, hpart, hstep⟩ := (mem_rawPairOrdFin_iff hb0 ho0).mp hst₀
      simp only [stepPairOrdList, List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq] at hnxt
      rcases hnxt with ⟨b', hb', o', ⟨ho', ⟨hsum, hvb⟩, hvo⟩, rfl⟩
      refine ⟨by simpa using h0, Fin.lastCases ?_ (fun s ↦ by simpa using hpart s),
        Fin.lastCases ?_ fun m ↦ ?_⟩
      · simp only [Fin.snoc_last]
        exact ⟨(mem_partLists_iff.mp hb').1, (mem_partLists_iff.mp ho').1⟩
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
        exact ⟨hsum, hvb, hvo⟩
      · simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.val_castSucc]; exact hstep m
    · refine ⟨Fin.init st, (mem_rawPairOrdFin_iff hb0 ho0).mpr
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
      simp only [stepPairOrdList, List.mem_flatMap, List.mem_map, List.mem_filter,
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

private theorem cast_pairOrdFin {K₁ K₂ : ℕ} (h : K₁ = K₂) (st : Fin (K₁ + 1) → List ℕ × List ℕ)
    (b0 o0 m0 : List ℕ) :
    let st' := st ∘ Fin.cast (congrArg (· + 1) h.symm)
    (st' ∈ rawPairOrdFin b0 o0 m0 K₂ ↔ st ∈ rawPairOrdFin b0 o0 m0 K₁) ∧
      pairOrdColWordFin st' = pairOrdColWordFin st ∧
      pairOrdMinRankFin st' = pairOrdMinRankFin st ∧
      st' (Fin.last K₂) = st (Fin.last K₁) := by
  subst h; exact ⟨Iff.rfl, rfl, rfl, rfl⟩

private theorem length_filter_pairOrdRanksFin (b0 o0 m0 bQ oQ : List ℕ) (N : ℕ) :
    ((pairOrdTableauxFin b0 o0 m0).filter fun st ↦
      decide (pairOrdMinRankFin st ≤ N ∧ st (Fin.last (m0.headD 0)) = (bQ, oQ))).length =
    ((pairOrdRanksFin b0 o0 m0 bQ oQ).filter fun r ↦ decide (r ≤ N)).length := by
  rw [pairOrdRanksFin]
  simp_rw [Bool.decide_and]
  induction pairOrdTableauxFin b0 o0 m0 with
  | nil => rfl
  | cons st rest ih =>
    by_cases h1 : st (Fin.last (m0.headD 0)) = (bQ, oQ) <;>
      by_cases h2 : pairOrdMinRankFin st ≤ N <;>
      simp [h1, h2, ih]

/-- Computable evaluation of `pairOrdMultiplicity` on concrete partition lists for all `N : ℕ`. -/
theorem pairOrdMultiplicity_ofPartList {b0 o0 m0 bQ oQ : List ℕ}
    (hb0 : IsPartList b0) (ho0 : IsPartList o0) (hm0 : IsPartList m0)
    (hbQ : IsPartList bQ) (hoQ : IsPartList oQ) (N : ℕ) :
    pairOrdMultiplicity ⟨ofPartList b0, ofPartList o0⟩ (ofPartList m0)
      ⟨ofPartList bQ, ofPartList oQ⟩ N =
      ((pairOrdRanksFin b0 o0 m0 bQ oQ).filter fun r ↦ decide (r ≤ N)).length := by
  set P : YoungDiagramPair := ⟨ofPartList b0, ofPartList o0⟩
  set μ : YoungDiagram := ofPartList m0; set Q : YoungDiagramPair := ⟨ofPartList bQ, ofPartList oQ⟩
  set K := m0.headD 0
  have hK : μ.rowLen 0 = K := by rw [← headD_rowLens, rowLens_ofPartList hm0]
  have hμ_col : ∀ m : Fin (μ.rowLen 0),
      μ.colLen m = (m0.filter fun x ↦ decide (m.1 < x)).length := fun m ↦ by
    rw [colLen_eq_length_filter_rowLens, rowLens_ofPartList hm0]
  let L := (pairOrdTableauxFin b0 o0 m0).filter fun st ↦
    decide (pairOrdMinRankFin st ≤ N ∧ st (Fin.last K) = (bQ, oQ))
  rw [← length_filter_pairOrdRanksFin]
  have hnodup : L.Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ (nodup_rawPairOrdFin b0 o0 m0 K))
  have hcard_L : Nat.card {st // st ∈ L} = L.length := by
    have hbij : Function.Bijective
        (fun i : Fin L.length ↦ (⟨L[i.1], List.getElem_mem i.2⟩ : {st // st ∈ L})) :=
      ⟨fun _ _ hij ↦ Fin.ext (hnodup.getElem_inj_iff.mp (congrArg Subtype.val hij)),
       fun ⟨_, hst⟩ ↦ let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hst; ⟨⟨i, hi⟩, Subtype.ext heq⟩⟩
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm.trans (Nat.card_fin L.length)
  rw [pairOrdMultiplicity_def, ← hcard_L]
  let stOf : (Fin (μ.rowLen 0 + 1) → YoungDiagramPair) → Fin (K + 1) → List ℕ × List ℕ :=
    fun steps ↦ (fun s ↦ ((steps s).barred.rowLens, (steps s).ordinary.rowLens)) ∘
      Fin.cast (congrArg (· + 1) hK.symm)
  let fwd : {T : PairOrdTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} → {st // st ∈ L} :=
    fun ⟨T, hTN, hfin⟩ ↦ ⟨stOf T.steps, by
      let st₀ : Fin (μ.rowLen 0 + 1) → List ℕ × List ℕ :=
        fun s ↦ ((T.steps s).barred.rowLens, (T.steps s).ordinary.rowLens)
      obtain ⟨hraw, hword, hmin, hlast⟩ := cast_pairOrdFin hK st₀ b0 o0 m0
      simp only [L, List.mem_filter, pairOrdTableauxFin, decide_eq_true_eq]
      dsimp only [stOf]; rw [hraw, hword, hmin, hlast]
      have hw0 : pairOrdColWordFin st₀ =
          pairOrdColWord (fun m : Fin (μ.rowLen 0) ↦ (m : ℕ) + 1) T.steps := by
        simp [pairOrdColWordFin, pairOrdColWord_def, st₀, getElem?_getD_rowLens]
      have hm0_eq : pairOrdMinRankFin st₀ = T.minRank := by
        rw [pairOrdMinRankFin, foldr_max_map_eq_sup, List.toFinset_finRange]
        simp [PairOrdTableau.minRank_def, st₀, T.steps_zero, YoungDiagramPair.minRank_def]
      have hl0 : st₀ (Fin.last (μ.rowLen 0)) = (bQ, oQ) := by
        rw [PairOrdTableau.finalPair_def] at hfin
        change ((T.steps (Fin.last (μ.rowLen 0))).barred.rowLens,
          (T.steps (Fin.last (μ.rowLen 0))).ordinary.rowLens) = (bQ, oQ)
        rw [hfin]; exact Prod.ext (rowLens_ofPartList hbQ) (rowLens_ofPartList hoQ)
      refine ⟨⟨(mem_rawPairOrdFin_iff hb0 ho0).mpr ⟨?_, fun s ↦ ⟨isPartList_rowLens _,
        isPartList_rowLens _⟩, fun m ↦ ?_⟩, hw0 ▸ T.admissible⟩, hm0_eq ▸ hTN, hl0⟩
      · simp [st₀, T.steps_zero, P, rowLens_ofPartList hb0, rowLens_ofPartList ho0]
      · simp only [st₀, sum_rowLens, ← hμ_col m]
        have hcs := T.card_step m
        have hb_le : (T.steps m.succ).barred.card ≤ (T.steps m.castSucc).barred.card :=
          Finset.card_le_card (T.barred_strip m).le
        have ho_le : (T.steps m.castSucc).ordinary.card ≤ (T.steps m.succ).ordinary.card :=
          Finset.card_le_card (T.ordinary_strip m).le
        exact ⟨hcs, isVertStripBool_eq_true_iff.mpr ⟨T.barred_strip m, by omega⟩,
          isVertStripBool_eq_true_iff.mpr ⟨T.ordinary_strip m, by omega⟩⟩⟩
  refine Nat.card_congr (Equiv.ofBijective fwd ⟨fun ⟨T₁, _, _⟩ ⟨T₂, _, _⟩ heq ↦ ?_, ?_⟩)
  · refine Subtype.ext (PairOrdTableau.ext (funext fun s ↦ ?_))
    have hs := congrFun (congrArg Subtype.val heq) (Fin.cast (congrArg (· + 1) hK) s)
    simp only [fwd, stOf, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at hs
    ext1
    · rw [← ofPartList_rowLens (T₁.steps s).barred, (Prod.mk.inj hs).1, ofPartList_rowLens]
    · rw [← ofPartList_rowLens (T₁.steps s).ordinary, (Prod.mk.inj hs).2, ofPartList_rowLens]
  · rintro ⟨st, hst⟩
    let st₀ : Fin (μ.rowLen 0 + 1) → List ℕ × List ℕ := st ∘ Fin.cast (congrArg (· + 1) hK)
    have hst_eq : st = st₀ ∘ Fin.cast (congrArg (· + 1) hK.symm) := funext fun s ↦ by simp [st₀]
    obtain ⟨hraw, hword, hmin, hlast⟩ := cast_pairOrdFin hK st₀ b0 o0 m0
    simp only [L, List.mem_filter, pairOrdTableauxFin, decide_eq_true_eq] at hst
    rw [hst_eq, hraw, hword, hmin, hlast] at hst
    obtain ⟨⟨hmem, hadm⟩, hminN, hlastQ⟩ := hst
    obtain ⟨h0, hpart, hstep⟩ := (mem_rawPairOrdFin_iff hb0 ho0).mp hmem
    let steps : Fin (μ.rowLen 0 + 1) → YoungDiagramPair := fun s ↦
      ⟨ofPartList (st₀ s).1, ofPartList (st₀ s).2⟩
    have hst₀_eq : (fun s ↦ ((steps s).barred.rowLens, (steps s).ordinary.rowLens)) = st₀ :=
      funext fun s ↦ Prod.ext (rowLens_ofPartList (hpart s).1) (rowLens_ofPartList (hpart s).2)
    have h0P : steps 0 = P := by simp [steps, h0, P]
    let T : PairOrdTableau P μ :=
      { steps := steps
        steps_zero := h0P
        barred_strip := fun m ↦ by
          have hvb := (hstep m).2.1
          rw [← rowLens_ofPartList (hpart m.castSucc).1, ← rowLens_ofPartList (hpart m.succ).1]
            at hvb
          exact (isVertStripBool_eq_true_iff.mp hvb).1
        ordinary_strip := fun m ↦ by
          have hvo := (hstep m).2.2
          rw [← rowLens_ofPartList (hpart m.succ).2, ← rowLens_ofPartList (hpart m.castSucc).2]
            at hvo
          exact (isVertStripBool_eq_true_iff.mp hvo).1
        card_step := fun m ↦ by
          have hsum := (hstep m).1
          dsimp only [steps]; rw [hμ_col m, ← sum_rowLens, ← sum_rowLens, ← sum_rowLens,
            ← sum_rowLens, rowLens_ofPartList (hpart m.succ).2,
            rowLens_ofPartList (hpart m.castSucc).1, rowLens_ofPartList (hpart m.castSucc).2,
            rowLens_ofPartList (hpart m.succ).1]; exact hsum
        admissible := by
          have hw0 : pairOrdColWord (fun m : Fin (μ.rowLen 0) ↦ (m : ℕ) + 1) steps =
              pairOrdColWordFin st₀ := by
            rw [← hst₀_eq]; simp [pairOrdColWordFin, pairOrdColWord_def, getElem?_getD_rowLens]
          rwa [hw0] }
    have hm0_eq : T.minRank = pairOrdMinRankFin st₀ := by
      rw [← hst₀_eq, pairOrdMinRankFin, foldr_max_map_eq_sup, List.toFinset_finRange]
      dsimp only [T]
      simp [PairOrdTableau.minRank_def, h0P, YoungDiagramPair.minRank_def]
    have hfin : T.finalPair = Q := by
      rw [PairOrdTableau.finalPair_def]; change steps (Fin.last (μ.rowLen 0)) = Q
      dsimp only [steps]; rw [hlastQ]
    refine ⟨⟨T, hm0_eq ▸ hminN, hfin⟩, Subtype.ext ?_⟩
    dsimp only [fwd, stOf]; rw [hst₀_eq, ← hst_eq]

theorem fixedPairDiagram_ofPartList_eq {N width : ℕ} {b o w : List ℕ}
    (hb : IsPartList b) (ho : IsPartList o) (hw : IsPartList w)
    (h : (((List.range N).all fun i ↦
      decide (width - b.getD (N - 1 - i) 0 + o.getD i 0 = w.getD i 0)) &&
      decide (w.length ≤ N)) = true) :
    fixedPairDiagram N width ⟨ofPartList b, ofPartList o⟩ = ofPartList w := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  apply YoungDiagram.rowLen_injective; ext i
  by_cases hi : i < N
  · rw [rowLen_fixedPairDiagram_of_lt _ hi, rowLen_ofPartList hb, rowLen_ofPartList ho,
      rowLen_ofPartList hw]; exact h.1 i hi
  · rw [rowLen_fixedPairDiagram_of_le _ (not_lt.mp hi), rowLen_ofPartList hw,
      List.getD_eq_default _ _ (h.2.trans (not_lt.mp hi))]

theorem toYoungDiagram_ofPartList_eq {N : ℕ} {b o w : List ℕ}
    (hb : IsPartList b) (ho : IsPartList o) (hw : IsPartList w)
    (h : (((List.range N).all fun i ↦
      decide (b.headD 0 - b.getD (N - 1 - i) 0 + o.getD i 0 = w.getD i 0)) &&
      decide (w.length ≤ N)) = true) :
    (⟨ofPartList b, ofPartList o⟩ : YoungDiagramPair).toYoungDiagram N = ofPartList w := by
  rw [← fixedPairDiagram_eq_toYoungDiagram, ← headD_rowLens, rowLens_ofPartList hb]
  exact fixedPairDiagram_ofPartList_eq hb ho hw h

theorem minRank_ofPartList {b o : List ℕ} (hb : IsPartList b) (ho : IsPartList o) :
    (⟨ofPartList b, ofPartList o⟩ : YoungDiagramPair).minRank = b.length + o.length := by
  rw [YoungDiagramPair.minRank_def, ← YoungDiagram.length_rowLens, ← YoungDiagram.length_rowLens,
    rowLens_ofPartList hb, rowLens_ofPartList ho]

private theorem weylDimension_three_ofPartList {w : List ℕ} (hw : IsPartList w) :
    (weylDimension (weightOfShape 3 (ofPartList w)) : ℚ) =
      ((w.getD 0 0 : ℚ) - w.getD 1 0 + 1) * ((w.getD 0 0 : ℚ) - w.getD 2 0 + 2) *
        ((w.getD 1 0 : ℚ) - w.getD 2 0 + 1) / 2 := by
  rw [weylDimension_eq_prod_prod_div, Fin.prod_univ_three]
  have h0 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Ioi (2 : Fin 3) = ∅ := by decide
  rw [h0, h1, h2]; simp [weightOfShape_apply, rowLen_ofPartList hw]; ring

/-- Worked example $(\overline{(2, 1)}, (1, 1)) \otimes (1)$: four resulting pairs with exact
general-$N$ multiplicities (`1_4, 1_5, 1_4, 1_4`), intrinsic vs. within-product $N_{\min}$ gap
(`3 < 4`) on $(\overline{(2)}, (1, 1))$, and fixed-$N = 5$ diagram specializations. -/
theorem pairOrd_example_box :
    let P : YoungDiagramPair := ⟨ofPartList [2, 1], ofPartList [1, 1]⟩
    let μ := ofPartList [1]
    P.minRank = 4 ∧ (pairOrdTableauxFin [2, 1] [1, 1] [1]).length = 4 ∧
      (⟨ofPartList [2], ofPartList [1, 1]⟩ : YoungDiagramPair).minRank = 3 ∧
      (∀ N, pairOrdMultiplicity P μ ⟨ofPartList [2, 1], ofPartList [2, 1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨ofPartList [2, 1], ofPartList [1, 1, 1]⟩ N =
        if 5 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨ofPartList [2], ofPartList [1, 1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨ofPartList [1, 1], ofPartList [1, 1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (⟨ofPartList [2, 1], ofPartList [2, 1]⟩ : YoungDiagramPair).toYoungDiagram 5 =
        ofPartList [4, 3, 2, 1] ∧
      (⟨ofPartList [2, 1], ofPartList [1, 1, 1]⟩ : YoungDiagramPair).toYoungDiagram 5 =
        ofPartList [3, 3, 3, 1] ∧
      (⟨ofPartList [2], ofPartList [1, 1]⟩ : YoungDiagramPair).toYoungDiagram 5 =
        ofPartList [3, 3, 2, 2] ∧
      fixedPairDiagram 5 2 ⟨ofPartList [1, 1], ofPartList [1, 1]⟩ = ofPartList [3, 3, 2, 1, 1] ∧
      (⟨ofPartList [1, 1], ofPartList [1, 1]⟩ : YoungDiagramPair).toYoungDiagram 5 =
        ofPartList [2, 2, 1] := by
  dsimp only
  refine ⟨by rw [minRank_ofPartList (by decide) (by decide)]; decide, by decide,
    by rw [minRank_ofPartList (by decide) (by decide)]; decide, ?_, ?_, ?_, ?_,
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)⟩
  · intro N; rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [4])]
    by_cases h : 4 ≤ N <;> simp [h]
  · intro N; rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [5])]
    by_cases h : 5 ≤ N <;> simp [h]
  · intro N; rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [4])]
    by_cases h : 4 ≤ N <;> simp [h]
  · intro N; rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [4])]
    by_cases h : 4 ≤ N <;> simp [h]

/-- Worked example $(\overline{(1)}, (1)) \otimes (1, 1)$: multiplicities $1_3, 1_2, 1_4, 1_3$
for all $N$, intrinsic $N_{\min} = 2 < 3$ on $(\overline{\emptyset}, (1, 1))$, and $N = 2$
specialization leaving only $(2)$ (`eq:pair_times_11` and eq. 5.3). -/
theorem pairOrd_example_one_one :
    let P : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1]⟩
    let μ := ofPartList [1, 1]
    (pairOrdTableauxFin [1] [1] [1, 1]).length = 4 ∧
      (⟨ofPartList [], ofPartList [1, 1]⟩ : YoungDiagramPair).minRank = 2 ∧
      (∀ N, pairOrdMultiplicity P μ ⟨ofPartList [1], ofPartList [2, 1]⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨⊥, ofPartList [2]⟩ N = if 2 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨ofPartList [1], ofPartList [1, 1, 1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨⊥, ofPartList [1, 1]⟩ N = if 3 ≤ N then 1 else 0) ∧
      pairOrdMultiplicity P μ ⟨⊥, ofPartList [1, 1]⟩ 2 = 0 ∧
      P.minRank = 2 ∧
      P.toYoungDiagram 2 = ofPartList [2] ∧
      (∀ (hP2 : P.minRank ≤ 2) (V : Matrix.specialUnitaryGroup (Fin 2) ℂ),
        specialUnitaryWeylChar 2 (P.toDominantWeight 2 hP2) V *
          specialUnitaryWeylChar 2 (weightOfShape 2 μ) V =
        specialUnitaryWeylChar 2 (weightOfShape 2 (ofPartList [2])) V) := by
  dsimp only; have hbot : (⊥ : YoungDiagram) = ofPartList [] := ofPartList_nil.symm
  refine ⟨by decide, by rw [minRank_ofPartList (by decide) (by decide)]; decide,
    ?_, ?_, ?_, ?_, ?_, by rw [minRank_ofPartList (by decide) (by decide)]; decide,
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    fun _ V ↦ ?_⟩
  · intro N; rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [3])]
    by_cases h : 3 ≤ N <;> simp [h]
  · intro N; rw [hbot, pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [2])]
    by_cases h : 2 ≤ N <;> simp [h]
  · intro N; rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [4])]
    by_cases h : 4 ≤ N <;> simp [h]
  · intro N; rw [hbot, pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [3])]
    by_cases h : 3 ≤ N <;> simp [h]
  · rw [hbot, pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide)]; decide
  · have hto : (⟨ofPartList [1], ofPartList [1]⟩ : YoungDiagramPair).toYoungDiagram 2 =
        ofPartList [2] :=
      toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
    have hwμ : weightOfShape 2 (ofPartList [1, 1]) = (weightOfShape 2 ⊥).shift 1 := by
      ext i; fin_cases i <;>
        simp [weightOfShape_apply, rowLen_ofPartList (w := [1, 1]) (by decide)]
    have hbot1 : specialUnitaryWeylChar 2 (weightOfShape 2 ⊥) V = 1 :=
      (specialUnitaryWeylChar_eq_unitaryWeylChar 2 _ V).trans
        (unitaryWeylChar_eq_one_of_zero (funext fun i ↦ by simp [weightOfShape_apply]) _)
    rw [← YoungDiagramPair.specialUnitaryWeylChar_toYoungDiagram, hto, hwμ,
      specialUnitaryWeylChar_shift, hbot1, mul_one]

/-- Worked example $(\overline{(1)}, (1)) \otimes (2, 1)$: 7 valid semitableau pairs, exact
general-$N$ multiplicities including $1_2 + 1_3$ on $(\overline{\emptyset}, (2, 1))$, and
non-admissibility of `[2, 1, 1]` on the rejected dashed-`2` step chain. -/
theorem pairOrd_example_two_one :
    let P : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1]⟩
    let μ := ofPartList [2, 1]
    (pairOrdTableauxFin [1] [1] [2, 1]).length = 7 ∧
      pairOrdColWordFin ![( [1], [1] ), ( [1], [2, 1] ), ( [], [2, 1] )] = [2, 1, 1] ∧
      ¬ IsAdmissibleSeq ([2, 1, 1] : List ℕ) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨ofPartList [1], ofPartList [3, 1]⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨ofPartList [1], ofPartList [2, 2]⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨⊥, ofPartList [3]⟩ N = if 2 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨⊥, ofPartList [2, 1]⟩ N =
        (if 2 ≤ N then 1 else 0) + (if 3 ≤ N then 1 else 0)) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨ofPartList [1], ofPartList [2, 1, 1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (∀ N, pairOrdMultiplicity P μ ⟨⊥, ofPartList [1, 1, 1]⟩ N = if 3 ≤ N then 1 else 0) := by
  dsimp only; have hbot : (⊥ : YoungDiagram) = ofPartList [] := ofPartList_nil.symm
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro N
  · rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide) (by decide),
      (by decide : pairOrdRanksFin _ _ _ _ _ = [3])]; by_cases h : 3 ≤ N <;> simp [h]
  · rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide) (by decide),
      (by decide : pairOrdRanksFin _ _ _ _ _ = [3])]; by_cases h : 3 ≤ N <;> simp [h]
  · rw [hbot, pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [2])]; by_cases h : 2 ≤ N <;> simp [h]
  · rw [hbot, pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [3, 2])]
    by_cases h2 : 2 ≤ N <;> by_cases h3 : 3 ≤ N <;> simp [h2, h3]
  · rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide) (by decide),
      (by decide : pairOrdRanksFin _ _ _ _ _ = [4])]; by_cases h : 4 ≤ N <;> simp [h]
  · rw [hbot, pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairOrdRanksFin _ _ _ _ _ = [3])]; by_cases h : 3 ≤ N <;> simp [h]

/-- Rank-$N = 3$ specialization $8 \otimes 8 = 27 \oplus \overline{10} \oplus 10 \oplus 2 \cdot 8
\oplus 1$ of $(\overline{(1)}, (1)) \otimes (2, 1)$: fixed-$N$ shapes, pair dimensions, and
trivial $\mathrm{SU}(3)$ character of $(1, 1, 1)$. -/
theorem pairOrd_example_two_one_rank_three :
    let P : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1]⟩
    let μ := ofPartList [2, 1]
    P.toYoungDiagram 3 = μ ∧ P.pairDimension 3 = 8 ∧ weylDimension (weightOfShape 3 μ) = 8 ∧
      (⟨ofPartList [1], ofPartList [3, 1]⟩ : YoungDiagramPair).toYoungDiagram 3 =
        ofPartList [4, 2] ∧
      (⟨ofPartList [1], ofPartList [3, 1]⟩ : YoungDiagramPair).pairDimension 3 = 27 ∧
      (⟨ofPartList [1], ofPartList [2, 2]⟩ : YoungDiagramPair).toYoungDiagram 3 =
        ofPartList [3, 3] ∧
      (⟨ofPartList [1], ofPartList [2, 2]⟩ : YoungDiagramPair).pairDimension 3 = 10 ∧
      (⟨⊥, ofPartList [3]⟩ : YoungDiagramPair).pairDimension 3 = 10 ∧
      (⟨⊥, ofPartList [2, 1]⟩ : YoungDiagramPair).pairDimension 3 = 8 ∧
      pairOrdMultiplicity P μ ⟨⊥, ofPartList [2, 1]⟩ 3 = 2 ∧
      pairOrdMultiplicity P μ ⟨ofPartList [1], ofPartList [2, 1, 1]⟩ 3 = 0 ∧
      (⟨⊥, ofPartList [1, 1, 1]⟩ : YoungDiagramPair).pairDimension 3 = 1 ∧
      specialUnitaryWeylChar 3 (weightOfShape 3 (ofPartList [1, 1, 1])) =
        specialUnitaryWeylChar 3 (weightOfShape 3 ⊥) := by
  dsimp only; have hbot : (⊥ : YoungDiagram) = ofPartList [] := ofPartList_nil.symm
  have hdim : ∀ {b o w : List ℕ} (hb : IsPartList b) (ho : IsPartList o) (hw : IsPartList w)
      (hmin : b.length + o.length ≤ 3)
      (hto : (((List.range 3).all fun i ↦
        decide (b.headD 0 - b.getD (3 - 1 - i) 0 + o.getD i 0 = w.getD i 0)) &&
        decide (w.length ≤ 3)) = true),
      (⟨ofPartList b, ofPartList o⟩ : YoungDiagramPair).pairDimension 3 =
        ((w.getD 0 0 : ℚ) - w.getD 1 0 + 1) * ((w.getD 0 0 : ℚ) - w.getD 2 0 + 2) *
          ((w.getD 1 0 : ℚ) - w.getD 2 0 + 1) / 2 := fun hb ho hw hmin hto ↦ by
    change (⟨ofPartList _, ofPartList _⟩ : YoungDiagramPair).pairDimension (3 : ℕ) = _
    rw [YoungDiagramPair.pairDimension_eq_weylDimension_toYoungDiagram _
      ((minRank_ofPartList hb ho).trans_le hmin), toYoungDiagram_ofPartList_eq hb ho hw hto,
      weylDimension_three_ofPartList hw]
  refine ⟨toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide), ?_, ?_,
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide), ?_,
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide), ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdim (w := [2, 1]) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num
  · exact_mod_cast (by rw [weylDimension_three_ofPartList (by decide)]; norm_num :
      (weylDimension (weightOfShape 3 (ofPartList [2, 1])) : ℚ) = (8 : ℕ))
  · rw [hdim (w := [4, 2]) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num
  · rw [hdim (w := [3, 3]) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num
  · rw [hbot, hdim (w := [3]) (by decide) (by decide) (by decide) (by decide) (by decide)]; norm_num
  · rw [hbot, hdim (w := [2, 1]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [hbot, pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide)]; decide
  · rw [pairOrdMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [hbot, hdim (w := [1, 1, 1]) (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · have hw1 : weightOfShape 3 (ofPartList [1, 1, 1]) = (weightOfShape 3 ⊥).shift 1 := by
      ext i; fin_cases i <;> simp [weightOfShape_apply, rowLen_ofPartList (w := [1, 1, 1])
        (by decide)]
    rw [hw1, specialUnitaryWeylChar_shift]

end Papers.arxiv_2507_22981
