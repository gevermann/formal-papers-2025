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

public import Papers.arxiv_2507_22981.FixedPair
public import Papers.arxiv_2507_22981.ColStepChain
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.LittlewoodRichardson

/-!
# Multiplying a Young Diagram Pair by an Ordinary Young Diagram

This module formalizes Section 5.1 of *An $N$-independent
tensor decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan Keppeler, Malin
Sjodahl, and Bernanda Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.pairOrdColWord`, `PairOrdTableau`, `pairOrdMultiplicity`,
  `pairOrdActiveSupport`: semitableau pairs for multiplying a Young diagram pair $P$ by an
  ordinary Young diagram $\mu$, tracking minimum rank $N_{\min}$.
* `Papers.arxiv_2507_22981.pairOrdTableauFixedEquiv`,
  `pairOrdMultiplicity_eq_natCard_lrTableau`: exact bijection between semitableau pairs of rank
  $\le N$ and fixed-$N$ column-step chains.
* `Papers.arxiv_2507_22981.nonempty_equiv_tprod_rationalWeylRep_pairOrd`,
  `unitaryWeylChar_mul_ordinary_eq_sum_pairOrdMultiplicity`,
  `specialUnitaryWeylChar_mul_ordinary_eq_sum_pairOrdMultiplicity`: general-$N$ tensor product
  decomposition formulas for $\mathrm{GL}(N, \mathbb{C})$, $\mathrm{U}(N)$, and $\mathrm{SU}(N)$.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`), Section 5.1, Algorithm 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset MvPolynomial TauCeti

/-! ### Multiplying a Young diagram pair by an ordinary Young diagram -/

/-- Column reading word of a pair-by-ordinary step chain `steps`. -/
def pairOrdColWord {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (steps : Fin (K + 1) → YoungDiagramPair) : List L :=
  let W₀ := (steps 0).barred.rowLen 0
  ((List.range W₀).flatMap fun c ↦
    (List.range ((steps 0).barred.colLen 0)).flatMap fun r ↦
      (List.finRange K).flatMap fun m ↦
        if W₀ - (steps m.castSucc).barred.rowLen r ≤ c ∧
            c < W₀ - (steps m.succ).barred.rowLen r then [lbl m] else []) ++
  ((List.range ((steps (Fin.last K)).ordinary.rowLen 0)).flatMap fun c' ↦
    (List.range ((steps (Fin.last K)).ordinary.colLen 0)).reverse.flatMap fun i ↦
      (List.finRange K).flatMap fun m ↦
        if (steps m.castSucc).ordinary.rowLen i ≤ c' ∧
            c' < (steps m.succ).ordinary.rowLen i then [lbl m] else [])

theorem pairOrdColWord_def {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (steps : Fin (K + 1) → YoungDiagramPair) :
    pairOrdColWord lbl steps =
      let W₀ := (steps 0).barred.rowLen 0
      ((List.range W₀).flatMap fun c ↦
        (List.range ((steps 0).barred.colLen 0)).flatMap fun r ↦
          (List.finRange K).flatMap fun m ↦
            if W₀ - (steps m.castSucc).barred.rowLen r ≤ c ∧
                c < W₀ - (steps m.succ).barred.rowLen r then [lbl m] else []) ++
      ((List.range ((steps (Fin.last K)).ordinary.rowLen 0)).flatMap fun c' ↦
        (List.range ((steps (Fin.last K)).ordinary.colLen 0)).reverse.flatMap fun i ↦
          (List.finRange K).flatMap fun m ↦
            if (steps m.castSucc).ordinary.rowLen i ≤ c' ∧
                c' < (steps m.succ).ordinary.rowLen i then [lbl m] else []) := by rfl

/-- For any rank `N` bounding all step row heights, the fixed-`N` column reading word of
`fixedPairDiagram N ((steps 0).barred.rowLen 0) (steps s)` equals `pairOrdColWord lbl steps`. -/
theorem colStepWord_fixedPairDiagram_eq_pairOrdColWord {K : ℕ} {L : Type*}
    (lbl : Fin K → L) (steps : Fin (K + 1) → YoungDiagramPair) {N : ℕ}
    (hbar : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₂).barred ≤ (steps s₁).barred)
    (hord : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₁).ordinary ≤ (steps s₂).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.castSucc).barred.colLen 0 + (steps m.succ).ordinary.colLen 0 ≤ N) :
    colStepWord lbl (fun s ↦ fixedPairDiagram N ((steps 0).barred.rowLen 0) (steps s)) =
      pairOrdColWord lbl steps := by
  set W₀ := (steps 0).barred.rowLen 0; set W₁ := (steps (Fin.last K)).ordinary.rowLen 0
  set d : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N W₀ (steps s)
  have hmono : Monotone d := fun s₁ s₂ hs ↦ YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    by_cases hi : i < N
    · simp only [d, rowLen_fixedPairDiagram_of_lt _ hi]
      have := YoungDiagram.rowLen_le_of_le (hbar hs) (N - 1 - i)
      have := YoungDiagram.rowLen_le_of_le (hord hs) i; omega
    · simp [d, not_lt.mp hi]
  have hW : (d (Fin.last K)).rowLen 0 ≤ W₀ + W₁ := by
    by_cases hN0 : 0 < N; · simp only [d, rowLen_fixedPairDiagram_of_lt _ hN0]; omega
    · simp [d, Nat.le_zero.mp (not_lt.mp hN0)]
  rw [colStepWord_eq_pad lbl d hmono hW (colLen_zero_fixedPairDiagram_le N W₀ _),
    List.range_add, List.flatMap_append, List.flatMap_map, pairOrdColWord]
  have h0_col : (steps 0).barred.colLen 0 ≤ N := by rw [YoungDiagramPair.minRank_def] at h0; omega
  have hlast_col : (steps (Fin.last K)).ordinary.colLen 0 ≤ N := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · change (steps 0).ordinary.colLen 0 ≤ N; rw [YoungDiagramPair.minRank_def] at h0; omega
    · have := hN ⟨K - 1, Nat.sub_lt hKpos Nat.one_pos⟩
      have hs : (⟨K - 1, Nat.sub_lt hKpos Nat.one_pos⟩ : Fin K).succ = Fin.last K := by
        ext; simp; omega
      rw [hs] at this; omega
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [Nat.eq_zero_of_le_zero h0_col, Nat.eq_zero_of_le_zero hlast_col, W₀, W₁]
  have hrev_map : (List.range N).reverse = (List.range N).map (fun r ↦ N - 1 - r) :=
    List.ext_getElem (by simp) fun r _ _ ↦ by simp
  congr 1
  · refine List.flatMap_congr fun c hc ↦ ?_
    have hcW : c < W₀ := List.mem_range.mp hc; rw [hrev_map, List.flatMap_map]
    refine (flatMap_range_eq_of_le _ h0_col fun r hr hrN ↦ List.flatMap_eq_nil_iff.mpr fun m _ ↦
      ite_eq_right_iff.mpr fun hcond ↦ ?_).trans (List.flatMap_congr fun r hr ↦
        List.flatMap_congr fun m _ ↦ if_congr ?_ rfl rfl)
    · have hlo := hcond.1; have hi : N - 1 - r < N := by omega
      rw [rowLen_fixedPairDiagram_of_lt _ hi, show N - 1 - (N - 1 - r) = r by omega] at hlo
      have hb0 := (steps 0).barred.rowLen_eq_zero_of_colLen_le hr
      have hble := YoungDiagram.rowLen_le_of_le (hbar (Fin.zero_le m.castSucc)) r; omega
    · have hrN : r < N := (List.mem_range.mp hr).trans_le h0_col
      have hi : N - 1 - r < N := by omega
      rw [rowLen_fixedPairDiagram_of_lt _ hi, rowLen_fixedPairDiagram_of_lt _ hi,
        show N - 1 - (N - 1 - r) = r by omega]
      constructor <;> intro ⟨hlo, hhi⟩ <;> {
        have hr_lt := YoungDiagram.lt_colLen_zero_of_mem
          (YoungDiagram.mem_iff_lt_rowLen.mpr
            (by omega : 0 < (steps m.castSucc).barred.rowLen r))
        have ho_le : (steps m.succ).ordinary.colLen 0 ≤ N - 1 - r := by have := hN m; omega
        have ho1 := (steps m.succ).ordinary.rowLen_eq_zero_of_colLen_le ho_le
        have ho0 := YoungDiagram.rowLen_le_of_le (hord m.castSucc_le_succ) (N - 1 - r); omega }
  · refine List.flatMap_congr fun c' _ ↦
      (flatMap_reverse_range_eq_of_le _ hlast_col fun i hi hiN ↦ List.flatMap_eq_nil_iff.mpr
        fun m _ ↦ ite_eq_right_iff.mpr fun hcond ↦ ?_).trans
        (List.flatMap_congr fun i hi ↦ List.flatMap_congr fun m _ ↦ if_congr ?_ rfl rfl)
    · have hhi := hcond.2; rw [rowLen_fixedPairDiagram_of_lt _ hiN] at hhi
      have hoK := (steps (Fin.last K)).ordinary.rowLen_eq_zero_of_colLen_le hi
      have := YoungDiagram.rowLen_le_of_le (hord (Fin.le_last m.succ)) i; omega
    · have hiN : i < N := (List.mem_range.mp (List.mem_reverse.mp hi)).trans_le hlast_col
      rw [rowLen_fixedPairDiagram_of_lt _ hiN, rowLen_fixedPairDiagram_of_lt _ hiN]
      constructor <;> intro ⟨hlo, hhi⟩ <;> {
        have hi_lt := YoungDiagram.lt_colLen_zero_of_mem
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < (steps m.succ).ordinary.rowLen i))
        have hb_le : (steps m.castSucc).barred.colLen 0 ≤ N - 1 - i := by have := hN m; omega
        have hb0 := (steps m.castSucc).barred.rowLen_eq_zero_of_colLen_le hb_le
        have hb1 := YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) (N - 1 - i); omega }

/-- A **semitableau pair** for multiplying a Young diagram pair `P` by an ordinary diagram `μ`
(Algorithm 3). -/
@[ext]
structure PairOrdTableau (P : YoungDiagramPair) (μ : YoungDiagram) where
  /-- Sequence of intermediate Young diagram pairs as columns of `μ` are added. -/
  steps : Fin (μ.rowLen 0 + 1) → YoungDiagramPair
  /-- Initial pair equals `P`. -/
  steps_zero : steps 0 = P
  /-- At step `m`, boxes are removed from `barred` as a vertical strip. -/
  barred_strip (m : Fin (μ.rowLen 0)) :
    (steps m.castSucc).barred.IsVerticalStrip (steps m.succ).barred
  /-- At step `m`, boxes are added to `ordinary` as a vertical strip. -/
  ordinary_strip (m : Fin (μ.rowLen 0)) :
    (steps m.succ).ordinary.IsVerticalStrip (steps m.castSucc).ordinary
  /-- Total boxes moved at step `m` equals `μ.colLen m`. -/
  card_step (m : Fin (μ.rowLen 0)) :
    (steps m.succ).ordinary.card + (steps m.castSucc).barred.card =
      (steps m.castSucc).ordinary.card + (steps m.succ).barred.card + μ.colLen m
  /-- The 1-indexed pair column reading word is admissible. -/
  admissible :
    IsAdmissibleSeq (pairOrdColWord (fun m : Fin (μ.rowLen 0) ↦ (m : ℕ) + 1) steps)

/-- Resulting Young diagram pair after removing all dashed boxes and labels. -/
def PairOrdTableau.finalPair {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) : YoungDiagramPair := T.steps (Fin.last (μ.rowLen 0))

theorem PairOrdTableau.finalPair_def {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) : T.finalPair = T.steps (Fin.last (μ.rowLen 0)) := by rfl

/-- Minimum rank $N_{\min}$ of a semitableau pair. -/
def PairOrdTableau.minRank {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) : ℕ :=
  (Finset.univ.sup fun m : Fin (μ.rowLen 0) ↦
    (T.steps m.castSucc).barred.colLen 0 + (T.steps m.succ).ordinary.colLen 0) ⊔ P.minRank

theorem PairOrdTableau.minRank_def {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) : T.minRank =
      (Finset.univ.sup fun m : Fin (μ.rowLen 0) ↦
        (T.steps m.castSucc).barred.colLen 0 + (T.steps m.succ).ordinary.colLen 0) ⊔ P.minRank := by
  rfl

theorem PairOrdTableau.init_minRank_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) : P.minRank ≤ T.minRank := le_sup_right

theorem PairOrdTableau.step_rows_le_minRank {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) (m : Fin (μ.rowLen 0)) :
    (T.steps m.castSucc).barred.colLen 0 + (T.steps m.succ).ordinary.colLen 0 ≤ T.minRank :=
  (Finset.le_sup (f := fun m : Fin (μ.rowLen 0) ↦
    (T.steps m.castSucc).barred.colLen 0 + (T.steps m.succ).ordinary.colLen 0)
    (Finset.mem_univ m)).trans le_sup_left

theorem PairOrdTableau.steps_minRank_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) (s : Fin (μ.rowLen 0 + 1)) : (T.steps s).minRank ≤ T.minRank := by
  refine Fin.cases (by rw [T.steps_zero]; exact le_sup_right) (fun m ↦ ?_) s
  rw [YoungDiagramPair.minRank_def]
  exact (Nat.add_le_add_right (YoungDiagram.colLen_le_of_le (T.barred_strip m).le 0) _).trans
    (T.step_rows_le_minRank m)

theorem PairOrdTableau.finalPair_minRank_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) : T.finalPair.minRank ≤ T.minRank := T.steps_minRank_le _

theorem PairOrdTableau.barred_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) {s₁ s₂ : Fin (μ.rowLen 0 + 1)} (hs : s₁ ≤ s₂) :
    (T.steps s₂).barred ≤ (T.steps s₁).barred := by
  have hanti : Antitone (fun s : Fin (μ.rowLen 0 + 1) ↦ (T.steps s).barred) :=
    Fin.antitone_iff_succ_le.mpr fun m ↦ (T.barred_strip m).le
  exact hanti hs

theorem PairOrdTableau.ordinary_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) {s₁ s₂ : Fin (μ.rowLen 0 + 1)} (hs : s₁ ≤ s₂) :
    (T.steps s₁).ordinary ≤ (T.steps s₂).ordinary := by
  have hmono : Monotone (fun s : Fin (μ.rowLen 0 + 1) ↦ (T.steps s).ordinary) :=
    Fin.monotone_iff_le_succ.mpr fun m ↦ (T.ordinary_strip m).le
  exact hmono hs

theorem PairOrdTableau.barred_le_init {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) (s : Fin (μ.rowLen 0 + 1)) : (T.steps s).barred ≤ P.barred :=
  (T.barred_le (Fin.zero_le s)).trans_eq (congrArg YoungDiagramPair.barred T.steps_zero)

theorem PairOrdTableau.ordinary_card_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) (s : Fin (μ.rowLen 0 + 1)) :
    (T.steps s).ordinary.card ≤ P.ordinary.card + μ.card := by
  have hsum : (T.steps s).ordinary.card + P.barred.card =
      P.ordinary.card + (T.steps s).barred.card + ∑ k ∈ Finset.range (s : ℕ), μ.colLen k := by
    induction s using Fin.induction with
    | zero => simp [T.steps_zero]
    | succ m ih =>
      rw [Fin.val_succ, Finset.sum_range_succ]; rw [Fin.val_castSucc] at ih
      have := T.card_step m; omega
  have hcol : ∑ k ∈ Finset.range (s : ℕ), μ.colLen k ≤ μ.card := by
    have hμ : μ.card = ∑ k ∈ Finset.range (μ.rowLen 0), μ.colLen k := by
      simpa [YoungDiagram.rowLen_transpose, YoungDiagram.card_transpose] using
        μ.transpose.card_eq_sum_range_rowLen (by rw [YoungDiagram.colLen_transpose])
    rw [hμ]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_of_lt_succ s.isLt))
  have hb_card : (T.steps s).barred.card ≤ P.barred.card :=
    Finset.card_le_card (T.barred_le_init s)
  omega

/-- Finite candidate superset of all Young diagram pairs occurring in `P ⊗ μ`. -/
def pairOrdCandidates (P : YoungDiagramPair) (μ : YoungDiagram) : Finset YoungDiagramPair :=
  let B := P.ordinary.card + μ.card
  (((partLists (P.barred.colLen 0) (P.barred.rowLen 0)).toFinset ×ˢ
    (partLists B B).toFinset)).image fun p ↦ ⟨ofPartList p.1, ofPartList p.2⟩

theorem PairOrdTableau.steps_mem_pairOrdCandidates {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) (s : Fin (μ.rowLen 0 + 1)) :
    T.steps s ∈ pairOrdCandidates P μ := by
  rw [pairOrdCandidates, Finset.mem_image]
  refine ⟨((T.steps s).barred.rowLens, (T.steps s).ordinary.rowLens), ?_, by simp⟩
  rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset,
    mem_partLists_iff, mem_partLists_iff]
  have hb := T.barred_le_init s
  have ho_lh := length_and_headD_le_sum (T.steps s).ordinary.pos_of_mem_rowLens
  rw [sum_rowLens] at ho_lh; have ho_c := T.ordinary_card_le s
  refine ⟨⟨isPartList_rowLens _, ?_, ?_⟩,
    ⟨isPartList_rowLens _, ho_lh.1.trans ho_c, ho_lh.2.trans ho_c⟩⟩
  · rw [YoungDiagram.length_rowLens]; exact YoungDiagram.colLen_le_of_le hb 0
  · rw [headD_rowLens]; exact YoungDiagram.rowLen_le_of_le hb 0

instance instFinitePairOrdTableau (P : YoungDiagramPair) (μ : YoungDiagram) :
    Finite (PairOrdTableau P μ) :=
  Finite.of_injective
    (fun T : PairOrdTableau P μ ↦ fun s : Fin (μ.rowLen 0 + 1) ↦
      (⟨T.steps s, T.steps_mem_pairOrdCandidates s⟩ : pairOrdCandidates P μ))
    fun _ _ heq ↦ PairOrdTableau.ext (funext fun s ↦ congrArg Subtype.val (congrFun heq s))

/-- Rank-$N$ multiplicity of a Young diagram pair `Q` in `P ⊗ μ`. -/
noncomputable def pairOrdMultiplicity (P : YoungDiagramPair) (μ : YoungDiagram)
    (Q : YoungDiagramPair) (N : ℕ) : ℕ :=
  Nat.card {T : PairOrdTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q}

theorem pairOrdMultiplicity_def (P : YoungDiagramPair) (μ : YoungDiagram)
    (Q : YoungDiagramPair) (N : ℕ) :
    pairOrdMultiplicity P μ Q N =
      Nat.card {T : PairOrdTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} := by rfl

/-- Active rank-$N$ support of `P ⊗ μ`. -/
noncomputable def pairOrdActiveSupport (P : YoungDiagramPair) (μ : YoungDiagram) (N : ℕ) :
    Finset YoungDiagramPair :=
  (pairOrdCandidates P μ).filter fun Q ↦ 0 < pairOrdMultiplicity P μ Q N

@[simp]
theorem mem_pairOrdActiveSupport {P Q : YoungDiagramPair} {μ : YoungDiagram} {N : ℕ} :
    Q ∈ pairOrdActiveSupport P μ N ↔ 0 < pairOrdMultiplicity P μ Q N := by
  rw [pairOrdActiveSupport, Finset.mem_filter]; refine ⟨And.right, fun hpos ↦ ⟨?_, hpos⟩⟩
  obtain ⟨T, _, rfl⟩ := (Nat.card_pos_iff.mp hpos).1; exact T.steps_mem_pairOrdCandidates _

theorem minRank_le_of_mem_pairOrdActiveSupport {P Q : YoungDiagramPair} {μ : YoungDiagram} {N : ℕ}
    (hQ : Q ∈ pairOrdActiveSupport P μ N) : Q.minRank ≤ N := by
  obtain ⟨T, hTN, rfl⟩ := (Nat.card_pos_iff.mp (mem_pairOrdActiveSupport.mp hQ)).1
  exact T.finalPair_minRank_le.trans hTN

/-- **Fixed-$N$ Bijection for Pair-by-Ordinary Multiplication**: for every `N ≥ P.minRank`,
semitableau pairs `T : PairOrdTableau P μ` with `T.minRank ≤ N` biject with `N`-row column-step
chains `ColStepChain (P.toYoungDiagram N) ν μ`. -/
def pairOrdTableauFixedEquiv {P : YoungDiagramPair} {μ : YoungDiagram} {N : ℕ}
    (hP : P.minRank ≤ N) :
    {T : PairOrdTableau P μ // T.minRank ≤ N} ≃
      Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N}, ColStepChain (P.toYoungDiagram N) ν.1 μ where
  toFun := fun ⟨T, hTN⟩ ↦
    let W₀ := P.barred.rowLen 0
    let d : Fin (μ.rowLen 0 + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N W₀ (T.steps s)
    have hW : ∀ s, (T.steps s).barred.rowLen 0 ≤ W₀ :=
      fun s ↦ YoungDiagram.rowLen_le_of_le (T.barred_le_init s) 0
    ⟨⟨d (Fin.last (μ.rowLen 0)), colLen_zero_fixedPairDiagram_le N W₀ _⟩,
      { steps := d
        steps_zero := by simp only [d, T.steps_zero, W₀, fixedPairDiagram_eq_toYoungDiagram]
        steps_last := rfl
        strip := fun m ↦ YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ by
          by_cases hi : i < N
          · simp only [d, rowLen_fixedPairDiagram_of_lt _ hi]
            have hrows := (T.step_rows_le_minRank m).trans hTN
            have := (T.barred_strip m).rowLen_le (N - 1 - i)
            have := (T.barred_strip m).rowLen_le_succ (N - 1 - i)
            have := (T.ordinary_strip m).rowLen_le i
            have := (T.ordinary_strip m).rowLen_le_succ i
            have := ((T.steps m.castSucc).barred.rowLen_anti 0 (N - 1 - i)
              (Nat.zero_le _)).trans (hW m.castSucc)
            by_cases hbi : (T.steps m.castSucc).barred.rowLen (N - 1 - i) = 0; · omega
            · have hr_lt := YoungDiagram.lt_colLen_zero_of_mem
                (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hbi))
              have ho_le : (T.steps m.succ).ordinary.colLen 0 ≤ i := by omega
              have ho1 := (T.steps m.succ).ordinary.rowLen_eq_zero_of_colLen_le ho_le
              omega
          · simp [d, not_lt.mp hi]
        card_step := fun m ↦ by
          have hc1 := card_fixedPairDiagram ((T.steps_minRank_le m.succ).trans hTN) (hW m.succ)
          have hc0 := card_fixedPairDiagram ((T.steps_minRank_le m.castSucc).trans hTN)
            (hW m.castSucc)
          have := T.card_step m; dsimp only [d]; omega
        admissible := by
          have hW0 : W₀ = (T.steps 0).barred.rowLen 0 := by rw [T.steps_zero]
          have h0_min : (T.steps 0).minRank ≤ N := by rw [T.steps_zero]; exact hP
          change IsAdmissibleSeq (colStepWord _ fun s ↦ fixedPairDiagram N W₀ (T.steps s))
          rw [hW0, colStepWord_fixedPairDiagram_eq_pairOrdColWord _ T.steps
            T.barred_le T.ordinary_le h0_min fun m ↦ (T.step_rows_le_minRank m).trans hTN]
          exact T.admissible }⟩
  invFun := fun ⟨⟨ν, hν⟩, C⟩ ↦
    let W₀ := P.barred.rowLen 0
    let steps : Fin (μ.rowLen 0 + 1) → YoungDiagramPair := fun s ↦ recoverPair N W₀ (C.steps s)
    have hmono : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
    have hcol : ∀ s, (C.steps s).colLen 0 ≤ N := fun s ↦
      (YoungDiagram.colLen_le_of_le (hmono (Fin.le_last s)) 0).trans
        ((congrArg (·.colLen 0) C.steps_last).trans_le hν)
    have hzero : steps 0 = P := by
      dsimp only [steps]
      rw [C.steps_zero, ← fixedPairDiagram_eq_toYoungDiagram,
        recoverPair_fixedPairDiagram hP le_rfl]
    have hrows : ∀ m : Fin (μ.rowLen 0),
        (steps m.castSucc).barred.colLen 0 + (steps m.succ).ordinary.colLen 0 ≤ N := fun m ↦ by
      by_contra hgt; set i₀ := (steps m.succ).ordinary.colLen 0 - 1
      have hb_le : (steps m.castSucc).barred.colLen 0 ≤ N := by
        have := minRank_recoverPair_le N W₀ (C.steps m.castSucc)
        rw [YoungDiagramPair.minRank_def] at this; dsimp only [steps]; omega
      have ho_le : (steps m.succ).ordinary.colLen 0 ≤ N := by
        have := minRank_recoverPair_le N W₀ (C.steps m.succ)
        rw [YoungDiagramPair.minRank_def] at this; dsimp only [steps]; omega
      have ho_pos := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : i₀ < (steps m.succ).ordinary.colLen 0))
      have hb_pos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
        (by omega : N - 1 - i₀ < (steps m.castSucc).barred.colLen 0))
      simp only [steps, rowLen_ordinary_recoverPair, rowLen_barred_recoverPair,
        show i₀ < N by omega, show N - 1 - i₀ < N by omega, ↓reduceIte,
        show N - 1 - (N - 1 - i₀) = i₀ by omega] at ho_pos hb_pos
      have := (C.strip m).rowLen_le_succ i₀; omega
    have hb_strip : ∀ m : Fin (μ.rowLen 0),
        (steps m.castSucc).barred.IsVerticalStrip (steps m.succ).barred := fun m ↦
      YoungDiagram.isVerticalStrip_iff.mpr fun r ↦ by
        simp only [steps, rowLen_barred_recoverPair]; split_ifs with hr
        · have := (C.strip m).rowLen_le (N - 1 - r)
          have := (C.strip m).rowLen_le_succ (N - 1 - r); omega
        · simp
    have ho_strip : ∀ m : Fin (μ.rowLen 0),
        (steps m.succ).ordinary.IsVerticalStrip (steps m.castSucc).ordinary := fun m ↦
      YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ by
        simp only [steps, rowLen_ordinary_recoverPair]; split_ifs with hi
        · have := (C.strip m).rowLen_le i; have := (C.strip m).rowLen_le_succ i; omega
        · simp
    have hb_anti : Antitone (fun s : Fin (μ.rowLen 0 + 1) ↦ (steps s).barred) :=
      Fin.antitone_iff_succ_le.mpr fun m ↦ (hb_strip m).le
    have ho_mono : Monotone (fun s : Fin (μ.rowLen 0 + 1) ↦ (steps s).ordinary) :=
      Fin.monotone_iff_le_succ.mpr fun m ↦ (ho_strip m).le
    ⟨{ steps := steps, steps_zero := hzero, barred_strip := hb_strip, ordinary_strip := ho_strip
       card_step := fun m ↦ by
         have hc1 := card_fixedPairDiagram (minRank_recoverPair_le N W₀ (C.steps m.succ))
           (rowLen_zero_barred_recoverPair_le N W₀ (C.steps m.succ))
         have hc0 := card_fixedPairDiagram (minRank_recoverPair_le N W₀ (C.steps m.castSucc))
           (rowLen_zero_barred_recoverPair_le N W₀ (C.steps m.castSucc))
         rw [fixedPairDiagram_recoverPair (hcol m.succ)] at hc1
         rw [fixedPairDiagram_recoverPair (hcol m.castSucc)] at hc0
         have := C.card_step m; dsimp only [steps]; omega
       admissible := by
         have hW0 : (steps 0).barred.rowLen 0 = W₀ := by rw [hzero]
         have h0_min : (steps 0).minRank ≤ N := by rw [hzero]; exact hP
         have hfix : (fun s ↦ fixedPairDiagram N ((steps 0).barred.rowLen 0) (steps s)) =
             C.steps := funext fun s ↦ hW0 ▸ fixedPairDiagram_recoverPair (hcol s)
         rw [← colStepWord_fixedPairDiagram_eq_pairOrdColWord _ steps
           (fun hs ↦ hb_anti hs) (fun hs ↦ ho_mono hs) h0_min hrows, hfix]
         exact C.admissible },
     sup_le (Finset.sup_le fun m _ ↦ hrows m) hP⟩
  left_inv := fun ⟨T, hTN⟩ ↦ Subtype.ext <| PairOrdTableau.ext <| funext fun s ↦
    recoverPair_fixedPairDiagram ((T.steps_minRank_le s).trans hTN)
      (YoungDiagram.rowLen_le_of_le (T.barred_le_init s) 0)
  right_inv := fun ⟨⟨ν, hν⟩, C⟩ ↦ by
    have hmono : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
    have hcol : ∀ s, (C.steps s).colLen 0 ≤ N := fun s ↦
      (YoungDiagram.colLen_le_of_le (hmono (Fin.le_last s)) 0).trans
        ((congrArg (·.colLen 0) C.steps_last).trans_le hν)
    dsimp only
    have hlast_eq : fixedPairDiagram N (P.barred.rowLen 0)
        (recoverPair N (P.barred.rowLen 0) (C.steps (Fin.last (μ.rowLen 0)))) = ν :=
      (fixedPairDiagram_recoverPair (hcol _)).trans C.steps_last
    refine Sigma.ext (Subtype.ext hlast_eq) ?_
    have hC_eq : ∀ {ν' : YoungDiagram} (hν' : ν' = ν)
        (C' : ColStepChain (P.toYoungDiagram N) ν' μ),
        C'.steps = C.steps → C' ≍ C := by
      rintro _ rfl C' hst; exact heq_of_eq (ColStepChain.ext hst)
    exact hC_eq hlast_eq _ (funext fun s ↦ fixedPairDiagram_recoverPair (hcol s))

/-- For `N ≥ max P.minRank Q.minRank`, `pairOrdMultiplicity P μ Q N` equals the
Littlewood–Richardson coefficient on `fixedPairDiagram N (P.barred.rowLen 0) Q`. -/
theorem pairOrdMultiplicity_eq_natCard_lrTableau {P Q : YoungDiagramPair} {μ : YoungDiagram}
    {N : ℕ} (hP : P.minRank ≤ N) (hQ : Q.minRank ≤ N) :
    pairOrdMultiplicity P μ Q N =
      if Q.barred.rowLen 0 ≤ P.barred.rowLen 0 then
        Nat.card (LRTableau (P.toYoungDiagram N) (fixedPairDiagram N (P.barred.rowLen 0) Q) μ)
      else 0 := by
  set W₀ := P.barred.rowLen 0
  by_cases hW : Q.barred.rowLen 0 ≤ W₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hW h, ← natCard_colStepChain, pairOrdMultiplicity]
    let toChain : {T : PairOrdTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} →
        ColStepChain (P.toYoungDiagram N) (fixedPairDiagram N W₀ Q) μ := fun ⟨T, hTN, hfin⟩ ↦
      let C := (pairOrdTableauFixedEquiv hP ⟨T, hTN⟩).2
      { steps := C.steps, steps_zero := C.steps_zero
        steps_last := congrArg (fixedPairDiagram N W₀) hfin
        strip := C.strip, card_step := C.card_step, admissible := C.admissible }
    refine Nat.card_congr (Equiv.ofBijective toChain
      ⟨fun ⟨T₁, h₁, _⟩ ⟨T₂, h₂, _⟩ heq ↦ ?_, fun C ↦ ?_⟩)
    · refine Subtype.ext (PairOrdTableau.ext (funext fun s ↦ ?_))
      have hs := congrFun (congrArg ColStepChain.steps heq) s
      change fixedPairDiagram N W₀ (T₁.steps s) = fixedPairDiagram N W₀ (T₂.steps s) at hs
      rw [← recoverPair_fixedPairDiagram ((T₁.steps_minRank_le s).trans h₁)
        (YoungDiagram.rowLen_le_of_le (T₁.barred_le_init s) 0), hs,
        recoverPair_fixedPairDiagram ((T₂.steps_minRank_le s).trans h₂)
          (YoungDiagram.rowLen_le_of_le (T₂.barred_le_init s) 0)]
    · let y := (pairOrdTableauFixedEquiv hP).symm
        ⟨⟨fixedPairDiagram N W₀ Q, colLen_zero_fixedPairDiagram_le N W₀ Q⟩, C⟩
      have hy_fin : y.1.finalPair = Q := by
        change recoverPair N W₀ (C.steps (Fin.last (μ.rowLen 0))) = Q
        rw [C.steps_last, recoverPair_fixedPairDiagram hQ hW]
      have hmono : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
      refine ⟨⟨y.1, y.2, hy_fin⟩, ColStepChain.ext (funext fun s ↦ ?_)⟩
      change fixedPairDiagram N W₀ (recoverPair N W₀ (C.steps s)) = C.steps s
      exact fixedPairDiagram_recoverPair ((YoungDiagram.colLen_le_of_le (hmono (Fin.le_last s))
        0).trans ((congrArg (·.colLen 0) C.steps_last).trans_le
          (colLen_zero_fixedPairDiagram_le N W₀ Q)))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW, pairOrdMultiplicity]
    have : IsEmpty {T : PairOrdTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} :=
      ⟨fun ⟨T, _, hfin⟩ ↦ hW (hfin ▸ YoungDiagram.rowLen_le_of_le (T.barred_le_init _) 0)⟩
    simp

/-! ### `GL(N)`, `U(N)`, and `SU(N)` decompositions for pair-by-ordinary multiplication -/

/-- Local `AddCommGroup` instance on Weyl submodules. -/
private noncomputable local instance instAddCommGroupWeylSubmodule (N : ℕ) (d : YoungDiagram) :
    AddCommGroup (weylModuleOfShape ℂ N d).toSubmodule := inferInstance

private theorem char_rationalWeylRep_pairOrd_diagGL {N : ℕ} {P : YoungDiagramPair}
    {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N) (t : Fin N → ℂˣ) :
    (rationalWeylRep ℂ N (P.toDominantWeight N hP)).character (diagGL t) *
      (rationalWeylRep ℂ N (weightOfShape N μ)).character (diagGL t) =
      ∑ Q ∈ (pairOrdActiveSupport P μ N).attach,
        (pairOrdMultiplicity P μ Q.1 N : ℂ) *
          (rationalWeylRep ℂ N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport Q.2))).character
            (diagGL t) := by
  classical
  set W₀ := P.barred.rowLen 0; set lam := P.toYoungDiagram N
  have hshiftP : (weightOfShape N lam).shift (-(W₀ : ℤ)) = P.toDominantWeight N hP := by
    ext i; simp only [lam, P.weightOfShape_toYoungDiagram hP, DominantWeight.shift_apply, W₀]; ring
  rw [← hshiftP,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N (P.colLen_zero_toYoungDiagram_le N)
      (-(W₀ : ℤ)) t,
    char_rationalWeylRep_weightOfShape_diagonal ℂ N hμ t,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, mul_assoc, ← map_mul,
    diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau,
    sum_nsmul_diagramSchurPoly_eq_sum_colLen_le, map_sum, Finset.mul_sum]
  set S := (Finset.univ : Finset {ν : (lam.card + μ.card).Partition //
    (YoungDiagram.ofPartition ν).colLen 0 ≤ N}).filter fun ν ↦
      0 < Nat.card (LRTableau lam (YoungDiagram.ofPartition ν.1) μ)
  have hdrop : (∑ ν : {ν : (lam.card + μ.card).Partition //
        (YoungDiagram.ofPartition ν).colLen 0 ≤ N},
      (((∏ i, t i) ^ (-(W₀ : ℤ)) : ℂˣ) : ℂ) *
        (MvPolynomial.eval fun i ↦ (t i : ℂ))
          (Nat.card (LRTableau lam (YoungDiagram.ofPartition ν.1) μ) •
            diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν.1))) =
      ∑ ν ∈ S, (((∏ i, t i) ^ (-(W₀ : ℤ)) : ℂˣ) : ℂ) *
        ((Nat.card (LRTableau lam (YoungDiagram.ofPartition ν.1) μ) : ℂ) *
          (MvPolynomial.eval fun i ↦ (t i : ℂ))
            (diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν.1))) := by
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_; rw [map_nsmul, nsmul_eq_mul]
    · intro ν _ hnot; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [Nat.eq_zero_of_not_pos hnot]
  have hQ_lr : ∀ Q : {Q // Q ∈ pairOrdActiveSupport P μ N},
      Q.1.barred.rowLen 0 ≤ W₀ ∧
        0 < Nat.card (LRTableau lam (fixedPairDiagram N W₀ Q.1) μ) ∧
        (fixedPairDiagram N W₀ Q.1).card = lam.card + μ.card := fun Q ↦ by
    have hQ := minRank_le_of_mem_pairOrdActiveSupport Q.2
    have hpos := mem_pairOrdActiveSupport.mp Q.2
    rw [pairOrdMultiplicity_eq_natCard_lrTableau hP hQ] at hpos
    split_ifs at hpos with hW
    · obtain ⟨L⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨hW, hpos, L.card_eq⟩
    · omega
  rw [hdrop]; symm
  refine Finset.sum_bij (fun Q _ ↦ ⟨(hQ_lr Q).2.2 ▸ shapePartition (fixedPairDiagram N W₀ Q.1), by
      rw [ofPartition_eq_rec, ofPartition_shapePartition]
      exact colLen_zero_fixedPairDiagram_le N W₀ Q.1⟩)
    (fun Q _ ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ofPartition_eq_rec,
        ofPartition_shapePartition]; exact (hQ_lr Q).2.1)
    (fun Q₁ _ Q₂ _ heq ↦ by
      apply Subtype.ext; have h1 := congrArg (fun x ↦ YoungDiagram.ofPartition x.1) heq
      simp only [ofPartition_eq_rec, ofPartition_shapePartition] at h1
      rw [← recoverPair_fixedPairDiagram (minRank_le_of_mem_pairOrdActiveSupport Q₁.2)
          (hQ_lr Q₁).1, h1,
        recoverPair_fixedPairDiagram (minRank_le_of_mem_pairOrdActiveSupport Q₂.2) (hQ_lr Q₂).1])
    (fun ν hν ↦ ?_) (fun Q _ ↦ ?_)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hν
    set d := YoungDiagram.ofPartition ν.1; set Q₀ := recoverPair N W₀ d
    have hfix : fixedPairDiagram N W₀ Q₀ = d := fixedPairDiagram_recoverPair ν.2
    have hmult : pairOrdMultiplicity P μ Q₀ N = Nat.card (LRTableau lam d μ) := by
      rw [pairOrdMultiplicity_eq_natCard_lrTableau (hP := hP) (minRank_recoverPair_le N W₀ d),
        ite_eq_left_iff.mpr fun h ↦ absurd (rowLen_zero_barred_recoverPair_le N W₀ d) h, hfix]
    refine ⟨⟨Q₀, mem_pairOrdActiveSupport.mpr (hmult ▸ hν)⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
    apply YoungDiagram.ofPartition_injective
    simp only [ofPartition_eq_rec, ofPartition_shapePartition, hfix, d]
  · simp only [ofPartition_eq_rec, ofPartition_shapePartition]
    have hQ := minRank_le_of_mem_pairOrdActiveSupport Q.2; have hW := (hQ_lr Q).1
    have hshiftQ : (weightOfShape N (fixedPairDiagram N W₀ Q.1)).shift (-(W₀ : ℤ)) =
        Q.1.toDominantWeight N hQ := by
      ext i; simp only [weightOfShape_fixedPairDiagram Q.1 hQ hW, DominantWeight.shift_apply]; ring
    rw [pairOrdMultiplicity_eq_natCard_lrTableau hP hQ, ite_eq_left_iff.mpr fun h ↦ absurd hW h,
      ← hshiftQ, char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N
        (colLen_zero_fixedPairDiagram_le N W₀ Q.1) (-(W₀ : ℤ)) t]; ring

/-- **$\mathrm{GL}(N, \mathbb{C})$ Decomposition for Pair-by-Ordinary Multiplication**. -/
theorem nonempty_equiv_tprod_rationalWeylRep_pairOrd {N : ℕ} {P : YoungDiagramPair}
    {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N) :
    Nonempty (Representation.Equiv
      ((rationalWeylRep ℂ N (P.toDominantWeight N hP)).tprod (weylRepOfShape ℂ N μ))
      (Representation.directSum fun x :
          Σ Q : {Q // Q ∈ pairOrdActiveSupport P μ N}, Fin (pairOrdMultiplicity P μ Q.1 N) ↦
        rationalWeylRep ℂ N
          (x.1.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport x.1.2)))) := by
  let a := (P.toDominantWeight N hP).detShiftShape
  let _ : AddCommGroup (TensorProduct ℂ (weylModuleOfShape ℂ N a).toSubmodule
      (weylModuleOfShape ℂ N μ).toSubmodule) :=
    TensorProduct.addCommGroup (R := ℂ) (M := (weylModuleOfShape ℂ N a).toSubmodule)
      (N := (weylModuleOfShape ℂ N μ).toSubmodule)
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    ((isRationalRep_rationalWeylRep N _).tprod (isPolynomialRep_weylRepOfShape N μ).isRationalRep)
    (IsRationalRep.directSum fun _ ↦ isRationalRep_rationalWeylRep N _) fun t ↦ ?_
  refine (congrFun (Representation.char_tensor (V := (weylModuleOfShape ℂ N a).toSubmodule)
    (W := (weylModuleOfShape ℂ N μ).toSubmodule) _ _) (diagGL t)).trans ?_
  rw [Pi.mul_apply, Representation.char_directSum, Fintype.sum_sigma,
    ← char_rationalWeylRep_weightOfShape_diagonal ℂ N hμ t,
    char_rationalWeylRep_pairOrd_diagGL hP hμ t, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  symm
  calc (∑ _ : Fin (pairOrdMultiplicity P μ Q.1 N),
        (rationalWeylRep ℂ N (Q.1.toDominantWeight N
          (minRank_le_of_mem_pairOrdActiveSupport Q.2))).character (diagGL t))
      = (Finset.univ : Finset (Fin (pairOrdMultiplicity P μ Q.1 N))).card •
          (rationalWeylRep ℂ N (Q.1.toDominantWeight N
            (minRank_le_of_mem_pairOrdActiveSupport Q.2))).character (diagGL t) := by
        rw [Finset.sum_const]
    _ = (pairOrdMultiplicity P μ Q.1 N : ℂ) *
          (rationalWeylRep ℂ N (Q.1.toDominantWeight N
            (minRank_le_of_mem_pairOrdActiveSupport Q.2))).character (diagGL t) := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **$\mathrm{U}(N)$ Character Decomposition for Pair-by-Ordinary Multiplication**. -/
theorem unitaryWeylChar_mul_ordinary_eq_sum_pairOrdMultiplicity {N : ℕ} {P : YoungDiagramPair}
    {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N (P.toDominantWeight N hP) U * unitaryWeylChar N (weightOfShape N μ) U =
      ∑ Q ∈ (pairOrdActiveSupport P μ N).attach,
        (pairOrdMultiplicity P μ Q.1 N : ℂ) *
          unitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport Q.2)) U := by
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom U
  have h1 := (isClassFunction_unitaryWeylChar N (P.toDominantWeight N hP)).apply_eq_of_isConj hz
  have h2 := (isClassFunction_unitaryWeylChar N (weightOfShape N μ)).apply_eq_of_isConj hz
  have hrhs : (∑ Q ∈ (pairOrdActiveSupport P μ N).attach,
        (pairOrdMultiplicity P μ Q.1 N : ℂ) *
          unitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport Q.2)) U) =
      ∑ Q ∈ (pairOrdActiveSupport P μ N).attach,
        (pairOrdMultiplicity P μ Q.1 N : ℂ) *
          unitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport Q.2))
            (unitaryTorusHom (Fin N) z) :=
    Finset.sum_congr rfl fun _ _ ↦
      congrArg (_ * ·) ((isClassFunction_unitaryWeylChar N _).apply_eq_of_isConj hz)
  rw [h1, h2, hrhs]; simp only [unitaryWeylChar_apply, toUnits_unitaryTorusHom]
  exact char_rationalWeylRep_pairOrd_diagGL hP hμ fun j ↦ Circle.toUnits (z j)

/-- **$\mathrm{SU}(N)$ Character Decomposition for Pair-by-Ordinary Multiplication**. -/
theorem specialUnitaryWeylChar_mul_ordinary_eq_sum_pairOrdMultiplicity {N : ℕ}
    {P : YoungDiagramPair} {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N)
    (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N (P.toDominantWeight N hP) V *
      specialUnitaryWeylChar N (weightOfShape N μ) V =
      ∑ Q ∈ (pairOrdActiveSupport P μ N).attach,
        (pairOrdMultiplicity P μ Q.1 N : ℂ) *
          specialUnitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport Q.2)) V := by
  simp only [specialUnitaryWeylChar_eq_unitaryWeylChar]
  exact unitaryWeylChar_mul_ordinary_eq_sum_pairOrdMultiplicity hP hμ _

end Papers.arxiv_2507_22981
