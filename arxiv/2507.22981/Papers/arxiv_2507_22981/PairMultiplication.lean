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

public import Papers.arxiv_2507_22981.AppendixD

/-!
# Multiplying Two Young Diagram Pairs (Algorithm 5)

This module formalizes Section 6 of *An $N$-independent
tensor decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan Keppeler, Malin
Sjodahl, and Bernanda Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.PairPairTableau`, `pairPairMultiplicity`, `pairPairActiveSupport`:
  semitableau pairs for multiplying two Young diagram pairs $P \otimes R$ (Algorithm 5) with the
  repaired Step-4 minimum rank `PairPairTableau.minRank`.
* `Papers.arxiv_2507_22981.pairPair_colStepWord_admissible_iff`: equivalence between
  admissibility of the fixed-$N$ spliced column reading word and the pair-by-barred,
  pair-by-ordinary, and linking-sequence admissibility conditions.
* `Papers.arxiv_2507_22981.pairPairTableauFixedEquiv` and
  `pairPairMultiplicity_eq_natCard_lrTableau`: exact fixed-$N$ bijection with `ColStepChain` and
  Littlewood–Richardson coefficients for all $N \ge \max(N_{\min}(P), N_{\min}(R), N_{\min}(Q))$.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Section 6, Algorithm 5.
  - Appendix D, Figure 1: general linking-sequence
    admissibility equivalence (bridging `Papers.arxiv_2507_22981.AppendixD`).

## Formalization Notes

See `README.md#formalization-notes`: Algorithm 5 Step 4 (`main.tex:1755`) is formalized via
the repaired minimum-rank threshold `max bar.minRank (max ord.minRank (transMinRank +
linkingMinShift))`.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

/-! ### Pair-by-pair semitableau chains (Algorithm 5) -/

private theorem colLen_zero_ordinary_le_minRank {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairOrdTableau P μ) : μ.colLen 0 ≤ T.minRank := by
  rcases Nat.eq_zero_or_pos (μ.rowLen 0) with hK0 | hKpos
  · rw [← YoungDiagram.rowLen_transpose,
      μ.transpose.rowLen_eq_zero_of_colLen_le (by rw [YoungDiagram.colLen_transpose]; exact hK0.le)]
    exact Nat.zero_le _
  · set m : Fin (μ.rowLen 0) := ⟨0, hKpos⟩
    have hcs := T.card_step m
    have hoc : (T.steps m.succ).ordinary.card - (T.steps m.castSucc).ordinary.card ≤
        (T.steps m.succ).ordinary.colLen 0 := by
      calc (T.steps m.succ).ordinary.card - (T.steps m.castSucc).ordinary.card
          = ∑ i ∈ Finset.range ((T.steps m.succ).ordinary.colLen 0),
              ((T.steps m.succ).ordinary.rowLen i - (T.steps m.castSucc).ordinary.rowLen i) := by
            rw [(T.steps m.succ).ordinary.card_eq_sum_range_rowLen le_rfl,
              (T.steps m.castSucc).ordinary.card_eq_sum_range_rowLen
                (YoungDiagram.colLen_le_of_le (T.ordinary_strip m).le 0),
              Finset.sum_tsub_distrib _ fun i _ ↦ (T.ordinary_strip m).rowLen_le i]
        _ ≤ ∑ _ ∈ Finset.range ((T.steps m.succ).ordinary.colLen 0), 1 :=
            Finset.sum_le_sum fun i _ ↦ by
              have := (T.ordinary_strip m).rowLen_le i
              have := (T.ordinary_strip m).rowLen_le_succ i; omega
        _ = (T.steps m.succ).ordinary.colLen 0 := by simp
    have hbc : (T.steps m.castSucc).barred.card - (T.steps m.succ).barred.card ≤
        (T.steps m.castSucc).barred.colLen 0 := by
      calc (T.steps m.castSucc).barred.card - (T.steps m.succ).barred.card
          = ∑ r ∈ Finset.range ((T.steps m.castSucc).barred.colLen 0),
              ((T.steps m.castSucc).barred.rowLen r - (T.steps m.succ).barred.rowLen r) := by
            rw [(T.steps m.castSucc).barred.card_eq_sum_range_rowLen le_rfl,
              (T.steps m.succ).barred.card_eq_sum_range_rowLen
                (YoungDiagram.colLen_le_of_le (T.barred_strip m).le 0),
              Finset.sum_tsub_distrib _ fun r _ ↦ (T.barred_strip m).rowLen_le r]
        _ ≤ ∑ _ ∈ Finset.range ((T.steps m.castSucc).barred.colLen 0), 1 :=
            Finset.sum_le_sum fun r _ ↦ by
              have := (T.barred_strip m).rowLen_le r
              have := (T.barred_strip m).rowLen_le_succ r; omega
        _ = (T.steps m.castSucc).barred.colLen 0 := by simp
    rw [show (m : ℕ) = 0 from rfl] at hcs
    have hle1 := Finset.card_le_card (T.ordinary_strip m).le
    have hle2 := Finset.card_le_card (T.barred_strip m).le
    exact (by omega : μ.colLen 0 ≤ _).trans (T.step_rows_le_minRank m)

/-- A **semitableau pair** for multiplying two Young diagram pairs `P ⊗ R` (Algorithm 5):
first adds the columns of $\overline{R.\mathrm{barred}}$ to $P$ via Algorithm 4 (`bar`), then adds
the columns of $R.\mathrm{ordinary}$ via Algorithm 3 (`ord`), subject to linking-sequence
admissibility to the left of the separating bar whenever both `R.barred` and `R.ordinary` are
nonempty. -/
@[ext]
structure PairPairTableau (P R : YoungDiagramPair) where
  /-- Barred-multiplication chain for $P \otimes \overline{R.\mathrm{barred}}$ (Step 1). -/
  bar : PairBarTableau P R.barred
  /-- Ordinary-multiplication chain starting at `bar.finalPair` for $R.\mathrm{ordinary}$
  (Steps 2 and 5). -/
  ord : PairOrdTableau bar.finalPair R.ordinary
  /-- Left-of-bar admissibility of the linking sequence across the barred-to-ordinary boundary
  (Steps 3–4). -/
  linking_admissible :
    ∀ (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0),
      Dominates 0 1 (linkingLeft
        (bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1, Nat.sub_lt hb Nat.one_pos⟩))
        bar.finalPair
        (ord.steps ⟨1, Nat.succ_lt_succ ho⟩))

/-- Resulting Young diagram pair after removing dashed boxes and labels (Step 6). -/
def PairPairTableau.finalPair {P R : YoungDiagramPair} (T : PairPairTableau P R) :
    YoungDiagramPair :=
  T.ord.finalPair

theorem PairPairTableau.finalPair_def {P R : YoungDiagramPair} (T : PairPairTableau P R) :
    T.finalPair = T.ord.finalPair := by rfl

/-- Repaired minimum rank $N_{\min}(T)$ of a pair-by-pair semitableau `T : PairPairTableau P R`:
takes the maximum of `T.bar.minRank`, `T.ord.minRank`, and (when both factors are nonempty) the
exact transition rank threshold `transMinRank P_prev P_mid P_after1 + linkingMinShift L R`
(repairing Step 4 of Algorithm 5; see `README.md#formalization-notes`). -/
def PairPairTableau.minRank {P R : YoungDiagramPair} (T : PairPairTableau P R) : ℕ :=
  if h : 0 < R.barred.rowLen 0 ∧ 0 < R.ordinary.rowLen 0 then
    let P_prev := T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1, Nat.sub_lt h.1 Nat.one_pos⟩)
    let P_mid := T.bar.finalPair
    let P_after1 := T.ord.steps ⟨1, Nat.succ_lt_succ h.2⟩
    max T.bar.minRank (max T.ord.minRank (transMinRank P_prev P_mid P_after1 +
      linkingMinShift (linkingLeft P_prev P_mid P_after1) (linkingRight P_prev P_mid P_after1)))
  else
    max T.bar.minRank T.ord.minRank

theorem PairPairTableau.minRank_def {P R : YoungDiagramPair} (T : PairPairTableau P R) :
    T.minRank =
      if h : 0 < R.barred.rowLen 0 ∧ 0 < R.ordinary.rowLen 0 then
        let P_prev := T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1, Nat.sub_lt h.1 Nat.one_pos⟩)
        let P_mid := T.bar.finalPair
        let P_after1 := T.ord.steps ⟨1, Nat.succ_lt_succ h.2⟩
        max T.bar.minRank (max T.ord.minRank (transMinRank P_prev P_mid P_after1 +
          linkingMinShift (linkingLeft P_prev P_mid P_after1) (linkingRight P_prev P_mid P_after1)))
      else
        max T.bar.minRank T.ord.minRank := by rfl

theorem PairPairTableau.bar_minRank_le {P R : YoungDiagramPair} (T : PairPairTableau P R) :
    T.bar.minRank ≤ T.minRank := by
  rw [PairPairTableau.minRank_def]; split_ifs <;> exact le_max_left _ _

theorem PairPairTableau.ord_minRank_le {P R : YoungDiagramPair} (T : PairPairTableau P R) :
    T.ord.minRank ≤ T.minRank := by
  rw [PairPairTableau.minRank_def]; split_ifs
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact le_max_right _ _

theorem PairPairTableau.init_minRank_le {P R : YoungDiagramPair} (T : PairPairTableau P R) :
    P.minRank ≤ T.minRank :=
  T.bar.init_minRank_le.trans T.bar_minRank_le

theorem PairPairTableau.finalPair_minRank_le {P R : YoungDiagramPair} (T : PairPairTableau P R) :
    T.finalPair.minRank ≤ T.minRank :=
  T.ord.finalPair_minRank_le.trans T.ord_minRank_le

theorem PairPairTableau.trans_le_minRank {P R : YoungDiagramPair} (T : PairPairTableau P R)
    (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0) :
    let P_prev := T.bar.steps (Fin.castSucc ⟨R.barred.rowLen 0 - 1, Nat.sub_lt hb Nat.one_pos⟩)
    let P_mid := T.bar.finalPair
    let P_after1 := T.ord.steps ⟨1, Nat.succ_lt_succ ho⟩
    transMinRank P_prev P_mid P_after1 +
      linkingMinShift (linkingLeft P_prev P_mid P_after1) (linkingRight P_prev P_mid P_after1) ≤
      T.minRank := by
  rw [PairPairTableau.minRank_def]
  split_ifs with h
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact absurd ⟨hb, ho⟩ h

theorem PairPairTableau.rhs_minRank_le {P R : YoungDiagramPair} (T : PairPairTableau P R) :
    R.minRank ≤ T.minRank := by
  rw [YoungDiagramPair.minRank_def]
  by_cases hb : 0 < R.barred.rowLen 0 <;> by_cases ho : 0 < R.ordinary.rowLen 0
  · set m_b : Fin (R.barred.rowLen 0) := ⟨R.barred.rowLen 0 - 1, Nat.sub_lt hb Nat.one_pos⟩
    set m_o : Fin (R.ordinary.rowLen 0) := ⟨0, ho⟩
    set P_prev := T.bar.steps m_b.castSucc
    set P_mid := T.bar.finalPair
    set P_after1 := T.ord.steps m_o.succ
    have hmid_eq : T.bar.steps m_b.succ = P_mid := by
      dsimp only [P_mid]
      rw [PairBarTableau.finalPair_def]
      refine congrArg T.bar.steps (Fin.ext ?_)
      change (m_b : ℕ) + 1 = R.barred.rowLen 0
      dsimp [m_b]; omega
    have ho0_eq : T.ord.steps m_o.castSucc = P_mid := by
      dsimp only [P_mid]; exact T.ord.steps_zero
    have h_trans := T.trans_le_minRank hb ho
    have h_shift_le : transMinRank P_prev P_mid P_after1 ≤ T.minRank :=
      (Nat.le_add_right _ _).trans h_trans
    have hdom : Dominates 0 1 (linkingSeq P_prev P_mid P_after1 T.minRank) :=
      (dominates_linkingSeq_iff h_shift_le).mpr ⟨T.linking_admissible hb ho, h_trans⟩
    have hb1 : P_mid.barred.IsVerticalStrip P_prev.barred := by
      rw [← hmid_eq]; exact T.bar.barred_strip m_b
    have ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary := by
      rw [← hmid_eq]; exact T.bar.ordinary_strip m_b
    have hb2 : P_mid.barred.IsVerticalStrip P_after1.barred := by
      rw [← ho0_eq]; exact T.ord.barred_strip m_o
    have ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary := by
      rw [← ho0_eq]; exact T.ord.ordinary_strip m_o
    have hbound := rowCount_bound_of_dominates_linkingSeq hb1 ho1 hb2 ho2 h_shift_le hdom
    have hcs_b := T.bar.card_step m_b
    rw [hmid_eq, show R.barred.rowLen 0 - 1 - (m_b : ℕ) = 0 from by dsimp [m_b]; omega] at hcs_b
    change P_mid.barred.card + P_prev.ordinary.card =
      P_prev.barred.card + P_mid.ordinary.card + R.barred.colLen 0 at hcs_b
    have hcs_o := T.ord.card_step m_o
    rw [ho0_eq, show (m_o : ℕ) = 0 from rfl] at hcs_o
    change P_after1.ordinary.card + P_mid.barred.card =
      P_mid.ordinary.card + P_after1.barred.card + R.ordinary.colLen 0 at hcs_o
    have hb1_le := Finset.card_le_card hb1.le
    have ho1_le := Finset.card_le_card ho1.le
    have hb2_le := Finset.card_le_card hb2.le
    have ho2_le := Finset.card_le_card ho2.le
    change _ ≤ T.minRank at hbound
    omega
  · have ho0 : R.ordinary.colLen 0 = 0 := by
      rw [← YoungDiagram.rowLen_transpose]
      exact R.ordinary.transpose.rowLen_eq_zero_of_colLen_le
        (by rw [YoungDiagram.colLen_transpose]; exact not_lt.mp ho)
    rw [ho0, add_zero]; exact T.bar.colLen_zero_le_minRank.trans T.bar_minRank_le
  · have hb0 : R.barred.colLen 0 = 0 := by
      rw [← YoungDiagram.rowLen_transpose]
      exact R.barred.transpose.rowLen_eq_zero_of_colLen_le
        (by rw [YoungDiagram.colLen_transpose]; exact not_lt.mp hb)
    rw [hb0, zero_add]; exact (colLen_zero_ordinary_le_minRank T.ord).trans T.ord_minRank_le
  · have ho0 : R.ordinary.colLen 0 = 0 := by
      rw [← YoungDiagram.rowLen_transpose]
      exact R.ordinary.transpose.rowLen_eq_zero_of_colLen_le
        (by rw [YoungDiagram.colLen_transpose]; exact not_lt.mp ho)
    have hb0 : R.barred.colLen 0 = 0 := by
      rw [← YoungDiagram.rowLen_transpose]
      exact R.barred.transpose.rowLen_eq_zero_of_colLen_le
        (by rw [YoungDiagram.colLen_transpose]; exact not_lt.mp hb)
    rw [hb0, ho0]; exact Nat.zero_le _

/-- Finite candidate superset of all Young diagram pairs occurring in `P ⊗ R`. -/
def pairPairCandidates (P R : YoungDiagramPair) : Finset YoungDiagramPair :=
  let Bb := P.barred.card + R.barred.card
  let Bo := P.ordinary.card + R.ordinary.card
  (((partLists Bb Bb).toFinset ×ˢ (partLists Bo Bo).toFinset)).image
    fun p ↦ ⟨ofPartList p.1, ofPartList p.2⟩

private theorem PairPairTableau.ord_steps_mem_pairPairCandidates {P R : YoungDiagramPair}
    (T : PairPairTableau P R) (s : Fin (R.ordinary.rowLen 0 + 1)) :
    T.ord.steps s ∈ pairPairCandidates P R := by
  rw [pairPairCandidates, Finset.mem_image]
  refine ⟨((T.ord.steps s).barred.rowLens, (T.ord.steps s).ordinary.rowLens), ?_, by simp⟩
  rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset,
    mem_partLists_iff, mem_partLists_iff]
  have hb_lh := length_and_headD_le_sum (T.ord.steps s).barred.pos_of_mem_rowLens
  have ho_lh := length_and_headD_le_sum (T.ord.steps s).ordinary.pos_of_mem_rowLens
  rw [sum_rowLens] at hb_lh ho_lh
  have hb_ord : (T.ord.steps s).barred.card ≤ T.bar.finalPair.barred.card :=
    Finset.card_le_card (T.ord.barred_le_init s)
  have hb_bar := T.bar.barred_card_le (Fin.last _)
  have ho_ord := T.ord.ordinary_card_le s
  have ho_bar : T.bar.finalPair.ordinary.card ≤ P.ordinary.card := by
    rw [PairBarTableau.finalPair_def]
    exact Finset.card_le_card (T.bar.ordinary_le_init (Fin.last _))
  rw [← PairBarTableau.finalPair_def] at hb_bar
  refine ⟨⟨isPartList_rowLens _, hb_lh.1.trans (by omega), hb_lh.2.trans (by omega)⟩,
    ⟨isPartList_rowLens _, ho_lh.1.trans (by omega), ho_lh.2.trans (by omega)⟩⟩

theorem PairPairTableau.finalPair_mem_pairPairCandidates {P R : YoungDiagramPair}
    (T : PairPairTableau P R) : T.finalPair ∈ pairPairCandidates P R := by
  rw [PairPairTableau.finalPair_def, PairOrdTableau.finalPair_def]
  exact T.ord_steps_mem_pairPairCandidates (Fin.last _)

instance instFinitePairPairTableau (P R : YoungDiagramPair) : Finite (PairPairTableau P R) :=
  Finite.of_injective
    (fun T : PairPairTableau P R ↦
      (T.bar, fun s : Fin (R.ordinary.rowLen 0 + 1) ↦
        (⟨T.ord.steps s, T.ord_steps_mem_pairPairCandidates s⟩ : pairPairCandidates P R)))
    fun T₁ T₂ h ↦ by
      rcases T₁ with ⟨b₁, o₁, l₁⟩
      rcases T₂ with ⟨b₂, o₂, l₂⟩
      obtain ⟨hbar, hord⟩ := Prod.ext_iff.mp h
      dsimp only at hbar hord
      subst hbar
      have ho : o₁ = o₂ :=
        PairOrdTableau.ext (funext fun s ↦ congrArg Subtype.val (congrFun hord s))
      subst ho
      rfl

/-- Rank-$N$ multiplicity of a Young diagram pair `Q` in `P ⊗ R` (Algorithm 5). -/
noncomputable def pairPairMultiplicity (P R Q : YoungDiagramPair) (N : ℕ) : ℕ :=
  Nat.card {T : PairPairTableau P R // T.minRank ≤ N ∧ T.finalPair = Q}

theorem pairPairMultiplicity_def (P R Q : YoungDiagramPair) (N : ℕ) :
    pairPairMultiplicity P R Q N =
      Nat.card {T : PairPairTableau P R // T.minRank ≤ N ∧ T.finalPair = Q} := by rfl

/-- Active rank-$N$ support of `P ⊗ R`. -/
noncomputable def pairPairActiveSupport (P R : YoungDiagramPair) (N : ℕ) :
    Finset YoungDiagramPair :=
  (pairPairCandidates P R).filter fun Q ↦ 0 < pairPairMultiplicity P R Q N

@[simp]
theorem mem_pairPairActiveSupport {P R Q : YoungDiagramPair} {N : ℕ} :
    Q ∈ pairPairActiveSupport P R N ↔ 0 < pairPairMultiplicity P R Q N := by
  rw [pairPairActiveSupport, Finset.mem_filter]; refine ⟨And.right, fun hpos ↦ ⟨?_, hpos⟩⟩
  obtain ⟨T, _, rfl⟩ := (Nat.card_pos_iff.mp hpos).1
  exact T.finalPair_mem_pairPairCandidates

theorem minRank_le_of_mem_pairPairActiveSupport {P R Q : YoungDiagramPair} {N : ℕ}
    (hQ : Q ∈ pairPairActiveSupport P R N) : Q.minRank ≤ N := by
  obtain ⟨T, hTN, rfl⟩ := (Nat.card_pos_iff.mp (mem_pairPairActiveSupport.mp hQ)).1
  exact T.finalPair_minRank_le.trans hTN

private def subtypeConjEquiv {α β γ : Type*} (e : α ≃ β) (f : α → γ) (g : β → γ)
    (hfg : ∀ a, g (e a) = f a) (Q : γ) : {a // f a = Q} ≃ {b // g b = Q} where
  toFun a := ⟨e a.1, (hfg a.1).trans a.2⟩
  invFun b := ⟨e.symm b.1,
    ((hfg (e.symm b.1)).symm.trans (congrArg g (e.apply_symm_apply b.1))).trans b.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)

private def trivialPairOrdTableau (Q : YoungDiagramPair) {μ : YoungDiagram}
    (h0 : μ.rowLen 0 = 0) : PairOrdTableau Q μ where
  steps := fun _ ↦ Q
  steps_zero := rfl
  barred_strip := fun m ↦ absurd m.isLt (by omega)
  ordinary_strip := fun m ↦ absurd m.isLt (by omega)
  card_step := fun m ↦ absurd m.isLt (by omega)
  admissible := by
    have hfr : List.finRange (μ.rowLen 0) = [] := by rw [h0]; rfl
    have hword : pairOrdColWord (fun m : Fin (μ.rowLen 0) ↦ (m : ℕ) + 1) (fun _ ↦ Q) = [] := by
      rw [pairOrdColWord_def, hfr]
      simp [List.flatMap_nil]
    rw [hword, isAdmissibleSeq_iff]
    intro _ _ _ h
    simp at h

private theorem subsingleton_pairOrdTableau_of_rowLen_zero (Q : YoungDiagramPair)
    {μ : YoungDiagram} (h0 : μ.rowLen 0 = 0) : Subsingleton (PairOrdTableau Q μ) :=
  ⟨fun T₁ T₂ ↦ PairOrdTableau.ext <| funext fun s ↦ by
    have hs : s = 0 := Fin.ext (by omega)
    rw [hs, T₁.steps_zero, T₂.steps_zero]⟩

private theorem minRank_pairOrdTableau_of_rowLen_zero {Q : YoungDiagramPair} {μ : YoungDiagram}
    (h0 : μ.rowLen 0 = 0) (T : PairOrdTableau Q μ) : T.minRank = Q.minRank := by
  rw [PairOrdTableau.minRank_def]
  have hem : (Finset.univ : Finset (Fin (μ.rowLen 0))) = ∅ := by
    ext m; exact absurd m.isLt (by omega)
  simp [hem]

private def trivialPairBarTableau (P : YoungDiagramPair) {μ : YoungDiagram}
    (h0 : μ.rowLen 0 = 0) : PairBarTableau P μ where
  steps := fun _ ↦ P
  steps_zero := rfl
  barred_strip := fun m ↦ absurd m.isLt (by omega)
  ordinary_strip := fun m ↦ absurd m.isLt (by omega)
  card_step := fun m ↦ absurd m.isLt (by omega)
  admissible := by
    have hfr : List.finRange (μ.rowLen 0) = [] := by rw [h0]; rfl
    have hword : pairBarColWord (fun m : Fin (μ.rowLen 0) ↦ μ.rowLen 0 - (m : ℕ))
        (fun _ ↦ P) = [] := by
      rw [pairBarColWord_def, hfr]
      simp [List.flatMap_nil]
    rw [hword, isAdmissibleSeq_iff]
    intro _ _ _ h
    simp at h

private theorem subsingleton_pairBarTableau_of_rowLen_zero (P : YoungDiagramPair)
    {μ : YoungDiagram} (h0 : μ.rowLen 0 = 0) : Subsingleton (PairBarTableau P μ) :=
  ⟨fun T₁ T₂ ↦ PairBarTableau.ext <| funext fun s ↦ by
    have hs : s = 0 := Fin.ext (by omega)
    rw [hs, T₁.steps_zero, T₂.steps_zero]⟩

private theorem minRank_pairBarTableau_of_rowLen_zero {P : YoungDiagramPair} {μ : YoungDiagram}
    (h0 : μ.rowLen 0 = 0) (T : PairBarTableau P μ) : T.minRank = P.minRank := by
  rw [PairBarTableau.minRank_def]
  have hem : (Finset.univ : Finset (Fin (μ.rowLen 0))) = ∅ := by
    ext m; exact absurd m.isLt (by omega)
  simp [hem]

private def reinitPairOrdTableau {P₁ P₂ : YoungDiagramPair} (h : P₁ = P₂) {μ : YoungDiagram}
    (T : PairOrdTableau P₁ μ) : PairOrdTableau P₂ μ where
  steps := T.steps
  steps_zero := T.steps_zero.trans h
  barred_strip := T.barred_strip
  ordinary_strip := T.ordinary_strip
  card_step := T.card_step
  admissible := T.admissible

private theorem minRank_reinitPairOrdTableau {P₁ P₂ : YoungDiagramPair} (h : P₁ = P₂)
    {μ : YoungDiagram} (T : PairOrdTableau P₁ μ) :
    (reinitPairOrdTableau h T).minRank = T.minRank := by
  subst h
  simp [PairOrdTableau.minRank_def, reinitPairOrdTableau]

private theorem pairPair_mk_eq_of_steps {P R : YoungDiagramPair}
    {b₁ b₂ : PairBarTableau P R.barred} (hb : b₁ = b₂)
    {o₁ : PairOrdTableau b₁.finalPair R.ordinary} {o₂ : PairOrdTableau b₂.finalPair R.ordinary}
    (ho : o₁.steps = o₂.steps) (l₁ l₂) :
    ({ bar := b₁, ord := o₁, linking_admissible := l₁ } : PairPairTableau P R) =
      { bar := b₂, ord := o₂, linking_admissible := l₂ } := by
  subst hb
  exact PairPairTableau.ext rfl (heq_of_eq (PairOrdTableau.ext ho))

private def pairPairEquivBarOfOrdinaryZero {P R : YoungDiagramPair}
    (h0 : R.ordinary.rowLen 0 = 0) (N : ℕ) :
    {T : PairPairTableau P R // T.minRank ≤ N} ≃
      {T : PairBarTableau P R.barred // T.minRank ≤ N} where
  toFun := fun ⟨T, hTN⟩ ↦ ⟨T.bar, T.bar_minRank_le.trans hTN⟩
  invFun := fun ⟨b, hbN⟩ ↦
    ⟨{ bar := b
       ord := trivialPairOrdTableau b.finalPair h0
       linking_admissible := fun _ ho ↦ absurd ho (by omega) },
     by
      rw [PairPairTableau.minRank_def]
      split_ifs with h
      · exact absurd h.2 (by omega)
      · rw [minRank_pairOrdTableau_of_rowLen_zero h0]
        exact max_le hbN (b.finalPair_minRank_le.trans hbN)⟩
  left_inv := fun ⟨T, _⟩ ↦ Subtype.ext <| by
    have : Subsingleton (PairOrdTableau T.bar.finalPair R.ordinary) :=
      subsingleton_pairOrdTableau_of_rowLen_zero T.bar.finalPair h0
    exact PairPairTableau.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  right_inv := fun ⟨_, _⟩ ↦ rfl

private theorem pairPairEquivBarOfOrdinaryZero_finalPair {P R : YoungDiagramPair}
    (h0 : R.ordinary.rowLen 0 = 0) (N : ℕ) (x : {T : PairPairTableau P R // T.minRank ≤ N}) :
    ((pairPairEquivBarOfOrdinaryZero h0 N x).1).finalPair = x.1.finalPair := by
  change x.1.bar.finalPair = x.1.finalPair
  rw [PairPairTableau.finalPair_def, PairOrdTableau.finalPair_def]
  have hlast : Fin.last (R.ordinary.rowLen 0) = 0 := Fin.ext (by simp [h0])
  rw [hlast, x.1.ord.steps_zero]

private def pairPairEquivOrdOfBarredZero {P R : YoungDiagramPair}
    (h0 : R.barred.rowLen 0 = 0) (N : ℕ) :
    {T : PairPairTableau P R // T.minRank ≤ N} ≃
      {T : PairOrdTableau P R.ordinary // T.minRank ≤ N} where
  toFun := fun ⟨T, hTN⟩ ↦
    have hfin : T.bar.finalPair = P := by
      rw [PairBarTableau.finalPair_def,
        show Fin.last (R.barred.rowLen 0) = 0 from Fin.ext (by simp [h0]), T.bar.steps_zero]
    ⟨reinitPairOrdTableau hfin T.ord,
      (minRank_reinitPairOrdTableau hfin T.ord).le.trans (T.ord_minRank_le.trans hTN)⟩
  invFun := fun ⟨o, hoN⟩ ↦
    let b := trivialPairBarTableau P h0
    have hfin : P = b.finalPair := by
      rw [PairBarTableau.finalPair_def,
        show Fin.last (R.barred.rowLen 0) = 0 from Fin.ext (by simp [h0]), b.steps_zero]
    ⟨{ bar := b
       ord := reinitPairOrdTableau hfin o
       linking_admissible := fun hb _ ↦ absurd hb (by omega) },
     by
      rw [PairPairTableau.minRank_def]
      split_ifs with h
      · exact absurd h.1 (by omega)
      · rw [minRank_pairBarTableau_of_rowLen_zero h0, minRank_reinitPairOrdTableau hfin o]
        exact max_le (o.init_minRank_le.trans hoN) hoN⟩
  left_inv := fun ⟨T, _⟩ ↦ Subtype.ext <| by
    rcases T with ⟨bT, oT, lT⟩
    have hsub : Subsingleton (PairBarTableau P R.barred) :=
      subsingleton_pairBarTableau_of_rowLen_zero P h0
    exact pairPair_mk_eq_of_steps (hsub.elim (trivialPairBarTableau P h0) bT) rfl _ lT
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (PairOrdTableau.ext rfl)

private theorem pairPairEquivOrdOfBarredZero_finalPair {P R : YoungDiagramPair}
    (h0 : R.barred.rowLen 0 = 0) (N : ℕ) (x : {T : PairPairTableau P R // T.minRank ≤ N}) :
    ((pairPairEquivOrdOfBarredZero h0 N x).1).finalPair = x.1.finalPair := by
  simp only [pairPairEquivOrdOfBarredZero, Equiv.coe_fn_mk,
    PairPairTableau.finalPair_def, PairOrdTableau.finalPair_def]
  rfl

private def subtypeAndEquiv {α : Type*} (p q : α → Prop) :
    {a // p a ∧ q a} ≃ {x : {a // p a} // q x.1} where
  toFun := fun ⟨a, hp, hq⟩ ↦ ⟨⟨a, hp⟩, hq⟩
  invFun := fun ⟨⟨a, hp⟩, hq⟩ ↦ ⟨a, hp, hq⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private theorem pairPairMultiplicity_congr_equiv {P R Q : YoungDiagramPair} {N : ℕ} {α : Type*}
    {minR : α → ℕ} {finP : α → YoungDiagramPair}
    (e : {T : PairPairTableau P R // T.minRank ≤ N} ≃ {a : α // minR a ≤ N})
    (hfin : ∀ x, finP (e x).1 = x.1.finalPair) :
    pairPairMultiplicity P R Q N = Nat.card {a : α // minR a ≤ N ∧ finP a = Q} := by
  rw [pairPairMultiplicity_def]
  exact Nat.card_congr <|
    ((subtypeAndEquiv (fun T : PairPairTableau P R ↦ T.minRank ≤ N)
      (fun T ↦ T.finalPair = Q)).trans (subtypeConjEquiv e (fun x ↦ x.1.finalPair)
        (fun x ↦ finP x.1) hfin Q)).trans
      (subtypeAndEquiv (fun a ↦ minR a ≤ N) (fun a ↦ finP a = Q)).symm

/-- Whenever `R.ordinary = ⊥`, `pairPairMultiplicity` specializes to `pairBarMultiplicity`. -/
theorem pairPairMultiplicity_bot_ordinary (P R Q : YoungDiagramPair) {N : ℕ}
    (hbot : R.ordinary = ⊥) :
    pairPairMultiplicity P R Q N = pairBarMultiplicity P R.barred Q N := by
  have h0 : R.ordinary.rowLen 0 = 0 := by rw [hbot]; simp
  rw [pairBarMultiplicity_def]
  exact pairPairMultiplicity_congr_equiv (pairPairEquivBarOfOrdinaryZero h0 N)
    (pairPairEquivBarOfOrdinaryZero_finalPair h0 N)

/-- Whenever `R.barred = ⊥`, `pairPairMultiplicity` specializes to `pairOrdMultiplicity`. -/
theorem pairPairMultiplicity_bot_barred (P R Q : YoungDiagramPair) {N : ℕ}
    (hbot : R.barred = ⊥) :
    pairPairMultiplicity P R Q N = pairOrdMultiplicity P R.ordinary Q N := by
  have h0 : R.barred.rowLen 0 = 0 := by rw [hbot]; simp
  rw [pairOrdMultiplicity_def]
  exact pairPairMultiplicity_congr_equiv (pairPairEquivOrdOfBarredZero h0 N)
    (pairPairEquivOrdOfBarredZero_finalPair h0 N)

/-! ### Spliced fixed-$N$ chain, admissibility equivalence, and bijection -/

private theorem isVerticalStrip_fixedPairDiagram_ordSteps
    {K N W : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hbar_strip : ∀ m : Fin K, (steps m.castSucc).barred.IsVerticalStrip (steps m.succ).barred)
    (hord_strip : ∀ m : Fin K, (steps m.succ).ordinary.IsVerticalStrip (steps m.castSucc).ordinary)
    (hN : ∀ m : Fin K,
      (steps m.castSucc).barred.colLen 0 + (steps m.succ).ordinary.colLen 0 ≤ N)
    (hW : (steps 0).barred.rowLen 0 ≤ W) :
    ∀ m : Fin K,
      (fixedPairDiagram N W (steps m.succ)).IsVerticalStrip
        (fixedPairDiagram N W (steps m.castSucc)) := fun m ↦ by
  have hbar_anti : Antitone (fun s : Fin (K + 1) ↦ (steps s).barred) :=
    Fin.antitone_iff_succ_le.mpr fun k ↦ (hbar_strip k).le
  refine YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ ?_
  by_cases hi : i < N
  · rw [rowLen_fixedPairDiagram_of_lt (steps m.succ) hi,
      rowLen_fixedPairDiagram_of_lt (steps m.castSucc) hi]
    have hb_le := (hbar_strip m).rowLen_le (N - 1 - i)
    have hb_succ := (hbar_strip m).rowLen_le_succ (N - 1 - i)
    have ho_le := (hord_strip m).rowLen_le i
    have ho_succ := (hord_strip m).rowLen_le_succ i
    have hm0 : (steps m.castSucc).barred.rowLen (N - 1 - i) ≤ W :=
      ((steps m.castSucc).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans
        ((YoungDiagram.rowLen_le_of_le (hbar_anti (Fin.zero_le m.castSucc)) 0).trans hW)
    by_cases hbi : (steps m.castSucc).barred.rowLen (N - 1 - i) = 0; · omega
    · have hr_lt := YoungDiagram.lt_colLen_zero_of_mem
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hbi))
      have ho_le0 : (steps m.succ).ordinary.colLen 0 ≤ i := by have := hN m; omega
      have ho1 := (steps m.succ).ordinary.rowLen_eq_zero_of_colLen_le ho_le0
      omega
  · simp [not_lt.mp hi]

/-- Spliced pair chain combining a barred-step prefix `steps_b` with an ordinary-step suffix
`steps_o`. -/
def splicePair {K_b K_o : ℕ}
    (steps_b : Fin (K_b + 1) → YoungDiagramPair)
    (steps_o : Fin (K_o + 1) → YoungDiagramPair)
    (s : Fin (K_b + K_o + 1)) : YoungDiagramPair :=
  if h : (s : ℕ) ≤ K_b then
    steps_b ⟨(s : ℕ), Nat.lt_succ_of_le h⟩
  else
    steps_o ⟨(s : ℕ) - K_b, by have := s.isLt; omega⟩

/-- Fixed-$N$ diagram chain obtained by splicing `steps_b` (left-block width `W₀ + min s K_b`) and
`steps_o` (left-block width `W₀ + K_b`). -/
def spliceDiag {K_b K_o : ℕ} (N W₀ : ℕ)
    (steps_b : Fin (K_b + 1) → YoungDiagramPair)
    (steps_o : Fin (K_o + 1) → YoungDiagramPair)
    (s : Fin (K_b + K_o + 1)) : YoungDiagram :=
  fixedPairDiagram N (W₀ + min (s : ℕ) K_b) (splicePair steps_b steps_o s)

private theorem spliceDiag_le {K_b K_o : ℕ} (N W₀ : ℕ)
    (steps_b : Fin (K_b + 1) → YoungDiagramPair)
    (steps_o : Fin (K_o + 1) → YoungDiagramPair)
    (s : Fin (K_b + 1)) :
    spliceDiag N W₀ steps_b steps_o ⟨(s : ℕ), by omega⟩ =
      fixedPairDiagram N (W₀ + (s : ℕ)) (steps_b s) := by
  have hs : (s : ℕ) ≤ K_b := Nat.le_of_lt_succ s.isLt
  simp only [spliceDiag, splicePair, Nat.min_eq_left hs]
  rw [dite_eq_left_of_eq_true (eq_true hs)]

private theorem spliceDiag_ge {K_b K_o N W₀ : ℕ}
    {steps_b : Fin (K_b + 1) → YoungDiagramPair}
    {steps_o : Fin (K_o + 1) → YoungDiagramPair}
    (h_link : steps_b (Fin.last K_b) = steps_o 0) (t : Fin (K_o + 1)) :
    spliceDiag N W₀ steps_b steps_o ⟨K_b + (t : ℕ), by omega⟩ =
      fixedPairDiagram N (W₀ + K_b) (steps_o t) := by
  simp only [spliceDiag, splicePair, Nat.min_eq_right (Nat.le_add_right K_b (t : ℕ))]
  rcases Nat.eq_zero_or_pos (t : ℕ) with ht0 | htpos
  · rw [dite_eq_left_of_eq_true (eq_true (by omega : K_b + (t : ℕ) ≤ K_b))]
    have hlast : (⟨K_b + (t : ℕ), by omega⟩ : Fin (K_b + 1)) = Fin.last K_b := by
      ext; simp [ht0]
    have ht' : t = 0 := Fin.ext ht0
    rw [hlast, ht', h_link]
  · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ K_b + (t : ℕ) ≤ K_b))]
    congr 1; apply congrArg steps_o; ext; simp

private theorem spliceDiag_strip {K_b K_o N W₀ : ℕ}
    (steps_b : Fin (K_b + 1) → YoungDiagramPair)
    (steps_o : Fin (K_o + 1) → YoungDiagramPair)
    (h_link : steps_b (Fin.last K_b) = steps_o 0)
    (hbar_b : ∀ m : Fin K_b, (steps_b m.succ).barred.IsVerticalStrip (steps_b m.castSucc).barred)
    (hord_b : ∀ m : Fin K_b,
      (steps_b m.castSucc).ordinary.IsVerticalStrip (steps_b m.succ).ordinary)
    (hbar_o : ∀ m : Fin K_o, (steps_o m.castSucc).barred.IsVerticalStrip (steps_o m.succ).barred)
    (hord_o : ∀ m : Fin K_o,
      (steps_o m.succ).ordinary.IsVerticalStrip (steps_o m.castSucc).ordinary)
    (hN_b : ∀ m : Fin K_b,
      (steps_b m.succ).barred.colLen 0 + (steps_b m.castSucc).ordinary.colLen 0 ≤ N)
    (hN_o : ∀ m : Fin K_o,
      (steps_o m.castSucc).barred.colLen 0 + (steps_o m.succ).ordinary.colLen 0 ≤ N)
    (hW_b : ∀ s : Fin (K_b + 1), (steps_b s).barred.rowLen 0 ≤ W₀ + (s : ℕ)) :
    ∀ m : Fin (K_b + K_o),
      (spliceDiag N W₀ steps_b steps_o m.succ).IsVerticalStrip
        (spliceDiag N W₀ steps_b steps_o m.castSucc) := fun m ↦ by
  by_cases hm : (m : ℕ) < K_b
  · let m' : Fin K_b := ⟨m.1, hm⟩
    have h0 : m.castSucc = ⟨(m'.castSucc : ℕ), by omega⟩ := Fin.ext rfl
    have h1 : m.succ = ⟨(m'.succ : ℕ), by omega⟩ := Fin.ext rfl
    rw [h0, h1, spliceDiag_le, spliceDiag_le]
    exact isVerticalStrip_fixedPairDiagram_barSteps steps_b hbar_b hord_b hN_b hW_b m'
  · let m' : Fin K_o := ⟨m.1 - K_b, by have := m.isLt; omega⟩
    have h0 : m.castSucc = ⟨K_b + (m'.castSucc : ℕ), by omega⟩ := Fin.ext (by simp [m']; omega)
    have h1 : m.succ = ⟨K_b + (m'.succ : ℕ), by omega⟩ := Fin.ext (by simp [m']; omega)
    rw [h0, h1, spliceDiag_ge h_link, spliceDiag_ge h_link]
    have hW0 : (steps_o 0).barred.rowLen 0 ≤ W₀ + K_b := by
      rw [← h_link]; simpa using hW_b (Fin.last K_b)
    exact isVerticalStrip_fixedPairDiagram_ordSteps steps_o hbar_o hord_o hN_o hW0 m'

private theorem colStepWord_succ_bounds {K : ℕ} (d : Fin (K + 1) → YoungDiagram)
    (hmono : Monotone d) :
    ∀ a ∈ colStepWord (fun m : Fin K ↦ (m : ℕ) + 1) d, 1 ≤ a ∧ a ≤ K := by
  intro a ha; rw [colStepWord_eq_pad _ d hmono le_rfl le_rfl] at ha
  simp only [List.mem_flatMap, List.mem_finRange] at ha
  obtain ⟨_, _, _, _, m, _, hm⟩ := ha; split_ifs at hm <;> simp at hm; omega

private theorem mem_colStepWord_succ_of_forall_card_lt {K : ℕ}
    (d : Fin (K + 1) → YoungDiagram) (hmono : Monotone d)
    (hlt : ∀ n : Fin K, (d n.castSucc).card < (d n.succ).card) :
    ∀ m : ℕ, 1 ≤ m → m + 1 ∈ colStepWord (fun k : Fin K ↦ (k : ℕ) + 1) d →
      m ∈ colStepWord (fun k : Fin K ↦ (k : ℕ) + 1) d := by
  intro m hm1 hm_mem
  have hm_lt : m - 1 < K := by have := colStepWord_succ_bounds d hmono (m + 1) hm_mem; omega
  simpa [show m - 1 + 1 = m by omega] using
    mem_colStepWord_of_card_lt (fun k : Fin K ↦ (k : ℕ) + 1) d hmono ⟨m - 1, hm_lt⟩
      (hlt ⟨m - 1, hm_lt⟩)

private theorem steps_minRank_le_of_steps {K N : ℕ} {steps : Fin (K + 1) → YoungDiagramPair}
    (h0 : (steps 0).minRank ≤ N)
    (hstep : ∀ m : Fin K, (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hord : ∀ m : Fin K, (steps m.succ).ordinary ≤ (steps m.castSucc).ordinary)
    (s : Fin (K + 1)) : (steps s).minRank ≤ N := by
  refine Fin.cases h0 (fun m ↦ ?_) s; rw [YoungDiagramPair.minRank_def]
  exact (Nat.add_le_add_left (YoungDiagram.colLen_le_of_le (hord m) 0) _).trans (hstep m)

private theorem steps_ord_minRank_le_of_steps {K N : ℕ} {steps : Fin (K + 1) → YoungDiagramPair}
    (h0 : (steps 0).minRank ≤ N)
    (hstep : ∀ m : Fin K, (steps m.castSucc).barred.colLen 0 + (steps m.succ).ordinary.colLen 0 ≤ N)
    (hbar : ∀ m : Fin K, (steps m.succ).barred ≤ (steps m.castSucc).barred)
    (s : Fin (K + 1)) : (steps s).minRank ≤ N := by
  refine Fin.cases h0 (fun m ↦ ?_) s; rw [YoungDiagramPair.minRank_def]
  exact (Nat.add_le_add_right (YoungDiagram.colLen_le_of_le (hbar m) 0) _).trans (hstep m)

private theorem colStepWord_succ_filter_two {K : ℕ} (d : Fin (K + 1) → YoungDiagram)
    (hmono : Monotone d) {H W : ℕ} (hH : ∀ s, (d s).colLen 0 ≤ H) (hW : ∀ s, (d s).rowLen 0 ≤ W)
    {m : ℕ} (hm : m + 1 < K) :
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩; let j1 : Fin K := ⟨m + 1, hm⟩
    ((colStepWord (fun n : Fin K ↦ (n : ℕ) + 1) d).filter fun z ↦
      decide (z = m + 1 ∨ z = m + 2)) =
    twoStepColWord (m + 1) (m + 2) (d j0.castSucc) (d j0.succ) (d j1.succ) := by
  have hlbl : (fun n : Fin K ↦ (n : ℕ) + 1) = fun n : Fin K ↦ 0 + (n : ℕ) + 1 :=
    funext fun n ↦ by simp only [zero_add]
  rw [hlbl]; simpa only [zero_add] using colStepWord_filter_two d hmono hH hW (base := 0) hm

/-- **General Appendix D Spliced Admissibility Equivalence (Algorithm 5)**:
for positive `K_b, K_o` and matching boundary `steps_b (Fin.last K_b) = steps_o 0`,
admissibility of the fixed-`N` spliced column reading word is equivalent to admissibility of the
barred column word, the ordinary column word, and the transition linking sequence. -/
theorem pairPair_colStepWord_admissible_iff
    {K_b K_o N W₀ : ℕ} (hb : 0 < K_b) (ho : 0 < K_o)
    (steps_b : Fin (K_b + 1) → YoungDiagramPair)
    (steps_o : Fin (K_o + 1) → YoungDiagramPair)
    (h_link : steps_b (Fin.last K_b) = steps_o 0)
    (hbar_b : ∀ m : Fin K_b, (steps_b m.succ).barred.IsVerticalStrip (steps_b m.castSucc).barred)
    (hord_b : ∀ m : Fin K_b,
      (steps_b m.castSucc).ordinary.IsVerticalStrip (steps_b m.succ).ordinary)
    (hbar_o : ∀ m : Fin K_o, (steps_o m.castSucc).barred.IsVerticalStrip (steps_o m.succ).barred)
    (hord_o : ∀ m : Fin K_o,
      (steps_o m.succ).ordinary.IsVerticalStrip (steps_o m.castSucc).ordinary)
    (h0_b : (steps_b 0).minRank ≤ N)
    (hN_b : ∀ m : Fin K_b,
      (steps_b m.succ).barred.colLen 0 + (steps_b m.castSucc).ordinary.colLen 0 ≤ N)
    (hN_o : ∀ m : Fin K_o,
      (steps_o m.castSucc).barred.colLen 0 + (steps_o m.succ).ordinary.colLen 0 ≤ N)
    (hW_b : ∀ s : Fin (K_b + 1), (steps_b s).barred.rowLen 0 ≤ W₀ + (s : ℕ))
    (hbar_occur : ∀ m : Fin K_b,
      (steps_b m.castSucc).barred.card + (steps_b m.succ).ordinary.card <
        (steps_b m.succ).barred.card + (steps_b m.castSucc).ordinary.card)
    (hd_bar_lt : ∀ m : Fin K_b,
      (steps_b m.succ).barred.card + (steps_b m.castSucc).ordinary.card <
        (steps_b m.castSucc).barred.card + (steps_b m.succ).ordinary.card + N)
    (hord_occur : ∀ m : Fin K_o,
      (steps_o m.castSucc).ordinary.card + (steps_o m.succ).barred.card <
        (steps_o m.succ).ordinary.card + (steps_o m.castSucc).barred.card) :
    let d := spliceDiag N W₀ steps_b steps_o
    let P_prev := steps_b (Fin.castSucc ⟨K_b - 1, Nat.sub_lt hb Nat.one_pos⟩)
    let P_mid := steps_b (Fin.last K_b)
    let P_after1 := steps_o ⟨1, Nat.succ_lt_succ ho⟩
    IsAdmissibleSeq (colStepWord (fun m : Fin (K_b + K_o) ↦ (m : ℕ) + 1) d) ↔
      IsAdmissibleSeq (pairBarColWord (fun m : Fin K_b ↦ K_b - (m : ℕ)) steps_b) ∧
      IsAdmissibleSeq (pairOrdColWord (fun m : Fin K_o ↦ (m : ℕ) + 1) steps_o) ∧
      Dominates 0 1 (linkingSeq P_prev P_mid P_after1 N) := by
  intro d P_prev P_mid P_after1
  have hd_strip :=
    spliceDiag_strip steps_b steps_o h_link hbar_b hord_b hbar_o hord_o hN_b hN_o hW_b
  have hd_mono : Monotone d := Fin.monotone_iff_le_succ.mpr fun m ↦ (hd_strip m).le
  have hbar_o_anti : ∀ {s₁ s₂ : Fin (K_o + 1)}, s₁ ≤ s₂ →
      (steps_o s₂).barred ≤ (steps_o s₁).barred := fun hs ↦
    (Fin.antitone_iff_succ_le (f := fun s : Fin (K_o + 1) ↦ (steps_o s).barred)).mpr
      (fun m ↦ (hbar_o m).le) hs
  have hord_o_mono : ∀ {s₁ s₂ : Fin (K_o + 1)}, s₁ ≤ s₂ →
      (steps_o s₁).ordinary ≤ (steps_o s₂).ordinary := fun hs ↦
    (Fin.monotone_iff_le_succ (f := fun s : Fin (K_o + 1) ↦ (steps_o s).ordinary)).mpr
      (fun m ↦ (hord_o m).le) hs
  have hs_min_b : ∀ s : Fin (K_b + 1), (steps_b s).minRank ≤ N :=
    steps_minRank_le_of_steps h0_b hN_b fun m ↦ (hord_b m).le
  have h0_o : (steps_o 0).minRank ≤ N := h_link ▸ hs_min_b (Fin.last K_b)
  have hs_min_o : ∀ t : Fin (K_o + 1), (steps_o t).minRank ≤ N :=
    steps_ord_minRank_le_of_steps h0_o hN_o fun m ↦ (hbar_o m).le
  have hW_o_init : (steps_o 0).barred.rowLen 0 ≤ W₀ + K_b := by
    rw [← h_link]; simpa using hW_b (Fin.last K_b)
  have hW_o : ∀ t : Fin (K_o + 1), (steps_o t).barred.rowLen 0 ≤ W₀ + K_b := fun t ↦
    (YoungDiagram.rowLen_le_of_le (hbar_o_anti (Fin.zero_le t)) 0).trans hW_o_init
  let d_o : Fin (K_o + 1) → YoungDiagram := fun t ↦ fixedPairDiagram N (W₀ + K_b) (steps_o t)
  have hdo_strip := isVerticalStrip_fixedPairDiagram_ordSteps steps_o hbar_o hord_o hN_o hW_o_init
  have hdo_mono : Monotone d_o := Fin.monotone_iff_le_succ.mpr fun m ↦ (hdo_strip m).le
  have hdo_card : ∀ t : Fin K_o, (d_o t.castSucc).card < (d_o t.succ).card := fun t ↦ by
    have h1 := card_fixedPairDiagram (hs_min_o t.succ) (hW_o t.succ)
    have h0 := card_fixedPairDiagram (hs_min_o t.castSucc) (hW_o t.castSucc)
    have := hord_occur t; dsimp only [d_o]; omega
  have hd_card : ∀ n : Fin (K_b + K_o), (d n.castSucc).card < (d n.succ).card := fun n ↦ by
    by_cases hn : (n : ℕ) < K_b
    · let n' : Fin K_b := ⟨n.1, hn⟩
      rw [show n.castSucc = ⟨(n'.castSucc : ℕ), by omega⟩ from rfl,
        show n.succ = ⟨(n'.succ : ℕ), by omega⟩ from rfl]
      change (d _).card < (d _).card; simp only [d, spliceDiag_le]
      have h1 := card_fixedPairDiagram (hs_min_b n'.succ) (hW_b n'.succ)
      have h0 := card_fixedPairDiagram (hs_min_b n'.castSucc) (hW_b n'.castSucc)
      have hmul : N * (W₀ + (n'.succ : ℕ)) = N * (W₀ + (n'.castSucc : ℕ)) + N := by
        simp only [Fin.val_succ, Fin.val_castSucc]; ring
      have := hd_bar_lt n'; omega
    · let n' : Fin K_o := ⟨n.1 - K_b, by have := n.isLt; omega⟩
      rw [show n.castSucc = ⟨K_b + (n'.castSucc : ℕ), by omega⟩ from Fin.ext (by simp [n']; omega),
        show n.succ = ⟨K_b + (n'.succ : ℕ), by omega⟩ from Fin.ext (by simp [n']; omega)]
      change (d _).card < (d _).card; simp only [d, spliceDiag_ge h_link]; exact hdo_card n'
  have hword_o : pairOrdColWord (fun m : Fin K_o ↦ (m : ℕ) + 1) steps_o =
      colStepWord (fun m : Fin K_o ↦ (m : ℕ) + 1) d_o :=
    (colStepWord_fixedPairDiagram_of_le_eq_pairOrdColWord _ steps_o
      (fun hs ↦ hbar_o_anti hs) (fun hs ↦ hord_o_mono hs) h0_o hN_o hW_o_init).symm
  have hdown_b : ∀ m : ℕ, 1 ≤ m →
      m + 1 ∈ pairBarColWord (fun k : Fin K_b ↦ K_b - (k : ℕ)) steps_b →
      m ∈ pairBarColWord (fun k : Fin K_b ↦ K_b - (k : ℕ)) steps_b := fun m hm1 hm_mem ↦ by
    have hbd := mem_pairBarColWord_bounds steps_b hbar_b hord_b h0_b hN_b hW_b (m + 1) hm_mem
    simpa [show K_b - (K_b - m) = m by omega] using mem_pairBarColWord_of_card_lt steps_b
      hbar_b hord_b h0_b hN_b hW_b hbar_occur ⟨K_b - m, by omega⟩
  rw [isAdmissibleSeq_iff_succ_dominates (colStepWord_succ_bounds d hd_mono)
      (mem_colStepWord_succ_of_forall_card_lt d hd_mono hd_card),
    isAdmissibleSeq_rev_iff_dominates
      (mem_pairBarColWord_bounds steps_b hbar_b hord_b h0_b hN_b hW_b) hdown_b,
    hword_o, isAdmissibleSeq_iff_succ_dominates (colStepWord_succ_bounds d_o hdo_mono)
      (mem_colStepWord_succ_of_forall_card_lt d_o hdo_mono hdo_card)]
  have hcase_bar : ∀ m : ℕ, m + 1 < K_b →
      (Dominates (m + 1) (m + 2) (colStepWord (fun k : Fin (K_b + K_o) ↦ (k : ℕ) + 1) d) ↔
       Dominates (K_b - (m + 1)) (K_b - m)
         (pairBarColWord (fun k : Fin K_b ↦ K_b - (k : ℕ)) steps_b)) := fun m hm ↦ by
    have hW_d : ∀ s, (d s).rowLen 0 ≤ (d (Fin.last (K_b + K_o))).rowLen 0 :=
      fun s ↦ YoungDiagram.rowLen_le_of_le (hd_mono (Fin.le_last s)) 0
    rw [← dominates_filter_two_iff (x := m + 1) (y := m + 2),
      colStepWord_succ_filter_two d hd_mono (fun _ ↦ colLen_zero_fixedPairDiagram_le _ _ _) hW_d
        (by omega)]
    let j0 : Fin (K_b + K_o) := ⟨m, by omega⟩; let j1 : Fin (K_b + K_o) := ⟨m + 1, by omega⟩
    let j0' : Fin K_b := ⟨m, Nat.lt_of_succ_lt hm⟩; let j1' : Fin K_b := ⟨m + 1, hm⟩
    have hj0c : d j0.castSucc = fixedPairDiagram N (W₀ + (j0'.castSucc : ℕ))
        (steps_b j0'.castSucc) := by
      simpa [d, j0, j0'] using spliceDiag_le N W₀ steps_b steps_o j0'.castSucc
    have hj0s : d j0.succ = fixedPairDiagram N (W₀ + (j0'.succ : ℕ)) (steps_b j0'.succ) := by
      simpa [d, j0, j0'] using spliceDiag_le N W₀ steps_b steps_o j0'.succ
    have hj1s : d j1.succ = fixedPairDiagram N (W₀ + (j1'.succ : ℕ)) (steps_b j1'.succ) := by
      simpa [d, j1, j1'] using spliceDiag_le N W₀ steps_b steps_o j1'.succ
    change Dominates (m + 1) (m + 2)
      (twoStepColWord (m + 1) (m + 2) (d j0.castSucc) (d j0.succ) (d j1.succ)) ↔ _
    rw [hj0c, hj0s, hj1s]
    exact dominates_twoStepColWord_fixedPair_iff_pairBarColWord steps_b hbar_b hord_b h0_b hN_b
      hW_b hm
  have hcase_link :
      Dominates K_b (K_b + 1) (colStepWord (fun k : Fin (K_b + K_o) ↦ (k : ℕ) + 1) d) ↔
      Dominates 0 1 (linkingSeq P_prev P_mid P_after1 N) := by
    let m := K_b - 1
    have hKb : m + 1 = K_b := by omega
    have hKb2 : m + 2 = K_b + 1 := by omega
    have hW_d : ∀ s, (d s).rowLen 0 ≤ (d (Fin.last (K_b + K_o))).rowLen 0 :=
      fun s ↦ YoungDiagram.rowLen_le_of_le (hd_mono (Fin.le_last s)) 0
    have hdom_lhs : Dominates K_b (K_b + 1)
        (colStepWord (fun k : Fin (K_b + K_o) ↦ (k : ℕ) + 1) d) =
        Dominates (m + 1) (m + 2)
          (colStepWord (fun k : Fin (K_b + K_o) ↦ (k : ℕ) + 1) d) := by rw [hKb, hKb2]
    rw [hdom_lhs, ← dominates_filter_two_iff (x := m + 1) (y := m + 2),
      colStepWord_succ_filter_two d hd_mono (fun _ ↦ colLen_zero_fixedPairDiagram_le _ _ _) hW_d
        (by omega)]
    let j0 : Fin (K_b + K_o) := ⟨m, by omega⟩; let j1 : Fin (K_b + K_o) := ⟨m + 1, by omega⟩
    let mb : Fin K_b := ⟨m, Nat.sub_lt hb Nat.one_pos⟩
    have hlast : mb.succ = Fin.last K_b := Fin.ext (by simp [mb]; omega)
    have hj0c : d j0.castSucc = fixedPairDiagram N (W₀ + m) P_prev := by
      simpa [d, j0, mb, P_prev] using spliceDiag_le N W₀ steps_b steps_o mb.castSucc
    have hj0s : d j0.succ = fixedPairDiagram N (W₀ + m + 1) P_mid := by
      simpa [d, j0, mb, hlast, hKb, add_assoc, P_mid] using
        spliceDiag_le N W₀ steps_b steps_o mb.succ
    have hj1s : d j1.succ = fixedPairDiagram N (W₀ + m + 1) P_after1 := by
      let t1 : Fin (K_o + 1) := ⟨1, Nat.succ_lt_succ ho⟩
      have h1 : j1.succ = ⟨K_b + (t1 : ℕ), by omega⟩ := Fin.ext (by simp [j1, t1]; omega)
      simpa [d, h1, t1, hKb, add_assoc, P_after1] using
        spliceDiag_ge (N := N) (W₀ := W₀) h_link t1
    have hb1 : P_mid.barred.IsVerticalStrip P_prev.barred := by simpa [P_mid, hlast] using hbar_b mb
    have ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary := by
      simpa [P_mid, hlast] using hord_b mb
    have hmid_o : P_mid = steps_o (⟨0, ho⟩ : Fin K_o).castSucc := h_link
    have hb2 : P_mid.barred.IsVerticalStrip P_after1.barred := by
      simpa [hmid_o, P_after1] using hbar_o ⟨0, ho⟩
    have ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary := by
      simpa [hmid_o, P_after1] using hord_o ⟨0, ho⟩
    have htrans_N : transMinRank P_prev P_mid P_after1 ≤ N := by
      have hNb := hN_b mb; have hNo := hN_o ⟨0, ho⟩
      rw [hlast] at hNb; rw [← hmid_o] at hNo
      change P_mid.barred.colLen 0 + P_prev.ordinary.colLen 0 ≤ N at hNb
      change P_mid.barred.colLen 0 + P_after1.ordinary.colLen 0 ≤ N at hNo
      rw [transMinRank_def, transBarHeight_def, transOrdHeight_def]; omega
    have hWp : P_prev.barred.rowLen 0 ≤ W₀ + m := by simpa [P_prev, mb] using hW_b mb.castSucc
    have hαβ := isVerticalStrip_fixedPairDiagram_left hb1 ho1 htrans_N hWp
    have hβγ := isVerticalStrip_fixedPairDiagram_right hb1 hb2 ho2 htrans_N hWp
    change Dominates (m + 1) (m + 2)
      (twoStepColWord (m + 1) (m + 2) (d j0.castSucc) (d j0.succ) (d j1.succ)) ↔ _
    rw [hj0c, hj0s, hj1s, hKb, hKb2,
      show K_b = 0 + K_b from (zero_add K_b).symm, show 0 + K_b + 1 = 1 + K_b from by omega,
      twoStepColWord_map_of_le (· + K_b) 0 1 hαβ.le hβγ.le]
    refine (dominates_map_pair_iff (f := (· + K_b)) (x := 0) (y := 1) (by dsimp; omega)
      (fun _ hz ↦ mem_twoStepColWord_iff hαβ.le hβγ.le hz)).trans ?_
    exact dominates_twoStepColWord_fixed_iff_linkingSeq hb1 ho1 hb2 ho2 htrans_N hWp
  have hcase_ord : ∀ m' : ℕ, m' + 1 < K_o →
      (Dominates (K_b + m' + 1) (K_b + m' + 2)
        (colStepWord (fun k : Fin (K_b + K_o) ↦ (k : ℕ) + 1) d) ↔
       Dominates (m' + 1) (m' + 2) (colStepWord (fun k : Fin K_o ↦ (k : ℕ) + 1) d_o)) :=
    fun m' hm' ↦ by
      have hW_d : ∀ s, (d s).rowLen 0 ≤ (d (Fin.last (K_b + K_o))).rowLen 0 :=
        fun s ↦ YoungDiagram.rowLen_le_of_le (hd_mono (Fin.le_last s)) 0
      have hW_do : ∀ t, (d_o t).rowLen 0 ≤ (d_o (Fin.last K_o)).rowLen 0 :=
        fun t ↦ YoungDiagram.rowLen_le_of_le (hdo_mono (Fin.le_last t)) 0
      rw [← dominates_filter_two_iff (x := K_b + m' + 1) (y := K_b + m' + 2),
        ← dominates_filter_two_iff (x := m' + 1) (y := m' + 2)
          (w := colStepWord (fun k : Fin K_o ↦ (k : ℕ) + 1) d_o),
        colStepWord_succ_filter_two d hd_mono (fun _ ↦ colLen_zero_fixedPairDiagram_le _ _ _) hW_d
          (by omega),
        colStepWord_succ_filter_two d_o hdo_mono (fun _ ↦ colLen_zero_fixedPairDiagram_le _ _ _)
          hW_do hm']
      let j0 : Fin (K_b + K_o) := ⟨K_b + m', by omega⟩
      let j1 : Fin (K_b + K_o) := ⟨K_b + m' + 1, by omega⟩
      let j0' : Fin K_o := ⟨m', Nat.lt_of_succ_lt hm'⟩; let j1' : Fin K_o := ⟨m' + 1, hm'⟩
      have hj0c : d j0.castSucc = d_o j0'.castSucc := by
        simpa [d, d_o, j0, j0'] using spliceDiag_ge (N := N) (W₀ := W₀) h_link j0'.castSucc
      have hj0s : d j0.succ = d_o j0'.succ := by
        have h1 : j0.succ = ⟨K_b + (j0'.succ : ℕ), by omega⟩ := Fin.ext (by simp [j0, j0']; omega)
        simpa [d, d_o, h1] using spliceDiag_ge (N := N) (W₀ := W₀) h_link j0'.succ
      have hj1s : d j1.succ = d_o j1'.succ := by
        have h1 : j1.succ = ⟨K_b + (j1'.succ : ℕ), by omega⟩ := Fin.ext (by simp [j1, j1']; omega)
        simpa [d, d_o, h1] using spliceDiag_ge (N := N) (W₀ := W₀) h_link j1'.succ
      change Dominates (K_b + m' + 1) (K_b + m' + 2)
        (twoStepColWord (K_b + m' + 1) (K_b + m' + 2)
          (d j0.castSucc) (d j0.succ) (d j1.succ)) ↔ _
      rw [hj0c, hj0s, hj1s,
        show K_b + m' + 1 = (m' + 1) + K_b from by omega,
        show K_b + m' + 2 = (m' + 2) + K_b from by omega,
        twoStepColWord_map_of_le (· + K_b) (m' + 1) (m' + 2)
          (hdo_strip j0').le (hdo_strip j1').le]
      exact dominates_map_pair_iff (f := (· + K_b)) (x := m' + 1) (y := m' + 2)
        (by dsimp; omega)
        fun _ hz ↦ mem_twoStepColWord_iff (hdo_strip j0').le (hdo_strip j1').le hz
  constructor
  · intro h
    refine ⟨fun m hm ↦ (hcase_bar m hm).mp (h m (by omega)),
      fun m' hm' ↦ (hcase_ord m' hm').mp (by simpa [add_assoc] using h (K_b + m') (by omega)),
      hcase_link.mp (by
        have h1 := h (K_b - 1) (by omega)
        rwa [show K_b - 1 + 1 = K_b by omega, show K_b - 1 + 2 = K_b + 1 by omega] at h1)⟩
  · rintro ⟨h1, h2, h3⟩ m hm
    rcases lt_trichotomy (m + 1) K_b with hlt | heq | hgt
    · exact (hcase_bar m hlt).mpr (h1 m hlt)
    · rw [heq, show m + 2 = K_b + 1 by omega]; exact hcase_link.mpr h3
    · set m' := m - K_b; have hm_eq : m = K_b + m' := by omega
      have hm'_lt : m' + 1 < K_o := by omega
      rw [hm_eq]; exact (hcase_ord m' hm'_lt).mpr (h2 m' hm'_lt)

private theorem rowLen_zero_toYoungDiagram_eq {N : ℕ} {R : YoungDiagramPair}
    (hR : R.minRank ≤ N) (ho : 0 < R.ordinary.rowLen 0) :
    (R.toYoungDiagram N).rowLen 0 = R.barred.rowLen 0 + R.ordinary.rowLen 0 := by
  have hord0 : 0 < R.ordinary.colLen 0 :=
    YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr ho)
  rw [YoungDiagramPair.minRank_def] at hR
  have hb0 : R.barred.rowLen (N - 1) = 0 := R.barred.rowLen_eq_zero_of_colLen_le (by omega)
  rw [R.rowLen_toYoungDiagram_of_lt (by omega), show N - 1 - 0 = N - 1 from rfl, hb0, Nat.sub_zero]

private theorem colLen_barred_lt_of_minRank_le {R : YoungDiagramPair} {N : ℕ}
    (hR : R.minRank ≤ N) (ho : 0 < R.ordinary.rowLen 0) (j : ℕ) : R.barred.colLen j < N := by
  have hord0 : 0 < R.ordinary.colLen 0 :=
    YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr ho)
  rw [YoungDiagramPair.minRank_def] at hR
  exact (R.barred.colLen_anti 0 j (Nat.zero_le _)).trans_lt (by omega)

private theorem colLen_pos_of_lt_rowLen_zero {ξ : YoungDiagram} {m : ℕ} (hm : m < ξ.rowLen 0) :
    0 < ξ.colLen m :=
  YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hm)

private theorem colStepWord_cast_fin {K₁ K₂ : ℕ} (h : K₁ = K₂)
    (d : Fin (K₂ + 1) → YoungDiagram) :
    colStepWord (fun m : Fin K₁ ↦ (m : ℕ) + 1) (d ∘ Fin.cast (congrArg (· + 1) h)) =
      colStepWord (fun m : Fin K₂ ↦ (m : ℕ) + 1) d := by subst h; rfl

private def castColStepChain {lam ν ξ₁ ξ₂ : YoungDiagram} (h : ξ₁ = ξ₂) :
    ColStepChain lam ν ξ₁ ≃ ColStepChain lam ν ξ₂ := by subst h; exact Equiv.refl _

private theorem eq_bot_of_rowLen_zero {μ : YoungDiagram} (h0 : μ.rowLen 0 = 0) : μ = ⊥ := by
  apply YoungDiagram.rowLen_injective; ext i
  have := μ.rowLen_anti 0 i (Nat.zero_le _); simp [show μ.rowLen i = 0 by omega]

private theorem toYoungDiagram_eq_barredDiagram {N : ℕ} {R : YoungDiagramPair}
    (hbot : R.ordinary = ⊥) : R.toYoungDiagram N = barredDiagram N R.barred := by
  apply YoungDiagram.rowLen_injective; ext i
  by_cases hi : i < N
  · rw [R.rowLen_toYoungDiagram_of_lt hi, rowLen_barredDiagram_of_lt _ hi, hbot]; simp
  · rw [R.rowLen_toYoungDiagram_of_le (not_lt.mp hi), rowLen_barredDiagram_of_le _ (not_lt.mp hi)]

private theorem toYoungDiagram_eq_ordinary {N : ℕ} {R : YoungDiagramPair}
    (hR : R.minRank ≤ N) (hbot : R.barred = ⊥) : R.toYoungDiagram N = R.ordinary := by
  apply YoungDiagram.rowLen_injective; ext i
  by_cases hi : i < N
  · rw [R.rowLen_toYoungDiagram_of_lt hi, hbot]; simp
  · rw [R.rowLen_toYoungDiagram_of_le (not_lt.mp hi), R.ordinary.rowLen_eq_zero_of_colLen_le
      (by rw [YoungDiagramPair.minRank_def] at hR; omega)]

private theorem recoverPair_rows_add_le {N Wb Wo : ℕ} {db do_ : YoungDiagram}
    (h : ∀ i, Wo < do_.rowLen i → Wb ≤ db.rowLen i) :
    (recoverPair N Wb db).barred.colLen 0 + (recoverPair N Wo do_).ordinary.colLen 0 ≤ N := by
  by_contra hgt; set i₀ := (recoverPair N Wo do_).ordinary.colLen 0 - 1
  have hb_le : (recoverPair N Wb db).barred.colLen 0 ≤ N := by
    have := minRank_recoverPair_le N Wb db; rw [YoungDiagramPair.minRank_def] at this; omega
  have ho_le : (recoverPair N Wo do_).ordinary.colLen 0 ≤ N := by
    have := minRank_recoverPair_le N Wo do_; rw [YoungDiagramPair.minRank_def] at this; omega
  have ho_pos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
    (by omega : i₀ < (recoverPair N Wo do_).ordinary.colLen 0))
  have hb_pos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
    (by omega : N - 1 - i₀ < (recoverPair N Wb db).barred.colLen 0))
  simp only [rowLen_ordinary_recoverPair, rowLen_barred_recoverPair,
    show i₀ < N by omega, show N - 1 - i₀ < N by omega, ↓reduceIte,
    show N - 1 - (N - 1 - i₀) = i₀ by omega] at ho_pos hb_pos
  have := h i₀ (by omega); omega

private theorem recoverPair_barred_strip {N W₁ W₂ : ℕ} {d₁ d₂ : YoungDiagram}
    (h : ∀ r < N, W₁ - d₁.rowLen (N - 1 - r) ≤ W₂ - d₂.rowLen (N - 1 - r) ∧
      W₂ - d₂.rowLen (N - 1 - r) ≤ W₁ - d₁.rowLen (N - 1 - r) + 1) :
    (recoverPair N W₂ d₂).barred.IsVerticalStrip (recoverPair N W₁ d₁).barred :=
  YoungDiagram.isVerticalStrip_iff.mpr fun r ↦ by
    simp only [rowLen_barred_recoverPair]
    split_ifs with hr
    · exact h r hr
    · simp

private theorem recoverPair_ordinary_strip {N W₁ W₂ : ℕ} {d₁ d₂ : YoungDiagram}
    (h : ∀ i < N, d₁.rowLen i - W₁ ≤ d₂.rowLen i - W₂ ∧
      d₂.rowLen i - W₂ ≤ d₁.rowLen i - W₁ + 1) :
    (recoverPair N W₂ d₂).ordinary.IsVerticalStrip (recoverPair N W₁ d₁).ordinary :=
  YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ by
    simp only [rowLen_ordinary_recoverPair]
    split_ifs with hi
    · exact h i hi
    · simp

private def posToChain {P R : YoungDiagramPair} {N : ℕ}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N)
    (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0)
    (x : {T : PairPairTableau P R // T.minRank ≤ N}) :
    Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
      ColStepChain (P.toYoungDiagram N) ν.1 (R.toYoungDiagram N) :=
  let T := x.1; let hTN := x.2
  let W₀ := P.barred.rowLen 0; let K_b := R.barred.rowLen 0; let K_o := R.ordinary.rowLen 0
  have hK_eq : (R.toYoungDiagram N).rowLen 0 = K_b + K_o := rowLen_zero_toYoungDiagram_eq hR ho
  let d : Fin (K_b + K_o + 1) → YoungDiagram := spliceDiag N W₀ T.bar.steps T.ord.steps
  let steps : Fin ((R.toYoungDiagram N).rowLen 0 + 1) → YoungDiagram :=
    d ∘ Fin.cast (congrArg (· + 1) hK_eq)
  have h_link : T.bar.steps (Fin.last K_b) = T.ord.steps 0 := by
    rw [← PairBarTableau.finalPair_def, T.ord.steps_zero]
  have hd_strip := spliceDiag_strip T.bar.steps T.ord.steps h_link T.bar.barred_strip
    T.bar.ordinary_strip T.ord.barred_strip T.ord.ordinary_strip
    (fun m ↦ (T.bar.step_rows_le_minRank m).trans (T.bar_minRank_le.trans hTN))
    (fun m ↦ (T.ord.step_rows_le_minRank m).trans (T.ord_minRank_le.trans hTN))
    T.bar.rowLen_zero_barred_le
  have hd_card : ∀ m : Fin (K_b + K_o),
      (d m.succ).card = (d m.castSucc).card + (R.toYoungDiagram N).colLen (m : ℕ) := fun m ↦ by
    rw [R.colLen_toYoungDiagram hR (m : ℕ)]
    split_ifs with hm
    · let m' : Fin K_b := ⟨m.1, hm⟩
      have h0 : m.castSucc = ⟨(m'.castSucc : ℕ), by omega⟩ := Fin.ext rfl
      have h1 : m.succ = ⟨(m'.succ : ℕ), by omega⟩ := Fin.ext rfl
      have hc1 := card_fixedPairDiagram
        ((T.bar.steps_minRank_le m'.succ).trans (T.bar_minRank_le.trans hTN))
        (T.bar.rowLen_zero_barred_le m'.succ)
      have hc0 := card_fixedPairDiagram
        ((T.bar.steps_minRank_le m'.castSucc).trans (T.bar_minRank_le.trans hTN))
        (T.bar.rowLen_zero_barred_le m'.castSucc)
      have hcs := T.bar.card_step m'
      have hblt := (colLen_barred_lt_of_minRank_le hR ho (K_b - 1 - (m : ℕ))).le
      have hmul : N * (W₀ + (m'.succ : ℕ)) = N * (W₀ + (m'.castSucc : ℕ)) + N := by
        simp only [Fin.val_succ, Fin.val_castSucc]; ring
      dsimp only [d]; rw [h0, h1, spliceDiag_le, spliceDiag_le]
      dsimp only [W₀, K_b, m'] at hc1 hc0 hcs hblt hmul ⊢; omega
    · let m' : Fin K_o := ⟨m.1 - K_b, by have := m.isLt; omega⟩
      have h0 : m.castSucc = ⟨K_b + (m'.castSucc : ℕ), by omega⟩ := Fin.ext (by simp [m']; omega)
      have h1 : m.succ = ⟨K_b + (m'.succ : ℕ), by omega⟩ := Fin.ext (by simp [m']; omega)
      have hW_o : ∀ t, (T.ord.steps t).barred.rowLen 0 ≤ W₀ + K_b := fun t ↦
        (YoungDiagram.rowLen_le_of_le (T.ord.barred_le_init t) 0).trans
          (PairBarTableau.finalPair_def T.bar ▸ T.bar.rowLen_zero_barred_le (Fin.last K_b))
      have hc1 := card_fixedPairDiagram
        ((T.ord.steps_minRank_le m'.succ).trans (T.ord_minRank_le.trans hTN)) (hW_o m'.succ)
      have hc0 := card_fixedPairDiagram
        ((T.ord.steps_minRank_le m'.castSucc).trans (T.ord_minRank_le.trans hTN)) (hW_o m'.castSucc)
      have hcs := T.ord.card_step m'
      dsimp only [d]; rw [h0, h1, spliceDiag_ge h_link, spliceDiag_ge h_link]
      change _ = _ + R.ordinary.colLen (m' : ℕ); omega
  have hlast_eq : steps (Fin.last ((R.toYoungDiagram N).rowLen 0)) =
      fixedPairDiagram N (W₀ + K_b) T.finalPair := by
    have h1 : Fin.cast (congrArg (· + 1) hK_eq) (Fin.last ((R.toYoungDiagram N).rowLen 0)) =
        ⟨K_b + (Fin.last K_o : Fin (K_o + 1)).1, by omega⟩ := Fin.ext hK_eq
    dsimp only [steps, d]; rw [Function.comp_apply, h1, spliceDiag_ge h_link]
    rw [PairPairTableau.finalPair_def, PairOrdTableau.finalPair_def]
  ⟨⟨fixedPairDiagram N (W₀ + K_b) T.finalPair, colLen_zero_fixedPairDiagram_le N _ _⟩,
    { steps := steps
      steps_zero := by
        have h0 : Fin.cast (congrArg (· + 1) hK_eq) 0 = ⟨0, by omega⟩ := rfl
        dsimp only [steps, d]; rw [Function.comp_apply, h0]
        simpa [W₀, T.bar.steps_zero] using spliceDiag_le N W₀ T.bar.steps T.ord.steps 0
      steps_last := hlast_eq
      strip := fun m ↦ hd_strip ⟨m.1, m.isLt.trans_eq hK_eq⟩
      card_step := fun m ↦ hd_card ⟨m.1, m.isLt.trans_eq hK_eq⟩
      admissible := by
        dsimp only [steps]; rw [colStepWord_cast_fin hK_eq d]
        have h0_b : (T.bar.steps 0).minRank ≤ N := by rw [T.bar.steps_zero]; exact hP
        have hdom_link : Dominates 0 1 (linkingSeq
            (T.bar.steps (Fin.castSucc ⟨K_b - 1, Nat.sub_lt hb Nat.one_pos⟩))
            (T.bar.steps (Fin.last K_b)) (T.ord.steps ⟨1, Nat.succ_lt_succ ho⟩) N) := by
          have hlast : T.bar.steps (Fin.last K_b) = T.bar.finalPair :=
            (PairBarTableau.finalPair_def T.bar).symm
          rw [hlast]
          exact (dominates_linkingSeq_iff ((Nat.le_add_right _ _).trans
            ((T.trans_le_minRank hb ho).trans hTN))).mpr
              ⟨T.linking_admissible hb ho, (T.trans_le_minRank hb ho).trans hTN⟩
        exact (pairPair_colStepWord_admissible_iff hb ho T.bar.steps T.ord.steps h_link
          T.bar.barred_strip T.bar.ordinary_strip T.ord.barred_strip T.ord.ordinary_strip h0_b
          (fun m ↦ (T.bar.step_rows_le_minRank m).trans (T.bar_minRank_le.trans hTN))
          (fun m ↦ (T.ord.step_rows_le_minRank m).trans (T.ord_minRank_le.trans hTN))
          T.bar.rowLen_zero_barred_le
          (fun m ↦ by
            have := T.bar.card_step m
            have hlt : R.barred.rowLen 0 - 1 - (m : ℕ) < R.barred.rowLen 0 := by
              have := m.isLt; dsimp only [K_b] at *; omega
            have := colLen_pos_of_lt_rowLen_zero hlt; omega)
          (fun m ↦ by
            have := T.bar.card_step m
            have := colLen_barred_lt_of_minRank_le hR ho (R.barred.rowLen 0 - 1 - (m : ℕ)); omega)
          (fun m ↦ by
            have := T.ord.card_step m
            have := colLen_pos_of_lt_rowLen_zero m.isLt; omega)).mpr
          ⟨T.bar.admissible, T.ord.admissible, hdom_link⟩ }⟩

private def posOfChain {P R : YoungDiagramPair} {N : ℕ}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N)
    (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0)
    (x : Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
      ColStepChain (P.toYoungDiagram N) ν.1 (R.toYoungDiagram N)) :
    {T : PairPairTableau P R // T.minRank ≤ N} :=
  let hν := x.1.2; let C := x.2
  let W₀ := P.barred.rowLen 0; let K_b := R.barred.rowLen 0; let K_o := R.ordinary.rowLen 0
  have hK_eq : (R.toYoungDiagram N).rowLen 0 = K_b + K_o := rowLen_zero_toYoungDiagram_eq hR ho
  let d : Fin (K_b + K_o + 1) → YoungDiagram := C.steps ∘ Fin.cast (congrArg (· + 1) hK_eq.symm)
  let steps_b : Fin (K_b + 1) → YoungDiagramPair :=
    fun s ↦ recoverPair N (W₀ + (s : ℕ)) (d ⟨(s : ℕ), by omega⟩)
  let steps_o : Fin (K_o + 1) → YoungDiagramPair :=
    fun t ↦ recoverPair N (W₀ + K_b) (d ⟨K_b + (t : ℕ), by omega⟩)
  have hmono_C : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
  have hcol_d : ∀ s : Fin (K_b + K_o + 1), (d s).colLen 0 ≤ N := fun s ↦
    (YoungDiagram.colLen_le_of_le (hmono_C (Fin.le_last _)) 0).trans
      ((congrArg (·.colLen 0) C.steps_last).trans_le hν)
  have hd_strip : ∀ m : Fin (K_b + K_o), (d m.succ).IsVerticalStrip (d m.castSucc) := fun m ↦
    C.strip ⟨m.1, m.isLt.trans_eq hK_eq.symm⟩
  have hst_b : ∀ m : Fin K_b,
      (d ⟨(m.succ : ℕ), by omega⟩).IsVerticalStrip (d ⟨(m.castSucc : ℕ), by omega⟩) :=
    fun m ↦ hd_strip ⟨m.1, by omega⟩
  have hst_o : ∀ t : Fin K_o,
      (d ⟨K_b + (t.succ : ℕ), by omega⟩).IsVerticalStrip
        (d ⟨K_b + (t.castSucc : ℕ), by omega⟩) := fun t ↦ by
    have h0 : (⟨K_b + t.1, by omega⟩ : Fin (K_b + K_o)).castSucc =
        ⟨K_b + (t.castSucc : ℕ), by omega⟩ := Fin.ext rfl
    have h1 : (⟨K_b + t.1, by omega⟩ : Fin (K_b + K_o)).succ =
        ⟨K_b + (t.succ : ℕ), by omega⟩ := Fin.ext (by simp [Nat.add_assoc])
    simpa [h0, h1] using hd_strip ⟨K_b + t.1, by omega⟩
  have hzero_b : steps_b 0 = P := by
    have h0d : d ⟨((0 : Fin (K_b + 1)) : ℕ), by omega⟩ = C.steps 0 := rfl
    dsimp only [steps_b]
    rw [h0d, C.steps_zero, Fin.val_zero, add_zero, ← fixedPairDiagram_eq_toYoungDiagram,
      recoverPair_fixedPairDiagram hP le_rfl]
  have h_link : steps_b (Fin.last K_b) = steps_o 0 := by dsimp only [steps_b, steps_o]; simp
  have hrows_b : ∀ m : Fin K_b,
      (steps_b m.succ).barred.colLen 0 + (steps_b m.castSucc).ordinary.colLen 0 ≤ N := fun m ↦
    recoverPair_rows_add_le fun i hi ↦ by
      have := (hst_b m).rowLen_le i
      simp only [Fin.val_succ, Fin.val_castSucc] at this hi ⊢; omega
  have hrows_o : ∀ t : Fin K_o,
      (steps_o t.castSucc).barred.colLen 0 + (steps_o t.succ).ordinary.colLen 0 ≤ N := fun t ↦
    recoverPair_rows_add_le fun i hi ↦ by
      have := (hst_o t).rowLen_le_succ i
      simp only [Fin.val_succ, Fin.val_castSucc] at this hi ⊢; omega
  have hb_strip_b : ∀ m : Fin K_b,
      (steps_b m.succ).barred.IsVerticalStrip (steps_b m.castSucc).barred := fun m ↦
    recoverPair_barred_strip fun r _ ↦ by
      have h1 := (hst_b m).rowLen_le (N - 1 - r); have h2 := (hst_b m).rowLen_le_succ (N - 1 - r)
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2 ⊢; omega
  have ho_strip_b : ∀ m : Fin K_b,
      (steps_b m.castSucc).ordinary.IsVerticalStrip (steps_b m.succ).ordinary := fun m ↦
    recoverPair_ordinary_strip fun i _ ↦ by
      have h1 := (hst_b m).rowLen_le i; have h2 := (hst_b m).rowLen_le_succ i
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2 ⊢; omega
  have hb_strip_o : ∀ t : Fin K_o,
      (steps_o t.castSucc).barred.IsVerticalStrip (steps_o t.succ).barred := fun t ↦
    recoverPair_barred_strip fun r _ ↦ by
      have h1 := (hst_o t).rowLen_le (N - 1 - r); have h2 := (hst_o t).rowLen_le_succ (N - 1 - r)
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2 ⊢; omega
  have ho_strip_o : ∀ t : Fin K_o,
      (steps_o t.succ).ordinary.IsVerticalStrip (steps_o t.castSucc).ordinary := fun t ↦
    recoverPair_ordinary_strip fun i _ ↦ by
      have h1 := (hst_o t).rowLen_le i; have h2 := (hst_o t).rowLen_le_succ i
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2 ⊢; omega
  have hcard_b : ∀ m : Fin K_b,
      (steps_b m.succ).barred.card + (steps_b m.castSucc).ordinary.card =
        (steps_b m.castSucc).barred.card + (steps_b m.succ).ordinary.card +
          R.barred.colLen (K_b - 1 - (m : ℕ)) := fun m ↦ by
    have hc1 := card_fixedPairDiagram
      (minRank_recoverPair_le N (W₀ + (m.succ : ℕ)) (d ⟨(m.succ : ℕ), by omega⟩))
      (rowLen_zero_barred_recoverPair_le N (W₀ + (m.succ : ℕ)) (d ⟨(m.succ : ℕ), by omega⟩))
    have hc0 := card_fixedPairDiagram
      (minRank_recoverPair_le N (W₀ + (m.castSucc : ℕ)) (d ⟨(m.castSucc : ℕ), by omega⟩))
      (rowLen_zero_barred_recoverPair_le N (W₀ + (m.castSucc : ℕ)) (d ⟨(m.castSucc : ℕ), by omega⟩))
    rw [fixedPairDiagram_recoverPair (hcol_d ⟨(m.succ : ℕ), by omega⟩)] at hc1
    rw [fixedPairDiagram_recoverPair (hcol_d ⟨(m.castSucc : ℕ), by omega⟩)] at hc0
    have hcd := C.card_step ⟨m.1, by omega⟩
    change (d ⟨(m.succ : ℕ), by omega⟩).card =
      (d ⟨(m.castSucc : ℕ), by omega⟩).card + (R.toYoungDiagram N).colLen m.1 at hcd
    rw [R.colLen_toYoungDiagram hR m.1, ite_eq_left_iff.mpr (fun h ↦ absurd m.isLt h)] at hcd
    have hblt := (colLen_barred_lt_of_minRank_le hR ho (K_b - 1 - (m : ℕ))).le
    have hmul : N * (W₀ + ((m : ℕ) + 1)) = N * (W₀ + (m : ℕ)) + N := by ring
    dsimp only [steps_b]; dsimp only [K_b] at hcd hblt ⊢
    simp only [Fin.val_succ, Fin.val_castSucc] at hc1 hc0 hcd ⊢; omega
  have hcard_o : ∀ t : Fin K_o,
      (steps_o t.succ).ordinary.card + (steps_o t.castSucc).barred.card =
        (steps_o t.castSucc).ordinary.card + (steps_o t.succ).barred.card +
          R.ordinary.colLen t := fun t ↦ by
    have hc1 := card_fixedPairDiagram
      (minRank_recoverPair_le N (W₀ + K_b) (d ⟨K_b + (t.succ : ℕ), by omega⟩))
      (rowLen_zero_barred_recoverPair_le N (W₀ + K_b) (d ⟨K_b + (t.succ : ℕ), by omega⟩))
    have hc0 := card_fixedPairDiagram
      (minRank_recoverPair_le N (W₀ + K_b) (d ⟨K_b + (t.castSucc : ℕ), by omega⟩))
      (rowLen_zero_barred_recoverPair_le N (W₀ + K_b) (d ⟨K_b + (t.castSucc : ℕ), by omega⟩))
    rw [fixedPairDiagram_recoverPair (hcol_d ⟨K_b + (t.succ : ℕ), by omega⟩)] at hc1
    rw [fixedPairDiagram_recoverPair (hcol_d ⟨K_b + (t.castSucc : ℕ), by omega⟩)] at hc0
    have hcd := C.card_step ⟨K_b + t.1, by omega⟩
    change (d ⟨K_b + (t.succ : ℕ), by omega⟩).card =
      (d ⟨K_b + (t.castSucc : ℕ), by omega⟩).card +
        (R.toYoungDiagram N).colLen (K_b + t.1) at hcd
    rw [R.colLen_toYoungDiagram hR (K_b + t.1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge (Nat.le_add_right _ _))),
      Nat.add_sub_cancel_left] at hcd
    dsimp only [steps_o]; omega
  have hsplice_eq : spliceDiag N W₀ steps_b steps_o = d := funext fun s ↦ by
    by_cases hs : (s : ℕ) ≤ K_b
    · let s' : Fin (K_b + 1) := ⟨s.1, Nat.lt_succ_of_le hs⟩
      have heq : s = ⟨(s' : ℕ), by omega⟩ := Fin.ext rfl
      rw [heq, spliceDiag_le]; exact fixedPairDiagram_recoverPair (hcol_d _)
    · let t' : Fin (K_o + 1) := ⟨s.1 - K_b, by have := s.isLt; omega⟩
      have heq : s = ⟨K_b + (t' : ℕ), by omega⟩ := Fin.ext (by simp [t']; omega)
      rw [heq, spliceDiag_ge h_link]; exact fixedPairDiagram_recoverPair (hcol_d _)
  have hadm := (pairPair_colStepWord_admissible_iff hb ho steps_b steps_o h_link hb_strip_b
    ho_strip_b hb_strip_o ho_strip_o (hzero_b ▸ hP) hrows_b hrows_o
    (fun s ↦ rowLen_zero_barred_recoverPair_le N _ _)
    (fun m ↦ by
      have hcb := hcard_b m; dsimp only [K_b] at hcb
      have hlt : R.barred.rowLen 0 - 1 - (m : ℕ) < R.barred.rowLen 0 := by
        have := m.isLt; dsimp only [K_b] at *; omega
      have := colLen_pos_of_lt_rowLen_zero hlt; omega)
    (fun m ↦ by
      have hcb := hcard_b m; dsimp only [K_b] at hcb
      have := colLen_barred_lt_of_minRank_le hR ho (R.barred.rowLen 0 - 1 - (m : ℕ)); omega)
    (fun t ↦ by
      have := hcard_o t; have := colLen_pos_of_lt_rowLen_zero t.isLt; omega)).mp (by
      rw [hsplice_eq]; have hC := C.admissible
      rwa [← colStepWord_cast_fin hK_eq.symm C.steps] at hC)
  let b : PairBarTableau P R.barred :=
    { steps := steps_b, steps_zero := hzero_b, barred_strip := hb_strip_b
      ordinary_strip := ho_strip_b, card_step := hcard_b, admissible := hadm.1 }
  have hb_fin : b.finalPair = steps_o 0 := (PairBarTableau.finalPair_def b).trans h_link
  let o : PairOrdTableau b.finalPair R.ordinary :=
    { steps := steps_o, steps_zero := hb_fin.symm, barred_strip := hb_strip_o
      ordinary_strip := ho_strip_o, card_step := hcard_o, admissible := hadm.2.1 }
  let mb : Fin K_b := ⟨K_b - 1, Nat.sub_lt hb Nat.one_pos⟩
  have htrans_N :
      transMinRank (b.steps mb.castSucc) b.finalPair (o.steps ⟨1, Nat.succ_lt_succ ho⟩) ≤ N := by
    have hNb := hrows_b mb
    have hNo := hrows_o ⟨0, ho⟩
    have hlast : mb.succ = Fin.last K_b := Fin.ext (by simp [mb]; omega)
    rw [hlast] at hNb
    have hb_col : b.finalPair.barred.colLen 0 = (steps_b (Fin.last K_b)).barred.colLen 0 := by
      rw [PairBarTableau.finalPair_def]
    have ho_col : (o.steps ⟨1, Nat.succ_lt_succ ho⟩).ordinary.colLen 0 =
        (steps_o ⟨1, Nat.succ_lt_succ ho⟩).ordinary.colLen 0 := rfl
    have hp_col : (b.steps mb.castSucc).ordinary.colLen 0 =
        (steps_b mb.castSucc).ordinary.colLen 0 := rfl
    rw [transMinRank_def, transBarHeight_def, transOrdHeight_def, hb_col, ho_col, hp_col]
    change (steps_b (Fin.last K_b)).barred.colLen 0 +
      (steps_b mb.castSucc).ordinary.colLen 0 ≤ N at hNb
    change (steps_o 0).barred.colLen 0 +
      (steps_o ⟨1, Nat.succ_lt_succ ho⟩).ordinary.colLen 0 ≤ N at hNo
    rw [← h_link] at hNo
    omega
  have hadm_link : Dominates 0 1
      (linkingSeq (b.steps mb.castSucc) b.finalPair (o.steps ⟨1, Nat.succ_lt_succ ho⟩) N) := by
    dsimp only [b, o]; rw [PairBarTableau.finalPair_def]; dsimp only [b, mb, K_b]; exact hadm.2.2
  have hlink_shift := (dominates_linkingSeq_iff htrans_N).mp hadm_link
  let T : PairPairTableau P R :=
    { bar := b, ord := o, linking_admissible := fun _ _ ↦ hlink_shift.1 }
  have hb_min : b.minRank ≤ N := by
    rw [PairBarTableau.minRank_def]; exact sup_le (Finset.sup_le fun m _ ↦ hrows_b m) hP
  have ho_min : o.minRank ≤ N := by
    rw [PairOrdTableau.minRank_def]
    exact sup_le (Finset.sup_le fun t _ ↦ hrows_o t) (hb_fin ▸ b.finalPair_minRank_le.trans hb_min)
  have hT_min : T.minRank ≤ N := by
    rw [PairPairTableau.minRank_def, dite_eq_left_of_eq_true (eq_true ⟨hb, ho⟩)]
    exact max_le hb_min (max_le ho_min hlink_shift.2)
  ⟨T, hT_min⟩

private theorem pos_left_inv {P R : YoungDiagramPair} {N : ℕ}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N)
    (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0)
    (x : {T : PairPairTableau P R // T.minRank ≤ N}) :
    posOfChain hP hR hb ho (posToChain hP hR hb ho x) = x := by
  rcases x with ⟨T, hTN⟩; refine Subtype.ext ?_
  let W₀ := P.barred.rowLen 0; let K_b := R.barred.rowLen 0; let K_o := R.ordinary.rowLen 0
  have hK_eq : (R.toYoungDiagram N).rowLen 0 = K_b + K_o := rowLen_zero_toYoungDiagram_eq hR ho
  have h_link : T.bar.steps (Fin.last K_b) = T.ord.steps 0 := by
    rw [← PairBarTableau.finalPair_def, T.ord.steps_zero]
  have hcast_id : ∀ s : Fin (K_b + K_o + 1),
      Fin.cast (congrArg (· + 1) hK_eq) (Fin.cast (congrArg (· + 1) hK_eq.symm) s) = s := fun s ↦ by
    simp
  have hb_eq : ∀ s : Fin (K_b + 1),
      recoverPair N (W₀ + (s : ℕ))
        (spliceDiag N W₀ T.bar.steps T.ord.steps ⟨(s : ℕ), by omega⟩) = T.bar.steps s := fun s ↦ by
    rw [spliceDiag_le]
    exact recoverPair_fixedPairDiagram
      ((T.bar.steps_minRank_le s).trans (T.bar_minRank_le.trans hTN))
      (T.bar.rowLen_zero_barred_le s)
  have ho_eq : ∀ t : Fin (K_o + 1),
      recoverPair N (W₀ + K_b)
        (spliceDiag N W₀ T.bar.steps T.ord.steps ⟨K_b + (t : ℕ), by omega⟩) = T.ord.steps t :=
    fun t ↦ by
      rw [spliceDiag_ge h_link]
      have hW_t : (T.ord.steps t).barred.rowLen 0 ≤ W₀ + K_b :=
        (YoungDiagram.rowLen_le_of_le (T.ord.barred_le_init t) 0).trans
          (PairBarTableau.finalPair_def T.bar ▸ T.bar.rowLen_zero_barred_le (Fin.last K_b))
      exact recoverPair_fixedPairDiagram
        ((T.ord.steps_minRank_le t).trans (T.ord_minRank_le.trans hTN)) hW_t
  refine pairPair_mk_eq_of_steps ?_ ?_ _ T.linking_admissible
  · exact PairBarTableau.ext <| funext fun s ↦ by
      dsimp only [posOfChain, posToChain, Function.comp_apply]; rw [hcast_id]; exact hb_eq s
  · refine funext fun t ↦ ?_
    dsimp only [posOfChain, posToChain, Function.comp_apply]; rw [hcast_id]; exact ho_eq t

private theorem pos_right_inv {P R : YoungDiagramPair} {N : ℕ}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N)
    (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0)
    (x : Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
      ColStepChain (P.toYoungDiagram N) ν.1 (R.toYoungDiagram N)) :
    posToChain hP hR hb ho (posOfChain hP hR hb ho x) = x := by
  rcases x with ⟨⟨ν, hν⟩, C⟩
  let W₀ := P.barred.rowLen 0; let K_b := R.barred.rowLen 0; let K_o := R.ordinary.rowLen 0
  have hK_eq : (R.toYoungDiagram N).rowLen 0 = K_b + K_o := rowLen_zero_toYoungDiagram_eq hR ho
  have hmono_C : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
  have hcol_C : ∀ s, (C.steps s).colLen 0 ≤ N := fun s ↦
    (YoungDiagram.colLen_le_of_le (hmono_C (Fin.le_last s)) 0).trans
      ((congrArg (·.colLen 0) C.steps_last).trans_le hν)
  have hlast_eq : fixedPairDiagram N (W₀ + K_b)
      (recoverPair N (W₀ + K_b) (C.steps (Fin.cast (congrArg (· + 1) hK_eq.symm)
        ⟨K_b + K_o, by omega⟩))) = ν := by
    have hfin : Fin.cast (congrArg (· + 1) hK_eq.symm) ⟨K_b + K_o, by omega⟩ =
        Fin.last ((R.toYoungDiagram N).rowLen 0) := Fin.ext hK_eq.symm
    rw [fixedPairDiagram_recoverPair (hcol_C _), hfin, C.steps_last]
  have hfst_eq : (posToChain hP hR hb ho (posOfChain hP hR hb ho ⟨⟨ν, hν⟩, C⟩)).1.1 = ν := by
    dsimp only [posToChain, posOfChain]
    rw [PairPairTableau.finalPair_def, PairOrdTableau.finalPair_def]; exact hlast_eq
  refine Sigma.ext (Subtype.ext hfst_eq) ?_
  have hC_eq : ∀ {ν' : YoungDiagram} (hν' : ν' = ν)
      (C' : ColStepChain (P.toYoungDiagram N) ν' (R.toYoungDiagram N)),
      C'.steps = C.steps → C' ≍ C := by
    rintro _ rfl C' hst; exact heq_of_eq (ColStepChain.ext hst)
  refine hC_eq hfst_eq _ (funext fun s ↦ ?_)
  dsimp only [posToChain, posOfChain, Function.comp_apply]
  set s' := Fin.cast (congrArg (· + 1) hK_eq) s
  by_cases hs : (s' : ℕ) ≤ K_b
  · let sb : Fin (K_b + 1) := ⟨s'.1, Nat.lt_succ_of_le hs⟩
    have heq : s' = ⟨(sb : ℕ), by omega⟩ := Fin.ext rfl
    rw [heq, spliceDiag_le, fixedPairDiagram_recoverPair (hcol_C _)]; congr 1
  · let to' : Fin (K_o + 1) := ⟨s'.1 - K_b, by have := s'.isLt; omega⟩
    have heq : s' = ⟨K_b + (to' : ℕ), by omega⟩ := Fin.ext (by simp [to']; omega)
    have h_link : recoverPair N (W₀ + K_b)
        (C.steps (Fin.cast (congrArg (· + 1) hK_eq.symm) ⟨K_b, by omega⟩)) =
        recoverPair N (W₀ + K_b)
          (C.steps (Fin.cast (congrArg (· + 1) hK_eq.symm) ⟨K_b + 0, by omega⟩)) := rfl
    rw [heq, spliceDiag_ge h_link, fixedPairDiagram_recoverPair (hcol_C _)]
    have hs_gt : K_b < (s : ℕ) := by simpa [s'] using Nat.lt_of_not_ge hs
    refine congrArg C.steps (Fin.ext ?_)
    simp only [Fin.val_cast, to', s']
    omega

private def pairPairTableauFixedEquivPos {P R : YoungDiagramPair} {N : ℕ}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N)
    (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0) :
    {T : PairPairTableau P R // T.minRank ≤ N} ≃
      Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
        ColStepChain (P.toYoungDiagram N) ν.1 (R.toYoungDiagram N) where
  toFun := posToChain hP hR hb ho
  invFun := posOfChain hP hR hb ho
  left_inv := pos_left_inv hP hR hb ho
  right_inv := pos_right_inv hP hR hb ho

private theorem pairPairTableauFixedEquivPos_fst {P R : YoungDiagramPair} {N : ℕ}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N)
    (hb : 0 < R.barred.rowLen 0) (ho : 0 < R.ordinary.rowLen 0)
    (x : {T : PairPairTableau P R // T.minRank ≤ N}) :
    (pairPairTableauFixedEquivPos hP hR hb ho x).1.1 =
      fixedPairDiagram N (P.barred.rowLen 0 + R.barred.rowLen 0) x.1.finalPair := rfl

/-- **Fixed-$N$ Bijection for Pair-by-Pair Multiplication (Algorithm 5)**: for every
$N \ge \max(N_{\min}(P), N_{\min}(R))$, semitableau pairs `T : PairPairTableau P R` with
`T.minRank ≤ N` biject with $N$-row column-step chains
`ColStepChain (P.toYoungDiagram N) ν (R.toYoungDiagram N)`. -/
def pairPairTableauFixedEquiv {P R : YoungDiagramPair} {N : ℕ}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) :
    {T : PairPairTableau P R // T.minRank ≤ N} ≃
      Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
        ColStepChain (P.toYoungDiagram N) ν.1 (R.toYoungDiagram N) :=
  if ho0 : R.ordinary.rowLen 0 = 0 then
    have hbot : R.ordinary = ⊥ := eq_bot_of_rowLen_zero ho0
    have hμ : R.barred.colLen 0 ≤ N := by rw [YoungDiagramPair.minRank_def] at hR; omega
    let eR : (Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
          ColStepChain (P.toYoungDiagram N) ν.1 (barredDiagram N R.barred)) ≃
        (Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
          ColStepChain (P.toYoungDiagram N) ν.1 (R.toYoungDiagram N)) :=
      Equiv.sigmaCongrRight fun _ ↦ castColStepChain (toYoungDiagram_eq_barredDiagram hbot).symm
    ((pairPairEquivBarOfOrdinaryZero ho0 N).trans (pairBarTableauFixedEquiv hP hμ)).trans eR
  else if hb0 : R.barred.rowLen 0 = 0 then
    have hbot : R.barred = ⊥ := eq_bot_of_rowLen_zero hb0
    let eR : (Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
          ColStepChain (P.toYoungDiagram N) ν.1 R.ordinary) ≃
        (Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
          ColStepChain (P.toYoungDiagram N) ν.1 (R.toYoungDiagram N)) :=
      Equiv.sigmaCongrRight fun _ ↦ castColStepChain (toYoungDiagram_eq_ordinary hR hbot).symm
    ((pairPairEquivOrdOfBarredZero hb0 N).trans (pairOrdTableauFixedEquiv hP)).trans eR
  else pairPairTableauFixedEquivPos hP hR (Nat.pos_of_ne_zero hb0) (Nat.pos_of_ne_zero ho0)

/-- For every $N \ge \max(N_{\min}(P), N_{\min}(R), N_{\min}(Q))$, the rank-$N$ pair-by-pair
multiplicity `pairPairMultiplicity P R Q N` (Algorithm 5) equals the Littlewood–Richardson
coefficient on `fixedPairDiagram N (P.barred.rowLen 0 + R.barred.rowLen 0) Q` for
`(P.toYoungDiagram N) ⊗ (R.toYoungDiagram N)`. -/
theorem pairPairMultiplicity_eq_natCard_lrTableau {P R Q : YoungDiagramPair} {N : ℕ}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) (hQ : Q.minRank ≤ N) :
    pairPairMultiplicity P R Q N =
      if Q.barred.rowLen 0 ≤ P.barred.rowLen 0 + R.barred.rowLen 0 then
        Nat.card (LRTableau (P.toYoungDiagram N)
          (fixedPairDiagram N (P.barred.rowLen 0 + R.barred.rowLen 0) Q) (R.toYoungDiagram N))
      else 0 := by
  by_cases ho0 : R.ordinary.rowLen 0 = 0
  · have hbot : R.ordinary = ⊥ := eq_bot_of_rowLen_zero ho0
    have hμ : R.barred.colLen 0 ≤ N := by rw [YoungDiagramPair.minRank_def] at hR; omega
    rw [pairPairMultiplicity_bot_ordinary P R Q hbot,
      pairBarMultiplicity_eq_natCard_lrTableau hP hμ hQ, toYoungDiagram_eq_barredDiagram hbot]
  · by_cases hb0 : R.barred.rowLen 0 = 0
    · have hbot : R.barred = ⊥ := eq_bot_of_rowLen_zero hb0
      rw [pairPairMultiplicity_bot_barred P R Q hbot,
        pairOrdMultiplicity_eq_natCard_lrTableau hP hQ, hb0, add_zero,
        toYoungDiagram_eq_ordinary hR hbot]
    · have hb : 0 < R.barred.rowLen 0 := Nat.pos_of_ne_zero hb0
      have ho : 0 < R.ordinary.rowLen 0 := Nat.pos_of_ne_zero ho0
      set Wb := P.barred.rowLen 0 + R.barred.rowLen 0
      let eqv := pairPairTableauFixedEquivPos hP hR hb ho
      have heqv_fst : ∀ x : {T : PairPairTableau P R // T.minRank ≤ N},
          (eqv x).1.1 = fixedPairDiagram N Wb x.1.finalPair :=
        pairPairTableauFixedEquivPos_fst hP hR hb ho
      have hfin_W : ∀ T : PairPairTableau P R, T.finalPair.barred.rowLen 0 ≤ Wb := fun T ↦ by
        rw [PairPairTableau.finalPair_def, PairOrdTableau.finalPair_def]
        exact (YoungDiagram.rowLen_le_of_le (T.ord.barred_le_init (Fin.last _)) 0).trans
          (PairBarTableau.finalPair_def T.bar ▸ T.bar.rowLen_zero_barred_le (Fin.last _))
      by_cases hW : Q.barred.rowLen 0 ≤ Wb
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hW h, ← natCard_colStepChain, pairPairMultiplicity]
        let toChain : {T : PairPairTableau P R // T.minRank ≤ N ∧ T.finalPair = Q} →
            ColStepChain (P.toYoungDiagram N) (fixedPairDiagram N Wb Q) (R.toYoungDiagram N) :=
          fun ⟨T, hTN, hfin⟩ ↦
            let C := (eqv ⟨T, hTN⟩).2
            { steps := C.steps, steps_zero := C.steps_zero
              steps_last := C.steps_last.trans ((heqv_fst ⟨T, hTN⟩).trans
                (congrArg (fixedPairDiagram N Wb) hfin))
              strip := C.strip, card_step := C.card_step, admissible := C.admissible }
        refine Nat.card_congr (Equiv.ofBijective toChain
          ⟨fun ⟨T₁, h₁, hfin₁⟩ ⟨T₂, h₂, hfin₂⟩ heq ↦ ?_, fun C ↦ ?_⟩)
        · let s₁ := eqv ⟨T₁, h₁⟩; let s₂ := eqv ⟨T₂, h₂⟩
          have hν_eq : s₁.1 = s₂.1 := Subtype.ext <| (heqv_fst ⟨T₁, h₁⟩).trans
            ((congrArg (fixedPairDiagram N Wb) (hfin₁.trans hfin₂.symm)).trans
              (heqv_fst ⟨T₂, h₂⟩).symm)
          have hSigma : s₁ = s₂ := by
            have hC_eq : ∀ {ν₁ ν₂ : {ν : YoungDiagram // ν.colLen 0 ≤ N}}, ν₁ = ν₂ →
                ∀ (C₁ : ColStepChain (P.toYoungDiagram N) ν₁.1 (R.toYoungDiagram N))
                  (C₂ : ColStepChain (P.toYoungDiagram N) ν₂.1 (R.toYoungDiagram N)),
                  C₁.steps = C₂.steps →
                  (⟨ν₁, C₁⟩ : Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
                    ColStepChain (P.toYoungDiagram N) ν.1 (R.toYoungDiagram N)) = ⟨ν₂, C₂⟩ := by
              rintro ν₁ ν₂ hν C₁ C₂ hs; cases hν; exact congrArg (Sigma.mk ν₁) (ColStepChain.ext hs)
            exact hC_eq hν_eq s₁.2 s₂.2 (congrArg ColStepChain.steps heq)
          exact Subtype.ext (congrArg (fun x : {T : PairPairTableau P R // T.minRank ≤ N} ↦ x.1)
            (eqv.injective hSigma))
        · let x : Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
              ColStepChain (P.toYoungDiagram N) ν.1 (R.toYoungDiagram N) :=
            ⟨⟨fixedPairDiagram N Wb Q, colLen_zero_fixedPairDiagram_le N Wb Q⟩, C⟩
          obtain ⟨y, hy_eq⟩ : ∃ y, eqv y = x := ⟨eqv.symm x, eqv.apply_symm_apply x⟩
          have hy_fin : y.1.finalPair = Q := by
            have hfst : fixedPairDiagram N Wb y.1.finalPair = fixedPairDiagram N Wb Q :=
              (heqv_fst y).symm.trans (congrArg (fun z ↦ z.1.1) hy_eq)
            rw [← recoverPair_fixedPairDiagram (y.1.finalPair_minRank_le.trans y.2) (hfin_W y.1),
              hfst, recoverPair_fixedPairDiagram hQ hW]
          refine ⟨⟨y.1, y.2, hy_fin⟩, ColStepChain.ext ?_⟩
          have hst : ∀ {ν₁ ν₂ : YoungDiagram}
              {C₁ : ColStepChain (P.toYoungDiagram N) ν₁ (R.toYoungDiagram N)}
              {C₂ : ColStepChain (P.toYoungDiagram N) ν₂ (R.toYoungDiagram N)},
              ν₁ = ν₂ → C₁ ≍ C₂ → C₁.steps = C₂.steps := by
            rintro _ _ C₁ C₂ rfl hheq; exact congrArg ColStepChain.steps (eq_of_heq hheq)
          have hy_eta : (⟨y.1, y.2⟩ : {T : PairPairTableau P R // T.minRank ≤ N}) = y := rfl
          change (eqv ⟨y.1, y.2⟩).2.steps = C.steps; rw [hy_eta]
          exact hst (congrArg (fun z ↦ z.1) (Sigma.ext_iff.mp hy_eq).1) (Sigma.ext_iff.mp hy_eq).2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW, pairPairMultiplicity]
        have : IsEmpty {T : PairPairTableau P R // T.minRank ≤ N ∧ T.finalPair = Q} :=
          ⟨fun ⟨T, _, hfin⟩ ↦ hW (hfin ▸ hfin_W T)⟩
        simp

end Papers.arxiv_2507_22981
