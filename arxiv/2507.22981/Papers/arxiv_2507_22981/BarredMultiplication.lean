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
public import Papers.arxiv_2507_22981.AppendixC
public import Papers.arxiv_2507_22981.PairOrdMultiplication

/-!
# Multiplying a Young Diagram Pair by a Barred Young Diagram

This module formalizes Section 5.2 and its equivalence with
fixed-$N$ negative-label column multiplication from Appendix C for *An $N$-independent tensor
decomposition for
$\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan Keppeler, Malin Sjodahl, and Bernanda Telalovic
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.pairBarColWord`, `PairBarTableau`, `pairBarMultiplicity`,
  `pairBarActiveSupport`: semitableau pairs for multiplying a Young diagram pair $P$ by a barred
  Young diagram $\overline{\mu}$, tracking minimum rank $N_{\min}$.
* `Papers.arxiv_2507_22981.pairBarTableauFixedEquiv`,
  `pairBarMultiplicity_eq_natCard_lrTableau`: exact bijection between semitableau pairs of rank
  $\le N$ and fixed-$N$ column-step chains for `barredDiagram N μ`.
* `Papers.arxiv_2507_22981.nonempty_equiv_tprod_rationalWeylRep_pairBar`,
  `unitaryWeylChar_mul_dual_eq_sum_pairBarMultiplicity`,
  `specialUnitaryWeylChar_mul_barred_eq_sum_pairBarMultiplicity`: general-$N$ tensor product
  decomposition formulas for $\mathrm{GL}(N, \mathbb{C})$, $\mathrm{U}(N)$, and $\mathrm{SU}(N)$.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Section 5.2, Algorithm 4.
  - Appendix C: equivalence of barred and negative-label
    column sequences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset MvPolynomial TauCeti

/-! ### Pair-by-barred reading words and admissibility equivalence -/

/-- Column reading word of a pair-by-barred step chain `steps`: barred boxes are read bottom-to-top
and left-to-right across barred columns (`W_b - 1` down to `0`), followed by dashed ordinary
removals read bottom-to-top and left-to-right (`0` up to `W_o - 1`). -/
def pairBarColWord {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (steps : Fin (K + 1) → YoungDiagramPair) : List L :=
  let Wb := (steps (Fin.last K)).barred.rowLen 0
  let Hb := (steps (Fin.last K)).barred.colLen 0
  let Wo := (steps 0).ordinary.rowLen 0
  let Ho := (steps 0).ordinary.colLen 0
  ((List.range Wb).reverse.flatMap fun c ↦
    (List.range Hb).flatMap fun r ↦
      (List.finRange K).flatMap fun m ↦
        if (steps m.castSucc).barred.rowLen r ≤ c ∧
            c < (steps m.succ).barred.rowLen r then [lbl m] else []) ++
  ((List.range Wo).flatMap fun c' ↦
    (List.range Ho).reverse.flatMap fun i ↦
      (List.finRange K).flatMap fun m ↦
        if (steps m.succ).ordinary.rowLen i ≤ c' ∧
            c' < (steps m.castSucc).ordinary.rowLen i then [lbl m] else [])

theorem pairBarColWord_def {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (steps : Fin (K + 1) → YoungDiagramPair) :
    pairBarColWord lbl steps =
      ((List.range ((steps (Fin.last K)).barred.rowLen 0)).reverse.flatMap fun c ↦
        (List.range ((steps (Fin.last K)).barred.colLen 0)).flatMap fun r ↦
          (List.finRange K).flatMap fun m ↦
            if (steps m.castSucc).barred.rowLen r ≤ c ∧
                c < (steps m.succ).barred.rowLen r then [lbl m] else []) ++
      ((List.range ((steps 0).ordinary.rowLen 0)).flatMap fun c' ↦
        (List.range ((steps 0).ordinary.colLen 0)).reverse.flatMap fun i ↦
          (List.finRange K).flatMap fun m ↦
            if (steps m.succ).ordinary.rowLen i ≤ c' ∧
                c' < (steps m.castSucc).ordinary.rowLen i then [lbl m] else []) := by rfl

private theorem dominates_of_not_mem {L : Type*} [DecidableEq L] {x y : L} {w : List L}
    (hy : y ∉ w) : Dominates x y w := dominates_iff.mpr fun p hp ↦ by
  rw [List.count_eq_zero_of_not_mem (fun h ↦ hy (hp.subset h))]; exact Nat.zero_le _

private theorem isAdmissibleSeq_iff_succ_dominates {w : List ℕ} {K : ℕ}
    (hbounds : ∀ a ∈ w, 1 ≤ a ∧ a ≤ K)
    (hdown : ∀ m : ℕ, 1 ≤ m → m + 1 ∈ w → m ∈ w) :
    IsAdmissibleSeq w ↔ ∀ m : ℕ, m + 1 < K → Dominates (m + 1) (m + 2) w := by
  rw [isAdmissibleSeq_iff]
  constructor
  · intro hw m hm
    by_cases hm2 : m + 2 ∈ w
    · have hm1 : m + 1 ∈ w := hdown (m + 1) (Nat.le_add_left 1 m) hm2
      exact dominates_iff.mpr fun p hp ↦ hw (m + 1) (m + 2) (by omega) hm1 hm2 p hp
    · exact dominates_of_not_mem hm2
  · intro h j k hjk hj hk p hp
    have hj1 : 1 ≤ j := (hbounds j hj).1
    have hkK : k ≤ K := (hbounds k hk).2
    have hdom : ∀ d : ℕ, j + d ≤ K → Dominates j (j + d) w := by
      intro d hd
      induction d with
      | zero => simp [dominates_iff]
      | succ d ih =>
        have hstep := h (j + d - 1) (by omega)
        rw [show j + d - 1 + 1 = j + d by omega, show j + d - 1 + 2 = j + (d + 1) by omega]
          at hstep
        exact dominates_trans (ih (by omega)) hstep
    simpa [Nat.add_sub_of_le hjk.le] using dominates_iff.mp (hdom (k - j) (by omega)) p hp

private theorem isAdmissibleSeq_rev_iff_dominates {w : List ℕ} {K : ℕ}
    (hbounds : ∀ a ∈ w, 1 ≤ a ∧ a ≤ K)
    (hdown : ∀ m : ℕ, 1 ≤ m → m + 1 ∈ w → m ∈ w) :
    IsAdmissibleSeq w ↔ ∀ m : ℕ, m + 1 < K → Dominates (K - (m + 1)) (K - m) w := by
  rw [isAdmissibleSeq_iff_succ_dominates hbounds hdown]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have hlt : K - (m + 2) + 1 < K := by omega
    simpa [show K - (m + 2) + 1 = K - (m + 1) by omega,
      show K - (m + 2) + 2 = K - m by omega] using h (K - (m + 2)) hlt
  · have hlt : K - (m + 2) + 1 < K := by omega
    simpa [show K - (K - (m + 2) + 1) = m + 1 by omega,
      show K - (K - (m + 2)) = m + 2 by omega] using h (K - (m + 2)) hlt

private theorem dec_twoStep_finRange {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (u : Fin (K + 1) → YoungDiagram) (_hanti : Antitone u) {m : ℕ} (hm : m + 1 < K)
    (i c : ℕ) :
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let j1 : Fin K := ⟨m + 1, hm⟩
    ((List.finRange K).flatMap fun n ↦
      if (u n.succ).rowLen i ≤ c ∧ c < (u n.castSucc).rowLen i then
        if n = j1 ∨ n = j0 then [lbl n] else []
      else []) =
    if (u j1.succ).rowLen i ≤ c ∧ c < (u j1.castSucc).rowLen i then [lbl j1]
    else if (u j0.succ).rowLen i ≤ c ∧ c < (u j0.castSucc).rowLen i then [lbl j0]
    else [] := by
  intro j0 j1
  have hj01 : j0 < j1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
  have hmid : (u j1.castSucc).rowLen i = (u j0.succ).rowLen i := rfl
  have haux : ∀ l : List (Fin K), l.Nodup →
      (l.flatMap fun n ↦
        if (u n.succ).rowLen i ≤ c ∧ c < (u n.castSucc).rowLen i then
          if n = j1 ∨ n = j0 then [lbl n] else []
        else []) =
      if j1 ∈ l ∧ (u j1.succ).rowLen i ≤ c ∧ c < (u j1.castSucc).rowLen i then [lbl j1]
      else if j0 ∈ l ∧ (u j0.succ).rowLen i ≤ c ∧ c < (u j0.castSucc).rowLen i then [lbl j0]
      else [] := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a as ih =>
      obtain ⟨hna, hlas⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons, ih hlas]
      by_cases ha1 : a = j1
      · subst ha1
        by_cases hc1 : (u j1.succ).rowLen i ≤ c ∧ c < (u j1.castSucc).rowLen i
        · have hc0 : ¬ ((u j0.succ).rowLen i ≤ c ∧ c < (u j0.castSucc).rowLen i) := by omega
          simp [hc1, hc0, hna]
        · simp [hc1, hna, hj01.ne]
      · by_cases ha0 : a = j0
        · subst ha0
          by_cases hc0 : (u j0.succ).rowLen i ≤ c ∧ c < (u j0.castSucc).rowLen i
          · have hc1 : ¬ ((u j1.succ).rowLen i ≤ c ∧ c < (u j1.castSucc).rowLen i) := by omega
            simp [hc0, hc1, hna]
          · simp [hc0, hna, hj01.ne']
        · simp [ha1, ha0, Ne.symm ha1, Ne.symm ha0]
  simpa [List.mem_finRange] using haux (List.finRange K) (List.nodup_finRange K)

private theorem inc_twoStep_finRange {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (d : Fin (K + 1) → YoungDiagram) (_hmono : Monotone d) {m : ℕ} (hm : m + 1 < K)
    (i c : ℕ) :
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let j1 : Fin K := ⟨m + 1, hm⟩
    ((List.finRange K).flatMap fun n ↦
      if (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i then
        if n = j0 ∨ n = j1 then [lbl n] else []
      else []) =
    if (d j0.castSucc).rowLen i ≤ c ∧ c < (d j0.succ).rowLen i then [lbl j0]
    else if (d j1.castSucc).rowLen i ≤ c ∧ c < (d j1.succ).rowLen i then [lbl j1]
    else [] := by
  intro j0 j1
  have hj01 : j0 < j1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
  have hmid : (d j1.castSucc).rowLen i = (d j0.succ).rowLen i := rfl
  have haux : ∀ l : List (Fin K), l.Nodup →
      (l.flatMap fun n ↦
        if (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i then
          if n = j0 ∨ n = j1 then [lbl n] else []
        else []) =
      if j0 ∈ l ∧ (d j0.castSucc).rowLen i ≤ c ∧ c < (d j0.succ).rowLen i then [lbl j0]
      else if j1 ∈ l ∧ (d j1.castSucc).rowLen i ≤ c ∧ c < (d j1.succ).rowLen i then [lbl j1]
      else [] := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a as ih =>
      obtain ⟨hna, hlas⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons, ih hlas]
      by_cases ha0 : a = j0
      · subst ha0
        by_cases hc0 : (d j0.castSucc).rowLen i ≤ c ∧ c < (d j0.succ).rowLen i
        · have hc1 : ¬ ((d j1.castSucc).rowLen i ≤ c ∧ c < (d j1.succ).rowLen i) := by omega
          simp [hc0, hc1, hna]
        · simp [hc0, hna, hj01.ne']
      · by_cases ha1 : a = j1
        · subst ha1
          by_cases hc1 : (d j1.castSucc).rowLen i ≤ c ∧ c < (d j1.succ).rowLen i
          · have hc0 : ¬ ((d j0.castSucc).rowLen i ≤ c ∧ c < (d j0.succ).rowLen i) := by omega
            simp [hc1, hc0, hna]
          · simp [hc1, hna, hj01.ne]
        · simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1]
  simpa [List.mem_finRange] using haux (List.finRange K) (List.nodup_finRange K)

private theorem pairBarColWord_eq_decColWord {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (steps : Fin (K + 1) → YoungDiagramPair) {N M : ℕ}
    (hbar : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₁).barred ≤ (steps s₂).barred)
    (hord : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₂).ordinary ≤ (steps s₁).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hM : (steps (Fin.last K)).barred.rowLen 0 ≤ M) :
    let u : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N M (steps s)
    pairBarColWord lbl steps =
      (List.range (M + (steps 0).ordinary.rowLen 0)).flatMap fun c' ↦
        (List.range N).reverse.flatMap fun i ↦
          (List.finRange K).flatMap fun m ↦
            if (u m.succ).rowLen i ≤ c' ∧ c' < (u m.castSucc).rowLen i then [lbl m] else [] := by
  intro u
  set Wb := (steps (Fin.last K)).barred.rowLen 0
  set Hb := (steps (Fin.last K)).barred.colLen 0
  set Wo := (steps 0).ordinary.rowLen 0
  set Ho := (steps 0).ordinary.colLen 0
  have hHb_le : Hb ≤ N := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · have : (Fin.last 0 : Fin 1) = 0 := rfl
      dsimp only [Hb]; rw [this]; rw [YoungDiagramPair.minRank_def] at h0; omega
    · have := hN ⟨K - 1, Nat.sub_lt hKpos Nat.one_pos⟩
      have hs : (⟨K - 1, Nat.sub_lt hKpos Nat.one_pos⟩ : Fin K).succ = Fin.last K := by
        ext; simp; omega
      dsimp only [Hb]; rw [hs] at this; omega
  have hHo_le : Ho ≤ N := by rw [YoungDiagramPair.minRank_def] at h0; dsimp only [Ho]; omega
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hHb0 : (steps (Fin.last K)).barred.colLen 0 = 0 := Nat.eq_zero_of_le_zero hHb_le
    have hHo0 : (steps 0).ordinary.colLen 0 = 0 := Nat.eq_zero_of_le_zero hHo_le
    have hflat : ∀ l : List ℕ, (l.flatMap fun _ ↦ ([] : List L)) = [] :=
      fun l ↦ List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl
    simp [pairBarColWord_def, hHb0, hHo0, hflat]
  rw [pairBarColWord_def, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  · have hbar_pad : (List.range Wb).reverse.flatMap (fun c ↦
        (List.range Hb).flatMap fun r ↦ (List.finRange K).flatMap fun m ↦
          if (steps m.castSucc).barred.rowLen r ≤ c ∧
              c < (steps m.succ).barred.rowLen r then [lbl m] else []) =
        (List.range M).reverse.flatMap fun c ↦
          (List.range N).flatMap fun r ↦ (List.finRange K).flatMap fun m ↦
            if (steps m.castSucc).barred.rowLen r ≤ c ∧
                c < (steps m.succ).barred.rowLen r then [lbl m] else [] := by
      rw [← flatMap_reverse_range_eq_of_le _ hM fun c hc _ ↦
        List.flatMap_eq_nil_iff.mpr fun r _ ↦ List.flatMap_eq_nil_iff.mpr fun m _ ↦
          ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by
            have := YoungDiagram.rowLen_le_of_le (hbar (Fin.le_last m.succ)) r
            have := (steps (Fin.last K)).barred.rowLen_anti 0 r (Nat.zero_le r); omega]
      refine List.flatMap_congr fun c _ ↦
        (flatMap_range_eq_of_le _ hHb_le fun r hr _ ↦
          List.flatMap_eq_nil_iff.mpr fun m _ ↦ ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by
            have := (steps (Fin.last K)).barred.rowLen_eq_zero_of_colLen_le hr
            have := YoungDiagram.rowLen_le_of_le (hbar (Fin.le_last m.succ)) r; omega).symm
    dsimp only [Wb, Hb] at hbar_pad; rw [hbar_pad]
    rcases Nat.eq_zero_or_pos M with rfl | _
    · simp
    · have hrevM : (List.range M).reverse = (List.range M).map fun c' ↦ M - 1 - c' :=
        List.ext_getElem (by simp) fun j _ _ ↦ by simp
      have hrevN : (List.range N).reverse = (List.range N).map fun r ↦ N - 1 - r :=
        List.ext_getElem (by simp) fun j _ _ ↦ by simp
      rw [hrevM, List.flatMap_map]
      refine List.flatMap_congr fun c' hc' ↦ ?_
      have hc'M : c' < M := List.mem_range.mp hc'
      rw [hrevN, List.flatMap_map]
      refine List.flatMap_congr fun r hr ↦ List.flatMap_congr fun m _ ↦ ?_
      have hrN : r < N := List.mem_range.mp hr
      have hiN : N - 1 - r < N := by omega
      have hsub_r : N - 1 - (N - 1 - r) = r := by omega
      have hm_le : (steps m.succ).barred.rowLen r ≤ M :=
        ((steps m.succ).barred.rowLen_anti 0 r (Nat.zero_le _)).trans
          ((YoungDiagram.rowLen_le_of_le (hbar (Fin.le_last m.succ)) 0).trans hM)
      have hm_cast : (steps m.castSucc).barred.rowLen r ≤ M :=
        (YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) r).trans hm_le
      refine if_congr ?_ rfl rfl
      rw [rowLen_fixedPairDiagram_of_lt _ hiN, rowLen_fixedPairDiagram_of_lt _ hiN, hsub_r]
      constructor
      · intro ⟨h1, h2⟩
        have hr_lt := YoungDiagram.lt_colLen_zero_of_mem
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < (steps m.succ).barred.rowLen r))
        have ho_le : (steps m.castSucc).ordinary.colLen 0 ≤ N - 1 - r := by have := hN m; omega
        have ho0 := (steps m.castSucc).ordinary.rowLen_eq_zero_of_colLen_le ho_le
        have ho1 := YoungDiagram.rowLen_le_of_le (hord m.castSucc_le_succ) (N - 1 - r)
        omega
      · intro ⟨h1, h2⟩
        have hb_pos : 0 < (steps m.succ).barred.rowLen r := by
          have := YoungDiagram.rowLen_le_of_le (hord m.castSucc_le_succ) (N - 1 - r)
          omega
        have hr_lt := YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hb_pos)
        have ho_le : (steps m.castSucc).ordinary.colLen 0 ≤ N - 1 - r := by have := hN m; omega
        have ho0 := (steps m.castSucc).ordinary.rowLen_eq_zero_of_colLen_le ho_le
        have ho1 := YoungDiagram.rowLen_le_of_le (hord m.castSucc_le_succ) (N - 1 - r)
        omega
  · dsimp only [Ho] at hHo_le
    refine List.flatMap_congr fun c₀ _ ↦
      (flatMap_reverse_range_eq_of_le _ hHo_le fun i hi _ ↦
        List.flatMap_eq_nil_iff.mpr fun m _ ↦ ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by
          have := (steps 0).ordinary.rowLen_eq_zero_of_colLen_le hi
          have := YoungDiagram.rowLen_le_of_le (hord (Fin.zero_le m.castSucc)) i; omega).symm.trans
        (List.flatMap_congr fun i hi ↦ List.flatMap_congr fun m _ ↦ ?_)
    have hiN : i < N := List.mem_range.mp (List.mem_reverse.mp hi)
    refine if_congr ?_ rfl rfl
    rw [rowLen_fixedPairDiagram_of_lt _ hiN, rowLen_fixedPairDiagram_of_lt _ hiN]
    have hm_le : (steps m.succ).barred.rowLen (N - 1 - i) ≤ M :=
      ((steps m.succ).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans
        ((YoungDiagram.rowLen_le_of_le (hbar (Fin.le_last m.succ)) 0).trans hM)
    have hm_cast : (steps m.castSucc).barred.rowLen (N - 1 - i) ≤ M :=
      (YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) _).trans hm_le
    constructor
    · intro ⟨h1, h2⟩
      have hi_lt := YoungDiagram.lt_colLen_zero_of_mem
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < (steps m.castSucc).ordinary.rowLen i))
      have hb_le : (steps m.succ).barred.colLen 0 ≤ N - 1 - i := by have := hN m; omega
      have hb1 := (steps m.succ).barred.rowLen_eq_zero_of_colLen_le hb_le
      have hb0 := YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) (N - 1 - i)
      omega
    · intro ⟨h1, h2⟩
      have ho_pos : 0 < (steps m.castSucc).ordinary.rowLen i := by
        have := YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) (N - 1 - i)
        omega
      have hi_lt := YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr ho_pos)
      have hb_le : (steps m.succ).barred.colLen 0 ≤ N - 1 - i := by have := hN m; omega
      have hb1 := (steps m.succ).barred.rowLen_eq_zero_of_colLen_le hb_le
      have hb0 := YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) (N - 1 - i)
      omega

private theorem colStepWord_filter_two {K : ℕ} (d : Fin (K + 1) → YoungDiagram)
    (hmono : Monotone d) {N W : ℕ} (hN : ∀ s, (d s).colLen 0 ≤ N)
    (hW : ∀ s, (d s).rowLen 0 ≤ W) {m : ℕ} (hm : m + 1 < K) :
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let j1 : Fin K := ⟨m + 1, hm⟩
    ((colStepWord (fun n : Fin K ↦ (n : ℕ) + 1) d).filter fun z ↦
      decide (z = m + 1 ∨ z = m + 2)) =
    twoStepColWord (m + 1) (m + 2) (d j0.castSucc) (d j0.succ) (d j1.succ) := by
  intro j0 j1
  rw [colStepWord_eq_pad (fun n : Fin K ↦ (n : ℕ) + 1) d hmono (hW _) (hN _),
    List.filter_flatMap]
  have hpad2 : twoStepColWord (m + 1) (m + 2) (d j0.castSucc) (d j0.succ) (d j1.succ) =
      (List.range W).flatMap fun c ↦ (List.range N).reverse.flatMap fun i ↦
        if (d j0.castSucc).rowLen i ≤ c ∧ c < (d j0.succ).rowLen i then [m + 1]
        else if (d j1.castSucc).rowLen i ≤ c ∧ c < (d j1.succ).rowLen i then [m + 2]
        else [] :=
    twoStepColWord_eq_pad (m + 1) (m + 2) (d j0.castSucc) (d j0.succ) (d j1.succ)
      (hW j1.succ) (hN j1.succ) (hmono j0.castSucc_le_succ) (hmono j1.castSucc_le_succ)
  rw [hpad2]
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [List.filter_flatMap]
  have hflt : ((List.finRange K).flatMap fun n : Fin K ↦
      (if (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i then [(n : ℕ) + 1] else []).filter
        fun z ↦ decide (z = m + 1 ∨ z = m + 2)) =
      (List.finRange K).flatMap fun n : Fin K ↦
        if (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i then
          if n = j0 ∨ n = j1 then [(n : ℕ) + 1] else []
        else [] := by
    refine List.flatMap_congr fun n _ ↦ ?_
    by_cases hc : (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i
    · by_cases hn : n = j0 ∨ n = j1
      · simp only [hc, hn, ↓reduceIte]
        rcases hn with rfl | rfl <;> simp [j0, j1]
      · have hne1 : (n : ℕ) ≠ m := fun h ↦ hn (Or.inl (Fin.ext (by simp [j0, h])))
        have hne2 : (n : ℕ) ≠ m + 1 := fun h ↦ hn (Or.inr (Fin.ext (by simp [j1, h])))
        simp [hc, hn, hne1, hne2]
    · simp [hc]
  rw [hflt, inc_twoStep_finRange (fun n : Fin K ↦ (n : ℕ) + 1) d hmono hm i c]

private theorem pairBarColWord_filter_two {K : ℕ}
    (steps : Fin (K + 1) → YoungDiagramPair) {N M : ℕ}
    (hbar : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₁).barred ≤ (steps s₂).barred)
    (hord : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₂).ordinary ≤ (steps s₁).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hM : (steps (Fin.last K)).barred.rowLen 0 ≤ M)
    (u_strip : ∀ m : Fin K,
      (fixedPairDiagram N M (steps m.castSucc)).IsVerticalStrip
        (fixedPairDiagram N M (steps m.succ)))
    {m : ℕ} (hm : m + 1 < K) :
    let u : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N M (steps s)
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let j1 : Fin K := ⟨m + 1, hm⟩
    ((pairBarColWord (fun n : Fin K ↦ K - (n : ℕ)) steps).filter fun z ↦
      decide (z = K - (m + 1) ∨ z = K - m)) =
    twoStepColWord (K - (m + 1)) (K - m) (u j1.succ) (u j0.succ) (u j0.castSucc) := by
  intro u j0 j1
  have hanti : Antitone u := Fin.antitone_iff_succ_le.mpr fun n ↦ (u_strip n).le
  rw [pairBarColWord_eq_decColWord _ steps hbar hord h0 hN hM, List.filter_flatMap]
  have hW_u : (u j0.castSucc).rowLen 0 ≤ M + (steps 0).ordinary.rowLen 0 := by
    by_cases hN0 : 0 < N
    · rw [rowLen_fixedPairDiagram_of_lt _ hN0]
      have := YoungDiagram.rowLen_le_of_le (hord (Fin.zero_le j0.castSucc)) 0
      omega
    · rw [rowLen_fixedPairDiagram_of_le _ (not_lt.mp hN0)]; omega
  have hpad2 : twoStepColWord (K - (m + 1)) (K - m) (u j1.succ) (u j0.succ) (u j0.castSucc) =
      (List.range (M + (steps 0).ordinary.rowLen 0)).flatMap fun c' ↦
        (List.range N).reverse.flatMap fun i ↦
          if (u j1.succ).rowLen i ≤ c' ∧ c' < (u j0.succ).rowLen i then [K - (m + 1)]
          else if (u j0.succ).rowLen i ≤ c' ∧ c' < (u j0.castSucc).rowLen i then [K - m]
          else [] :=
    twoStepColWord_eq_pad (K - (m + 1)) (K - m) (u j1.succ) (u j0.succ) (u j0.castSucc)
      hW_u (colLen_zero_fixedPairDiagram_le N M _)
      (hanti j1.castSucc_le_succ) (hanti j0.castSucc_le_succ)
  rw [hpad2]
  refine List.flatMap_congr fun c' _ ↦ ?_
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [List.filter_flatMap]
  have hflt : ((List.finRange K).flatMap fun n : Fin K ↦
      (if (u n.succ).rowLen i ≤ c' ∧ c' < (u n.castSucc).rowLen i
        then [K - (n : ℕ)] else []).filter fun z ↦
          decide (z = K - (m + 1) ∨ z = K - m)) =
      (List.finRange K).flatMap fun n : Fin K ↦
        if (u n.succ).rowLen i ≤ c' ∧ c' < (u n.castSucc).rowLen i then
          if n = j1 ∨ n = j0 then [K - (n : ℕ)] else []
        else [] := by
    refine List.flatMap_congr fun n _ ↦ ?_
    by_cases hc : (u n.succ).rowLen i ≤ c' ∧ c' < (u n.castSucc).rowLen i
    · by_cases hn : n = j1 ∨ n = j0
      · simp only [hc, hn, ↓reduceIte]
        rcases hn with rfl | rfl <;> simp [j0, j1]
      · have hne1 : K - (n : ℕ) ≠ K - (m + 1) :=
          fun h ↦ hn (Or.inl (Fin.ext (by simp [j1]; omega)))
        have hne0 : K - (n : ℕ) ≠ K - m :=
          fun h ↦ hn (Or.inr (Fin.ext (by simp [j0]; omega)))
        simp [hc, hn, hne1, hne0]
    · simp [hc]
  rw [hflt, dec_twoStep_finRange (fun n : Fin K ↦ K - (n : ℕ)) u hanti hm i c']
  simp [j0, j1]

/-! ### Pair-by-barred semitableau chains (Algorithm 4) -/

/-- A **semitableau pair** for multiplying a Young diagram pair `P` by a barred diagram
$\overline{\mu}$ (Algorithm 4): columns of $\overline{\mu}$ are added left-to-right (corresponding
to columns `K - 1` down to `0` of `μ`, labeled $\overline{K}, \dots, \overline{1}$), extending
`barred` or removing from `ordinary` as vertical strips. -/
@[ext]
structure PairBarTableau (P : YoungDiagramPair) (μ : YoungDiagram) where
  /-- Sequence of intermediate Young diagram pairs as columns of $\overline{\mu}$ are added. -/
  steps : Fin (μ.rowLen 0 + 1) → YoungDiagramPair
  /-- Initial pair equals `P`. -/
  steps_zero : steps 0 = P
  /-- At step `m`, boxes are added to `barred` as a vertical strip. -/
  barred_strip (m : Fin (μ.rowLen 0)) :
    (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred
  /-- At step `m`, boxes are removed from `ordinary` as a vertical strip. -/
  ordinary_strip (m : Fin (μ.rowLen 0)) :
    (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary
  /-- Total boxes moved at step `m` equals `μ.colLen (μ.rowLen 0 - 1 - m)`. -/
  card_step (m : Fin (μ.rowLen 0)) :
    (steps m.succ).barred.card + (steps m.castSucc).ordinary.card =
      (steps m.castSucc).barred.card + (steps m.succ).ordinary.card +
        μ.colLen (μ.rowLen 0 - 1 - (m : ℕ))
  /-- The barred column reading word (`K, K - 1, …, 1`) is admissible. -/
  admissible :
    IsAdmissibleSeq (pairBarColWord (fun m : Fin (μ.rowLen 0) ↦ μ.rowLen 0 - (m : ℕ)) steps)

/-- Resulting Young diagram pair after removing all dashed boxes and labels. -/
def PairBarTableau.finalPair {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) : YoungDiagramPair := T.steps (Fin.last (μ.rowLen 0))

theorem PairBarTableau.finalPair_def {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) : T.finalPair = T.steps (Fin.last (μ.rowLen 0)) := by rfl

/-- Minimum rank $N_{\min}$ of a pair-by-barred semitableau pair (Step 3 of Algorithm 4). -/
def PairBarTableau.minRank {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) : ℕ :=
  (Finset.univ.sup fun m : Fin (μ.rowLen 0) ↦
    (T.steps m.succ).barred.colLen 0 + (T.steps m.castSucc).ordinary.colLen 0) ⊔ P.minRank

theorem PairBarTableau.minRank_def {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) : T.minRank =
      (Finset.univ.sup fun m : Fin (μ.rowLen 0) ↦
        (T.steps m.succ).barred.colLen 0 + (T.steps m.castSucc).ordinary.colLen 0) ⊔ P.minRank := by
  rfl

theorem PairBarTableau.init_minRank_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) : P.minRank ≤ T.minRank := le_sup_right

theorem PairBarTableau.step_rows_le_minRank {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) (m : Fin (μ.rowLen 0)) :
    (T.steps m.succ).barred.colLen 0 + (T.steps m.castSucc).ordinary.colLen 0 ≤ T.minRank :=
  (Finset.le_sup (f := fun m : Fin (μ.rowLen 0) ↦
    (T.steps m.succ).barred.colLen 0 + (T.steps m.castSucc).ordinary.colLen 0)
    (Finset.mem_univ m)).trans le_sup_left

theorem PairBarTableau.steps_minRank_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) (s : Fin (μ.rowLen 0 + 1)) : (T.steps s).minRank ≤ T.minRank := by
  refine Fin.cases (by rw [T.steps_zero]; exact le_sup_right) (fun m ↦ ?_) s
  rw [YoungDiagramPair.minRank_def]
  exact (Nat.add_le_add_left (YoungDiagram.colLen_le_of_le (T.ordinary_strip m).le 0) _).trans
    (T.step_rows_le_minRank m)

theorem PairBarTableau.finalPair_minRank_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) : T.finalPair.minRank ≤ T.minRank := T.steps_minRank_le _

theorem PairBarTableau.barred_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) {s₁ s₂ : Fin (μ.rowLen 0 + 1)} (hs : s₁ ≤ s₂) :
    (T.steps s₁).barred ≤ (T.steps s₂).barred :=
  (Fin.monotone_iff_le_succ (f := fun s : Fin (μ.rowLen 0 + 1) ↦ (T.steps s).barred)).mpr
    (fun m ↦ (T.barred_strip m).le) hs

theorem PairBarTableau.ordinary_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) {s₁ s₂ : Fin (μ.rowLen 0 + 1)} (hs : s₁ ≤ s₂) :
    (T.steps s₂).ordinary ≤ (T.steps s₁).ordinary :=
  (Fin.antitone_iff_succ_le (f := fun s : Fin (μ.rowLen 0 + 1) ↦ (T.steps s).ordinary)).mpr
    (fun m ↦ (T.ordinary_strip m).le) hs

theorem PairBarTableau.ordinary_le_init {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) (s : Fin (μ.rowLen 0 + 1)) : (T.steps s).ordinary ≤ P.ordinary :=
  (T.ordinary_le (Fin.zero_le s)).trans_eq (congrArg YoungDiagramPair.ordinary T.steps_zero)

theorem PairBarTableau.rowLen_zero_barred_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) (s : Fin (μ.rowLen 0 + 1)) :
    (T.steps s).barred.rowLen 0 ≤ P.barred.rowLen 0 + (s : ℕ) := by
  induction s using Fin.induction with
  | zero => simp [T.steps_zero]
  | succ m ih =>
    have h1 := (T.barred_strip m).rowLen_le_succ 0
    simp only [Fin.val_succ]; simp only [Fin.val_castSucc] at ih; omega

theorem PairBarTableau.colLen_zero_le_minRank {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) : μ.colLen 0 ≤ T.minRank := by
  rcases Nat.eq_zero_or_pos (μ.rowLen 0) with hK0 | hKpos
  · rw [← YoungDiagram.rowLen_transpose,
      μ.transpose.rowLen_eq_zero_of_colLen_le (by rw [YoungDiagram.colLen_transpose]; exact hK0.le)]
    exact Nat.zero_le _
  · set m : Fin (μ.rowLen 0) := ⟨μ.rowLen 0 - 1, Nat.sub_lt hKpos Nat.one_pos⟩
    have hsub : μ.rowLen 0 - 1 - (m : ℕ) = 0 := by dsimp [m]; omega
    have hcs := T.card_step m; rw [hsub] at hcs
    have hbc : (T.steps m.succ).barred.card - (T.steps m.castSucc).barred.card ≤
        (T.steps m.succ).barred.colLen 0 := by
      calc (T.steps m.succ).barred.card - (T.steps m.castSucc).barred.card
          = ∑ r ∈ Finset.range ((T.steps m.succ).barred.colLen 0),
              ((T.steps m.succ).barred.rowLen r - (T.steps m.castSucc).barred.rowLen r) := by
            rw [(T.steps m.succ).barred.card_eq_sum_range_rowLen le_rfl,
              (T.steps m.castSucc).barred.card_eq_sum_range_rowLen
                (YoungDiagram.colLen_le_of_le (T.barred_strip m).le 0),
              Finset.sum_tsub_distrib _ fun r _ ↦ (T.barred_strip m).rowLen_le r]
        _ ≤ ∑ _ ∈ Finset.range ((T.steps m.succ).barred.colLen 0), 1 :=
            Finset.sum_le_sum fun r _ ↦ by
              have := (T.barred_strip m).rowLen_le r
              have := (T.barred_strip m).rowLen_le_succ r
              omega
        _ = (T.steps m.succ).barred.colLen 0 := by simp
    have hoc : (T.steps m.castSucc).ordinary.card - (T.steps m.succ).ordinary.card ≤
        (T.steps m.castSucc).ordinary.colLen 0 := by
      calc (T.steps m.castSucc).ordinary.card - (T.steps m.succ).ordinary.card
          = ∑ i ∈ Finset.range ((T.steps m.castSucc).ordinary.colLen 0),
              ((T.steps m.castSucc).ordinary.rowLen i - (T.steps m.succ).ordinary.rowLen i) := by
            rw [(T.steps m.castSucc).ordinary.card_eq_sum_range_rowLen le_rfl,
              (T.steps m.succ).ordinary.card_eq_sum_range_rowLen
                (YoungDiagram.colLen_le_of_le (T.ordinary_strip m).le 0),
              Finset.sum_tsub_distrib _ fun i _ ↦ (T.ordinary_strip m).rowLen_le i]
        _ ≤ ∑ _ ∈ Finset.range ((T.steps m.castSucc).ordinary.colLen 0), 1 :=
            Finset.sum_le_sum fun i _ ↦ by
              have := (T.ordinary_strip m).rowLen_le i
              have := (T.ordinary_strip m).rowLen_le_succ i
              omega
        _ = (T.steps m.castSucc).ordinary.colLen 0 := by simp
    have hle1 := Finset.card_le_card (T.barred_strip m).le
    have hle2 := Finset.card_le_card (T.ordinary_strip m).le
    exact (by omega : μ.colLen 0 ≤ _).trans (T.step_rows_le_minRank m)

theorem PairBarTableau.barred_card_le {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) (s : Fin (μ.rowLen 0 + 1)) :
    (T.steps s).barred.card ≤ P.barred.card + μ.card := by
  have hsum : (T.steps s).barred.card + P.ordinary.card =
      P.barred.card + (T.steps s).ordinary.card +
        ∑ k ∈ Finset.range (s : ℕ), μ.colLen (μ.rowLen 0 - 1 - k) := by
    induction s using Fin.induction with
    | zero => simp [T.steps_zero]
    | succ m ih =>
      rw [Fin.val_succ, Finset.sum_range_succ]; rw [Fin.val_castSucc] at ih
      have := T.card_step m; omega
  have hcol : ∑ k ∈ Finset.range (s : ℕ), μ.colLen (μ.rowLen 0 - 1 - k) ≤ μ.card := by
    have hμ : μ.card = ∑ k ∈ Finset.range (μ.rowLen 0), μ.colLen k := by
      simpa [YoungDiagram.rowLen_transpose, YoungDiagram.card_transpose] using
        μ.transpose.card_eq_sum_range_rowLen (by rw [YoungDiagram.colLen_transpose])
    have hbij : ∑ k ∈ Finset.range (μ.rowLen 0), μ.colLen (μ.rowLen 0 - 1 - k) = μ.card := by
      rw [hμ]
      exact Finset.sum_bij (fun k _ ↦ μ.rowLen 0 - 1 - k)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun k₁ h₁ k₂ h₂ heq ↦ by
          have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
        (fun j hj ↦ ⟨μ.rowLen 0 - 1 - j,
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ ↦ rfl)
    exact (Finset.sum_le_sum_of_subset
      (Finset.range_subset_range.mpr (Nat.le_of_lt_succ s.isLt))).trans_eq hbij
  have ho_card : (T.steps s).ordinary.card ≤ P.ordinary.card :=
    Finset.card_le_card (T.ordinary_le_init s)
  omega

/-- Finite candidate superset of all Young diagram pairs occurring in `P ⊗ \overline{μ}`. -/
def pairBarCandidates (P : YoungDiagramPair) (μ : YoungDiagram) : Finset YoungDiagramPair :=
  let B := P.barred.card + μ.card
  (((partLists B B).toFinset ×ˢ
    (partLists (P.ordinary.colLen 0) (P.ordinary.rowLen 0)).toFinset)).image
      fun p ↦ ⟨ofPartList p.1, ofPartList p.2⟩

theorem PairBarTableau.steps_mem_pairBarCandidates {P : YoungDiagramPair} {μ : YoungDiagram}
    (T : PairBarTableau P μ) (s : Fin (μ.rowLen 0 + 1)) :
    T.steps s ∈ pairBarCandidates P μ := by
  rw [pairBarCandidates, Finset.mem_image]
  refine ⟨((T.steps s).barred.rowLens, (T.steps s).ordinary.rowLens), ?_, by simp⟩
  rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset,
    mem_partLists_iff, mem_partLists_iff]
  have ho := T.ordinary_le_init s
  have hb_lh := length_and_headD_le_sum (T.steps s).barred.pos_of_mem_rowLens
  rw [sum_rowLens] at hb_lh; have hb_c := T.barred_card_le s
  refine ⟨⟨isPartList_rowLens _, hb_lh.1.trans hb_c, hb_lh.2.trans hb_c⟩,
    ⟨isPartList_rowLens _, ?_, ?_⟩⟩
  · rw [YoungDiagram.length_rowLens]; exact YoungDiagram.colLen_le_of_le ho 0
  · rw [headD_rowLens]; exact YoungDiagram.rowLen_le_of_le ho 0

instance instFinitePairBarTableau (P : YoungDiagramPair) (μ : YoungDiagram) :
    Finite (PairBarTableau P μ) :=
  Finite.of_injective
    (fun T : PairBarTableau P μ ↦ fun s : Fin (μ.rowLen 0 + 1) ↦
      (⟨T.steps s, T.steps_mem_pairBarCandidates s⟩ : pairBarCandidates P μ))
    fun _ _ heq ↦ PairBarTableau.ext (funext fun s ↦ congrArg Subtype.val (congrFun heq s))

/-- Rank-$N$ multiplicity of a Young diagram pair `Q` in `P ⊗ \overline{μ}` (Algorithm 4). -/
noncomputable def pairBarMultiplicity (P : YoungDiagramPair) (μ : YoungDiagram)
    (Q : YoungDiagramPair) (N : ℕ) : ℕ :=
  Nat.card {T : PairBarTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q}

theorem pairBarMultiplicity_def (P : YoungDiagramPair) (μ : YoungDiagram)
    (Q : YoungDiagramPair) (N : ℕ) :
    pairBarMultiplicity P μ Q N =
      Nat.card {T : PairBarTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} := by rfl

/-- Active rank-$N$ support of `P ⊗ \overline{μ}`. -/
noncomputable def pairBarActiveSupport (P : YoungDiagramPair) (μ : YoungDiagram) (N : ℕ) :
    Finset YoungDiagramPair :=
  (pairBarCandidates P μ).filter fun Q ↦ 0 < pairBarMultiplicity P μ Q N

@[simp]
theorem mem_pairBarActiveSupport {P Q : YoungDiagramPair} {μ : YoungDiagram} {N : ℕ} :
    Q ∈ pairBarActiveSupport P μ N ↔ 0 < pairBarMultiplicity P μ Q N := by
  rw [pairBarActiveSupport, Finset.mem_filter]; refine ⟨And.right, fun hpos ↦ ⟨?_, hpos⟩⟩
  obtain ⟨T, _, rfl⟩ := (Nat.card_pos_iff.mp hpos).1; exact T.steps_mem_pairBarCandidates _

theorem minRank_le_of_mem_pairBarActiveSupport {P Q : YoungDiagramPair} {μ : YoungDiagram} {N : ℕ}
    (hQ : Q ∈ pairBarActiveSupport P μ N) : Q.minRank ≤ N := by
  obtain ⟨T, hTN, rfl⟩ := (Nat.card_pos_iff.mp (mem_pairBarActiveSupport.mp hQ)).1
  exact T.finalPair_minRank_le.trans hTN

/-! ### Fixed-$N$ bijection via Appendix C row complementation -/

private theorem rowLen_barredDiagram_le (N : ℕ) (μ : YoungDiagram) :
    (barredDiagram N μ).rowLen 0 ≤ μ.rowLen 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · rw [rowLen_barredDiagram_of_lt _ hNpos]; exact Nat.sub_le _ _

private theorem step_u_and_d_properties {K N W₀ : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hbar_strip : ∀ m : Fin K, (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred)
    (hord_strip : ∀ m : Fin K, (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hW : ∀ s : Fin (K + 1), (steps s).barred.rowLen 0 ≤ W₀ + (s : ℕ)) :
    let M := W₀ + K
    let u : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N M (steps s)
    let d : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N (W₀ + (s : ℕ)) (steps s)
    (∀ m : Fin K, (u m.castSucc).IsVerticalStrip (u m.succ)) ∧
    (∀ m : Fin K, (d m.succ).IsVerticalStrip (d m.castSucc)) := by
  intro M u d
  constructor <;> intro m <;> refine YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ ?_ <;>
  by_cases hi : i < N
  · simp only [u, rowLen_fixedPairDiagram_of_lt _ hi]
    have hb0 := (hbar_strip m).rowLen_le (N - 1 - i)
    have hb1 := (hbar_strip m).rowLen_le_succ (N - 1 - i)
    have ho0 := (hord_strip m).rowLen_le i
    have ho1 := (hord_strip m).rowLen_le_succ i
    have hm1 : (steps m.succ).barred.rowLen (N - 1 - i) ≤ M :=
      ((steps m.succ).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans
        ((hW m.succ).trans (by dsimp [M]; omega))
    have hm0 : (steps m.castSucc).barred.rowLen (N - 1 - i) ≤ M := hb0.trans hm1
    by_cases hbi : (steps m.succ).barred.rowLen (N - 1 - i) = 0; · omega
    · have hr_lt := YoungDiagram.lt_colLen_zero_of_mem
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hbi))
      have ho_le : (steps m.castSucc).ordinary.colLen 0 ≤ i := by have := hN m; omega
      have hoz := (steps m.castSucc).ordinary.rowLen_eq_zero_of_colLen_le ho_le
      omega
  · simp [u, not_lt.mp hi]
  · simp only [d, rowLen_fixedPairDiagram_of_lt _ hi]
    have hb0 := (hbar_strip m).rowLen_le (N - 1 - i)
    have hb1 := (hbar_strip m).rowLen_le_succ (N - 1 - i)
    have ho0 := (hord_strip m).rowLen_le i
    have ho1 := (hord_strip m).rowLen_le_succ i
    have hm1 : (steps m.succ).barred.rowLen (N - 1 - i) ≤ W₀ + (m.succ : ℕ) :=
      ((steps m.succ).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans (hW m.succ)
    have hm0 : (steps m.castSucc).barred.rowLen (N - 1 - i) ≤ W₀ + (m.castSucc : ℕ) :=
      ((steps m.castSucc).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans (hW m.castSucc)
    simp only [Fin.val_castSucc, Fin.val_succ] at hm0 hm1 ⊢
    by_cases hbi : (steps m.succ).barred.rowLen (N - 1 - i) = 0; · omega
    · have hr_lt := YoungDiagram.lt_colLen_zero_of_mem
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hbi))
      have ho_le : (steps m.castSucc).ordinary.colLen 0 ≤ i := by have := hN m; omega
      have hoz := (steps m.castSucc).ordinary.rowLen_eq_zero_of_colLen_le ho_le
      omega
  · simp [d, not_lt.mp hi]

private theorem colStepWord_fixedPair_admissible_iff_pairBarColWord
    {K N W₀ : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hbar_strip : ∀ m : Fin K, (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred)
    (hord_strip : ∀ m : Fin K, (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hW : ∀ s : Fin (K + 1), (steps s).barred.rowLen 0 ≤ W₀ + (s : ℕ))
    (hbar_occur : ∀ m : Fin K, (steps m.castSucc).barred.card + (steps m.succ).ordinary.card <
      (steps m.succ).barred.card + (steps m.castSucc).ordinary.card)
    (hd_down : ∀ m₀ m₁ : Fin K, m₀ ≤ m₁ →
      (fixedPairDiagram N (W₀ + (m₁.succ : ℕ)) (steps m₁.succ)).card -
        (fixedPairDiagram N (W₀ + (m₁.castSucc : ℕ)) (steps m₁.castSucc)).card ≤
      (fixedPairDiagram N (W₀ + (m₀.succ : ℕ)) (steps m₀.succ)).card -
        (fixedPairDiagram N (W₀ + (m₀.castSucc : ℕ)) (steps m₀.castSucc)).card) :
    IsAdmissibleSeq (colStepWord (fun m : Fin K ↦ (m : ℕ) + 1)
      (fun s ↦ fixedPairDiagram N (W₀ + (s : ℕ)) (steps s))) ↔
    IsAdmissibleSeq (pairBarColWord (fun m : Fin K ↦ K - (m : ℕ)) steps) := by
  set M := W₀ + K
  set u : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N M (steps s)
  set d : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N (W₀ + (s : ℕ)) (steps s)
  have hbar_le : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₁).barred ≤ (steps s₂).barred := fun hs ↦
    (Fin.monotone_iff_le_succ (f := fun s : Fin (K + 1) ↦ (steps s).barred)).mpr
      (fun m ↦ (hbar_strip m).le) hs
  have hord_le : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₂).ordinary ≤ (steps s₁).ordinary := fun hs ↦
    (Fin.antitone_iff_succ_le (f := fun s : Fin (K + 1) ↦ (steps s).ordinary)).mpr
      (fun m ↦ (hord_strip m).le) hs
  obtain ⟨hu_strip, hd_strip⟩ := step_u_and_d_properties steps hbar_strip hord_strip hN hW
  have hd_mono : Monotone d := Fin.monotone_iff_le_succ.mpr fun m ↦ (hd_strip m).le
  have hM_last : (steps (Fin.last K)).barred.rowLen 0 ≤ M := by
    have := hW (Fin.last K); simpa [M] using this
  have hWd_mem : ∀ a ∈ colStepWord (fun m : Fin K ↦ (m : ℕ) + 1) d, 1 ≤ a ∧ a ≤ K := by
    intro a ha
    rw [colStepWord_eq_pad _ d hd_mono le_rfl le_rfl] at ha
    simp only [List.mem_flatMap, List.mem_finRange] at ha
    obtain ⟨_, _, _, _, m, _, hm⟩ := ha; split_ifs at hm <;> simp at hm; omega
  have hWu_mem : ∀ a ∈ pairBarColWord (fun m : Fin K ↦ K - (m : ℕ)) steps, 1 ≤ a ∧ a ≤ K := by
    intro a ha
    rw [pairBarColWord_eq_decColWord _ steps hbar_le hord_le h0 hN hM_last] at ha
    simp only [List.mem_flatMap, List.mem_finRange] at ha
    obtain ⟨_, _, _, _, m, _, hm⟩ := ha; split_ifs at hm <;> simp at hm; omega
  have hwd_mem_iff : ∀ (n : Fin K),
      (n : ℕ) + 1 ∈ colStepWord (fun m : Fin K ↦ (m : ℕ) + 1) d ↔
        (d n.castSucc).card < (d n.succ).card := fun n ↦ by
    constructor
    · intro hn
      rw [colStepWord_eq_pad _ d hd_mono le_rfl le_rfl] at hn
      simp only [List.mem_flatMap, List.mem_finRange] at hn
      obtain ⟨c, _, i, _, m, _, hm⟩ := hn; split_ifs at hm with hc
      · simp only [List.mem_singleton] at hm
        have hmn : m = n := Fin.ext (by omega); subst m
        have hlt : d n.castSucc < d n.succ := lt_of_le_of_ne (hd_strip n).le fun heq ↦ by
          rw [heq] at hc; omega
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨(hd_strip n).le, mt YoungDiagram.ext hlt.ne⟩)
      · simp at hm
    · intro hlt
      have hne : ∃ i, (d n.castSucc).rowLen i < (d n.succ).rowLen i := by
        by_contra hall; push Not at hall
        have heq : d n.succ ≤ d n.castSucc := YoungDiagram.le_of_forall_rowLen_le hall
        exact (not_le_of_gt hlt) (Finset.card_le_card heq)
      obtain ⟨i, hi⟩ := hne
      have hiN : i < N := by
        by_contra hiN; simp only [d, rowLen_fixedPairDiagram_of_le _ (not_lt.mp hiN)] at hi
        omega
      have hi_col : i < (d (Fin.last K)).colLen 0 :=
        YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr
          (lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt hi)
            (YoungDiagram.rowLen_le_of_le (hd_mono (Fin.le_last n.succ)) i)))
      have hc_row : (d n.castSucc).rowLen i < (d (Fin.last K)).rowLen 0 :=
        lt_of_lt_of_le hi ((YoungDiagram.rowLen_le_of_le (hd_mono (Fin.le_last n.succ)) i).trans
          ((d (Fin.last K)).rowLen_anti 0 i (Nat.zero_le i)))
      rw [colStepWord_eq_pad _ d hd_mono le_rfl le_rfl]
      simp only [List.mem_flatMap, List.mem_range, List.mem_reverse, List.mem_finRange]
      refine ⟨(d n.castSucc).rowLen i, hc_row, i, hi_col, n, ?_⟩
      simp [hi]
  have hwu_mem_iff : ∀ (n : Fin K),
      K - (n : ℕ) ∈ pairBarColWord (fun m : Fin K ↦ K - (m : ℕ)) steps := fun n ↦ by
    have hlt_card : (u n.succ).card < (u n.castSucc).card := by
      have h1 := card_fixedPairDiagram (N := N) (width := M) (P := steps n.succ)
        (Fin.cases h0 (fun k ↦ by
          rw [YoungDiagramPair.minRank_def]
          exact (Nat.add_le_add_left (YoungDiagram.colLen_le_of_le (hord_strip k).le 0) _).trans
            (hN k)) n.succ)
        ((hW n.succ).trans (by change W₀ + (n.succ : ℕ) ≤ W₀ + K; omega))
      have h0' := card_fixedPairDiagram (N := N) (width := M) (P := steps n.castSucc)
        (Fin.cases h0 (fun k ↦ by
          rw [YoungDiagramPair.minRank_def]
          exact (Nat.add_le_add_left (YoungDiagram.colLen_le_of_le (hord_strip k).le 0) _).trans
            (hN k)) n.castSucc)
        ((hW n.castSucc).trans (by change W₀ + (n.castSucc : ℕ) ≤ W₀ + K; omega))
      have := hbar_occur n; dsimp only [u]; omega
    have hne : ∃ i, (u n.succ).rowLen i < (u n.castSucc).rowLen i := by
      by_contra hall; push Not at hall
      exact (not_le_of_gt hlt_card) (Finset.card_le_card (YoungDiagram.le_of_forall_rowLen_le hall))
    obtain ⟨i, hi⟩ := hne
    have hiN : i < N := by
      by_contra hiN; simp only [u, rowLen_fixedPairDiagram_of_le _ (not_lt.mp hiN)] at hi; omega
    have hc_row : (u n.succ).rowLen i < M + (steps 0).ordinary.rowLen 0 := by
      have h0u : (u n.castSucc).rowLen i ≤ (u 0).rowLen i :=
        YoungDiagram.rowLen_le_of_le (Fin.antitone_iff_succ_le.mpr (fun k ↦ (hu_strip k).le)
          (Fin.zero_le n.castSucc)) i
      have h0r : (u 0).rowLen i ≤ M + (steps 0).ordinary.rowLen 0 := by
        rw [rowLen_fixedPairDiagram_of_lt _ hiN]
        have := (steps 0).ordinary.rowLen_anti 0 i (Nat.zero_le i); omega
      omega
    rw [pairBarColWord_eq_decColWord _ steps hbar_le hord_le h0 hN hM_last]
    simp only [List.mem_flatMap, List.mem_range, List.mem_reverse, List.mem_finRange]
    refine ⟨(u n.succ).rowLen i, hc_row, i, hiN, n, ?_⟩
    simp [u, hi]
  have hwd_down : ∀ m : ℕ, 1 ≤ m →
      m + 1 ∈ colStepWord (fun n : Fin K ↦ (n : ℕ) + 1) d →
      m ∈ colStepWord (fun n : Fin K ↦ (n : ℕ) + 1) d := by
    intro m hm1 hm_mem
    have hbd := hWd_mem (m + 1) hm_mem
    have hm_lt : m < K := by omega
    have hm1_lt : m - 1 < K := by omega
    set k0 : Fin K := ⟨m - 1, hm1_lt⟩
    set k1 : Fin K := ⟨m, hm_lt⟩
    have hlt1 := (hwd_mem_iff k1).mp (by simpa [k1] using hm_mem)
    have h0' := hd_down k0 k1 (Fin.mk_le_mk.mpr (by omega))
    dsimp only [d] at hlt1
    have hlt0 : (d k0.castSucc).card < (d k0.succ).card := by dsimp only [d]; omega
    simpa [k0, show m - 1 + 1 = m by omega] using (hwd_mem_iff k0).mpr hlt0
  have hwu_down : ∀ m : ℕ, 1 ≤ m →
      m + 1 ∈ pairBarColWord (fun n : Fin K ↦ K - (n : ℕ)) steps →
      m ∈ pairBarColWord (fun n : Fin K ↦ K - (n : ℕ)) steps := by
    intro m hm1 hm_mem
    have hbd := hWu_mem (m + 1) hm_mem
    set k : Fin K := ⟨K - m, by omega⟩
    simpa [k, show K - (K - m) = m by omega] using hwu_mem_iff k
  rw [isAdmissibleSeq_iff_succ_dominates hWd_mem hwd_down,
    isAdmissibleSeq_rev_iff_dominates hWu_mem hwu_down]
  refine forall₂_congr fun m hm ↦ ?_
  set j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
  set j1 : Fin K := ⟨m + 1, hm⟩
  have hW_d : ∀ s : Fin (K + 1), (d s).rowLen 0 ≤ W₀ + K + (steps 0).ordinary.rowLen 0 := fun s ↦ by
    by_cases hN0 : 0 < N
    · rw [rowLen_fixedPairDiagram_of_lt _ hN0]
      have := YoungDiagram.rowLen_le_of_le (hord_le (Fin.zero_le s)) 0; omega
    · rw [rowLen_fixedPairDiagram_of_le _ (not_lt.mp hN0)]; omega
  rw [← dominates_filter_two_iff (x := m + 1) (y := m + 2),
    ← dominates_filter_two_iff (x := K - (m + 1)) (y := K - m),
    colStepWord_filter_two d hd_mono (fun s ↦ colLen_zero_fixedPairDiagram_le N _ _) hW_d hm,
    pairBarColWord_filter_two steps hbar_le hord_le h0 hN hM_last hu_strip hm]
  symm
  have hmid : j1.castSucc = j0.succ := Fin.ext rfl
  have hbm_le : ∀ (s : Fin (K + 1)) (i : ℕ),
      (steps s).barred.rowLen (N - 1 - i) ≤ W₀ + (s : ℕ) := fun s i ↦
    ((steps s).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans (hW s)
  have hbm_M : ∀ (s : Fin (K + 1)) (i : ℕ),
      (steps s).barred.rowLen (N - 1 - i) ≤ M := fun s i ↦
    (hbm_le s i).trans (by dsimp [M]; have := Nat.le_of_lt_succ s.isLt; omega)
  refine dominates_twoStepColWord_iff_rowComplement (N := N) (D₁ := 0) (D₂ := K - m - 1)
    (by omega) (by omega) (hu_strip j1) (hu_strip j0) (hd_strip j0) (hd_strip j1)
    (colLen_zero_fixedPairDiagram_le N _ _) (colLen_zero_fixedPairDiagram_le N _ _)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hsu1 := (hu_strip j1).rowLen_le i; have hsd1 := (hd_strip j1).rowLen_le i
    have hb1 := hbm_le j0.succ i; have hb2 := hbm_le j1.succ i
    have hb1M := hbm_M j0.succ i; have hb2M := hbm_M j1.succ i
    dsimp only [u, d, M] at hsu1 hsd1 hb1M hb2M ⊢
    simp only [hmid, rowLen_fixedPairDiagram_of_lt _ hi, Fin.val_succ] at hsu1 hsd1 hb1 hb2 ⊢
    dsimp only [j0, j1] at hsu1 hsd1 hb1 hb2 hb1M hb2M ⊢; omega
  · have hsu0 := (hu_strip j0).rowLen_le i; have hsd0 := (hd_strip j0).rowLen_le i
    have hb0 := hbm_le j0.castSucc i; have hb1 := hbm_le j0.succ i
    have hb0M := hbm_M j0.castSucc i; have hb1M := hbm_M j0.succ i
    dsimp only [u, d, M] at hsu0 hsd0 hb0M hb1M ⊢
    simp only [rowLen_fixedPairDiagram_of_lt _ hi, Fin.val_succ, Fin.val_castSucc]
      at hsu0 hsd0 hb0 hb1 ⊢
    dsimp only [j0] at hsu0 hsd0 hb0 hb1 hb0M hb1M ⊢; omega
  · have hb2 := hbm_le j1.succ i; have hb2M := hbm_M j1.succ i
    dsimp only [u, d, M] at hb2M ⊢
    simp only [rowLen_fixedPairDiagram_of_lt _ hi, Fin.val_succ] at hb2 ⊢
    dsimp only [j1] at hb2 hb2M ⊢; omega

private theorem colStepWord_trunc_eq {K K' : ℕ} (hK' : K' ≤ K) (d : Fin (K + 1) → YoungDiagram)
    (hmono : Monotone d) (hconst : ∀ m : Fin K, K' ≤ (m : ℕ) → d m.succ = d m.castSucc) :
    let steps' : Fin (K' + 1) → YoungDiagram :=
      fun s ↦ d ⟨(s : ℕ), Nat.lt_succ_of_le ((Nat.le_of_lt_succ s.isLt).trans hK')⟩
    steps' (Fin.last K') = d (Fin.last K) →
    colStepWord (fun m : Fin K' ↦ (m : ℕ) + 1) steps' =
      colStepWord (fun m : Fin K ↦ (m : ℕ) + 1) d := by
  intro steps' hlast_eq
  have hmono_s : Monotone steps' := fun a b hab ↦ hmono (Fin.mk_le_mk.mpr hab)
  rw [colStepWord_eq_pad _ steps' hmono_s
      (show (steps' (Fin.last K')).rowLen 0 ≤ (d (Fin.last K)).rowLen 0 from hlast_eq ▸ le_rfl)
      (show (steps' (Fin.last K')).colLen 0 ≤ (d (Fin.last K)).colLen 0 from hlast_eq ▸ le_rfl),
    colStepWord_eq_pad _ d hmono le_rfl le_rfl]
  refine List.flatMap_congr fun c _ ↦ List.flatMap_congr fun i _ ↦ ?_
  have hK_split : List.finRange K =
      ((List.finRange K').map (Fin.castLE hK')) ++
        ((List.finRange (K - K')).map fun t : Fin (K - K') ↦
          (⟨K' + (t : ℕ), by have := t.isLt; omega⟩ : Fin K)) := by
    apply List.ext_getElem
    · simp [hK']
    · intro r hr1 _
      rw [List.length_finRange] at hr1
      by_cases hrc : r < K'
      · rw [List.getElem_append_left (by simp [hrc])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hK_split, List.flatMap_append, List.flatMap_map]
  have htail0 : (((List.finRange (K - K')).map
        (fun t : Fin (K - K') ↦ (⟨K' + (t : ℕ), by have := t.isLt; omega⟩ : Fin K))).flatMap
      fun m : Fin K ↦ if (d m.castSucc).rowLen i ≤ c ∧ c < (d m.succ).rowLen i
        then [(m : ℕ) + 1] else []) = [] := by
    rw [List.flatMap_map, List.flatMap_eq_nil_iff]; intro t _
    have hmK' : K' ≤ ((⟨K' + (t : ℕ), by have := t.isLt; omega⟩ : Fin K) : ℕ) :=
      Nat.le_add_right _ _
    rw [hconst ⟨K' + (t : ℕ), by have := t.isLt; omega⟩ hmK']
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [htail0, List.append_nil]; rfl

private theorem eq_of_const_tail {K K' : ℕ} (hK' : K' ≤ K) (d : Fin (K + 1) → YoungDiagram)
    (heq_lt : ∀ m : Fin K, K' ≤ (m : ℕ) → d m.succ = d m.castSucc)
    {s : Fin (K + 1)} (hs : K' ≤ (s : ℕ)) :
    d ⟨K', Nat.lt_succ_of_le hK'⟩ = d s := by
  have hback : ∀ t : ℕ, K' ≤ t → (ht : t ≤ K) →
      d ⟨t, Nat.lt_succ_of_le ht⟩ = d ⟨K', Nat.lt_succ_of_le hK'⟩ := by
    intro t hKt
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hKt; clear hKt
    induction e with
    | zero => intro _; simp
    | succ e ih =>
      intro ht
      have he1 : (⟨K' + e, by omega⟩ : Fin K).succ = ⟨K' + (e + 1), Nat.lt_succ_of_le ht⟩ :=
        Fin.ext rfl
      have he0 : (⟨K' + e, by omega⟩ : Fin K).castSucc =
          ⟨K' + e, Nat.lt_succ_of_le (by omega)⟩ := Fin.ext rfl
      rw [← he1, heq_lt ⟨K' + e, by omega⟩ (Nat.le_add_right _ _), he0]
      exact ih (by omega)
  exact (hback s.1 hs (Nat.le_of_lt_succ s.isLt)).symm

/-- **Fixed-$N$ Bijection for Pair-by-Barred Multiplication**: for `N ≥ P.minRank` and
`N ≥ μ.colLen 0`, semitableau pairs `T : PairBarTableau P μ` with `T.minRank ≤ N` biject with
`N`-row column-step chains `ColStepChain (P.toYoungDiagram N) ν (barredDiagram N μ)`. -/
def pairBarTableauFixedEquiv {P : YoungDiagramPair} {μ : YoungDiagram} {N : ℕ}
    (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N) :
    {T : PairBarTableau P μ // T.minRank ≤ N} ≃
      Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
        ColStepChain (P.toYoungDiagram N) ν.1 (barredDiagram N μ) where
  toFun := fun ⟨T, hTN⟩ ↦
    let W₀ := P.barred.rowLen 0
    let K := μ.rowLen 0
    let K' := (barredDiagram N μ).rowLen 0
    have hK' : K' ≤ K := rowLen_barredDiagram_le N μ
    let d : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N (W₀ + (s : ℕ)) (T.steps s)
    have hW : ∀ s, (T.steps s).barred.rowLen 0 ≤ W₀ + (s : ℕ) := T.rowLen_zero_barred_le
    have h0_min : (T.steps 0).minRank ≤ N := by rw [T.steps_zero]; exact hP
    have hd_strip : ∀ m : Fin K, (d m.succ).IsVerticalStrip (d m.castSucc) :=
      (step_u_and_d_properties T.steps T.barred_strip T.ordinary_strip
        (fun m ↦ (T.step_rows_le_minRank m).trans hTN) hW).2
    have hcard_d : ∀ m : Fin K,
        (d m.succ).card = (d m.castSucc).card + (barredDiagram N μ).colLen (m : ℕ) := fun m ↦ by
      have hc1 := card_fixedPairDiagram ((T.steps_minRank_le m.succ).trans hTN) (hW m.succ)
      have hc0 := card_fixedPairDiagram ((T.steps_minRank_le m.castSucc).trans hTN) (hW m.castSucc)
      have hcs := T.card_step m; rw [colLen_barredDiagram_of_lt μ m.isLt]
      have hμm : μ.colLen (μ.rowLen 0 - 1 - (m : ℕ)) ≤ N :=
        (μ.colLen_anti 0 _ (Nat.zero_le _)).trans hμ
      have hmul : N * (W₀ + ((m : ℕ) + 1)) = N * (W₀ + (m : ℕ)) + N := by ring
      dsimp only [d]; simp only [Fin.val_succ, Fin.val_castSucc] at hc1 hc0 ⊢; omega
    have heq_lt : ∀ m : Fin K, K' ≤ (m : ℕ) → d m.succ = d m.castSucc := fun m hm ↦ by
      have hcol0 : (barredDiagram N μ).colLen (m : ℕ) = 0 := by
        rw [← YoungDiagram.rowLen_transpose]
        exact (barredDiagram N μ).transpose.rowLen_eq_zero_of_colLen_le
          (by rw [YoungDiagram.colLen_transpose]; exact hm)
      refine (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (hd_strip m).le ?_)).symm
      change (d m.succ).card ≤ (d m.castSucc).card
      rw [hcard_d m, hcol0, add_zero]
    have hlast : d ⟨K', Nat.lt_succ_of_le hK'⟩ = d (Fin.last K) :=
      eq_of_const_tail hK' d heq_lt (by simpa using hK')
    let steps' : Fin (K' + 1) → YoungDiagram :=
      fun s ↦ d ⟨(s : ℕ), Nat.lt_succ_of_le ((Nat.le_of_lt_succ s.isLt).trans hK')⟩
    ⟨⟨d (Fin.last K), colLen_zero_fixedPairDiagram_le N _ _⟩,
      { steps := steps'
        steps_zero := by simp [steps', d, T.steps_zero, W₀]
        steps_last := hlast
        strip := fun m ↦ hd_strip ⟨m.1, m.isLt.trans_le hK'⟩
        card_step := fun m ↦ hcard_d ⟨m.1, m.isLt.trans_le hK'⟩
        admissible := by
          rw [colStepWord_trunc_eq hK' d (Fin.monotone_iff_le_succ.mpr fun m ↦ (hd_strip m).le)
            heq_lt hlast]
          exact (colStepWord_fixedPair_admissible_iff_pairBarColWord T.steps
            T.barred_strip T.ordinary_strip h0_min
            (fun m ↦ (T.step_rows_le_minRank m).trans hTN) hW
            (fun m ↦ by
              have := T.card_step m
              have hKm : (m : ℕ) < μ.rowLen 0 := m.isLt
              have hpos : 0 < μ.colLen (μ.rowLen 0 - 1 - (m : ℕ)) :=
                YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
              omega)
            (fun m0 m1 hm01 ↦ by
              have h0d := hcard_d m0; have h1d := hcard_d m1; dsimp only [d] at h0d h1d
              rw [h0d, h1d, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
              have h1 := μ.colLen_anti (μ.rowLen 0 - 1 - (m1 : ℕ)) (μ.rowLen 0 - 1 - (m0 : ℕ))
                (by have := Fin.mk_le_mk.mp hm01; omega)
              have h0b : μ.colLen (μ.rowLen 0 - 1 - (m0 : ℕ)) ≤ N :=
                (μ.colLen_anti 0 _ (Nat.zero_le _)).trans hμ
              have h1b : μ.colLen (μ.rowLen 0 - 1 - (m1 : ℕ)) ≤ N :=
                (μ.colLen_anti 0 _ (Nat.zero_le _)).trans hμ
              rw [colLen_barredDiagram_of_lt _ m0.isLt, colLen_barredDiagram_of_lt _ m1.isLt]
              omega)).mpr T.admissible }⟩
  invFun := fun ⟨⟨ν, hν⟩, C⟩ ↦
    let W₀ := P.barred.rowLen 0; let K := μ.rowLen 0; let K' := (barredDiagram N μ).rowLen 0
    have hK' : K' ≤ K := rowLen_barredDiagram_le N μ
    let d : Fin (K + 1) → YoungDiagram :=
      fun s ↦ C.steps ⟨min (s : ℕ) K', Nat.lt_succ_of_le (min_le_right _ _)⟩
    let steps : Fin (K + 1) → YoungDiagramPair := fun s ↦ recoverPair N (W₀ + (s : ℕ)) (d s)
    have hmono_C : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
    have hcol_d : ∀ s : Fin (K + 1), (d s).colLen 0 ≤ N := fun s ↦
      (YoungDiagram.colLen_le_of_le (hmono_C (Fin.le_last _)) 0).trans
        ((congrArg (·.colLen 0) C.steps_last).trans_le hν)
    have hd_strip : ∀ m : Fin K, (d m.succ).IsVerticalStrip (d m.castSucc) := fun m ↦ by
      by_cases hm : (m : ℕ) < K'
      · have heq0 : d m.castSucc = C.steps (⟨m, hm⟩ : Fin K').castSucc := by
          simp [d, Nat.min_eq_left hm.le]
        have heq1 : d m.succ = C.steps (⟨m, hm⟩ : Fin K').succ := by
          simp [d, Nat.min_eq_left (by omega : m.1 + 1 ≤ K')]
        rw [heq0, heq1]; exact C.strip ⟨m, hm⟩
      · have heq : d m.succ = d m.castSucc := by dsimp only [d]; congr 1; ext; simp; omega
        rw [heq]; exact YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩
    have hzero : steps 0 = P := by
      dsimp only [steps, d]
      have h0C : C.steps ⟨min ((0 : Fin (K + 1)) : ℕ) K',
          Nat.lt_succ_of_le (min_le_right _ _)⟩ = C.steps 0 := rfl
      rw [h0C, C.steps_zero, Fin.val_zero, add_zero, ← fixedPairDiagram_eq_toYoungDiagram,
        recoverPair_fixedPairDiagram hP le_rfl]
    have hrows : ∀ m : Fin K,
        (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N := fun m ↦ by
      by_contra hgt; set i₀ := (steps m.castSucc).ordinary.colLen 0 - 1
      have hb_le : (steps m.succ).barred.colLen 0 ≤ N := by
        have := minRank_recoverPair_le N (W₀ + (m.succ : ℕ)) (d m.succ)
        rw [YoungDiagramPair.minRank_def] at this; dsimp only [steps]; omega
      have ho_le : (steps m.castSucc).ordinary.colLen 0 ≤ N := by
        have := minRank_recoverPair_le N (W₀ + (m.castSucc : ℕ)) (d m.castSucc)
        rw [YoungDiagramPair.minRank_def] at this; dsimp only [steps]; omega
      have ho_pos := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : i₀ < (steps m.castSucc).ordinary.colLen 0))
      have hb_pos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
        (by omega : N - 1 - i₀ < (steps m.succ).barred.colLen 0))
      simp only [steps, rowLen_ordinary_recoverPair, rowLen_barred_recoverPair,
        show i₀ < N by omega, show N - 1 - i₀ < N by omega, ↓reduceIte,
        show N - 1 - (N - 1 - i₀) = i₀ by omega, Fin.val_castSucc, Fin.val_succ] at ho_pos hb_pos
      have := (hd_strip m).rowLen_le i₀; omega
    have hb_strip : ∀ m : Fin K, (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred :=
      fun m ↦ YoungDiagram.isVerticalStrip_iff.mpr fun r ↦ by
        simp only [steps, rowLen_barred_recoverPair, Fin.val_succ, Fin.val_castSucc]
        split_ifs with hr
        · have := (hd_strip m).rowLen_le (N - 1 - r)
          have := (hd_strip m).rowLen_le_succ (N - 1 - r); omega
        · simp
    have ho_strip : ∀ m : Fin K,
        (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary :=
      fun m ↦ YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ by
        simp only [steps, rowLen_ordinary_recoverPair, Fin.val_succ, Fin.val_castSucc]
        split_ifs with hi
        · have := (hd_strip m).rowLen_le i; have := (hd_strip m).rowLen_le_succ i; omega
        · simp
    have hcard_d : ∀ m : Fin K,
        (d m.succ).card = (d m.castSucc).card + (barredDiagram N μ).colLen (m : ℕ) := fun m ↦ by
      by_cases hm : (m : ℕ) < K'
      · have heq0 : d m.castSucc = C.steps (⟨m, hm⟩ : Fin K').castSucc := by
          simp [d, Nat.min_eq_left hm.le]
        have heq1 : d m.succ = C.steps (⟨m, hm⟩ : Fin K').succ := by
          simp [d, Nat.min_eq_left (by omega : m.1 + 1 ≤ K')]
        rw [heq0, heq1]; exact C.card_step ⟨m, hm⟩
      · have heq : d m.succ = d m.castSucc := by dsimp only [d]; congr 1; ext; simp; omega
        have hcol0 : (barredDiagram N μ).colLen (m : ℕ) = 0 := by
          rw [← YoungDiagram.rowLen_transpose]
          exact (barredDiagram N μ).transpose.rowLen_eq_zero_of_colLen_le
            (by rw [YoungDiagram.colLen_transpose]; exact not_lt.mp hm)
        rw [heq, hcol0, add_zero]
    have hcard_step : ∀ m : Fin K,
        (steps m.succ).barred.card + (steps m.castSucc).ordinary.card =
          (steps m.castSucc).barred.card + (steps m.succ).ordinary.card +
            μ.colLen (K - 1 - (m : ℕ)) := fun m ↦ by
      have hc1 := card_fixedPairDiagram (minRank_recoverPair_le N (W₀ + (m.succ : ℕ)) (d m.succ))
        (rowLen_zero_barred_recoverPair_le N (W₀ + (m.succ : ℕ)) (d m.succ))
      have hc0 := card_fixedPairDiagram
        (minRank_recoverPair_le N (W₀ + (m.castSucc : ℕ)) (d m.castSucc))
        (rowLen_zero_barred_recoverPair_le N (W₀ + (m.castSucc : ℕ)) (d m.castSucc))
      rw [fixedPairDiagram_recoverPair (hcol_d m.succ)] at hc1
      rw [fixedPairDiagram_recoverPair (hcol_d m.castSucc)] at hc0
      have hcd := hcard_d m; rw [colLen_barredDiagram_of_lt μ m.isLt] at hcd
      have hμm : μ.colLen (μ.rowLen 0 - 1 - (m : ℕ)) ≤ N :=
        (μ.colLen_anti 0 _ (Nat.zero_le _)).trans hμ
      have hmul : N * (W₀ + ((m : ℕ) + 1)) = N * (W₀ + (m : ℕ)) + N := by ring
      rw [show μ.colLen (K - 1 - (m : ℕ)) = μ.colLen (μ.rowLen 0 - 1 - (m : ℕ)) from rfl]
      dsimp only [steps]; simp only [Fin.val_succ, Fin.val_castSucc] at hc1 hc0 ⊢; omega
    have hfix : (fun s : Fin (K + 1) ↦ fixedPairDiagram N (W₀ + (s : ℕ)) (steps s)) = d :=
      funext fun s ↦ fixedPairDiagram_recoverPair (hcol_d s)
    have hsteps_C : ∀ s : Fin (K' + 1),
        d ⟨(s : ℕ), Nat.lt_succ_of_le ((Nat.le_of_lt_succ s.isLt).trans hK')⟩ = C.steps s :=
      fun s ↦ by dsimp only [d]; congr 1; ext; simp [Nat.min_eq_left (Nat.le_of_lt_succ s.isLt)]
    have hword_C : colStepWord (fun m : Fin K' ↦ (m : ℕ) + 1) C.steps =
        colStepWord (fun m : Fin K ↦ (m : ℕ) + 1) d := by
      have hsteps_fn : (fun s : Fin (K' + 1) ↦
          d ⟨(s : ℕ), Nat.lt_succ_of_le ((Nat.le_of_lt_succ s.isLt).trans hK')⟩) = C.steps :=
        funext hsteps_C
      rw [← hsteps_fn]
      exact colStepWord_trunc_eq hK' d (Fin.monotone_iff_le_succ.mpr fun m ↦ (hd_strip m).le)
        (fun m hm ↦ by dsimp only [d]; congr 1; ext; simp; omega)
        ((hsteps_C (Fin.last K')).trans (by
          dsimp only [d]; symm; congr 1; ext; simp [Nat.min_eq_right hK']))
    ⟨{ steps := steps, steps_zero := hzero, barred_strip := hb_strip, ordinary_strip := ho_strip
       card_step := hcard_step
       admissible := by
         have h0_min : (steps 0).minRank ≤ N := by rw [hzero]; exact hP
         refine (colStepWord_fixedPair_admissible_iff_pairBarColWord steps hb_strip ho_strip
           h0_min hrows (fun s ↦ rowLen_zero_barred_recoverPair_le N _ _)
           (fun m ↦ by
             have := hcard_step m
             have hKm : (m : ℕ) < μ.rowLen 0 := m.isLt
             have hpos : 0 < μ.colLen (μ.rowLen 0 - 1 - (m : ℕ)) :=
               YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
             rw [show μ.colLen (K - 1 - (m : ℕ)) =
               μ.colLen (μ.rowLen 0 - 1 - (m : ℕ)) from rfl] at this
             omega)
           (fun m0 m1 hm01 ↦ by
             have h0d := hcard_d m0; have h1d := hcard_d m1
             rw [congrFun hfix m1.succ, congrFun hfix m1.castSucc,
               congrFun hfix m0.succ, congrFun hfix m0.castSucc,
               h0d, h1d, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
             have h1 := μ.colLen_anti (μ.rowLen 0 - 1 - (m1 : ℕ)) (μ.rowLen 0 - 1 - (m0 : ℕ))
               (by have := Fin.mk_le_mk.mp hm01; omega)
             have h0b : μ.colLen (μ.rowLen 0 - 1 - (m0 : ℕ)) ≤ N :=
               (μ.colLen_anti 0 _ (Nat.zero_le _)).trans hμ
             have h1b : μ.colLen (μ.rowLen 0 - 1 - (m1 : ℕ)) ≤ N :=
               (μ.colLen_anti 0 _ (Nat.zero_le _)).trans hμ
             rw [colLen_barredDiagram_of_lt _ m0.isLt, colLen_barredDiagram_of_lt _ m1.isLt]
             omega)).mp ?_
         rw [hfix, ← hword_C]; exact C.admissible },
     sup_le (Finset.sup_le fun m _ ↦ hrows m) hP⟩
  left_inv := fun ⟨T, hTN⟩ ↦ by
    set W₀ := P.barred.rowLen 0; set K := μ.rowLen 0; set K' := (barredDiagram N μ).rowLen 0
    have hK' : K' ≤ K := rowLen_barredDiagram_le N μ
    set d : Fin (K + 1) → YoungDiagram := fun t ↦ fixedPairDiagram N (W₀ + (t : ℕ)) (T.steps t)
    have hcard_d : ∀ m : Fin K,
        (d m.succ).card = (d m.castSucc).card + (barredDiagram N μ).colLen (m : ℕ) := fun m ↦ by
      have hc1 := card_fixedPairDiagram ((T.steps_minRank_le m.succ).trans hTN)
        (T.rowLen_zero_barred_le m.succ)
      have hc0 := card_fixedPairDiagram ((T.steps_minRank_le m.castSucc).trans hTN)
        (T.rowLen_zero_barred_le m.castSucc)
      have hcs := T.card_step m; rw [colLen_barredDiagram_of_lt μ m.isLt]
      have hμm : μ.colLen (μ.rowLen 0 - 1 - (m : ℕ)) ≤ N :=
        (μ.colLen_anti 0 _ (Nat.zero_le _)).trans hμ
      have hmul : N * (P.barred.rowLen 0 + ((m : ℕ) + 1)) =
          N * (P.barred.rowLen 0 + (m : ℕ)) + N := by ring
      dsimp only [d, W₀]; simp only [Fin.val_succ, Fin.val_castSucc] at hc1 hc0 ⊢; omega
    have hd_strip : ∀ m : Fin K, (d m.succ).IsVerticalStrip (d m.castSucc) :=
      (step_u_and_d_properties T.steps T.barred_strip T.ordinary_strip
        (fun m ↦ (T.step_rows_le_minRank m).trans hTN) T.rowLen_zero_barred_le).2
    have heq_lt : ∀ m : Fin K, K' ≤ (m : ℕ) → d m.succ = d m.castSucc := fun m hm ↦ by
      have hcol0 : (barredDiagram N μ).colLen (m : ℕ) = 0 := by
        rw [← YoungDiagram.rowLen_transpose]
        exact (barredDiagram N μ).transpose.rowLen_eq_zero_of_colLen_le
          (by rw [YoungDiagram.colLen_transpose]; exact hm)
      refine (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (hd_strip m).le ?_)).symm
      change (d m.succ).card ≤ (d m.castSucc).card
      rw [hcard_d m, hcol0, add_zero]
    refine Subtype.ext <| PairBarTableau.ext <| funext fun s ↦ ?_
    have hd_eq : d ⟨min (s : ℕ) K', Nat.lt_succ_of_le ((min_le_right _ _).trans hK')⟩ =
        d s := by
      by_cases hs : (s : ℕ) ≤ K'
      · congr 1; exact Fin.ext (Nat.min_eq_left hs)
      · have hKt : K' ≤ (s : ℕ) := by omega
        have hmin : (⟨min (s : ℕ) K', Nat.lt_succ_of_le ((min_le_right _ _).trans hK')⟩ :
            Fin (K + 1)) = ⟨K', Nat.lt_succ_of_le hK'⟩ := Fin.ext (Nat.min_eq_right hKt)
        rw [hmin]
        exact eq_of_const_tail hK' d heq_lt hKt
    change recoverPair N (W₀ + (s : ℕ))
      (d ⟨min (s : ℕ) K', Nat.lt_succ_of_le ((min_le_right _ _).trans hK')⟩) = T.steps s
    rw [hd_eq]
    exact recoverPair_fixedPairDiagram ((T.steps_minRank_le s).trans hTN)
      (T.rowLen_zero_barred_le s)
  right_inv := fun ⟨⟨ν, hν⟩, C⟩ ↦ by
    set W₀ := P.barred.rowLen 0; set K := μ.rowLen 0; set K' := (barredDiagram N μ).rowLen 0
    have hK' : K' ≤ K := rowLen_barredDiagram_le N μ
    have hmono_C : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
    have hcol_C : ∀ t : Fin (K' + 1), (C.steps t).colLen 0 ≤ N := fun t ↦
      (YoungDiagram.colLen_le_of_le (hmono_C (Fin.le_last t)) 0).trans
        ((congrArg (·.colLen 0) C.steps_last).trans_le hν)
    have hlast_eq : fixedPairDiagram N (W₀ + K)
        (recoverPair N (W₀ + K) (C.steps ⟨min K K', Nat.lt_succ_of_le (min_le_right _ _)⟩)) =
        ν := by
      rw [fixedPairDiagram_recoverPair (hcol_C _)]
      have hlast : (⟨min K K', Nat.lt_succ_of_le (min_le_right K K')⟩ : Fin (K' + 1)) =
          Fin.last K' := by ext; simp [Nat.min_eq_right hK']
      rw [hlast, C.steps_last]
    refine Sigma.ext (Subtype.ext hlast_eq) ?_
    have hC_eq : ∀ {ν' : YoungDiagram} (hν' : ν' = ν)
        (C' : ColStepChain (P.toYoungDiagram N) ν' (barredDiagram N μ)),
        C'.steps = C.steps → C' ≍ C := by
      rintro _ rfl C' hst; exact heq_of_eq (ColStepChain.ext hst)
    refine hC_eq hlast_eq _ (funext fun t ↦ ?_)
    dsimp only
    change fixedPairDiagram N (W₀ + (t : ℕ))
      (recoverPair N (W₀ + (t : ℕ)) (C.steps ⟨min (t : ℕ) K', _⟩)) = C.steps t
    rw [fixedPairDiagram_recoverPair (hcol_C _)]
    congr 1; exact Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ t.isLt : (t : ℕ) ≤ K'))

private theorem pairBarTableauFixedEquiv_fst {P : YoungDiagramPair} {μ : YoungDiagram} {N : ℕ}
    (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N)
    (x : {T : PairBarTableau P μ // T.minRank ≤ N}) :
    ((pairBarTableauFixedEquiv hP hμ x).1 : YoungDiagram) =
      fixedPairDiagram N (P.barred.rowLen 0 + μ.rowLen 0) x.1.finalPair := by
  simp [pairBarTableauFixedEquiv, PairBarTableau.finalPair]

/-- For `N ≥ max P.minRank (max μ.colLen 0 Q.minRank)`, `pairBarMultiplicity P μ Q N` equals
the Littlewood–Richardson coefficient on `fixedPairDiagram N (P.barred.rowLen 0 + μ.rowLen 0) Q`. -/
theorem pairBarMultiplicity_eq_natCard_lrTableau {P Q : YoungDiagramPair} {μ : YoungDiagram}
    {N : ℕ} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N) (hQ : Q.minRank ≤ N) :
    pairBarMultiplicity P μ Q N =
      if Q.barred.rowLen 0 ≤ P.barred.rowLen 0 + μ.rowLen 0 then
        Nat.card (LRTableau (P.toYoungDiagram N)
          (fixedPairDiagram N (P.barred.rowLen 0 + μ.rowLen 0) Q) (barredDiagram N μ))
      else 0 := by
  set Wb := P.barred.rowLen 0 + μ.rowLen 0
  by_cases hW : Q.barred.rowLen 0 ≤ Wb
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hW h, ← natCard_colStepChain, pairBarMultiplicity]
    let toChain : {T : PairBarTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} →
        ColStepChain (P.toYoungDiagram N) (fixedPairDiagram N Wb Q) (barredDiagram N μ) :=
      fun ⟨T, hTN, hfin⟩ ↦
        let C := (pairBarTableauFixedEquiv hP hμ ⟨T, hTN⟩).2
        { steps := C.steps, steps_zero := C.steps_zero
          steps_last := C.steps_last.trans
            ((pairBarTableauFixedEquiv_fst hP hμ ⟨T, hTN⟩).trans
              (congrArg (fixedPairDiagram N Wb) hfin))
          strip := C.strip, card_step := C.card_step, admissible := C.admissible }
    refine Nat.card_congr (Equiv.ofBijective toChain
      ⟨fun ⟨T₁, h₁, hfin₁⟩ ⟨T₂, h₂, hfin₂⟩ heq ↦ ?_, fun C ↦ ?_⟩)
    · let s₁ := pairBarTableauFixedEquiv hP hμ ⟨T₁, h₁⟩
      let s₂ := pairBarTableauFixedEquiv hP hμ ⟨T₂, h₂⟩
      have hν_eq : s₁.1 = s₂.1 := Subtype.ext <|
        (pairBarTableauFixedEquiv_fst hP hμ ⟨T₁, h₁⟩).trans
          ((congrArg (fixedPairDiagram N Wb) (hfin₁.trans hfin₂.symm)).trans
            (pairBarTableauFixedEquiv_fst hP hμ ⟨T₂, h₂⟩).symm)
      have hSigma : s₁ = s₂ := by
        have hC_eq : ∀ {ν₁ ν₂ : {ν : YoungDiagram // ν.colLen 0 ≤ N}}
            (C₁ : ColStepChain (P.toYoungDiagram N) ν₁.1 (barredDiagram N μ))
            (C₂ : ColStepChain (P.toYoungDiagram N) ν₂.1 (barredDiagram N μ)),
            ν₁ = ν₂ → C₁.steps = C₂.steps →
            (⟨ν₁, C₁⟩ : Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
              ColStepChain (P.toYoungDiagram N) ν.1 (barredDiagram N μ)) = ⟨ν₂, C₂⟩ := by
          rintro ν₁ ν₂ C₁ C₂ rfl hs; exact congrArg (Sigma.mk ν₁) (ColStepChain.ext hs)
        exact hC_eq s₁.2 s₂.2 hν_eq (congrArg ColStepChain.steps heq)
      have hinj := (pairBarTableauFixedEquiv hP hμ).injective hSigma
      exact Subtype.ext (congrArg (fun x : {T : PairBarTableau P μ // T.minRank ≤ N} ↦ x.1) hinj)
    · let x : Σ ν : {ν : YoungDiagram // ν.colLen 0 ≤ N},
          ColStepChain (P.toYoungDiagram N) ν.1 (barredDiagram N μ) :=
        ⟨⟨fixedPairDiagram N Wb Q, colLen_zero_fixedPairDiagram_le N Wb Q⟩, C⟩
      let y := (pairBarTableauFixedEquiv hP hμ).symm x
      have hy_eq : pairBarTableauFixedEquiv hP hμ y = x :=
        (pairBarTableauFixedEquiv hP hμ).apply_symm_apply x
      have hy_fin : y.1.finalPair = Q := by
        have hfst : fixedPairDiagram N Wb y.1.finalPair = fixedPairDiagram N Wb Q :=
          (pairBarTableauFixedEquiv_fst hP hμ y).symm.trans (congrArg (fun z ↦ z.1.1) hy_eq)
        have hW_y : y.1.finalPair.barred.rowLen 0 ≤ Wb := y.1.rowLen_zero_barred_le _
        have hN_y : y.1.finalPair.minRank ≤ N := y.1.finalPair_minRank_le.trans y.2
        rw [← recoverPair_fixedPairDiagram hN_y hW_y, hfst, recoverPair_fixedPairDiagram hQ hW]
      refine ⟨⟨y.1, y.2, hy_fin⟩, ColStepChain.ext ?_⟩
      have hst : ∀ {ν₁ ν₂ : YoungDiagram}
          {C₁ : ColStepChain (P.toYoungDiagram N) ν₁ (barredDiagram N μ)}
          {C₂ : ColStepChain (P.toYoungDiagram N) ν₂ (barredDiagram N μ)},
          ν₁ = ν₂ → C₁ ≍ C₂ → C₁.steps = C₂.steps := by
        rintro _ _ C₁ C₂ rfl hheq; exact congrArg ColStepChain.steps (eq_of_heq hheq)
      change (pairBarTableauFixedEquiv hP hμ ⟨y.1, y.2⟩).2.steps = C.steps
      exact hst (congrArg (fun z ↦ z.1) (Sigma.ext_iff.mp hy_eq).1) (Sigma.ext_iff.mp hy_eq).2
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hW, pairBarMultiplicity]
    have : IsEmpty {T : PairBarTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} :=
      ⟨fun ⟨T, _, hfin⟩ ↦ hW (hfin ▸ T.rowLen_zero_barred_le _)⟩
    simp

/-! ### `GL(N)`, `U(N)`, `SU(N)` decompositions and conjugation symmetry -/

/-- Local `AddCommGroup` instance on Weyl submodules. -/
private noncomputable local instance instAddCommGroupWeylSubmoduleBar (N : ℕ) (d : YoungDiagram) :
    AddCommGroup (weylModuleOfShape ℂ N d).toSubmodule := inferInstance

private theorem char_rationalWeylRep_pairBar_diagGL {N : ℕ} {P : YoungDiagramPair}
    {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N) (t : Fin N → ℂˣ) :
    (rationalWeylRep ℂ N (P.toDominantWeight N hP)).character (diagGL t) *
      (rationalWeylRep ℂ N (weightOfShape N μ).dual).character (diagGL t) =
      ∑ Q ∈ (pairBarActiveSupport P μ N).attach,
        (pairBarMultiplicity P μ Q.1 N : ℂ) *
          (rationalWeylRep ℂ N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport Q.2))).character
            (diagGL t) := by
  classical
  set W₀ := P.barred.rowLen 0; set K := μ.rowLen 0; set Wb := W₀ + K
  set lam := P.toYoungDiagram N; set μb := barredDiagram N μ
  have hshiftP : (weightOfShape N lam).shift (-(W₀ : ℤ)) = P.toDominantWeight N hP := by
    ext i; simp only [lam, P.weightOfShape_toYoungDiagram hP, DominantWeight.shift_apply, W₀]; ring
  have hshiftμ : (weightOfShape N μb).shift (-(K : ℤ)) = (weightOfShape N μ).dual := by
    ext i; simp only [μb, weightOfShape_barredDiagram, DominantWeight.shift_apply, K]; ring
  rw [← hshiftP, ← hshiftμ,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N (P.colLen_zero_toYoungDiagram_le N)
      (-(W₀ : ℤ)) t,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N (colLen_zero_barredDiagram_le N μ)
      (-(K : ℤ)) t]
  have hdet : (((∏ i, t i) ^ (-(W₀ : ℤ)) : ℂˣ) : ℂ) * (((∏ i, t i) ^ (-(K : ℤ)) : ℂˣ) : ℂ) =
      (((∏ i, t i) ^ (-(Wb : ℤ)) : ℂˣ) : ℂ) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; simp only [Wb]; push_cast; ring
  have hmul : ((((∏ i, t i) ^ (-(W₀ : ℤ)) : ℂˣ) : ℂ) *
        (MvPolynomial.eval fun i ↦ (t i : ℂ)) (diagramSchurPoly N ℂ lam)) *
      ((((∏ i, t i) ^ (-(K : ℤ)) : ℂˣ) : ℂ) *
        (MvPolynomial.eval fun i ↦ (t i : ℂ)) (diagramSchurPoly N ℂ μb)) =
      (((∏ i, t i) ^ (-(Wb : ℤ)) : ℂˣ) : ℂ) *
        (MvPolynomial.eval fun i ↦ (t i : ℂ))
          (diagramSchurPoly N ℂ lam * diagramSchurPoly N ℂ μb) := by
    rw [map_mul, ← hdet]; ring
  rw [hmul, diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau,
    sum_nsmul_diagramSchurPoly_eq_sum_colLen_le, map_sum, Finset.mul_sum]
  set S := (Finset.univ : Finset {ν : (lam.card + μb.card).Partition //
    (YoungDiagram.ofPartition ν).colLen 0 ≤ N}).filter fun ν ↦
      0 < Nat.card (LRTableau lam (YoungDiagram.ofPartition ν.1) μb)
  have hdrop : (∑ ν : {ν : (lam.card + μb.card).Partition //
        (YoungDiagram.ofPartition ν).colLen 0 ≤ N},
      (((∏ i, t i) ^ (-(Wb : ℤ)) : ℂˣ) : ℂ) *
        (MvPolynomial.eval fun i ↦ (t i : ℂ))
          (Nat.card (LRTableau lam (YoungDiagram.ofPartition ν.1) μb) •
            diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν.1))) =
      ∑ ν ∈ S, (((∏ i, t i) ^ (-(Wb : ℤ)) : ℂˣ) : ℂ) *
        ((Nat.card (LRTableau lam (YoungDiagram.ofPartition ν.1) μb) : ℂ) *
          (MvPolynomial.eval fun i ↦ (t i : ℂ))
            (diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν.1))) := by
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_; rw [map_nsmul, nsmul_eq_mul]
    · intro ν _ hnot; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [Nat.eq_zero_of_not_pos hnot]
  have hQ_lr : ∀ Q : {Q // Q ∈ pairBarActiveSupport P μ N},
      Q.1.barred.rowLen 0 ≤ Wb ∧
        0 < Nat.card (LRTableau lam (fixedPairDiagram N Wb Q.1) μb) ∧
        (fixedPairDiagram N Wb Q.1).card = lam.card + μb.card := fun Q ↦ by
    have hQ := minRank_le_of_mem_pairBarActiveSupport Q.2
    have hpos := mem_pairBarActiveSupport.mp Q.2
    rw [pairBarMultiplicity_eq_natCard_lrTableau hP hμ hQ] at hpos
    split_ifs at hpos with hW
    · obtain ⟨L⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨hW, hpos, L.card_eq⟩
    · omega
  rw [hdrop]; symm
  refine Finset.sum_bij (fun Q _ ↦ ⟨(hQ_lr Q).2.2 ▸ shapePartition (fixedPairDiagram N Wb Q.1), by
      rw [ofPartition_eq_rec, ofPartition_shapePartition]
      exact colLen_zero_fixedPairDiagram_le N Wb Q.1⟩)
    (fun Q _ ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ofPartition_eq_rec,
        ofPartition_shapePartition]; exact (hQ_lr Q).2.1)
    (fun Q₁ _ Q₂ _ heq ↦ by
      apply Subtype.ext; have h1 := congrArg (fun x ↦ YoungDiagram.ofPartition x.1) heq
      simp only [ofPartition_eq_rec, ofPartition_shapePartition] at h1
      rw [← recoverPair_fixedPairDiagram (minRank_le_of_mem_pairBarActiveSupport Q₁.2)
          (hQ_lr Q₁).1, h1,
        recoverPair_fixedPairDiagram (minRank_le_of_mem_pairBarActiveSupport Q₂.2) (hQ_lr Q₂).1])
    (fun ν hν ↦ ?_) (fun Q _ ↦ ?_)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hν
    set d := YoungDiagram.ofPartition ν.1; set Q₀ := recoverPair N Wb d
    have hfix : fixedPairDiagram N Wb Q₀ = d := fixedPairDiagram_recoverPair ν.2
    have hmult : pairBarMultiplicity P μ Q₀ N = Nat.card (LRTableau lam d μb) := by
      rw [pairBarMultiplicity_eq_natCard_lrTableau hP hμ (minRank_recoverPair_le N Wb d),
        ite_eq_left_iff.mpr fun h ↦ absurd (rowLen_zero_barred_recoverPair_le N Wb d) h, hfix]
    refine ⟨⟨Q₀, mem_pairBarActiveSupport.mpr (hmult ▸ hν)⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
    apply YoungDiagram.ofPartition_injective
    simp only [ofPartition_eq_rec, ofPartition_shapePartition, hfix, d]
  · simp only [ofPartition_eq_rec, ofPartition_shapePartition]
    have hQ := minRank_le_of_mem_pairBarActiveSupport Q.2; have hW := (hQ_lr Q).1
    have hshiftQ : (weightOfShape N (fixedPairDiagram N Wb Q.1)).shift (-(Wb : ℤ)) =
        Q.1.toDominantWeight N hQ := by
      ext i; simp only [weightOfShape_fixedPairDiagram Q.1 hQ hW, DominantWeight.shift_apply]; ring
    rw [pairBarMultiplicity_eq_natCard_lrTableau hP hμ hQ, ite_eq_left_iff.mpr fun h ↦ absurd hW h,
      ← hshiftQ, char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N
        (colLen_zero_fixedPairDiagram_le N Wb Q.1) (-(Wb : ℤ)) t]; ring

/-- **$\mathrm{GL}(N, \mathbb{C})$ Decomposition for Pair-by-Barred Multiplication** (Alg. 4). -/
theorem nonempty_equiv_tprod_rationalWeylRep_pairBar {N : ℕ} {P : YoungDiagramPair}
    {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N) :
    Nonempty (Representation.Equiv
      ((rationalWeylRep ℂ N (P.toDominantWeight N hP)).tprod
        (rationalWeylRep ℂ N (weightOfShape N μ).dual))
      (Representation.directSum fun x :
          Σ Q : {Q // Q ∈ pairBarActiveSupport P μ N}, Fin (pairBarMultiplicity P μ Q.1 N) ↦
        rationalWeylRep ℂ N
          (x.1.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport x.1.2)))) := by
  let a := (P.toDominantWeight N hP).detShiftShape
  let b := ((weightOfShape N μ).dual).detShiftShape
  let _ : AddCommGroup (TensorProduct ℂ (weylModuleOfShape ℂ N a).toSubmodule
      (weylModuleOfShape ℂ N b).toSubmodule) :=
    TensorProduct.addCommGroup (R := ℂ) (M := (weylModuleOfShape ℂ N a).toSubmodule)
      (N := (weylModuleOfShape ℂ N b).toSubmodule)
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    ((isRationalRep_rationalWeylRep N _).tprod (isRationalRep_rationalWeylRep N _))
    (IsRationalRep.directSum fun _ ↦ isRationalRep_rationalWeylRep N _) fun t ↦ ?_
  refine (congrFun (Representation.char_tensor (V := (weylModuleOfShape ℂ N a).toSubmodule)
    (W := (weylModuleOfShape ℂ N b).toSubmodule) _ _) (diagGL t)).trans ?_
  rw [Pi.mul_apply, Representation.char_directSum, Fintype.sum_sigma,
    char_rationalWeylRep_pairBar_diagGL hP hμ t, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  symm
  calc (∑ _ : Fin (pairBarMultiplicity P μ Q.1 N),
        (rationalWeylRep ℂ N (Q.1.toDominantWeight N
          (minRank_le_of_mem_pairBarActiveSupport Q.2))).character (diagGL t))
      = (Finset.univ : Finset (Fin (pairBarMultiplicity P μ Q.1 N))).card •
          (rationalWeylRep ℂ N (Q.1.toDominantWeight N
            (minRank_le_of_mem_pairBarActiveSupport Q.2))).character (diagGL t) := by
        rw [Finset.sum_const]
    _ = (pairBarMultiplicity P μ Q.1 N : ℂ) *
          (rationalWeylRep ℂ N (Q.1.toDominantWeight N
            (minRank_le_of_mem_pairBarActiveSupport Q.2))).character (diagGL t) := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **$\mathrm{U}(N)$ Character Decomposition for Pair-by-Barred Multiplication**. -/
theorem unitaryWeylChar_mul_dual_eq_sum_pairBarMultiplicity {N : ℕ} {P : YoungDiagramPair}
    {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N (P.toDominantWeight N hP) U *
        unitaryWeylChar N (weightOfShape N μ).dual U =
      ∑ Q ∈ (pairBarActiveSupport P μ N).attach,
        (pairBarMultiplicity P μ Q.1 N : ℂ) *
          unitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport Q.2)) U := by
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom U
  have h1 := (isClassFunction_unitaryWeylChar N (P.toDominantWeight N hP)).apply_eq_of_isConj hz
  have h2 := (isClassFunction_unitaryWeylChar N (weightOfShape N μ).dual).apply_eq_of_isConj hz
  have hrhs : (∑ Q ∈ (pairBarActiveSupport P μ N).attach,
        (pairBarMultiplicity P μ Q.1 N : ℂ) *
          unitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport Q.2)) U) =
      ∑ Q ∈ (pairBarActiveSupport P μ N).attach,
        (pairBarMultiplicity P μ Q.1 N : ℂ) *
          unitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport Q.2))
            (unitaryTorusHom (Fin N) z) :=
    Finset.sum_congr rfl fun _ _ ↦
      congrArg (_ * ·) ((isClassFunction_unitaryWeylChar N _).apply_eq_of_isConj hz)
  rw [h1, h2, hrhs]; simp only [unitaryWeylChar_apply, toUnits_unitaryTorusHom]
  exact char_rationalWeylRep_pairBar_diagGL hP hμ fun j ↦ Circle.toUnits (z j)

/-- **$\mathrm{SU}(N)$ Character Decomposition for Pair-by-Barred Multiplication** (Alg. 4). -/
theorem specialUnitaryWeylChar_mul_barred_eq_sum_pairBarMultiplicity {N : ℕ}
    {P : YoungDiagramPair} {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N)
    (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N (P.toDominantWeight N hP) V *
        specialUnitaryWeylChar N (weightOfShape N (barredDiagram N μ)) V =
      ∑ Q ∈ (pairBarActiveSupport P μ N).attach,
        (pairBarMultiplicity P μ Q.1 N : ℂ) *
          specialUnitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport Q.2)) V := by
  rw [weightOfShape_barredDiagram N μ, specialUnitaryWeylChar_shift]
  simp only [specialUnitaryWeylChar_eq_unitaryWeylChar]
  exact unitaryWeylChar_mul_dual_eq_sum_pairBarMultiplicity hP hμ _

end Papers.arxiv_2507_22981
