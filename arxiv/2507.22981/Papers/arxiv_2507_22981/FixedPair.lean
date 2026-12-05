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

public import Papers.arxiv_2507_22981.Defs
public import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Partition Enumerators and Fixed-$N$ Generalized Pair Diagrams

This module provides decidable admissibility checks, executable trimmed partition enumerators
`partLists`, vertical-strip checkers `isVertStripBool`, and the generalized fixed-$N$ pair map
`fixedPairDiagram N width P` together with its exact inverse `recoverPair N width d` for
*An $N$-independent tensor decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan
Keppeler, Malin Sjodahl, and Bernanda Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.IsPartList`, `ofPartList`, `partLists`, `isVertStripBool`:
  verified executable enumerators for trimmed Young diagram row-length lists.
* `Papers.arxiv_2507_22981.fixedPairDiagram`, `recoverPair`: generalized fixed-$N$ Young
  diagram of a pair inside an $N \times \text{width}$ left block and its inverse, with
  cardinality (`card_fixedPairDiagram`) and dominant-weight shift (`weightOfShape_fixedPairDiagram`)
  identities.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Section 4, generalized left-block width mapping underlying
    Sections 5 and 6 and Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

/-! ### Decidable admissibility and executable partition enumerators -/

instance instDecidableIsAdmissibleSeq {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)]
    [DecidableEq α] (w : List α) : Decidable (IsAdmissibleSeq w) :=
  decidable_of_iff (∀ j ∈ w, ∀ k ∈ w, j < k →
      ((List.range (w.length + 1)).all fun n ↦
        decide ((w.take n).count k ≤ (w.take n).count j)) = true) <| by
    simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range, isAdmissibleSeq_iff]
    exact ⟨fun h j k hjk hj hk p hp ↦
        List.prefix_iff_eq_take.mp hp ▸ h j hj k hk hjk p.length (Nat.lt_succ_of_le hp.length_le),
      fun h j hj k hk hjk n _ ↦ h j k hjk hj hk (w.take n) (List.take_prefix n w)⟩

/-- Trimmed row-length list of a Young diagram: weakly decreasing and strictly positive. -/
@[expose]
def IsPartList (w : List ℕ) : Prop := w.SortedGE ∧ ∀ x ∈ w, 0 < x

instance instDecidableIsPartList (w : List ℕ) : Decidable (IsPartList w) :=
  inferInstanceAs (Decidable (w.SortedGE ∧ ∀ x ∈ w, 0 < x))

theorem isPartList_rowLens (μ : YoungDiagram) : IsPartList μ.rowLens :=
  ⟨μ.rowLens_sorted, μ.pos_of_mem_rowLens⟩

/-- Young diagram constructed from a row-length list (defaulting to `⊥` if unsorted). -/
def ofPartList (w : List ℕ) : YoungDiagram :=
  if hw : w.SortedGE then YoungDiagram.ofRowLens w hw else ⊥

@[simp]
theorem ofPartList_nil : ofPartList [] = ⊥ := by
  apply YoungDiagram.rowLen_injective; ext i
  rw [ofPartList, dite_eq_left_of_eq_true (eq_true List.sortedGE_nil),
    ← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (by simp)]; simp

@[simp]
theorem ofPartList_rowLens (μ : YoungDiagram) : ofPartList μ.rowLens = μ := by
  rw [ofPartList, dite_eq_left_of_eq_true (eq_true μ.rowLens_sorted),
    μ.ofRowLens_to_rowLens_eq_self]

theorem rowLens_ofPartList {w : List ℕ} (hw : IsPartList w) : (ofPartList w).rowLens = w := by
  rw [ofPartList, dite_eq_left_of_eq_true (eq_true hw.1)]
  exact YoungDiagram.rowLens_ofRowLens_eq_self hw.2

theorem rowLen_ofPartList {w : List ℕ} (hw : IsPartList w) (i : ℕ) :
    (ofPartList w).rowLen i = w.getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, rowLens_ofPartList hw]

theorem headD_rowLens (μ : YoungDiagram) : μ.rowLens.headD 0 = μ.rowLen 0 := by
  have h := μ.getD_rowLens 0; rcases h1 : μ.rowLens with _ | ⟨a, u⟩ <;> simp [h1] at h ⊢ <;> omega

theorem sum_rowLens (μ : YoungDiagram) : μ.rowLens.sum = μ.card := by
  have h1 := μ.sum_map_coe_rowLens id
  rw [Multiset.map_coe, List.map_id, Multiset.sum_coe] at h1
  exact h1.trans (μ.card_eq_sum_range_rowLen le_rfl).symm

theorem length_and_headD_le_sum {w : List ℕ} (hpos : ∀ x ∈ w, 0 < x) :
    w.length ≤ w.sum ∧ w.headD 0 ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a u ih =>
    have := hpos a List.mem_cons_self
    have := ih fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons, List.headD_cons]; omega

theorem colLen_eq_length_filter_rowLens (μ : YoungDiagram) (j : ℕ) :
    μ.colLen j = (μ.rowLens.filter (fun x ↦ decide (j < x))).length := by
  have h1 := μ.card_filter_coe_rowLens (fun x ↦ j < x)
  rw [Multiset.filter_coe, Multiset.coe_card] at h1
  refine (Finset.card_range (μ.colLen j)).symm.trans (Eq.trans ?_ h1.symm)
  congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter]
  exact ⟨fun hi ↦ ⟨hi.trans_le (μ.colLen_anti 0 j (Nat.zero_le j)),
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)⟩,
    fun ⟨_, hj⟩ ↦ YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)⟩

/-- Executable enumerator of all trimmed partition lists in an `H × W` bounding box. -/
@[expose]
def partLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | H + 1, W => [] :: ((List.range W).flatMap fun a ↦ (partLists H (a + 1)).map ((a + 1) :: ·))

theorem nodup_partLists : ∀ H W : ℕ, (partLists H W).Nodup
  | 0, _ => by simp [partLists]
  | H + 1, W => List.nodup_cons.mpr ⟨by simp, List.nodup_flatMap.mpr
      ⟨fun a _ ↦ (nodup_partLists H (a + 1)).map fun _ _ h ↦ (List.cons.inj h).2,
       List.nodup_range.imp fun hne _ h1 h2 ↦ by
         obtain ⟨_, _, he1⟩ := List.mem_map.mp h1; obtain ⟨_, _, he2⟩ := List.mem_map.mp h2
         exact hne (Nat.succ.inj (List.cons.inj (he1.trans he2.symm)).1)⟩⟩

theorem mem_partLists_iff :
    ∀ {H W : ℕ} {w : List ℕ}, w ∈ partLists H W ↔ IsPartList w ∧ w.length ≤ H ∧ w.headD 0 ≤ W
  | 0, _, w => by
    simp only [partLists, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h ↦ by subst h; exact ⟨⟨List.sortedGE_nil, by simp⟩, rfl, Nat.zero_le _⟩,
      fun ⟨_, hw, _⟩ ↦ hw⟩
  | _ + 1, _, [] => by simp [partLists, IsPartList, List.sortedGE_nil]
  | H + 1, W, b :: v => by
    simp only [partLists, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_range,
      List.mem_map, List.cons.injEq]
    refine ⟨?_, fun ⟨⟨hsort, hpos⟩, hlen, hhd⟩ ↦ ?_⟩
    · rintro ⟨a, haW, u, hu, rfl, rfl⟩
      obtain ⟨hp, hlen, hhd⟩ := mem_partLists_iff.mp hu
      have hge : ∀ x ∈ u, x ≤ a + 1 := by
        rcases u with _ | ⟨c, us⟩; · simp
        simp only [List.headD_cons] at hhd; simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hhd, fun x hx ↦ ((List.sortedGE_cons.mp hp.1).1 x hx).trans hhd⟩
      exact ⟨⟨List.sortedGE_cons.mpr ⟨hge, hp.1⟩,
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ by omega) (hp.2 x)⟩,
        Nat.succ_le_succ hlen, haW⟩
    · have hb_pos : 0 < b := hpos b List.mem_cons_self
      have hvhd : v.headD 0 ≤ b := by
        rcases v with _ | ⟨c, _⟩; · exact Nat.zero_le _
        exact (List.sortedGE_cons.mp hsort).1 c List.mem_cons_self
      exact ⟨b - 1, by simp only [List.headD_cons] at hhd; omega, v, mem_partLists_iff.mpr
        ⟨⟨(List.sortedGE_cons.mp hsort).2, fun x hx ↦ hpos x (List.mem_cons_of_mem b hx)⟩,
          Nat.le_of_succ_le_succ (by simpa using hlen), by omega⟩, by omega, rfl⟩

/-- Executable vertical-strip check with size increment `d` on trimmed partition lists. -/
@[expose]
def isVertStripBool (outer inner : List ℕ) (d : ℕ) : Bool :=
  outer.sum == inner.sum + d &&
    (List.range (max outer.length inner.length)).all fun i ↦
      decide (inner.getD i 0 ≤ outer.getD i 0 ∧ outer.getD i 0 ≤ inner.getD i 0 + 1)

theorem isVertStripBool_eq_true_iff {μ ν : YoungDiagram} {d : ℕ} :
    isVertStripBool μ.rowLens ν.rowLens d = true ↔
      μ.IsVerticalStrip ν ∧ μ.card = ν.card + d := by
  simp only [isVertStripBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, sum_rowLens, μ.getD_rowLens, ν.getD_rowLens, YoungDiagram.length_rowLens,
    YoungDiagram.isVerticalStrip_iff]
  refine (and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩).trans and_comm
  by_cases hi : i < max (μ.colLen 0) (ν.colLen 0); · exact h i hi
  have hμ0 : μ.colLen 0 ≤ i := by omega
  have hν0 : ν.colLen 0 ≤ i := by omega
  rw [μ.rowLen_eq_zero_of_colLen_le hμ0, ν.rowLen_eq_zero_of_colLen_le hν0]; simp

/-! ### Fixed-`N` generalized pair diagrams -/

private theorem barred_or_ordinary_rowLen_eq_zero {N : ℕ} {P : YoungDiagramPair}
    (hP : P.minRank ≤ N) {i : ℕ} (_ : i < N) :
    P.barred.rowLen (N - 1 - i) = 0 ∨ P.ordinary.rowLen i = 0 := by
  by_contra h; push Not at h
  have := YoungDiagram.lt_colLen_zero_of_mem
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h.1))
  have := YoungDiagram.lt_colLen_zero_of_mem
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h.2))
  rw [YoungDiagramPair.minRank_def] at hP; omega

/-- Fixed-`N` Young diagram of a pair `P` inside an `N × width` left block (`width ≥ ρ₀`). -/
def fixedPairDiagram (N width : ℕ) (P : YoungDiagramPair) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin N ↦ width - P.barred.rowLen (N - 1 - i) + P.ordinary.rowLen i)
    fun _ _ hi ↦ Nat.add_le_add (Nat.sub_le_sub_left (P.barred.rowLen_anti _ _ (by omega)) width)
      (P.ordinary.rowLen_anti _ _ hi)

@[simp]
theorem rowLen_fixedPairDiagram_of_lt {N width : ℕ} (P : YoungDiagramPair) {i : ℕ}
    (hi : i < N) :
    (fixedPairDiagram N width P).rowLen i =
      width - P.barred.rowLen (N - 1 - i) + P.ordinary.rowLen i :=
  YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩

@[simp]
theorem rowLen_fixedPairDiagram_of_le {N width : ℕ} (P : YoungDiagramPair) {i : ℕ}
    (hi : N ≤ i) : (fixedPairDiagram N width P).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

theorem colLen_zero_fixedPairDiagram_le (N width : ℕ) (P : YoungDiagramPair) :
    (fixedPairDiagram N width P).colLen 0 ≤ N :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

@[simp]
theorem fixedPairDiagram_eq_toYoungDiagram (N : ℕ) (P : YoungDiagramPair) :
    fixedPairDiagram N (P.barred.rowLen 0) P = P.toYoungDiagram N := by
  apply YoungDiagram.rowLen_injective; ext i
  by_cases hi : i < N; · simp [hi]
  · simp [not_lt.mp hi]

theorem weightOfShape_fixedPairDiagram {N width : ℕ} (P : YoungDiagramPair)
    (hN : P.minRank ≤ N) (hw : P.barred.rowLen 0 ≤ width) :
    weightOfShape N (fixedPairDiagram N width P) =
      (P.toDominantWeight N hN).shift (width : ℤ) := by
  ext i; have hle := (P.barred.rowLen_anti 0 (N - 1 - i) (Nat.zero_le _)).trans hw
  rw [weightOfShape_apply, rowLen_fixedPairDiagram_of_lt P i.isLt, DominantWeight.shift_apply,
    YoungDiagramPair.toDominantWeight_apply]
  push_cast [Nat.cast_sub hle]; ring

theorem card_fixedPairDiagram {N width : ℕ} {P : YoungDiagramPair}
    (hN : P.minRank ≤ N) (hw : P.barred.rowLen 0 ≤ width) :
    (fixedPairDiagram N width P).card + P.barred.card = N * width + P.ordinary.card := by
  have hbN : P.barred.colLen 0 ≤ N := by rw [YoungDiagramPair.minRank_def] at hN; omega
  have hoN : P.ordinary.colLen 0 ≤ N := by rw [YoungDiagramPair.minRank_def] at hN; omega
  have hbar_sum : ∑ i ∈ Finset.range N, P.barred.rowLen (N - 1 - i) = P.barred.card := by
    rw [P.barred.card_eq_sum_range_rowLen hbN]
    exact Finset.sum_bij (fun i _ ↦ N - 1 - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun _ h₁ _ h₂ _ ↦ by
        have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
      (fun r hr ↦ ⟨N - 1 - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
        by have := Finset.mem_range.mp hr; omega⟩) (fun _ _ ↦ rfl)
  rw [(fixedPairDiagram N width P).card_eq_sum_range_rowLen
      (colLen_zero_fixedPairDiagram_le N width P),
    ← hbar_sum, ← Finset.sum_add_distrib, P.ordinary.card_eq_sum_range_rowLen hoN]
  have hcongr : ∑ i ∈ Finset.range N,
      ((fixedPairDiagram N width P).rowLen i + P.barred.rowLen (N - 1 - i)) =
      ∑ i ∈ Finset.range N, (width + P.ordinary.rowLen i) := Finset.sum_congr rfl fun i hi ↦ by
    rw [rowLen_fixedPairDiagram_of_lt P (Finset.mem_range.mp hi)]
    have := (P.barred.rowLen_anti 0 (N - 1 - i) (Nat.zero_le _)).trans hw; omega
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Inverse of `fixedPairDiagram N width`: splits an `N`-row Young diagram `d` at column
`width`. -/
def recoverPair (N width : ℕ) (d : YoungDiagram) : YoungDiagramPair where
  barred := YoungDiagram.ofRowLensFin (fun r : Fin N ↦ width - d.rowLen (N - 1 - r))
    (fun _ _ _ ↦ Nat.sub_le_sub_left (d.rowLen_anti _ _ (by omega)) width)
  ordinary := YoungDiagram.ofRowLensFin (fun i : Fin N ↦ d.rowLen i - width)
    (fun _ _ hi ↦ Nat.sub_le_sub_right (d.rowLen_anti _ _ hi) width)

@[simp]
theorem rowLen_barred_recoverPair (N width : ℕ) (d : YoungDiagram) (r : ℕ) :
    (recoverPair N width d).barred.rowLen r =
      if r < N then width - d.rowLen (N - 1 - r) else 0 := by
  split_ifs with hr; · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨r, hr⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hr)

@[simp]
theorem rowLen_ordinary_recoverPair (N width : ℕ) (d : YoungDiagram) (i : ℕ) :
    (recoverPair N width d).ordinary.rowLen i = if i < N then d.rowLen i - width else 0 := by
  split_ifs with hi; · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)

theorem minRank_recoverPair_le (N width : ℕ) (d : YoungDiagram) :
    (recoverPair N width d).minRank ≤ N := by
  set Q := recoverPair N width d
  have hb_le : Q.barred.colLen 0 ≤ N := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have ho_le : Q.ordinary.colLen 0 ≤ N := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  by_contra hgt; rw [YoungDiagramPair.minRank_def] at hgt; set i₀ := Q.ordinary.colLen 0 - 1
  have ho_pos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
    (by omega : i₀ < Q.ordinary.colLen 0))
  have hb_pos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
    (by omega : N - 1 - i₀ < Q.barred.colLen 0))
  simp only [Q, rowLen_ordinary_recoverPair, rowLen_barred_recoverPair,
    show i₀ < N by omega, show N - 1 - i₀ < N by omega, ↓reduceIte,
    show N - 1 - (N - 1 - i₀) = i₀ by omega] at ho_pos hb_pos; omega

theorem rowLen_zero_barred_recoverPair_le (N width : ℕ) (d : YoungDiagram) :
    (recoverPair N width d).barred.rowLen 0 ≤ width := by
  rw [rowLen_barred_recoverPair]; split_ifs <;> omega

@[simp]
theorem recoverPair_fixedPairDiagram {N width : ℕ} {P : YoungDiagramPair}
    (hN : P.minRank ≤ N) (hw : P.barred.rowLen 0 ≤ width) :
    recoverPair N width (fixedPairDiagram N width P) = P := by
  ext1 <;> apply YoungDiagram.rowLen_injective <;> ext r
  · by_cases hr : r < N
    · have := (P.barred.rowLen_anti 0 r (Nat.zero_le r)).trans hw
      have hd := barred_or_ordinary_rowLen_eq_zero hN (by omega : N - 1 - r < N)
      simp only [rowLen_barred_recoverPair, hr, ↓reduceIte,
        rowLen_fixedPairDiagram_of_lt P (by omega : N - 1 - r < N),
        show N - 1 - (N - 1 - r) = r by omega] at hd ⊢; rcases hd with hd | hd <;> omega
    · have hb0 : P.barred.colLen 0 ≤ r := by rw [YoungDiagramPair.minRank_def] at hN; omega
      rw [rowLen_barred_recoverPair, ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
        P.barred.rowLen_eq_zero_of_colLen_le hb0]
  · by_cases hr : r < N
    · have := (P.barred.rowLen_anti 0 (N - 1 - r) (Nat.zero_le _)).trans hw
      have hd := barred_or_ordinary_rowLen_eq_zero hN hr
      simp only [rowLen_ordinary_recoverPair, hr, ↓reduceIte, rowLen_fixedPairDiagram_of_lt P hr]
      rcases hd with hd | hd <;> omega
    · have ho0 : P.ordinary.colLen 0 ≤ r := by rw [YoungDiagramPair.minRank_def] at hN; omega
      rw [rowLen_ordinary_recoverPair, ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
        P.ordinary.rowLen_eq_zero_of_colLen_le ho0]

@[simp]
theorem fixedPairDiagram_recoverPair {N width : ℕ} {d : YoungDiagram}
    (hd : d.colLen 0 ≤ N) : fixedPairDiagram N width (recoverPair N width d) = d := by
  apply YoungDiagram.rowLen_injective; ext i
  by_cases hi : i < N
  · simp only [rowLen_fixedPairDiagram_of_lt _ hi, rowLen_barred_recoverPair,
      rowLen_ordinary_recoverPair, hi, show N - 1 - i < N by omega, ↓reduceIte,
      show N - 1 - (N - 1 - i) = i by omega]; omega
  · rw [rowLen_fixedPairDiagram_of_le _ (not_lt.mp hi),
      d.rowLen_eq_zero_of_colLen_le (hd.trans (not_lt.mp hi))]

end Papers.arxiv_2507_22981
