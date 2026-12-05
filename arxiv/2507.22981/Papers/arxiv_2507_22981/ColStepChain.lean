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
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.VerticalStrip
import Papers.arxiv_2507_22981.ColumnMultiplication

/-!
# Column-Step Chains and Littlewood–Richardson Tableaux

This module defines column reading words `colStepWord` and column-step chains `ColStepChain`,
establishes their canonical bijection `colStepChainEquivLRTableau` with transposed
Littlewood–Richardson tableaux, and proves `natCard_colStepChain` for *An $N$-independent tensor
decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan Keppeler, Malin Sjodahl,
and Bernanda Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.colStepWord`, `colStepWord_map`, `colStepWord_eq_pad`: column
  reading word of a monotone Young diagram chain and padding invariance.
* `Papers.arxiv_2507_22981.ColStepChain`, `colStepChainEquivLRTableau`,
  `natCard_colStepChain`: bijection between column-step chains and Littlewood–Richardson tableaux.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Section 3, Algorithm 2, and Appendix B.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

/-! ### Column-step chains and Littlewood–Richardson tableaux -/

/-- Column reading word of a monotone chain `steps : Fin (K + 1) → YoungDiagram`. -/
def colStepWord {K : ℕ} {L : Type*} (lbl : Fin K → L) (steps : Fin (K + 1) → YoungDiagram) :
    List L :=
  (List.range ((steps (Fin.last K)).rowLen 0)).flatMap fun c ↦
    (List.range ((steps (Fin.last K)).colLen 0)).reverse.flatMap fun i ↦
      (List.finRange K).flatMap fun m ↦
        if (steps m.castSucc).rowLen i ≤ c ∧ c < (steps m.succ).rowLen i then [lbl m] else []

theorem colStepWord_map {K : ℕ} {L₁ L₂ : Type*} (g : L₁ → L₂) (lbl : Fin K → L₁)
    (steps : Fin (K + 1) → YoungDiagram) :
    colStepWord (g ∘ lbl) steps = (colStepWord lbl steps).map g := by
  simp only [colStepWord, List.map_flatMap, Function.comp_apply]
  refine List.flatMap_congr fun _ _ ↦ List.flatMap_congr fun _ _ ↦ List.flatMap_congr fun _ _ ↦ ?_
  split_ifs <;> simp

theorem flatMap_range_eq_of_le {α : Type*} (f : ℕ → List α) {a b : ℕ} (hab : a ≤ b)
    (h0 : ∀ k, a ≤ k → k < b → f k = []) :
    (List.range b).flatMap f = (List.range a).flatMap f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, List.range_succ, List.flatMap_append,
      ih (fun k h1 h2 ↦ h0 k h1 (Nat.lt_succ_of_lt h2)), List.flatMap_singleton,
      h0 _ (Nat.le_add_right _ _) (Nat.lt_succ_self _), List.append_nil]

theorem flatMap_reverse_range_eq_of_le {α : Type*} (f : ℕ → List α) {a b : ℕ} (hab : a ≤ b)
    (h0 : ∀ k, a ≤ k → k < b → f k = []) :
    (List.range b).reverse.flatMap f = (List.range a).reverse.flatMap f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.flatMap_append, ih (fun k h1 h2 ↦ h0 k h1 (Nat.lt_succ_of_lt h2)),
      List.flatMap_singleton, h0 _ (Nat.le_add_right _ _) (Nat.lt_succ_self _), List.nil_append]

/-- Padding `colStepWord` to any outer bounding box `W × H` leaves the word unchanged. -/
theorem colStepWord_eq_pad {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (steps : Fin (K + 1) → YoungDiagram) (hmono : Monotone steps) {W H : ℕ}
    (hW : (steps (Fin.last K)).rowLen 0 ≤ W) (hH : (steps (Fin.last K)).colLen 0 ≤ H) :
    colStepWord lbl steps =
      (List.range W).flatMap fun c ↦ (List.range H).reverse.flatMap fun i ↦
        (List.finRange K).flatMap fun m ↦
          if (steps m.castSucc).rowLen i ≤ c ∧ c < (steps m.succ).rowLen i
          then [lbl m] else [] := by
  symm; rw [colStepWord]
  have hcol : ∀ c, (steps (Fin.last K)).rowLen 0 ≤ c → c < W →
      ((List.range H).reverse.flatMap fun i ↦ (List.finRange K).flatMap fun m ↦
        if (steps m.castSucc).rowLen i ≤ c ∧ c < (steps m.succ).rowLen i
        then [lbl m] else []) = [] := fun c hc _ ↦
    List.flatMap_eq_nil_iff.mpr fun i _ ↦ List.flatMap_eq_nil_iff.mpr fun m _ ↦
      ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by
        have := YoungDiagram.rowLen_le_of_le (hmono (Fin.le_last m.succ)) i
        have := (steps (Fin.last K)).rowLen_anti 0 i (Nat.zero_le i); omega
  refine (flatMap_range_eq_of_le _ hW hcol).trans (List.flatMap_congr fun c _ ↦
    flatMap_reverse_range_eq_of_le _ hH fun i hi _ ↦
      List.flatMap_eq_nil_iff.mpr fun m _ ↦ ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ ?_)
  have := (steps (Fin.last K)).rowLen_eq_zero_of_colLen_le hi
  have := YoungDiagram.rowLen_le_of_le (hmono (Fin.le_last m.succ)) i; omega

/-- A **column-step chain** from `lam` to `ν` of column profile `ξ`. -/
@[ext]
structure ColStepChain (lam ν ξ : YoungDiagram) where
  /-- Sequence of intermediate Young diagrams from `lam` to `ν`. -/
  steps : Fin (ξ.rowLen 0 + 1) → YoungDiagram
  /-- Initial diagram equals `lam`. -/
  steps_zero : steps 0 = lam
  /-- Final diagram equals `ν`. -/
  steps_last : steps (Fin.last (ξ.rowLen 0)) = ν
  /-- Each column step adds a vertical strip. -/
  strip (m : Fin (ξ.rowLen 0)) : (steps m.succ).IsVerticalStrip (steps m.castSucc)
  /-- Number of boxes added at step `m` equals `ξ.colLen m`. -/
  card_step (m : Fin (ξ.rowLen 0)) : (steps m.succ).card = (steps m.castSucc).card + ξ.colLen m
  /-- The 1-indexed column reading word is admissible. -/
  admissible : IsAdmissibleSeq (colStepWord (fun m : Fin (ξ.rowLen 0) ↦ (m : ℕ) + 1) steps)

theorem colStepWord_finRange_unique {K : ℕ} {L : Type*} (lbl : Fin K → L)
    {steps : Fin (K + 1) → YoungDiagram} (hmono : Monotone steps) {c i : ℕ} (m₀ : Fin K)
    (hm₀ : (steps m₀.castSucc).rowLen i ≤ c ∧ c < (steps m₀.succ).rowLen i) :
    ((List.finRange K).flatMap fun m ↦
      if (steps m.castSucc).rowLen i ≤ c ∧ c < (steps m.succ).rowLen i then [lbl m] else []) =
      [lbl m₀] := by
  have hex : ∀ m : Fin K,
      ((steps m.castSucc).rowLen i ≤ c ∧ c < (steps m.succ).rowLen i) ↔ m = m₀ := fun m ↦
    ⟨fun hm ↦ by
      rcases lt_trichotomy m m₀ with hlt | heq | hgt
      · have := YoungDiagram.rowLen_le_of_le (hmono (Fin.succ_le_castSucc_iff.mpr hlt)) i; omega
      · exact heq
      · have := YoungDiagram.rowLen_le_of_le (hmono (Fin.succ_le_castSucc_iff.mpr hgt)) i; omega,
     fun h ↦ h ▸ hm₀⟩
  have haux : ∀ l : List (Fin K), l.Nodup → (l.flatMap fun m ↦
      if (steps m.castSucc).rowLen i ≤ c ∧ c < (steps m.succ).rowLen i then [lbl m] else []) =
      if m₀ ∈ l then [lbl m₀] else [] := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a as ih =>
      obtain ⟨hna, hlas⟩ := List.nodup_cons.mp hl; rw [List.flatMap_cons, ih hlas]
      by_cases ha : a = m₀; · subst ha; simp [hm₀, hna]
      · simp [mt (hex a).mp ha, List.mem_cons, Ne.symm ha]
  simpa [List.mem_finRange] using haux (List.finRange K) (List.nodup_finRange K)

private theorem exists_step_of_mem_sdiff {K : ℕ} (steps : Fin (K + 1) → YoungDiagram)
    {c i : ℕ} (h0 : (steps 0).rowLen i ≤ c) (hK : c < (steps (Fin.last K)).rowLen i) :
    ∃ m : Fin K, (steps m.castSucc).rowLen i ≤ c ∧ c < (steps m.succ).rowLen i := by
  induction K with
  | zero => change c < (steps 0).rowLen i at hK; omega
  | succ k ih =>
    by_cases hk : c < (steps (Fin.last k).castSucc).rowLen i
    · obtain ⟨m, hm⟩ := ih (fun s ↦ steps s.castSucc) h0 hk; exact ⟨m.castSucc, hm⟩
    · exact ⟨Fin.last k, not_lt.mp hk, by simpa [Fin.succ_last] using hK⟩

private theorem readingWord_eq_of_colLen_sum {K : ℕ} {lam ν : YoungDiagram}
    (T : SkewSemistandardYoungTableau lam.transpose ν.transpose)
    (steps : Fin (K + 1) → YoungDiagram) (h0 : steps 0 = lam) (hK : steps (Fin.last K) = ν)
    (hmono : Monotone steps) (hsum : ∀ (m : Fin (K + 1)) (c : ℕ),
      (steps m).colLen c = lam.transpose.rowLen c + ∑ k ∈ Finset.range (m : ℕ), T.rowCount c k) :
    T.readingWord = colStepWord Fin.val steps := by
  have hmatch : ∀ {c i : ℕ} (m : Fin K),
      (steps m.castSucc).rowLen i ≤ c → c < (steps m.succ).rowLen i → T c i = (m : ℕ) :=
    fun {c i} m h1 h2 ↦ by
      have hi_lo := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr
        (mt YoungDiagram.mem_iff_lt_rowLen.mp (not_lt.mpr h1)))
      have hi_hi := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h2)
      rw [hsum m.castSucc c, Fin.val_castSucc] at hi_lo; rw [hsum m.succ c, Fin.val_succ] at hi_hi
      have hlam_lo : lam.transpose.rowLen c ≤ i := by omega
      have hν_hi : i < ν.transpose.rowLen c := by
        have := T.sum_range_rowCount_le c ((m : ℕ) + 1)
        have := YoungDiagram.rowLen_le_of_le T.le c; omega
      have := mt (T.apply_lt_iff hlam_lo hν_hi).mp (by omega : ¬ i - _ < ∑ k ∈ range m, _)
      have := (T.apply_lt_iff hlam_lo hν_hi).mpr (by omega : i - _ < ∑ k ∈ range (m + 1), _); omega
  have hle : lam ≤ ν := YoungDiagram.transpose_le_iff.mp T.le
  rw [SkewSemistandardYoungTableau.readingWord_def, YoungDiagram.colLen_transpose, colStepWord, hK]
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [SkewSemistandardYoungTableau.rowReadingWord_def, YoungDiagram.rowLen_transpose,
    YoungDiagram.rowLen_transpose, ← List.map_reverse]
  set a := lam.colLen c; set b := ν.colLen c
  have hab : a ≤ b := YoungDiagram.colLen_le_of_le hle c
  rw [flatMap_reverse_range_eq_of_le _ (ν.colLen_anti 0 c (Nat.zero_le c)) fun i hi _ ↦
    List.flatMap_eq_nil_iff.mpr fun m _ ↦ ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by
      have hnotν : (i, c) ∉ ν := by rw [YoungDiagram.mem_iff_lt_colLen]; omega
      have hν_le := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnotν)
      have hm_le := YoungDiagram.rowLen_le_of_le (hmono (Fin.le_last m.succ)) i
      rw [hK] at hm_le; omega]
  have h1 : List.range b = List.range a ++ List.range' a (b - a) := by
    simpa [List.range_eq_range', show a + (b - a) = b by omega] using
      (List.range'_append (s := 0) (m := a) (n := b - a) (step := 1)).symm
  have hbot : (List.range a).reverse.flatMap (fun i ↦ (List.finRange K).flatMap fun m : Fin K ↦
      if (steps m.castSucc).rowLen i ≤ c ∧ c < (steps m.succ).rowLen i then [(m : ℕ)] else []) =
      [] := List.flatMap_eq_nil_iff.mpr fun i hi ↦ List.flatMap_eq_nil_iff.mpr fun m _ ↦ by
    have hlam_gt := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (List.mem_range.mp (List.mem_reverse.mp hi)))
    have hm_ge := YoungDiagram.rowLen_le_of_le (hmono (Fin.zero_le m.castSucc)) i
    rw [h0] at hm_ge; exact ite_eq_right_iff.mpr fun ⟨hlo, _⟩ ↦ absurd hlam_gt (by omega)
  have hmap_sing : ∀ l : List ℕ, l.map (T c) = l.flatMap (fun i ↦ [T c i]) := fun l ↦ by
    induction l <;> simp [*]
  rw [h1, List.reverse_append, List.flatMap_append, hbot, List.append_nil, hmap_sing]
  refine List.flatMap_congr fun i hi ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp (List.mem_reverse.mp hi)
  have h0' : (steps 0).rowLen (a + 1 * k) ≤ c := by
    rw [h0]; exact not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr
      (by rw [YoungDiagram.mem_iff_lt_colLen]; omega))
  have hK' : c < (steps (Fin.last K)).rowLen (a + 1 * k) := by
    rw [hK]; exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  obtain ⟨m₀, hm₀_lo, hm₀_hi⟩ := exists_step_of_mem_sdiff steps h0' hK'
  rw [hmatch m₀ hm₀_lo hm₀_hi, colStepWord_finRange_unique Fin.val hmono m₀ ⟨hm₀_lo, hm₀_hi⟩]

private def chainRowCount {lam ν ξ : YoungDiagram} (C : ColStepChain lam ν ξ) (c k : ℕ) : ℕ :=
  if hk : k < ξ.rowLen 0 then
    (C.steps (⟨k, hk⟩ : Fin (ξ.rowLen 0)).succ).colLen c -
      (C.steps (⟨k, hk⟩ : Fin (ξ.rowLen 0)).castSucc).colLen c
  else 0

private theorem colLen_add_sum_chainRowCount {lam ν ξ : YoungDiagram} (C : ColStepChain lam ν ξ)
    (c : ℕ) {x : ℕ} (hx : x ≤ ξ.rowLen 0) :
    lam.colLen c + ∑ k ∈ Finset.range x, chainRowCount C c k =
      (C.steps ⟨x, Nat.lt_succ_of_le hx⟩).colLen c := by
  induction x with
  | zero =>
    have : (⟨0, Nat.zero_lt_succ (ξ.rowLen 0)⟩ : Fin (ξ.rowLen 0 + 1)) = 0 := rfl
    rw [this, C.steps_zero]; simp
  | succ y ih =>
    have hy : y < ξ.rowLen 0 := hx; rw [Finset.sum_range_succ, ← add_assoc, ih hy.le]
    have hle := YoungDiagram.colLen_le_of_le (C.strip ⟨y, hy⟩).le c
    simp only [chainRowCount, hy, ↓reduceDIte]
    have hc : (⟨y, Nat.lt_succ_of_le hy.le⟩ : Fin (ξ.rowLen 0 + 1)) =
      (⟨y, hy⟩ : Fin (ξ.rowLen 0)).castSucc := rfl
    have hs : (⟨y + 1, Nat.lt_succ_of_le hx⟩ : Fin (ξ.rowLen 0 + 1)) =
      (⟨y, hy⟩ : Fin (ξ.rowLen 0)).succ := rfl
    rw [hc, hs]; omega

private def colStepChainSkewTableau {lam ν ξ : YoungDiagram} (C : ColStepChain lam ν ξ) :
    SkewSemistandardYoungTableau lam.transpose ν.transpose :=
  have hmono : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
  have hle : lam ≤ ν := YoungDiagram.le_of_forall_rowLen_le fun i ↦
    (congrArg (·.rowLen i) C.steps_zero).symm.trans_le
      ((YoungDiagram.rowLen_le_of_le (hmono (Fin.zero_le _)) i).trans_eq
        (congrArg (·.rowLen i) C.steps_last))
  SkewSemistandardYoungTableau.ofRowCount (YoungDiagram.transpose_mono hle) (ξ.rowLen 0)
    (chainRowCount C)
    (fun c ↦ by
      have h := colLen_add_sum_chainRowCount C c le_rfl
      change _ = (C.steps (Fin.last (ξ.rowLen 0))).colLen c at h; rw [C.steps_last] at h
      have := YoungDiagram.colLen_le_of_le hle c
      rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]; omega)
    (fun c x ↦ by
      rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]
      by_cases hx : x < ξ.rowLen 0
      · rw [colLen_add_sum_chainRowCount C (c + 1) hx, colLen_add_sum_chainRowCount C c hx.le]
        have hint := YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp (C.strip ⟨x, hx⟩)
        simpa [YoungDiagram.rowLen_transpose] using (YoungDiagram.interlacedBy_iff.mp hint c).1
      · have hsat : ∀ b y, ξ.rowLen 0 ≤ y →
            lam.colLen b + ∑ k ∈ Finset.range y, chainRowCount C b k = ν.colLen b :=
          fun b y hy ↦ by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy
            have htail : ∑ l ∈ Finset.range d, chainRowCount C b (ξ.rowLen 0 + l) = 0 :=
              Finset.sum_eq_zero fun l _ ↦ dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
            rw [Finset.sum_range_add, htail, add_zero, colLen_add_sum_chainRowCount C b le_rfl]
            exact congrArg (·.colLen b) C.steps_last
        rw [hsat (c + 1) (x + 1) (by omega), hsat c x (not_lt.mp hx)]
        exact ν.colLen_anti c (c + 1) (Nat.le_succ c))

private theorem rowCount_colStepChainSkewTableau {lam ν ξ : YoungDiagram}
    (C : ColStepChain lam ν ξ) (c k : ℕ) :
    (colStepChainSkewTableau C).rowCount c k = chainRowCount C c k :=
  SkewSemistandardYoungTableau.rowCount_ofRowCount _ _ _
    (fun _ l hl ↦ by simp [chainRowCount, not_lt.mpr hl]) c k

private theorem content_colStepChainSkewTableau {lam ν ξ : YoungDiagram}
    (C : ColStepChain lam ν ξ) (k : ℕ) :
    (colStepChainSkewTableau C).content k = ξ.transpose.rowLen k := by
  have hmono : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
  rw [← (colStepChainSkewTableau C).sum_range_rowCount_eq_content k le_rfl,
    YoungDiagram.colLen_transpose]; simp only [rowCount_colStepChainSkewTableau]
  by_cases hk : k < ξ.rowLen 0
  · set m : Fin (ξ.rowLen 0) := ⟨k, hk⟩
    rw [YoungDiagram.rowLen_transpose]; simp only [chainRowCount, hk, ↓reduceDIte]
    have hle_succ : (C.steps m.succ).rowLen 0 ≤ ν.rowLen 0 :=
      (YoungDiagram.rowLen_le_of_le (hmono (Fin.le_last m.succ)) 0).trans_eq
        (congrArg (·.rowLen 0) C.steps_last)
    have hcard_col : ∀ d : YoungDiagram, d.rowLen 0 ≤ ν.rowLen 0 →
        ∑ c ∈ Finset.range (ν.rowLen 0), d.colLen c = d.card := fun d hd ↦ by
      simpa [YoungDiagram.rowLen_transpose, YoungDiagram.card_transpose] using
        (d.transpose.card_eq_sum_range_rowLen (by rwa [YoungDiagram.colLen_transpose])).symm
    rw [Finset.sum_tsub_distrib _ fun c _ ↦ YoungDiagram.colLen_le_of_le (C.strip m).le c,
      hcard_col _ hle_succ, hcard_col _ ((YoungDiagram.rowLen_le_of_le (C.strip m).le 0).trans
        hle_succ), C.card_step m, Nat.add_sub_cancel_left]
  · have hcol_le : ξ.transpose.colLen 0 ≤ k := by rw [YoungDiagram.colLen_transpose]; omega
    rw [Finset.sum_eq_zero fun _ _ ↦ by simp [chainRowCount, hk],
      ξ.transpose.rowLen_eq_zero_of_colLen_le hcol_le]

private def colStepChainToLR {lam ν ξ : YoungDiagram} (C : ColStepChain lam ν ξ) :
    LRTableau lam.transpose ν.transpose ξ.transpose :=
  let hmono : Monotone C.steps := Fin.monotone_iff_le_succ.mpr fun m ↦ (C.strip m).le
  ⟨colStepChainSkewTableau C, funext (content_colStepChainSkewTableau C), by
    have hword := readingWord_eq_of_colLen_sum (colStepChainSkewTableau C) C.steps
      C.steps_zero C.steps_last hmono fun m c ↦ by
        simp only [YoungDiagram.rowLen_transpose, rowCount_colStepChainSkewTableau]
        exact (colLen_add_sum_chainRowCount C c (Nat.le_of_lt_succ m.isLt)).symm
    refine (isAdmissibleSeq_iff_isLatticeWord fun k hk j hjk ↦ ?_).mp (hword ▸
      (isAdmissibleSeq_map_iff (fun _ _ h ↦ Nat.add_lt_add_right h 1)).mp
        (colStepWord_map (· + 1) Fin.val C.steps ▸ C.admissible))
    rw [← List.count_pos_iff, SkewSemistandardYoungTableau.count_readingWord,
      content_colStepChainSkewTableau] at hk ⊢
    exact lt_of_lt_of_le hk (ξ.transpose.rowLen_anti j k hjk.le)⟩

private def stepDiagramOfLR {lam ν ξ : YoungDiagram}
    (T : LRTableau lam.transpose ν.transpose ξ.transpose) (m : Fin (ξ.rowLen 0 + 1)) :
    YoungDiagram :=
  have hanti : Antitone
      (fun c : ℕ ↦ lam.transpose.rowLen c + ∑ k ∈ Finset.range (m : ℕ), T.1.rowCount c k) :=
    antitone_nat_of_succ_le fun c ↦ by
      rcases eq_or_ne (m : ℕ) 0 with hm0 | hmpos
      · rw [hm0]; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact lam.transpose.rowLen_anti c (c + 1) (Nat.le_succ _)
      · obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero hmpos; rw [hx]
        exact (T.1.rowLen_add_sum_range_rowCount_succ_le c x).trans
          (Nat.add_le_add_left (Finset.sum_le_sum_of_subset
            (Finset.range_subset_range.mpr (Nat.le_succ x))) _)
  (YoungDiagram.ofRowLensFin _
    (hanti.comp_monotone (fun _ _ h ↦ h : Monotone (Fin.val : Fin (ν.rowLen 0) → ℕ)))).transpose

private theorem colLen_stepDiagramOfLR {lam ν ξ : YoungDiagram}
    (T : LRTableau lam.transpose ν.transpose ξ.transpose) (m : Fin (ξ.rowLen 0 + 1)) (c : ℕ) :
    (stepDiagramOfLR T m).colLen c =
      lam.transpose.rowLen c + ∑ k ∈ Finset.range (m : ℕ), T.1.rowCount c k := by
  rw [stepDiagramOfLR, ← YoungDiagram.rowLen_transpose, YoungDiagram.transpose_transpose]
  by_cases hc : c < ν.rowLen 0; · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨c, hc⟩
  · have hc' : ν.transpose.colLen 0 ≤ c := by rw [YoungDiagram.colLen_transpose]; exact not_lt.mp hc
    rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hc),
      lam.transpose.rowLen_eq_zero_of_colLen_le ((YoungDiagram.colLen_le_of_le T.1.le 0).trans hc'),
      Finset.sum_eq_zero fun k _ ↦ T.1.rowCount_eq_zero_of_colLen_le hc' k, add_zero]

private theorem eq_of_colLen_eq {d₁ d₂ : YoungDiagram} (h : ∀ c, d₁.colLen c = d₂.colLen c) :
    d₁ = d₂ := by
  rw [← d₁.transpose_transpose, ← d₂.transpose_transpose]
  exact congrArg YoungDiagram.transpose (YoungDiagram.rowLen_injective (funext fun c ↦ by simp [h]))

private def lrToColStepChain {lam ν ξ : YoungDiagram}
    (T : LRTableau lam.transpose ν.transpose ξ.transpose) : ColStepChain lam ν ξ :=
  let K := ξ.rowLen 0
  have h0 : stepDiagramOfLR T 0 = lam := eq_of_colLen_eq fun c ↦ by simp [colLen_stepDiagramOfLR]
  have hK : stepDiagramOfLR T (Fin.last K) = ν := eq_of_colLen_eq fun c ↦ by
    rw [colLen_stepDiagramOfLR, Fin.val_last, T.1.sum_range_rowCount_of_forall_lt fun i h1 h2 ↦
      by simpa [YoungDiagram.colLen_transpose] using
        T.1.apply_lt_colLen_zero_of_content_le (ν := ξ.transpose) (fun k ↦ by rw [T.2.1]) h1 h2]
    have := YoungDiagram.rowLen_le_of_le T.1.le c
    rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose] at this ⊢; omega
  have hstrip : ∀ m : Fin K,
      (stepDiagramOfLR T m.succ).IsVerticalStrip (stepDiagramOfLR T m.castSucc) := fun m ↦ by
    rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose, YoungDiagram.interlacedBy_iff]
    intro c
    rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
      colLen_stepDiagramOfLR, colLen_stepDiagramOfLR, colLen_stepDiagramOfLR, Fin.val_succ,
      Fin.val_castSucc]
    exact ⟨T.1.rowLen_add_sum_range_rowCount_succ_le c m, Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ _))) _⟩
  { steps := stepDiagramOfLR T, steps_zero := h0, steps_last := hK, strip := hstrip
    card_step := fun m ↦ by
      have hcard : ∀ s : Fin (K + 1), (stepDiagramOfLR T s).card =
          ∑ c ∈ Finset.range (ν.rowLen 0), (stepDiagramOfLR T s).colLen c := fun s ↦ by
        simpa [YoungDiagram.rowLen_transpose, YoungDiagram.card_transpose] using
          (stepDiagramOfLR T s).transpose.card_eq_sum_range_rowLen
            (by rw [stepDiagramOfLR, YoungDiagram.transpose_transpose]
                exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
      rw [hcard m.succ, hcard m.castSucc]
      simp only [colLen_stepDiagramOfLR, Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ,
        ← add_assoc, Finset.sum_add_distrib]
      rw [T.1.sum_range_rowCount_eq_content m (by rw [YoungDiagram.colLen_transpose]),
        congrFun T.2.1 m, YoungDiagram.rowLen_transpose]
    admissible := by
      have hword := readingWord_eq_of_colLen_sum T.1 (stepDiagramOfLR T) h0 hK
        (Fin.monotone_iff_le_succ.mpr fun m ↦ (hstrip m).le) (colLen_stepDiagramOfLR T)
      rw [show (fun m : Fin K ↦ (m : ℕ) + 1) = (· + 1) ∘ Fin.val from rfl,
        colStepWord_map (· + 1) Fin.val (stepDiagramOfLR T),
        isAdmissibleSeq_map_iff (fun _ _ h ↦ Nat.add_lt_add_right h 1), ← hword]
      exact IsLatticeWord.isAdmissibleSeq T.2.2 }

/-- Equivalence between column-step chains `ColStepChain lam ν ξ` and transposed
Littlewood–Richardson tableaux `LRTableau lam.transpose ν.transpose ξ.transpose`. -/
def colStepChainEquivLRTableau (lam ν ξ : YoungDiagram) :
    ColStepChain lam ν ξ ≃ LRTableau lam.transpose ν.transpose ξ.transpose where
  toFun := colStepChainToLR
  invFun := lrToColStepChain
  left_inv C := by
    ext m : 2; refine eq_of_colLen_eq fun c ↦ ?_
    change (stepDiagramOfLR (colStepChainToLR C) m).colLen c = (C.steps m).colLen c
    rw [colLen_stepDiagramOfLR, YoungDiagram.rowLen_transpose]
    simp only [colStepChainToLR, rowCount_colStepChainSkewTableau]
    exact colLen_add_sum_chainRowCount C c (Nat.le_of_lt_succ m.isLt)
  right_inv T := by
    refine Subtype.ext (SkewSemistandardYoungTableau.eq_of_rowCount_eq fun c k ↦ ?_)
    change (colStepChainSkewTableau (lrToColStepChain T)).rowCount c k = T.1.rowCount c k
    rw [rowCount_colStepChainSkewTableau, chainRowCount]; split_ifs with hk
    · change (stepDiagramOfLR T (⟨k, hk⟩ : Fin (ξ.rowLen 0)).succ).colLen c -
        (stepDiagramOfLR T (⟨k, hk⟩ : Fin (ξ.rowLen 0)).castSucc).colLen c = T.1.rowCount c k
      rw [colLen_stepDiagramOfLR, colLen_stepDiagramOfLR, Fin.val_succ, Fin.val_castSucc,
        Finset.sum_range_succ, ← add_assoc, Nat.add_sub_cancel_left]
    · symm
      have h0 := T.1.sum_range_rowCount_eq_content k (by rw [YoungDiagram.colLen_transpose])
      have hcol_le : ξ.transpose.colLen 0 ≤ k := by rw [YoungDiagram.colLen_transpose]; omega
      have hc0 : T.1.content k = 0 := by
        rw [congrFun T.2.1 k, ξ.transpose.rowLen_eq_zero_of_colLen_le hcol_le]
      rw [hc0, Finset.sum_eq_zero_iff] at h0
      by_cases hc : c < ν.rowLen 0; · exact h0 c (Finset.mem_range.mpr hc)
      · exact T.1.rowCount_eq_zero_of_colLen_le
          (by rw [YoungDiagram.colLen_transpose]; exact not_lt.mp hc) k

/-- Casting a partition along an equality of sums does not change `YoungDiagram.ofPartition`. -/
theorem ofPartition_eq_rec {a b : ℕ} (hab : b = a) (μ : b.Partition) :
    YoungDiagram.ofPartition (hab ▸ μ) = YoungDiagram.ofPartition μ := by subst hab; rfl

theorem natCard_colStepChain (lam ν ξ : YoungDiagram) :
    Nat.card (ColStepChain lam ν ξ) = Nat.card (LRTableau lam ν ξ) :=
  (Nat.card_congr (colStepChainEquivLRTableau lam ν ξ)).trans
    (natCard_lrTableau_transpose lam ν ξ)

end Papers.arxiv_2507_22981
