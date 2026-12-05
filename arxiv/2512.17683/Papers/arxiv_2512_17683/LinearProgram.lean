module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SequenceSaturation.MatrixPlacements
public import PaperLib.Combinatorics.Words.SequenceSaturation.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Linear Programming Characterization of Sequence Saturation

Formalization of Section 5 of Shihan Kanungo, *Upper Bounds for
Sequence Saturation* (`arXiv:2512.17683`), establishing the exact integer linear programming
formulation of $\Sat(n, u)$ for `2 ≤ distinctLetterCount u` and `distinctLetterCount u - 1 ≤ n`.

## Main declarations

* `Papers.arxiv_2512_17683.uPatternPlacementsAt`,
  `Papers.arxiv_2512_17683.uPlusPatternPlacementsAt`,
  `Papers.arxiv_2512_17683.uMinusPatternPlacementsAt`: local pattern-star families $A_{i, j}$,
  $A^+_{i, j}$, and $A^-_{i, j}$.
* `Papers.arxiv_2512_17683.exists_uOrMinusPatternPlacement_of_containsSeqCopy_insertAt_before`,
  `Papers.arxiv_2512_17683.exists_uOrPlusPatternPlacement_of_containsSeqCopy_insertAt_before`,
  `Papers.arxiv_2512_17683.exists_uOrPlusPatternPlacement_of_containsSeqCopy_insertAt_after`,
  `Papers.arxiv_2512_17683.exists_uOrMinusPatternPlacement_of_containsSeqCopy_insertAt_after`,
  `Papers.arxiv_2512_17683.containsSeqCopy_insertAt_before_and_after_of_uPatternPlacement`,
  `Papers.arxiv_2512_17683.containsSeqCopy_insertAt_of_uPlusPatternPlacement_pinned`,
  `Papers.arxiv_2512_17683.containsSeqCopy_insertAt_of_uMinusPatternPlacement_pinned`:
  column-pinned forward and converse single-letter insertion bridges.
* `Papers.arxiv_2512_17683.IsSatLPFeasible`: repaired ILP feasibility predicate.
* `Papers.arxiv_2512_17683.seqSat_le_sum_of_isSatLPFeasible`,
  `Papers.arxiv_2512_17683.exists_isSatLPFeasible_sum_eq_seqSat`,
  `Papers.arxiv_2512_17683.isLeast_sum_isSatLPFeasible_eq_seqSat`: soundness, attainment, and
  exact minimization theorem $\min \sum x_{i, j} = \Sat(n, u)$.

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `kanungo-paper.tex`:
  * `\label{thm: linear program}` (with verified source discrepancies repaired).

## Formalization Notes

Four discrepancies in the printed linear program are repaired here
and proved against concrete counterexamples in `Papers.arxiv_2512_17683.ErrataCounterexamples`:
1. Row index range `1 ≤ i ≤ r` repaired to `i : Fin n` (`1 ≤ i ≤ n`).
2. Integrality `y_{P'} ∈ {0, 1}` extended from `𝒫` to `𝒫 ∪ 𝒫⁺ ∪ 𝒫⁻`.
3. Corrected signs and `BEFORE`/`AFTER` sparsity windows across the four change-one inequalities.
4. Nontriviality constraint `x_{i, i} = 1` indexed over `i < min n (r - 1)` under `2 ≤ r`,
   `r - 1 ≤ n`.
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

/-! ### 1. Local Pattern Stars -/

section LocalStars

/-- Local `u`-pattern star `A_{i, j}`: all `u`-pattern placements containing coordinate `p`. -/
noncomputable def uPatternPlacementsAt {β : Type*} (u : List β) (n N : ℕ) (p : Fin n × Fin N) :
    Finset (Finset (Fin n × Fin N)) :=
  (uPatternPlacements u n N).filter fun P' ↦ p ∈ P'

/-- Definitional unfolding of `uPatternPlacementsAt`. -/
theorem uPatternPlacementsAt_def {β : Type*} (u : List β) (n N : ℕ) (p : Fin n × Fin N) :
    uPatternPlacementsAt u n N p = (uPatternPlacements u n N).filter fun P' ↦ p ∈ P' := by
  unfold uPatternPlacementsAt; rfl

@[simp, grind =]
theorem mem_uPatternPlacementsAt_iff {β : Type*} {u : List β} {n N : ℕ} {p : Fin n × Fin N}
    {P' : Finset (Fin n × Fin N)} :
    P' ∈ uPatternPlacementsAt u n N p ↔ P' ∈ uPatternPlacements u n N ∧ p ∈ P' := by
  simp [uPatternPlacementsAt]

/-- Local `u⁺`-pattern star `A⁺_{i, j}`: all `u⁺`-pattern placements containing coordinate `p`. -/
noncomputable def uPlusPatternPlacementsAt {β : Type*} (u : List β) (n N : ℕ)
    (p : Fin n × Fin N) : Finset (Finset (Fin n × Fin N)) :=
  (uPlusPatternPlacements u n N).filter fun Q' ↦ p ∈ Q'

/-- Definitional unfolding of `uPlusPatternPlacementsAt`. -/
theorem uPlusPatternPlacementsAt_def {β : Type*} (u : List β) (n N : ℕ) (p : Fin n × Fin N) :
    uPlusPatternPlacementsAt u n N p =
      (uPlusPatternPlacements u n N).filter fun Q' ↦ p ∈ Q' := by
  unfold uPlusPatternPlacementsAt; rfl

@[simp, grind =]
theorem mem_uPlusPatternPlacementsAt_iff {β : Type*} {u : List β} {n N : ℕ}
    {p : Fin n × Fin N} {Q' : Finset (Fin n × Fin N)} :
    Q' ∈ uPlusPatternPlacementsAt u n N p ↔ Q' ∈ uPlusPatternPlacements u n N ∧ p ∈ Q' := by
  simp [uPlusPatternPlacementsAt]

/-- Local `u⁻`-pattern star `A⁻_{i, j}`: all `u⁻`-pattern placements containing coordinate `p`. -/
noncomputable def uMinusPatternPlacementsAt {β : Type*} (u : List β) (n N : ℕ)
    (p : Fin n × Fin N) : Finset (Finset (Fin n × Fin N)) :=
  (uMinusPatternPlacements u n N).filter fun Q' ↦ p ∈ Q'

/-- Definitional unfolding of `uMinusPatternPlacementsAt`. -/
theorem uMinusPatternPlacementsAt_def {β : Type*} (u : List β) (n N : ℕ) (p : Fin n × Fin N) :
    uMinusPatternPlacementsAt u n N p =
      (uMinusPatternPlacements u n N).filter fun Q' ↦ p ∈ Q' := by
  unfold uMinusPatternPlacementsAt; rfl

@[simp, grind =]
theorem mem_uMinusPatternPlacementsAt_iff {β : Type*} {u : List β} {n N : ℕ}
    {p : Fin n × Fin N} {Q' : Finset (Fin n × Fin N)} :
    Q' ∈ uMinusPatternPlacementsAt u n N p ↔ Q' ∈ uMinusPatternPlacements u n N ∧ p ∈ Q' := by
  simp [uMinusPatternPlacementsAt]

end LocalStars

/-! ### 2. Column-Pinned Insertion Bridges -/

section PinnedBridges

private lemma insertAt_getElem_lt {α : Type*} (s : List α) (p : Fin (s.length + 1)) (a : α)
    {k : ℕ} (hk : k < p.1) :
    (insertAt s p a)[k]'(by rw [length_insertAt]; exact lt_trans hk p.isLt) =
      s[k]'(lt_of_lt_of_le hk (Nat.lt_succ_iff.mp p.isLt)) := by
  have hlen : (s.take p.1).length = p.1 := by simp [List.length_take, Nat.lt_succ_iff.mp p.isLt]
  simp only [insertAt_def, List.getElem_append_left (by omega : k < (s.take p.1).length),
    List.getElem_take]

private lemma insertAt_getElem_eq {α : Type*} (s : List α) (p : Fin (s.length + 1)) (a : α) :
    (insertAt s p a)[p.1]'(by rw [length_insertAt]; exact p.isLt) = a := by
  have hlen : (s.take p.1).length = p.1 := by simp [List.length_take, Nat.lt_succ_iff.mp p.isLt]
  simp only [insertAt_def, List.getElem_append_right (by omega : (s.take p.1).length ≤ p.1),
    hlen, Nat.sub_self, List.getElem_cons_zero]

private lemma insertAt_getElem_gt {α : Type*} (s : List α) (p : Fin (s.length + 1)) (a : α)
    {k : ℕ} (hk_gt : p.1 < k) (hk_lt : k < s.length + 1) :
    (insertAt s p a)[k]'(by rw [length_insertAt]; exact hk_lt) = s[k - 1]'(by omega) := by
  have hlen : (s.take p.1).length = p.1 := by simp [List.length_take, Nat.lt_succ_iff.mp p.isLt]
  obtain ⟨d, hd⟩ : ∃ d, k - p.1 = d + 1 := ⟨k - p.1 - 1, by omega⟩
  simp only [insertAt_def, List.getElem_append_right (by omega : (s.take p.1).length ≤ k), hlen,
    hd, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega

private lemma forward_pinned_data {β : Type*} {n : ℕ} {s : List (Fin n)} {u : List β}
    (hav : AvoidsSeq s u) (p : Fin (s.length + 1)) (a : Fin n)
    (hcopy : ContainsSeqCopy (insertAt s p a) u) :
    ∃ (e : Fin u.length ↪o Fin (insertAt s p a).length) (t : Fin u.length)
      (ρ : Fin (distinctLetterCount u) ↪o Fin n)
      (f : Fin u.length → Fin (distinctLetterCount u)),
      (e t).1 = p.1 ∧ IsSeqIso u (List.ofFn f) ∧ ρ (f t) = a ∧
      (∀ k : Fin u.length, ρ (f k) = (insertAt s p a)[e k]) := by
  have hs'_len : (insertAt s p a).length = s.length + 1 := length_insertAt s p a
  obtain ⟨e, he⟩ := containsSeqCopy_iff_exists_orderEmbedding.mp hcopy
  have hex_t : ∃ t : Fin u.length, (e t).1 = p.1 := by
    by_contra hno; push Not at hno; apply hav; rw [containsSeqCopy_iff_exists_orderEmbedding]
    let e₀ : Fin u.length → Fin s.length := fun k ↦
      if hlt : (e k).1 < p.1 then ⟨(e k).1, by have := p.isLt; omega⟩
      else ⟨(e k).1 - 1, by
        have : (e k).1 < s.length + 1 := hs'_len ▸ (e k).isLt; have := hno k; omega⟩
    let e_emb : Fin u.length ↪o Fin s.length := OrderEmbedding.ofStrictMono e₀ fun k₁ k₂ hk ↦ by
      have h12 : (e k₁).1 < (e k₂).1 := e.strictMono hk; have := hno k₁; have := hno k₂
      dsimp only [e₀]; split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)
    refine ⟨e_emb, fun i j ↦ ?_⟩
    have hget : ∀ k, s[e_emb k] = (insertAt s p a)[e k] := fun k ↦ by
      change s[(e₀ k).1] = _; have := hno k; dsimp only [e₀]
      split_ifs with hlt
      · exact (insertAt_getElem_lt s p a hlt).symm
      · exact (insertAt_getElem_gt s p a (by omega) (hs'_len ▸ (e k).isLt)).symm
    rw [hget i, hget j]; exact he i j
  obtain ⟨t, ht⟩ := hex_t
  let w : List (Fin n) := List.ofFn fun k : Fin u.length ↦ (insertAt s p a)[e k]
  obtain ⟨ρ, f, hρf, hf_iso⟩ := exists_orderEmb_seqIso_ofFn
    (⟨by simp [w], fun i₁ i₂ ↦ by
      simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_ofFn, w]; exact he _ _⟩ : IsSeqIso u w)
  have hρf' : ∀ k : Fin u.length, ρ (f k) = (insertAt s p a)[e k] :=
    fun k ↦ by simpa [w] using hρf k
  refine ⟨e, t, ρ, f, ht, hf_iso, (hρf' t).trans ?_, hρf'⟩
  simp only [Fin.getElem_fin, ht]; exact insertAt_getElem_eq s p a

private lemma forward_pinned_pos {α : Type*} {s : List α} {m : ℕ}
    (p : Fin (s.length + 1)) (a : α) (e : Fin m ↪o Fin (insertAt s p a).length)
    (t : Fin m) (ht : (e t).1 = p.1) (g : Fin m → α)
    (hg : ∀ k : Fin m, g k = (insertAt s p a)[e k]) :
    let pos : Fin m → ℕ := fun k ↦ if k < t then (e k).1 else (e k).1 - 1
    (∀ {k}, k ≠ t → pos k < s.length) ∧
    (∀ {k}, k ≠ t → ∀ hlt : pos k < s.length, s[pos k]'hlt = g k) ∧
    (∀ {k₁ k₂}, k₁ ≠ t → k₂ ≠ t → k₁ < k₂ → pos k₁ < pos k₂) := by
  have hs'_len : (insertAt s p a).length = s.length + 1 := length_insertAt s p a
  intro pos
  refine ⟨fun {k} hkt ↦ ?_, fun {k} hk _ ↦ ?_, fun {k₁ k₂} hk₁ hk₂ hlt ↦ ?_⟩
  · dsimp only [pos]; split_ifs with hlt
    · have := Fin.lt_def.mp (e.strictMono hlt); have := p.isLt; omega
    · have := Fin.lt_def.mp (e.strictMono (lt_of_le_of_ne (le_of_not_gt hlt) hkt.symm))
      have : (e k).1 < s.length + 1 := hs'_len ▸ (e k).isLt; omega
  · rw [hg k]; dsimp only [pos]; split_ifs with hlt
    · exact (insertAt_getElem_lt s p a (ht ▸ e.strictMono hlt)).symm
    · exact (insertAt_getElem_gt s p a
        (ht ▸ e.strictMono (lt_of_le_of_ne (le_of_not_gt hlt) hk.symm))
        (hs'_len ▸ (e k).isLt)).symm
  · have he12 := e.strictMono hlt; dsimp only [pos]
    by_cases h1 : k₁ < t <;> by_cases h2 : k₂ < t
    · simp [h1, h2, he12]
    · have := Fin.lt_def.mp (e.strictMono (lt_of_le_of_ne (le_of_not_gt h2) hk₂.symm))
      have := Fin.lt_def.mp (e.strictMono h1); simp only [h1, h2, ↓reduceIte]; omega
    · exfalso; have : t < k₁ := lt_of_le_of_ne (le_of_not_gt h1) hk₁.symm; omega
    · have := Fin.lt_def.mp (e.strictMono (lt_of_le_of_ne (le_of_not_gt h1) hk₁.symm))
      simp only [h1, h2, ↓reduceIte]; omega

private lemma mk_pinned_uPattern {β : Type*} {n N : ℕ} {s : List (Fin n)} {u : List β}
    (hsN : s.length ≤ N) (a : Fin n) (j : Fin s.length)
    (ρ : Fin (distinctLetterCount u) ↪o Fin n)
    (f : Fin u.length → Fin (distinctLetterCount u)) (hf_iso : IsSeqIso u (List.ofFn f))
    (t : Fin u.length) (κ₀ : Fin u.length → Fin s.length) (hκ₀_mono : StrictMono κ₀)
    (hκ₀_t : κ₀ t = j) (ha_eq : ρ (f t) = a)
    (hκ₀_other : ∀ k : Fin u.length, k ≠ t → s[κ₀ k] = ρ (f k)) :
    ∃ P' ∈ uPatternPlacements u n N, (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) := by
  let κ := (OrderEmbedding.ofStrictMono κ₀ hκ₀_mono).trans (finCastLEOrderEmb hsN)
  let P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ :=
    Matrix.of fun x y ↦ if f y = x then 1 else 0
  have hP : IsUPattern u P := isUPattern_iff.mpr
    ⟨fun x y ↦ by simp only [P, Matrix.of_apply]; split_ifs <;> simp,
     fun y ↦ by simp [P], f, fun y ↦ by simp [P], hf_iso⟩
  refine ⟨(matrixSupport P).image (fun q ↦ (ρ q.1, κ q.2)),
    mem_uPatternPlacements_iff.mpr ⟨P, ρ, κ, hP, rfl⟩,
    Finset.mem_image.mpr ⟨(f t, t), mem_matrixSupport_iff.mpr (by simp [P]),
      Prod.ext ha_eq (by simp [κ, hκ₀_t])⟩, fun q hq ↦ ?_⟩
  obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
  obtain ⟨⟨x, k⟩, hxk, rfl⟩ := Finset.mem_image.mp hq_mem
  have hfx : f k = x := by
    have := mem_matrixSupport_iff.mp hxk; simp only [P, Matrix.of_apply] at this
    by_contra hne; simp [hne] at this
  subst hfx; have hkt : k ≠ t := fun heq ↦
    hq_ne (by subst heq; exact Prod.ext ha_eq (by simp [κ, hκ₀_t]))
  rw [mem_matrixSupport_iff, seqToZeroOneMatrix_eq_one_iff]
  have hκ_eq : (κ k).1 = (κ₀ k).1 := by simp [κ]
  exact ⟨hκ_eq ▸ (κ₀ k).isLt, by simpa [hκ_eq] using hκ₀_other k hkt⟩

private lemma mk_pinned_twoRow_placement {β : Type*} {n N : ℕ} {s : List (Fin n)} {u : List β}
    (hsN : s.length ≤ N) (a : Fin n) (j : Fin s.length)
    (ρ : Fin (distinctLetterCount u) ↪o Fin n)
    (f : Fin u.length → Fin (distinctLetterCount u)) (hf_iso : IsSeqIso u (List.ofFn f))
    (c : Fin (u.length - 1)) (κ₀ : Fin (u.length - 1) → Fin s.length)
    (hκ₀_mono : StrictMono κ₀) (hκ₀_c : κ₀ c = j) (t_new t_old : Fin u.length)
    (hpair : (t_new.1 = c.1 ∧ t_old.1 = c.1 + 1) ∨ (t_old.1 = c.1 ∧ t_new.1 = c.1 + 1))
    (ha_eq : ρ (f t_new) = a) (hs_j : s[j] = ρ (f t_old)) (hne : a ≠ s[j])
    (hκ₀_other : ∀ col : Fin (u.length - 1), col ≠ c →
      s[κ₀ col] = ρ (if col.1 < c.1 then f ⟨col.1, by omega⟩ else f ⟨col.1 + 1, by omega⟩)) :
    ∃ Q' : Finset (Fin n × Fin N),
      ((f ⟨c.1, by omega⟩ < f ⟨c.1 + 1, by omega⟩ → Q' ∈ uMinusPatternPlacements u n N) ∧
       (f ⟨c.1 + 1, by omega⟩ < f ⟨c.1, by omega⟩ → Q' ∈ uPlusPatternPlacements u n N)) ∧
      (a, Fin.castLE hsN j) ∈ Q' ∧
      Q'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) := by
  let rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u) := fun col ↦
    if col.1 < c.1 then f ⟨col.1, by omega⟩ else f ⟨col.1 + 1, by omega⟩
  let κ := (OrderEmbedding.ofStrictMono κ₀ hκ₀_mono).trans (finCastLEOrderEmb hsN)
  let r_c := f ⟨c.1, by omega⟩; let r_s := f ⟨c.1 + 1, by omega⟩
  have hpair_rows : (r_c = f t_new ∧ r_s = f t_old) ∨ (r_c = f t_old ∧ r_s = f t_new) := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg f (Fin.ext h1.symm), congrArg f (Fin.ext h2.symm)⟩
    · exact Or.inr ⟨congrArg f (Fin.ext h1.symm), congrArg f (Fin.ext h2.symm)⟩
  have hi_ne : f t_new ≠ f t_old := fun heq ↦
    hne (ha_eq.symm.trans ((congrArg ρ heq).trans hs_j.symm))
  have hne_rc_rs : r_c ≠ r_s := by
    rcases hpair_rows with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2]]
    exacts [hi_ne, hi_ne.symm]
  let i_lo := min r_c r_s; let i_hi := max r_c r_s
  have h_ilo_hi : i_lo < i_hi := lt_of_le_of_ne min_le_max (by
    rcases lt_or_gt_of_ne hne_rc_rs with h | h <;> simp [i_lo, i_hi, h.le, h.ne])
  let Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ := Matrix.of fun r col ↦
    if col = c then if r = i_lo ∨ r = i_hi then 1 else 0 else if rowOf col = r then 1 else 0
  have hQ01 : Q.IsZeroOneValued := fun r col ↦ by simp only [Q, Matrix.of_apply]; split_ifs <;> simp
  have hQcol : ∀ r, Q r c = 1 ↔ r = i_lo ∨ r = i_hi := fun r ↦ by
    simp only [Q, Matrix.of_apply, ↓reduceIte]; split_ifs with h <;> simp [h]
  have hexp : expandTwoRowColumn c r_c r_s rowOf = List.ofFn f := by
    refine List.ext_getElem (by simp; omega) fun k _ hk₂ ↦ ?_
    have hku : k < u.length := by simpa using hk₂
    simp only [List.getElem_ofFn]; rcases lt_trichotomy k c.1 with hlt | rfl | hgt
    · rw [getElem_expandTwoRowColumn_lt c r_c r_s rowOf hlt]; simp only [rowOf, hlt, ↓reduceIte]
    · rw [getElem_expandTwoRowColumn_eq]
    · rcases eq_or_ne k (c.1 + 1) with rfl | hne_k
      · rw [getElem_expandTwoRowColumn_succ]
      · rw [getElem_expandTwoRowColumn_gt c r_c r_s rowOf (by omega) (by omega)]
        simp only [rowOf, show ¬ k - 1 < c.1 by omega, ↓reduceIte]
        exact congrArg f (Fin.ext (by dsimp; omega))
  let Q' := (matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2))
  have hft_mem : f t_new = i_lo ∨ f t_new = i_hi := by
    rcases hpair_rows with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;>
      rcases le_total r_c r_s with h | h <;> simp [i_lo, i_hi, h]
  have hmem_pt : (a, Fin.castLE hsN j) ∈ Q' :=
    Finset.mem_image.mpr ⟨(f t_new, c), mem_matrixSupport_iff.mpr ((hQcol (f t_new)).mpr hft_mem),
      Prod.ext ha_eq (by simp [κ, hκ₀_c])⟩
  have hsub : Q'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) := by
    intro q hq; obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
    obtain ⟨⟨r, col⟩, hrc, rfl⟩ := Finset.mem_image.mp hq_mem
    have hrc1 : Q r col = 1 := mem_matrixSupport_iff.mp hrc
    by_cases hcolc : col = c
    · subst hcolc
      have hr_ne : r ≠ f t_new := fun heq ↦
        hq_ne (by subst heq; exact Prod.ext ha_eq (by simp [κ, hκ₀_c]))
      have hr_old : r = f t_old := by
        have hp' : r = r_c ∨ r = r_s := by
          rcases (hQcol r).mp hrc1 with rfl | rfl <;>
            rcases le_total r_c r_s with h | h <;> simp [i_lo, i_hi, h]
        rcases hpair_rows with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp' with h | h <;> simp_all
      subst hr_old; rw [mem_matrixSupport_iff, seqToZeroOneMatrix_eq_one_iff]
      exact ⟨by simp [κ, hκ₀_c], by simpa [κ, hκ₀_c] using hs_j⟩
    · have hrow_eq : rowOf col = r := by
        simp only [Q, Matrix.of_apply, hcolc, ↓reduceIte] at hrc1; by_contra hne; simp [hne] at hrc1
      subst hrow_eq; rw [mem_matrixSupport_iff, seqToZeroOneMatrix_eq_one_iff]
      exact ⟨by simp [κ], by simpa [κ, rowOf] using hκ₀_other col hcolc⟩
  have h_exp_iso : IsSeqIso u (expandTwoRowColumn c r_c r_s rowOf) := hexp ▸ hf_iso
  refine ⟨Q', ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩, hmem_pt, hsub⟩
  · refine mem_uMinusPatternPlacements_iff.mpr ⟨Q, ρ, κ, isUMinusPattern_iff.mpr
      ⟨by omega, hQ01, c, i_lo, i_hi, h_ilo_hi, hQcol, fun col hc ↦ by simp [Q, hc],
       rowOf, fun col hc ↦ by simp [Q, hc], ?_⟩, rfl⟩
    dsimp only [i_lo, i_hi]; rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact h_exp_iso
  · refine mem_uPlusPatternPlacements_iff.mpr ⟨Q, ρ, κ, isUPlusPattern_iff.mpr
      ⟨by omega, hQ01, c, i_lo, i_hi, h_ilo_hi, hQcol, fun col hc ↦ by simp [Q, hc],
       rowOf, fun col hc ↦ by simp [Q, hc], ?_⟩, rfl⟩
    dsimp only [i_lo, i_hi]; rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact h_exp_iso

private lemma forward_pinned_twoRow {β : Type*} {n N : ℕ} {s : List (Fin n)} {u : List β}
    (hsN : s.length ≤ N) (j : Fin s.length) (a : Fin n)
    (ρ : Fin (distinctLetterCount u) ↪o Fin n) (f : Fin u.length → Fin (distinctLetterCount u))
    (hf_iso : IsSeqIso u (List.ofFn f)) (t : Fin u.length) (pos : Fin u.length → ℕ)
    (hpos_lt : ∀ {k : Fin u.length}, k ≠ t → pos k < s.length)
    (hpos_get : ∀ {k : Fin u.length}, k ≠ t → ∀ hlt : pos k < s.length, s[pos k]'hlt = ρ (f k))
    (hpos_mono : ∀ {k₁ k₂ : Fin u.length}, k₁ ≠ t → k₂ ≠ t → k₁ < k₂ → pos k₁ < pos k₂)
    (ha_eq : ρ (f t) = a) (hne : a ≠ s[j]) (c : Fin (u.length - 1)) (t_adj : Fin u.length)
    (ht_ne : t_adj ≠ t) (hpos_adj : pos t_adj = j.1)
    (hpair : (t.1 = c.1 ∧ t_adj.1 = c.1 + 1) ∨ (t_adj.1 = c.1 ∧ t.1 = c.1 + 1)) :
    ∃ Q' : Finset (Fin n × Fin N),
      ((f ⟨c.1, by omega⟩ < f ⟨c.1 + 1, by omega⟩ → Q' ∈ uMinusPatternPlacements u n N) ∧
       (f ⟨c.1 + 1, by omega⟩ < f ⟨c.1, by omega⟩ → Q' ∈ uPlusPatternPlacements u n N)) ∧
      (a, Fin.castLE hsN j) ∈ Q' ∧
      Q'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) := by
  have hu1 : (u.length - 1) + 1 = u.length := by have := c.isLt; omega
  let t_cast : Fin ((u.length - 1) + 1) := t.cast hu1.symm
  have hsucc_ne : ∀ col : Fin (u.length - 1), (t_cast.succAbove col).cast hu1 ≠ t := fun col h ↦
    Fin.succAbove_ne t_cast col (Fin.ext (by simpa [t_cast] using congrArg Fin.val h))
  let κ₀ : Fin (u.length - 1) → Fin s.length :=
    fun col ↦ ⟨pos ((t_cast.succAbove col).cast hu1), hpos_lt (hsucc_ne col)⟩
  have hκ₀_mono : StrictMono κ₀ := fun c₁ c₂ hc ↦
    Fin.lt_def.mpr (hpos_mono (hsucc_ne c₁) (hsucc_ne c₂) (Fin.strictMono_succAbove t_cast hc))
  have hsucc_c : (t_cast.succAbove c).cast hu1 = t_adj := by
    rcases hpair with ⟨htc, hta⟩ | ⟨hta, htc⟩
    · have hle : t_cast ≤ c.castSucc := Fin.le_def.mpr (by dsimp [t_cast]; omega)
      ext; simp [Fin.succAbove_of_le_castSucc t_cast c hle, hta]
    · have hlt : c.castSucc < t_cast := Fin.lt_def.mpr (by dsimp [t_cast]; omega)
      ext; simp [Fin.succAbove_of_castSucc_lt t_cast c hlt, hta]
  have hsucc_col : ∀ col : Fin (u.length - 1), col ≠ c →
      (t_cast.succAbove col).cast hu1 =
        if col.1 < c.1 then ⟨col.1, by omega⟩ else ⟨col.1 + 1, by omega⟩ := fun col hne_c ↦ by
    have hval_ne : col.1 ≠ c.1 := Fin.val_ne_of_ne hne_c
    split_ifs with hlt
    · have hc' : col.castSucc < t_cast := Fin.lt_def.mpr
        (by rcases hpair with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [t_cast] <;> omega)
      ext; simp [Fin.succAbove_of_castSucc_lt t_cast col hc']
    · have hc' : t_cast ≤ col.castSucc := Fin.le_def.mpr
        (by rcases hpair with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [t_cast] <;> omega)
      ext; simp [Fin.succAbove_of_le_castSucc t_cast col hc']
  have hsj_eq : s[j] = ρ (f t_adj) := by
    rw [← hpos_get ht_ne (hpos_lt ht_ne)]
    simp only [Fin.getElem_fin]; congr 1; exact hpos_adj.symm
  have hκ₀_c : κ₀ c = j := Fin.ext ((congrArg pos hsucc_c).trans hpos_adj)
  refine mk_pinned_twoRow_placement hsN a j ρ f hf_iso c κ₀ hκ₀_mono hκ₀_c t t_adj hpair ha_eq
    hsj_eq hne fun col hcol ↦ ?_
  have h1 := hpos_get (hsucc_ne col) (hpos_lt (hsucc_ne col))
  by_cases hlt : col.1 < c.1 <;>
    simpa only [Fin.getElem_fin, κ₀, hsucc_col col hcol, hlt, ↓reduceIte] using h1

private lemma forward_before_pinned {β : Type*} {n N : ℕ} {s : List (Fin n)} {u : List β}
    (hav : AvoidsSeq s u) (hsN : s.length ≤ N) (j : Fin s.length) (a : Fin n) (hne : a ≠ s[j])
    (hcopy : ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ a) u) :
    (a < s[j] → ∃ P' ∈ uPatternPlacements u n N ∪ uMinusPatternPlacements u n N,
      (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) ∧
    (s[j] < a → ∃ P' ∈ uPatternPlacements u n N ∪ uPlusPatternPlacements u n N,
      (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) := by
  let p : Fin (s.length + 1) := ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩
  obtain ⟨e, t, ρ, f, ht, hf_iso, ha_eq, hρf'⟩ := forward_pinned_data hav p a hcopy
  let pos : Fin u.length → ℕ := fun k ↦ if k < t then (e k).1 else (e k).1 - 1
  obtain ⟨hpos_lt, hpos_get, hpos_mono⟩ := forward_pinned_pos p a e t ht (fun k ↦ ρ (f k)) hρf'
  by_cases hcase : ∀ k : Fin u.length, t < k → j.1 < pos k
  · let κ₀ : Fin u.length → Fin s.length := fun k ↦ if hk : k = t then j else ⟨pos k, hpos_lt hk⟩
    have hκ₀_mono : StrictMono κ₀ := fun k₁ k₂ hk ↦ by
      by_cases h1 : k₁ = t <;> by_cases h2 : k₂ = t <;> simp only [κ₀, h1, h2, ↓reduceDIte]
      · exfalso; subst h1 h2; exact lt_irrefl _ hk
      · exact Fin.lt_def.mpr (hcase k₂ (h1 ▸ hk))
      · have hlt_e : (e k₁).1 < p.1 := ht ▸ Fin.lt_def.mp (e.strictMono (h2 ▸ hk))
        exact Fin.lt_def.mpr (by dsimp [pos, p] at *; simp [h2 ▸ hk]; omega)
      · exact Fin.lt_def.mpr (hpos_mono h1 h2 hk)
    obtain ⟨P', hmem, hij, hsub⟩ := mk_pinned_uPattern hsN a j ρ f hf_iso t κ₀ hκ₀_mono
      (by simp [κ₀]) ha_eq (fun k hk ↦ by simp only [κ₀, hk, ↓reduceDIte]; exact hpos_get hk _)
    exact ⟨fun _ ↦ ⟨P', Finset.mem_union_left _ hmem, hij, hsub⟩,
      fun _ ↦ ⟨P', Finset.mem_union_left _ hmem, hij, hsub⟩⟩
  · push Not at hcase; obtain ⟨k₀, htk₀, hk₀_le⟩ := hcase
    have htu : t.1 + 1 < u.length := by have := k₀.isLt; have : t.1 < k₀.1 := htk₀; omega
    let t1 : Fin u.length := ⟨t.1 + 1, htu⟩
    have htk1 : t < t1 := Fin.lt_def.mpr (by dsimp [t1]; omega)
    have hpos_t1 : pos t1 = j.1 := by
      have hle1 : pos t1 ≤ pos k₀ := by
        rcases eq_or_lt_of_le (Fin.le_def.mpr htk₀ : t1 ≤ k₀) with rfl | h
        · exact le_rfl
        · exact Nat.le_of_lt (hpos_mono (Fin.ne_of_gt htk1) (Fin.ne_of_gt htk₀) h)
      have := Fin.lt_def.mp (e.strictMono htk1)
      simp only [pos, show ¬ t1 < t from not_lt_of_gt htk1, ↓reduceIte, ht, p] at *; omega
    let c : Fin (u.length - 1) := ⟨t.1, by omega⟩
    obtain ⟨Q', ⟨hQ_m, hQ_p⟩, hij, hsub⟩ := forward_pinned_twoRow hsN j a ρ f hf_iso t pos
      hpos_lt hpos_get hpos_mono ha_eq hne c t1 (Fin.ne_of_gt htk1) hpos_t1 (Or.inl ⟨rfl, rfl⟩)
    have hsj_eq : ρ (f t1) = s[j] := by
      rw [← hpos_get (Fin.ne_of_gt htk1) (hpos_lt (Fin.ne_of_gt htk1))]
      simp only [Fin.getElem_fin]; congr 1
    have hcm : (⟨c.1, by omega⟩ : Fin u.length) = t ∧
        (⟨c.1 + 1, by omega⟩ : Fin u.length) = t1 := ⟨rfl, rfl⟩
    refine ⟨fun hlt ↦ ⟨Q', Finset.mem_union_right _ (hQ_m ?_), hij, hsub⟩,
      fun hgt ↦ ⟨Q', Finset.mem_union_right _ (hQ_p ?_), hij, hsub⟩⟩ <;>
      rwa [← ρ.lt_iff_lt, hcm.1, hcm.2, ha_eq, hsj_eq]

private lemma forward_after_pinned {β : Type*} {n N : ℕ} {s : List (Fin n)} {u : List β}
    (hav : AvoidsSeq s u) (hsN : s.length ≤ N) (j : Fin s.length) (a : Fin n) (hne : a ≠ s[j])
    (hcopy : ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ a) u) :
    (a < s[j] → ∃ P' ∈ uPatternPlacements u n N ∪ uPlusPatternPlacements u n N,
      (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) ∧
    (s[j] < a → ∃ P' ∈ uPatternPlacements u n N ∪ uMinusPatternPlacements u n N,
      (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) := by
  let p : Fin (s.length + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
  obtain ⟨e, t, ρ, f, ht, hf_iso, ha_eq, hρf'⟩ := forward_pinned_data hav p a hcopy
  let pos : Fin u.length → ℕ := fun k ↦ if k < t then (e k).1 else (e k).1 - 1
  obtain ⟨hpos_lt, hpos_get, hpos_mono⟩ := forward_pinned_pos p a e t ht (fun k ↦ ρ (f k)) hρf'
  by_cases hcase : ∀ k : Fin u.length, k < t → pos k < j.1
  · let κ₀ : Fin u.length → Fin s.length := fun k ↦ if hk : k = t then j else ⟨pos k, hpos_lt hk⟩
    have hκ₀_mono : StrictMono κ₀ := fun k₁ k₂ hk ↦ by
      by_cases h1 : k₁ = t <;> by_cases h2 : k₂ = t <;> simp only [κ₀, h1, h2, ↓reduceDIte]
      · exfalso; subst h1 h2; exact lt_irrefl _ hk
      · have hgt_e : p.1 < (e k₂).1 := ht ▸ Fin.lt_def.mp (e.strictMono (h1 ▸ hk))
        exact Fin.lt_def.mpr (by dsimp [pos, p] at *; simp [not_lt_of_gt (h1 ▸ hk)]; omega)
      · exact Fin.lt_def.mpr (hcase k₁ (h2 ▸ hk))
      · exact Fin.lt_def.mpr (hpos_mono h1 h2 hk)
    obtain ⟨P', hmem, hij, hsub⟩ := mk_pinned_uPattern hsN a j ρ f hf_iso t κ₀ hκ₀_mono
      (by simp [κ₀]) ha_eq (fun k hk ↦ by simp only [κ₀, hk, ↓reduceDIte]; exact hpos_get hk _)
    exact ⟨fun _ ↦ ⟨P', Finset.mem_union_left _ hmem, hij, hsub⟩,
      fun _ ↦ ⟨P', Finset.mem_union_left _ hmem, hij, hsub⟩⟩
  · push Not at hcase; obtain ⟨k₀, hk₀t, hk₀_ge⟩ := hcase
    have ht0 : 0 < t.1 := by have : k₀.1 < t.1 := hk₀t; omega
    let t0 : Fin u.length := ⟨t.1 - 1, by omega⟩
    have hkt0 : t0 < t := Fin.lt_def.mpr (by dsimp [t0]; omega)
    have hpos_t0 : pos t0 = j.1 := by
      have hle1 : pos k₀ ≤ pos t0 := by
        rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.le_sub_one_of_lt hk₀t) : k₀ ≤ t0) with h | h
        · rw [h]
        · exact Nat.le_of_lt (hpos_mono (Fin.ne_of_lt hk₀t) (Fin.ne_of_lt hkt0) h)
      have := Fin.lt_def.mp (e.strictMono hkt0); simp only [pos, hkt0, ↓reduceIte, ht, p] at *
      omega
    let c : Fin (u.length - 1) := ⟨t.1 - 1, by have := t.isLt; omega⟩
    have ht_eq : t.1 = c.1 + 1 := by dsimp [c]; omega
    obtain ⟨Q', ⟨hQ_m, hQ_p⟩, hij, hsub⟩ := forward_pinned_twoRow hsN j a ρ f hf_iso t pos
      hpos_lt hpos_get hpos_mono ha_eq hne c t0 (Fin.ne_of_lt hkt0) hpos_t0 (Or.inr ⟨rfl, ht_eq⟩)
    have hf0 : ρ (f ⟨c.1, by omega⟩) = s[j] := by
      rw [← hpos_get (Fin.ne_of_lt hkt0) (hpos_lt (Fin.ne_of_lt hkt0))]
      simp only [Fin.getElem_fin]; congr 1
    have hf1 : ρ (f ⟨c.1 + 1, by omega⟩) = a :=
      (congrArg (fun k ↦ ρ (f k)) (Fin.ext ht_eq.symm)).trans ha_eq
    refine ⟨fun hlt ↦ ⟨Q', Finset.mem_union_right _ (hQ_p ?_), hij, hsub⟩,
      fun hgt ↦ ⟨Q', Finset.mem_union_right _ (hQ_m ?_), hij, hsub⟩⟩ <;>
      rwa [← ρ.lt_iff_lt, hf0, hf1]

/-- Forward BEFORE insertion bridge for `a < s[j]`: inserting `a` before `s[j]` yields a `u`- or
`u⁻`-placement containing `(a, j)`. -/
theorem exists_uOrMinusPatternPlacement_of_containsSeqCopy_insertAt_before {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} (hav : AvoidsSeq s u) (hsN : s.length ≤ N)
    {j : Fin s.length} {a : Fin n} (hlt : a < s[j])
    (hcopy : ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ a) u) :
    ∃ P' ∈ uPatternPlacements u n N ∪ uMinusPatternPlacements u n N,
      (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) :=
  (forward_before_pinned hav hsN j a hlt.ne hcopy).1 hlt

/-- Forward BEFORE insertion bridge for `s[j] < a`: inserting `a` before `s[j]` yields a `u`- or
`u⁺`-placement containing `(a, j)`. -/
theorem exists_uOrPlusPatternPlacement_of_containsSeqCopy_insertAt_before {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} (hav : AvoidsSeq s u) (hsN : s.length ≤ N)
    {j : Fin s.length} {a : Fin n} (hgt : s[j] < a)
    (hcopy : ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ a) u) :
    ∃ P' ∈ uPatternPlacements u n N ∪ uPlusPatternPlacements u n N,
      (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) :=
  (forward_before_pinned hav hsN j a hgt.ne' hcopy).2 hgt

/-- Forward AFTER insertion bridge for `a < s[j]`: inserting `a` after `s[j]` yields a `u`- or
`u⁺`-placement containing `(a, j)`. -/
theorem exists_uOrPlusPatternPlacement_of_containsSeqCopy_insertAt_after {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} (hav : AvoidsSeq s u) (hsN : s.length ≤ N)
    {j : Fin s.length} {a : Fin n} (hlt : a < s[j])
    (hcopy : ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ a) u) :
    ∃ P' ∈ uPatternPlacements u n N ∪ uPlusPatternPlacements u n N,
      (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) :=
  (forward_after_pinned hav hsN j a hlt.ne hcopy).1 hlt

/-- Forward AFTER insertion bridge for `s[j] < a`: inserting `a` after `s[j]` yields a `u`- or
`u⁻`-placement containing `(a, j)`. -/
theorem exists_uOrMinusPatternPlacement_of_containsSeqCopy_insertAt_after {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} (hav : AvoidsSeq s u) (hsN : s.length ≤ N)
    {j : Fin s.length} {a : Fin n} (hgt : s[j] < a)
    (hcopy : ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ a) u) :
    ∃ P' ∈ uPatternPlacements u n N ∪ uMinusPatternPlacements u n N,
      (a, Fin.castLE hsN j) ∈ P' ∧
      P'.erase (a, Fin.castLE hsN j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) :=
  (forward_after_pinned hav hsN j a hgt.ne' hcopy).2 hgt

/-- Converse pinned insertion bridge for `u`-patterns: if `j.1 < s.length`, inserting `i` either
before (`j.1`) or after (`j.1 + 1`) `s[j.1]` induces a copy of `u`. -/
theorem containsSeqCopy_insertAt_before_and_after_of_uPatternPlacement {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} {P' : Finset (Fin n × Fin N)} {i : Fin n} {j : Fin N}
    (hP' : P' ∈ uPatternPlacements u n N) (hij : (i, j) ∈ P')
    (hsub : P'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) (hj : j.1 < s.length) :
    ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt hj⟩ i) u ∧
      ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ i) u := by
  refine ⟨?_, ?_⟩
  · simpa [Nat.min_eq_left hj.le] using containsSeqCopy_insertAt_of_uPatternPlacement hP' hij hsub
  · obtain ⟨P, ρ, κ, hP, rfl⟩ := mem_uPatternPlacements_iff.mp hP'
    obtain ⟨⟨r₀, c₀⟩, hrc₀, hpair⟩ := Finset.mem_image.mp hij
    have hρr₀ : ρ r₀ = i := congrArg Prod.fst hpair
    have hκc₀ : κ c₀ = j := congrArg Prod.snd hpair
    obtain ⟨_, _, f, hf, hiso⟩ := isUPattern_iff.mp hP
    have hr₀_eq : f c₀ = r₀ :=
      (hP.existsUnique_row c₀).unique (hf c₀) (mem_matrixSupport_iff.mp hrc₀)
    let p : Fin (s.length + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hj⟩
    let s' := insertAt s p i; have hs'_len : s'.length = s.length + 1 := length_insertAt s p i
    have hother : ∀ c : Fin u.length, c ≠ c₀ →
        ∃ h : (κ c).1 < s.length, s[(κ c).1]'h = ρ (f c) := fun c hc ↦
      (seqToZeroOneMatrix_eq_one_iff n N s (ρ (f c)) (κ c)).mp (mem_matrixSupport_iff.mp (hsub
        (Finset.mem_erase.mpr ⟨fun h ↦ hc (κ.injective (hκc₀.symm ▸ congrArg Prod.snd h)),
          Finset.mem_image.mpr ⟨(f c, c), mem_matrixSupport_iff.mpr (hf c), rfl⟩⟩)))
    let e₀ : Fin u.length → Fin s'.length := fun c ↦
      if hlt : c < c₀ then
        ⟨(κ c).1, by rw [hs'_len]; exact Nat.lt_succ_of_lt (hother c (Fin.ne_of_lt hlt)).1⟩
      else if heq : c = c₀ then ⟨p.1, by rw [hs'_len]; exact p.isLt⟩
      else ⟨(κ c).1 + 1, by rw [hs'_len]; exact Nat.succ_lt_succ (hother c (fun h ↦ heq h)).1⟩
    have he₀_mono : StrictMono e₀ := fun c₁ c₂ hc ↦ Fin.lt_def.mpr (by
      have hκ12 : (κ c₁).1 < (κ c₂).1 := κ.strictMono hc; dsimp only [e₀]
      by_cases h1 : c₁ < c₀
      · simp only [h1, ↓reduceDIte]; split_ifs with h2 h2e
        · exact hκ12
        · have := hκc₀ ▸ κ.strictMono h1; dsimp [p]; omega
        · exact Nat.lt_succ_of_lt hκ12
      · have h2 : ¬ c₂ < c₀ := fun h2 ↦ h1 (lt_trans hc h2); simp only [h1, h2, ↓reduceDIte]
        by_cases h1e : c₁ = c₀
        · have h2e : c₂ ≠ c₀ := Fin.ne_of_gt (h1e ▸ hc); simp only [h1e, h2e, ↓reduceDIte]
          have := hκc₀ ▸ κ.strictMono (h1e ▸ hc); dsimp [p]; omega
        · have h2e : c₂ ≠ c₀ := fun h2e ↦ h1 (lt_of_lt_of_eq hc h2e)
          simp only [h1e, h2e, ↓reduceDIte]; exact Nat.succ_lt_succ hκ12)
    have hs'_eq : ∀ c : Fin u.length, s'[e₀ c] = ρ (f c) := fun c ↦ by
      dsimp only [e₀, s']; split_ifs with hlt heq
      · have := hκc₀ ▸ κ.strictMono hlt
        exact (insertAt_getElem_lt s p i (by dsimp [p]; omega)).trans
          (hother c (Fin.ne_of_lt hlt)).2
      · subst heq; exact (insertAt_getElem_eq s p i).trans (by rw [hr₀_eq, hρr₀])
      · have hc_gt : c₀ < c := lt_of_le_of_ne (le_of_not_gt hlt) (fun h ↦ heq h.symm)
        have := hκc₀ ▸ κ.strictMono hc_gt; have := (hother c (Fin.ne_of_gt hc_gt)).1
        exact (insertAt_getElem_gt s p i (by dsimp [p]; omega) (by omega)).trans
          (by simpa using (hother c (Fin.ne_of_gt hc_gt)).2)
    rw [containsSeqCopy_iff_exists_orderEmbedding]
    let e_emb := OrderEmbedding.ofStrictMono e₀ he₀_mono
    have he_val : ∀ k, (e_emb k).1 = (e₀ k).1 := fun _ ↦ rfl
    refine ⟨e_emb, fun a b ↦ (hiso.2 a b).trans ?_⟩
    have ha := hs'_eq a; have hb := hs'_eq b
    simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_ofFn, he_val] at ha hb ⊢
    rw [ha, hb, ρ.injective.eq_iff]

private lemma containsSeqCopy_insertAt_of_twoRowPlacement_pinned {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ}
    {ρ : Fin (distinctLetterCount u) ↪o Fin n} {κ : Fin (u.length - 1) ↪o Fin N}
    {c : Fin (u.length - 1)} {r₁ r₂ : Fin (distinctLetterCount u)}
    {rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u)}
    (hne : r₁ ≠ r₂) (hcol : ∀ r, Q r c = 1 ↔ r = r₁ ∨ r = r₂)
    (hrowOf : ∀ col, col ≠ c → Q (rowOf col) col = 1)
    (hiso : IsSeqIso u (expandTwoRowColumn c r₁ r₂ rowOf)) {i : Fin n} {j : Fin N}
    (hij : (i, j) ∈ (matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2)))
    (hsub : ((matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2))).erase (i, j) ⊆
      matrixSupport (seqToZeroOneMatrix n N s)) :
    ∃ (hj : j.1 < s.length) (r₀ : Fin (distinctLetterCount u)),
      (r₀ = r₁ ∨ r₀ = r₂) ∧ ρ r₀ = i ∧
      (r₀ = r₁ → s[j.1]'hj = ρ r₂ ∧ ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt hj⟩ i) u) ∧
      (r₀ = r₂ → s[j.1]'hj = ρ r₁ ∧
        ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ i) u) := by
  obtain ⟨⟨r₀, c₀⟩, hrc₀, hpair⟩ := Finset.mem_image.mp hij
  have hρr₀ : ρ r₀ = i := congrArg Prod.fst hpair; have hκc₀ : κ c₀ = j := congrArg Prod.snd hpair
  have hc₀_eq : c₀ = c := by
    by_contra hne_c
    have hmem : ∀ r, r = r₁ ∨ r = r₂ → ∃ h : (κ c).1 < s.length, s[(κ c).1]'h = ρ r := fun r hr ↦
      (seqToZeroOneMatrix_eq_one_iff n N s (ρ r) (κ c)).mp (mem_matrixSupport_iff.mp (hsub
        (Finset.mem_erase.mpr ⟨fun h ↦ hne_c (κ.injective (hκc₀.symm ▸ congrArg Prod.snd h)).symm,
          Finset.mem_image.mpr ⟨(r, c), mem_matrixSupport_iff.mpr ((hcol r).mpr hr), rfl⟩⟩)))
    exact hne (ρ.injective ((hmem r₁ (Or.inl rfl)).2.symm.trans (hmem r₂ (Or.inr rfl)).2))
  subst c₀; have hr₀_cases : r₀ = r₁ ∨ r₀ = r₂ := (hcol r₀).mp (mem_matrixSupport_iff.mp hrc₀)
  have hother_col : ∀ col : Fin (u.length - 1), col ≠ c →
      ∃ h : (κ col).1 < s.length, s[(κ col).1]'h = ρ (rowOf col) := fun col hcol_ne ↦
    (seqToZeroOneMatrix_eq_one_iff n N s (ρ (rowOf col)) (κ col)).mp (mem_matrixSupport_iff.mp (hsub
      (Finset.mem_erase.mpr ⟨fun h ↦ hcol_ne (κ.injective (hκc₀.symm ▸ congrArg Prod.snd h)),
        Finset.mem_image.mpr
          ⟨(rowOf col, col), mem_matrixSupport_iff.mpr (hrowOf col hcol_ne), rfl⟩⟩)))
  have hsplit_info : ∀ r_other, (r_other = r₁ ∨ r_other = r₂) → r_other ≠ r₀ →
      ∃ h : j.1 < s.length, s[j.1]'h = ρ r_other := fun r_other hrmem hrne ↦ by
    have h_img : (ρ r_other, j) ∈ (matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2)) :=
      Finset.mem_image.mpr
        ⟨(r_other, c), mem_matrixSupport_iff.mpr ((hcol r_other).mpr hrmem), Prod.ext rfl hκc₀⟩
    have h_er : (ρ r_other, j) ∈ ((matrixSupport Q).image (fun q ↦ (ρ q.1, κ q.2))).erase (i, j) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hrne (ρ.injective (hρr₀.symm ▸ congrArg Prod.fst h)), h_img⟩
    exact (seqToZeroOneMatrix_eq_one_iff n N s (ρ r_other) j).mp (mem_matrixSupport_iff.mp
      (hsub h_er))
  have hlen_u : (u.length - 1) + 1 = u.length := by
    have := hiso.length_eq; rw [length_expandTwoRowColumn] at this; exact this.symm
  let c_pred : Fin u.length → Fin (u.length - 1) := fun t ↦
    if hlt : t.1 < c.1 then ⟨t.1, hlt.trans c.isLt⟩ else ⟨t.1 - 1, by omega⟩
  have hc_pred_mono : ∀ {t₁ t₂ : Fin u.length}, t₁.1 ≠ c.1 → t₂.1 ≠ c.1 → t₁ < t₂ →
      c_pred t₁ < c_pred t₂ := fun {t₁ t₂} h1 h2 hlt ↦ by
    have ht12 := hlt; have := c.isLt; dsimp only [c_pred]
    split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)
  have hbuild : ∀ (p : Fin (s.length + 1)), (p.1 = j.1 ∨ p.1 = j.1 + 1) →
      (hj_lt : j.1 < s.length) →
      ((insertAt s p i)[j.1]'(by rw [length_insertAt]; omega) = ρ r₁ ∧
       (insertAt s p i)[j.1 + 1]'(by rw [length_insertAt]; omega) = ρ r₂) →
      ContainsSeqCopy (insertAt s p i) u := fun p hp hj_lt hpair_s ↦ by
    let s' := insertAt s p i; have hs'_len : s'.length = s.length + 1 := length_insertAt s p i
    let pos' : Fin u.length → ℕ := fun t ↦
      if t.1 < c.1 then (κ (c_pred t)).1 else if t.1 = c.1 then j.1
      else if t.1 = c.1 + 1 then j.1 + 1 else (κ (c_pred t)).1 + 1
    have hpos'_lt : ∀ t : Fin u.length, pos' t < s'.length := fun t ↦ by
      rw [hs'_len]; dsimp only [pos']; split_ifs with h1 h2 h3
      · exact Nat.lt_succ_of_lt (hother_col _ (fun h ↦ by
          have := congrArg Fin.val h; simp [c_pred, h1] at this; omega)).1
      · omega
      · omega
      · exact Nat.succ_lt_succ (hother_col _ (fun h ↦ by
          have := congrArg Fin.val h; simp [c_pred, h1] at this; omega)).1
    let fpos : Fin u.length → Fin s'.length := fun t ↦ ⟨pos' t, hpos'_lt t⟩
    have hpos'_mono : StrictMono fpos := fun t₁ t₂ ht ↦ Fin.lt_def.mpr (by
      have hc1 : t₁.1 < c.1 → (κ (c_pred t₁)).1 < j.1 := fun h ↦ by
        simpa [hκc₀] using κ.strictMono (Fin.lt_def.mpr (by simp [c_pred, h]) : c_pred t₁ < c)
      have ht12 : t₁.1 < t₂.1 := ht; dsimp only [fpos, pos']
      by_cases h1 : t₁.1 < c.1
      · simp only [h1, ↓reduceIte]; split_ifs with h2 h2e h2e1
        · exact κ.strictMono (hc_pred_mono (by omega) (by omega) ht)
        · exact hc1 h1
        · have := hc1 h1; omega
        · exact Nat.lt_succ_of_lt (κ.strictMono (hc_pred_mono (by omega) (by omega) ht))
      · have h2 : ¬ t₂.1 < c.1 := by omega
        simp only [h1, h2, ↓reduceIte]; split_ifs with h1e h1e1 h2e h2e1 <;> try omega
        · have hc2 : c < c_pred t₂ := Fin.lt_def.mpr (by simp [c_pred, h2]; omega)
          have := (by simpa [hκc₀] using κ.strictMono hc2 : j.1 < (κ (c_pred t₂)).1); omega
        · have hc2 : c < c_pred t₂ := Fin.lt_def.mpr (by simp [c_pred, h2]; omega)
          have := (by simpa [hκc₀] using κ.strictMono hc2 : j.1 < (κ (c_pred t₂)).1); omega
        · exact Nat.succ_lt_succ (κ.strictMono (hc_pred_mono (by omega) (by omega) ht)))
    have hs'_eq : ∀ t : Fin u.length, s'[pos' t]'(hpos'_lt t) =
        ρ ((expandTwoRowColumn c r₁ r₂ rowOf)[t.1]'(by simp; omega)) := fun t ↦ by
      dsimp only [pos', s']; split_ifs with hlt heq heq1
      · rw [getElem_expandTwoRowColumn_lt c r₁ r₂ rowOf hlt]
        have hc_lt : c_pred t < c := Fin.lt_def.mpr (by simp [c_pred, hlt])
        have hκ_lt_j : (κ (c_pred t)).1 < j.1 := hκc₀ ▸ κ.strictMono hc_lt
        have hκ_lt_p : (κ (c_pred t)).1 < p.1 := by rcases hp with h | h <;> omega
        have hpred_eq : c_pred t = ⟨t.1, hlt.trans c.isLt⟩ := by ext; simp [c_pred, hlt]
        rw [insertAt_getElem_lt s p i hκ_lt_p, ← hpred_eq]
        exact (hother_col _ (Fin.ne_of_lt hc_lt)).2
      · simp only [heq, getElem_expandTwoRowColumn_eq]; exact hpair_s.1
      · simp only [heq1, getElem_expandTwoRowColumn_succ]; exact hpair_s.2
      · rw [getElem_expandTwoRowColumn_gt c r₁ r₂ rowOf (by omega) (by omega)]
        have hc_gt : c < c_pred t := Fin.lt_def.mpr (by simp [c_pred, hlt]; omega)
        have hκ_gt_j : j.1 < (κ (c_pred t)).1 := hκc₀ ▸ κ.strictMono hc_gt
        have hp_le : p.1 ≤ (κ (c_pred t)).1 := by rcases hp with h | h <;> omega
        have hc_ne : c_pred t ≠ c := Fin.ne_of_gt hc_gt
        have hpred_eq : c_pred t = ⟨t.1 - 1, by omega⟩ := by ext; simp [c_pred, hlt]
        rw [insertAt_getElem_gt s p i (by omega) (by have := (hother_col _ hc_ne).1; omega)]
        simp only [Nat.add_sub_cancel, ← hpred_eq]; exact (hother_col _ hc_ne).2
    rw [containsSeqCopy_iff_exists_orderEmbedding]
    refine ⟨OrderEmbedding.ofStrictMono fpos hpos'_mono, fun a b ↦ (hiso.2 a b).trans ?_⟩
    have ha := hs'_eq a; have hb := hs'_eq b
    simp only [Fin.getElem_fin, Fin.val_cast] at ha hb ⊢
    change (expandTwoRowColumn c r₁ r₂ rowOf)[a.1]'(by simp; omega) =
      (expandTwoRowColumn c r₁ r₂ rowOf)[b.1]'(by simp; omega) ↔
      s'[pos' a]'(hpos'_lt a) = s'[pos' b]'(hpos'_lt b)
    rw [ha, hb, ρ.injective.eq_iff]
  rcases hr₀_cases with rfl | rfl
  · obtain ⟨hj_lt, hsj⟩ := hsplit_info r₂ (Or.inr rfl) hne.symm
    refine ⟨hj_lt, r₀, Or.inl rfl, hρr₀, fun _ ↦ ⟨hsj, ?_⟩, fun h ↦ absurd h hne⟩
    let p : Fin (s.length + 1) := ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩
    exact hbuild p (Or.inl rfl) hj_lt ⟨(insertAt_getElem_eq s p i).trans hρr₀.symm,
      (insertAt_getElem_gt s p i (by dsimp [p]; omega) (by omega)).trans (by simpa [p] using hsj)⟩
  · obtain ⟨hj_lt, hsj⟩ := hsplit_info r₁ (Or.inl rfl) hne
    refine ⟨hj_lt, r₀, Or.inr rfl, hρr₀, fun h ↦ absurd h hne.symm, fun _ ↦ ⟨hsj, ?_⟩⟩
    let p : Fin (s.length + 1) := ⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩
    exact hbuild p (Or.inr rfl) hj_lt
      ⟨(insertAt_getElem_lt s p i (by dsimp [p]; omega)).trans hsj,
       (insertAt_getElem_eq s p i).trans hρr₀.symm⟩

/-- Converse pinned insertion bridge for `u⁺`-patterns: if `s[j.1] < i`, inserting `i` before
`s[j.1]` induces a copy of `u`; if `i < s[j.1]`, inserting `i` after `s[j.1]` induces a copy of `u`.
-/
theorem containsSeqCopy_insertAt_of_uPlusPatternPlacement_pinned {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} {Q' : Finset (Fin n × Fin N)} {i : Fin n} {j : Fin N}
    (hQ' : Q' ∈ uPlusPatternPlacements u n N) (hij : (i, j) ∈ Q')
    (hsub : Q'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) :
    ∃ h : j.1 < s.length,
      (s[j.1]'h < i → ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt h⟩ i) u) ∧
      (i < s[j.1]'h → ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ h⟩ i) u) := by
  obtain ⟨Q, ρ, κ, hQ, rfl⟩ := mem_uPlusPatternPlacements_iff.mp hQ'
  obtain ⟨_, _, c, i_lo, i_hi, hlt, hcol, _, rowOf, hrowOf, hiso⟩ := isUPlusPattern_iff.mp hQ
  obtain ⟨hj, r₀, hr₀, hρr₀, h1, h2⟩ := containsSeqCopy_insertAt_of_twoRowPlacement_pinned hlt.ne'
    (fun r ↦ (hcol r).trans or_comm) hrowOf hiso hij hsub
  refine ⟨hj, fun hlt_s ↦ ?_, fun hgt_s ↦ ?_⟩
  · rcases hr₀ with rfl | rfl
    · exact (h1 rfl).2
    · exfalso; have hsj := (h2 rfl).1; rw [hsj, ← hρr₀, ρ.lt_iff_lt] at hlt_s; omega
  · rcases hr₀ with rfl | rfl
    · exfalso; have hsj := (h1 rfl).1; rw [hsj, ← hρr₀, ρ.lt_iff_lt] at hgt_s; omega
    · exact (h2 rfl).2

/-- Converse pinned insertion bridge for `u⁻`-patterns: if `i < s[j.1]`, inserting `i` before
`s[j.1]` induces a copy of `u`; if `s[j.1] < i`, inserting `i` after `s[j.1]` induces a copy of `u`.
-/
theorem containsSeqCopy_insertAt_of_uMinusPatternPlacement_pinned {β : Type*} {n N : ℕ}
    {s : List (Fin n)} {u : List β} {Q' : Finset (Fin n × Fin N)} {i : Fin n} {j : Fin N}
    (hQ' : Q' ∈ uMinusPatternPlacements u n N) (hij : (i, j) ∈ Q')
    (hsub : Q'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s)) :
    ∃ h : j.1 < s.length,
      (i < s[j.1]'h → ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt h⟩ i) u) ∧
      (s[j.1]'h < i → ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ h⟩ i) u) := by
  obtain ⟨Q, ρ, κ, hQ, rfl⟩ := mem_uMinusPatternPlacements_iff.mp hQ'
  obtain ⟨_, _, c, i_lo, i_hi, hlt, hcol, _, rowOf, hrowOf, hiso⟩ := isUMinusPattern_iff.mp hQ
  obtain ⟨hj, r₀, hr₀, hρr₀, h1, h2⟩ := containsSeqCopy_insertAt_of_twoRowPlacement_pinned hlt.ne
    hcol hrowOf hiso hij hsub
  refine ⟨hj, fun hlt_s ↦ ?_, fun hgt_s ↦ ?_⟩
  · rcases hr₀ with rfl | rfl
    · exact (h1 rfl).2
    · exfalso; have hsj := (h2 rfl).1; rw [hsj, ← hρr₀, ρ.lt_iff_lt] at hlt_s; omega
  · rcases hr₀ with rfl | rfl
    · exfalso; have hsj := (h1 rfl).1; rw [hsj, ← hρr₀, ρ.lt_iff_lt] at hgt_s; omega
    · exact (h2 rfl).2

end PinnedBridges

/-! ### 3. Repaired ILP Predicate and Equivalence with `seqSat` -/

section LinearProgram

/-- Repaired feasibility predicate for the sequence-saturation integer linear program on an `n ×
N` matrix `x` and placement variables `y`. -/
def IsSatLPFeasible {β : Type*} (u : List β) (n N : ℕ)
    (x : Matrix (Fin n) (Fin N) ℝ) (y : Finset (Fin n × Fin N) → ℝ) : Prop :=
  let r : ℕ := distinctLetterCount u
  let ell : ℝ := (u.length : ℝ)
  let f : Finset (Fin n × Fin N) → ℝ := fun P' ↦ ∑ p ∈ P', x p.1 p.2
  (∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1) ∧
  (∀ P' ∈ uAllPatternPlacements u n N, y P' = 0 ∨ y P' = 1) ∧
  (∀ P' ∈ uPatternPlacements u n N, f P' < ell) ∧
  (∀ P' ∈ uAllPatternPlacements u n N, (ell - 1) * y P' - f P' ≤ 0) ∧
  (∀ P' ∈ uAllPatternPlacements u n N, -ell + 2 ≤ y P' - f P') ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
  (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
    uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
      (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
  (∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1) ∧
  (∀ j : Fin (N - 1), ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) ∧
  (∀ (i : Fin n) (j : Fin N),
    ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r), x i t ≤ 1) ∧
  (∀ i : ℕ, i < min n (r - 1) → ∃ (hin : i < n) (hiN : i < N), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)

/-- Definitional unfolding of `IsSatLPFeasible`. -/
theorem isSatLPFeasible_def {β : Type*} (u : List β) (n N : ℕ)
    (x : Matrix (Fin n) (Fin N) ℝ) (y : Finset (Fin n × Fin N) → ℝ) :
    IsSatLPFeasible u n N x y =
      (let r : ℕ := distinctLetterCount u
      let ell : ℝ := (u.length : ℝ)
      let f : Finset (Fin n × Fin N) → ℝ := fun P' ↦ ∑ p ∈ P', x p.1 p.2
      (∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, y P' = 0 ∨ y P' = 1) ∧
      (∀ P' ∈ uPatternPlacements u n N, f P' < ell) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, (ell - 1) * y P' - f P' ≤ 0) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, -ell + 2 ≤ y P' - f P') ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1) ∧
      (∀ j : Fin (N - 1), ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) ∧
      (∀ (i : Fin n) (j : Fin N),
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r), x i t ≤ 1) ∧
      (∀ i : ℕ, i < min n (r - 1) →
        ∃ (hin : i < n) (hiN : i < N), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)) := by
  unfold IsSatLPFeasible; rfl

/-- Unfolding equivalence for `IsSatLPFeasible`. -/
theorem isSatLPFeasible_iff {β : Type*} {u : List β} {n N : ℕ}
    {x : Matrix (Fin n) (Fin N) ℝ} {y : Finset (Fin n × Fin N) → ℝ} :
    IsSatLPFeasible u n N x y ↔
      (let r : ℕ := distinctLetterCount u
      let ell : ℝ := (u.length : ℝ)
      let f : Finset (Fin n × Fin N) → ℝ := fun P' ↦ ∑ p ∈ P', x p.1 p.2
      (∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, y P' = 0 ∨ y P' = 1) ∧
      (∀ P' ∈ uPatternPlacements u n N, f P' < ell) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, (ell - 1) * y P' - f P' ≤ 0) ∧
      (∀ P' ∈ uAllPatternPlacements u n N, -ell + 2 ≤ y P' - f P') ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uPlusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (i < ·), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ (i : Fin n) (j : Fin N), 0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪
        uMinusPatternPlacementsAt u n N (i, j), y P' - ∑ t ∈ Finset.univ.filter (· < i), x t j +
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t) ∧
      (∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1) ∧
      (∀ j : Fin (N - 1), ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) ∧
      (∀ (i : Fin n) (j : Fin N),
        ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r), x i t ≤ 1) ∧
      (∀ i : ℕ, i < min n (r - 1) →
        ∃ (hin : i < n) (hiN : i < N), x ⟨i, hin⟩ ⟨i, hiN⟩ = 1)) := by
  rw [isSatLPFeasible_def]

private lemma antitone_of_succ_le {N : ℕ} {g : Fin N → ℕ}
    (h : ∀ j : Fin (N - 1), g ⟨j.1 + 1, by omega⟩ ≤ g ⟨j.1, by omega⟩) : Antitone g := by
  intro j₁ j₂ hj
  have haux : ∀ d : ℕ, ∀ (hj1 : j₁.1 + d < N), g ⟨j₁.1 + d, hj1⟩ ≤ g j₁ := fun d ↦ by
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hd; exact (h ⟨j₁.1 + d, by omega⟩).trans (ih (by omega))
  have hd : j₁.1 + (j₂.1 - j₁.1) = j₂.1 := by have : j₁.1 ≤ j₂.1 := hj; omega
  have hres := haux (j₂.1 - j₁.1) (by omega)
  rwa [show (⟨j₁.1 + (j₂.1 - j₁.1), _⟩ : Fin N) = j₂ from Fin.ext hd] at hres

private lemma sum_nat_eq_length_sub_one_of_avoid {β : Type*} {n N : ℕ} {s : List (Fin n)}
    {u : List β} (hsN : s.length ≤ N) (hav : AvoidsSeq s u) :
    ∀ P' ∈ uAllPatternPlacements u n N,
      ∑ p ∈ P', seqToZeroOneMatrix n N s p.1 p.2 ≤ u.length - 1 := by
  intro P' hP'; have hA01 := isZeroOneValued_seqToZeroOneMatrix n N s
  have hcard := card_mem_uAllPatternPlacements hP'
  have hle : ∑ p ∈ P', seqToZeroOneMatrix n N s p.1 p.2 ≤ u.length := by
    calc ∑ p ∈ P', seqToZeroOneMatrix n N s p.1 p.2
        ≤ ∑ _p ∈ P', 1 := Finset.sum_le_sum fun p _ ↦ by rcases hA01 p.1 p.2 with h | h <;> omega
      _ = u.length := by simp [hcard]
  by_contra hgt; push Not at hgt
  have hsub : P' ⊆ matrixSupport (seqToZeroOneMatrix n N s) :=
    (sum_matrix_eq_length_iff_subset_matrixSupport hA01 hcard).mpr (by omega)
  rcases mem_uAllPatternPlacements_iff.mp hP' with h1 | h2 | h3
  · exact hav ((containsSeqCopy_iff_exists_uPatternPlacement_subset hsN u).mpr ⟨P', h1, hsub⟩)
  · obtain ⟨Q, hQ, hc⟩ :=
      (matrixContainsZeroOne_uPlusPattern_iff_exists_subset u).mpr ⟨P', h2, hsub⟩
    exact not_matrixContains_uPlusPattern_seqToZeroOneMatrix s u hQ hc
  · obtain ⟨Q, hQ, hc⟩ :=
      (matrixContainsZeroOne_uMinusPattern_iff_exists_subset u).mpr ⟨P', h3, hsub⟩
    exact not_matrixContains_uMinusPattern_seqToZeroOneMatrix s u hQ hc

private lemma exists_mem_of_not_isRSparse_insertAt {α : Type*} {r : ℕ} {s : List α}
    (hs : IsRSparse r s) (p : Fin (s.length + 1)) (a : α)
    (hnot : ¬ IsRSparse r (insertAt s p a)) :
    ∃ t : Fin s.length,
      s[t] = a ∧ ((t.1 < p.1 → p.1 - t.1 < r) ∧ (p.1 ≤ t.1 → t.1 + 1 - p.1 < r)) := by
  rw [isRSparse_iff_forall_lt] at hs hnot; push Not at hnot; obtain ⟨i, j, hij, hdiff, heq⟩ := hnot
  have hs'_len : (insertAt s p a).length = s.length + 1 := length_insertAt s p a
  have hilt : i.1 < s.length + 1 := hs'_len ▸ i.isLt
  have hjlt : j.1 < s.length + 1 := hs'_len ▸ j.isLt
  have : i.1 < j.1 := hij; have : j.1 - i.1 < r := hdiff
  by_cases hip : i.1 = p.1
  · refine ⟨⟨j.1 - 1, by omega⟩, (insertAt_getElem_gt s p a (by omega) hjlt).symm.trans
      (heq.symm.trans (by simp only [Fin.getElem_fin, hip]; exact insertAt_getElem_eq s p a)),
      fun _ ↦ by dsimp; omega, fun _ ↦ by dsimp; omega⟩
  · by_cases hjp : j.1 = p.1
    · have hip' : i.1 < p.1 := by omega
      refine ⟨⟨i.1, by omega⟩, (insertAt_getElem_lt s p a hip').symm.trans
        (heq.trans (by simp only [Fin.getElem_fin, hjp]; exact insertAt_getElem_eq s p a)),
        fun _ ↦ by dsimp; omega, fun _ ↦ by dsimp; omega⟩
    · exfalso; have hp_le : p.1 ≤ s.length := Nat.lt_succ_iff.mp p.isLt
      have hi_lt : (if i.1 < p.1 then i.1 else i.1 - 1) < s.length := by split_ifs <;> omega
      have hj_lt : (if j.1 < p.1 then j.1 else j.1 - 1) < s.length := by split_ifs <;> omega
      have hget : ∀ (k : Fin (insertAt s p a).length)
          (hk : (if k.1 < p.1 then k.1 else k.1 - 1) < s.length)
          (hne : k.1 ≠ p.1) (hklt : k.1 < s.length + 1),
          s[if k.1 < p.1 then k.1 else k.1 - 1]'hk = (insertAt s p a)[k] :=
        fun k hk hne hklt ↦ by
          split_ifs with h1
          · exact (insertAt_getElem_lt s p a h1).symm
          · exact (insertAt_getElem_gt s p a (by omega) hklt).symm
      exact hs ⟨_, hi_lt⟩ ⟨_, hj_lt⟩ (Fin.lt_def.mpr (by dsimp; split_ifs <;> omega))
        (by dsimp; split_ifs <;> omega)
        ((hget i hi_lt hip hilt).trans (heq.trans (hget j hj_lt hjp hjlt).symm))

private lemma exists_one_of_sum_pos {α : Type*} {S : Finset α} {y : α → ℝ}
    (hy01 : ∀ a ∈ S, y a = 0 ∨ y a = 1) (hpos : 0 < ∑ a ∈ S, y a) : ∃ a ∈ S, y a = 1 := by
  by_contra hno; push Not at hno
  have hzero : ∀ a ∈ S, y a = 0 := fun a ha ↦ (hy01 a ha).elim id (absurd · (hno a ha))
  rw [Finset.sum_eq_zero hzero] at hpos; exact lt_irrefl 0 hpos

private lemma extract_seq_of_lp_x {n N : ℕ} {x : Matrix (Fin n) (Fin N) ℝ}
    (hx01 : ∀ (i : Fin n) (j : Fin N), x i j = 0 ∨ x i j = 1)
    (hcol : ∀ j : Fin N, ∑ i : Fin n, x i j ≤ 1)
    (hleft : ∀ j : Fin (N - 1),
      ∑ i : Fin n, x i ⟨j.1 + 1, by omega⟩ ≤ ∑ i : Fin n, x i ⟨j.1, by omega⟩) :
    ∃ (s : List (Fin n)) (hsN : s.length ≤ N),
      (∀ i j, (seqToZeroOneMatrix n N s i j : ℝ) = x i j) ∧
      (∀ j : Fin s.length, seqToZeroOneMatrix n N s s[j] (Fin.castLE hsN j) = 1) ∧
      (∀ j : Fin N, ∑ i : Fin n, seqToZeroOneMatrix n N s i j = 1 ↔ j.1 < s.length) ∧
      ∑ i : Fin n, ∑ j : Fin N, x i j = (s.length : ℝ) := by
  classical
  let A : Matrix (Fin n) (Fin N) ℕ := Matrix.of fun i j ↦ if x i j = 1 then 1 else 0
  have hAx : ∀ i j, (A i j : ℝ) = x i j := fun i j ↦ by rcases hx01 i j with h | h <;> simp [A, h]
  have hA01 : A.IsZeroOneValued := fun i j ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> simp
  have hcol_A : ∀ j : Fin N, ∑ i : Fin n, A i j ≤ 1 := fun j ↦ by
    exact_mod_cast (by simpa [hAx] using hcol j : ((∑ i : Fin n, A i j : ℕ) : ℝ) ≤ 1)
  have hanti : Antitone (fun j : Fin N ↦ ∑ i : Fin n, A i j) := antitone_of_succ_le fun j ↦ by
    exact_mod_cast (by simpa [hAx] using hleft j :
      ((∑ i : Fin n, A i ⟨j.1 + 1, by omega⟩ : ℕ) : ℝ) ≤ ((∑ i, A i ⟨j.1, by omega⟩ : ℕ) : ℝ))
  let k : ℕ := ∑ j : Fin N, ∑ i : Fin n, A i j
  have hk_le_N : k ≤ N := (Finset.sum_le_sum fun j _ ↦ hcol_A j).trans (by simp)
  have hk_iff : ∀ j : Fin N, ∑ i : Fin n, A i j = 1 ↔ j.1 < k := fun j ↦ by
    let F : Finset (Fin N) := Finset.univ.filter fun t : Fin N ↦ ∑ i : Fin n, A i t = 1
    have hk_eq_card : k = F.card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hct := hcol_A t
      rcases (by omega : ∑ i, A i t = 0 ∨ ∑ i, A i t = 1) with h | h <;> simp [h]
    have hF_seg : ∀ t ∈ F, ∀ t' : Fin N, t' ≤ t → t' ∈ F := fun t ht t' htt' ↦ by
      rw [Finset.mem_filter] at ht ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : ∑ i : Fin n, A i t ≤ ∑ i : Fin n, A i t' := hanti htt'
      have h2 := hcol_A t'; have h3 := ht.2; omega
    have hF_eq : F = Finset.univ.filter fun t : Fin N ↦ t.1 < k := by
      by_contra hne
      have hcard_lt : (Finset.univ.filter fun t : Fin N ↦ t.1 < k).card = k := by
        rw [show (Finset.univ.filter fun t : Fin N ↦ t.1 < k) =
            Finset.univ.map (finCastLEOrderEmb hk_le_N).toEmbedding by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            RelEmbedding.coe_toEmbedding, finCastLEOrderEmb_apply]
          exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩]
        simp
      obtain ⟨t, htF, ht_not⟩ := Finset.not_subset.mp fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht_not
      have hsub2 : Finset.univ.filter (fun t' : Fin N ↦ t'.1 < k) ⊂ F :=
        Finset.ssubset_iff_of_subset (fun t' ht' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
          exact hF_seg t htF t' (Nat.le_of_lt (lt_of_lt_of_le ht' ht_not))) |>.mpr
          ⟨t, htF, by simpa [not_lt] using ht_not⟩
      have := Finset.card_lt_card hsub2; omega
    simpa [F] using Finset.ext_iff.mp hF_eq j
  have hcol_row : ∀ j : Fin k, ∃! i : Fin n, A i (Fin.castLE hk_le_N j) = 1 := fun j ↦ by
    have hsum1 : ∑ i : Fin n, A i (Fin.castLE hk_le_N j) = 1 := (hk_iff _).mpr j.isLt
    have hfilt :
        (Finset.univ.filter fun i : Fin n ↦ A i (Fin.castLE hk_le_N j) = 1).card = 1 := by
      rw [Finset.card_filter]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum1
      rcases hA01 i (Fin.castLE hk_le_N j) with h | h <;> simp [h]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hfilt
    have hi_mem : i ∈ Finset.univ.filter fun i : Fin n ↦ A i (Fin.castLE hk_le_N j) = 1 :=
      hi ▸ Finset.mem_singleton_self i
    exact ⟨i, (Finset.mem_filter.mp hi_mem).2, fun i' hi' ↦
      Finset.mem_singleton.mp (hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)⟩
  let s : List (Fin n) := List.ofFn fun j : Fin k ↦ (hcol_row j).choose
  have hs_len : s.length = k := by simp [s]
  have hsN : s.length ≤ N := hs_len ▸ hk_le_N
  have hs_get : ∀ j : Fin k, A (s[j.1]'(by simp [s])) (Fin.castLE hk_le_N j) = 1 := fun j ↦ by
    simp only [s, List.getElem_ofFn]; exact (hcol_row j).choose_spec.1
  have hA_eq : A = seqToZeroOneMatrix n N s := by
    ext i j; simp only [seqToZeroOneMatrix_apply]
    by_cases hj : j.1 < k
    · have hj' : j.1 < s.length := hs_len ▸ hj; simp only [hj', ↓reduceDIte]
      have huniq := hcol_row ⟨j.1, hj⟩; have hAj := hs_get ⟨j.1, hj⟩
      split_ifs with hsj
      · subst hsj; exact hAj
      · by_contra hne
        have hAi1 : A i j = 1 := by rcases hA01 i j with h0 | h1 <;> [exact absurd h0 hne; exact h1]
        exact hsj (huniq.unique hAj hAi1)
    · have hj' : ¬ j.1 < s.length := hs_len ▸ hj; simp only [hj', ↓reduceDIte]
      have hsum0 : ∑ i : Fin n, A i j = 0 := by
        have := hcol_A j; by_contra hne; exact hj ((hk_iff j).mp (by omega))
      exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
  refine ⟨s, hsN, fun i j ↦ by rw [← hA_eq, hAx],
    fun j ↦ by rw [← hA_eq]; exact hs_get ⟨j.1, hs_len ▸ j.isLt⟩,
    fun j ↦ by rw [← hA_eq, hs_len]; exact hk_iff j, ?_⟩
  rw [hs_len]; have h1 : (∑ i : Fin n, ∑ j : Fin N, x i j) =
      ((∑ i : Fin n, ∑ j : Fin N, A i j : ℕ) : ℝ) := by push_cast; simp_rw [hAx]
  rw [h1, Finset.sum_comm (f := fun i j ↦ A i j)]

/-- **Soundness**: every feasible solution of the repaired ILP
yields an explicit `u`-saturated sequence over `Fin n`, so `seqSat n u ≤ ∑ x`. -/
theorem seqSat_le_sum_of_isSatLPFeasible {β : Type*} {u : List β} {n N : ℕ}
    {x : Matrix (Fin n) (Fin N) ℝ} {y : Finset (Fin n × Fin N) → ℝ}
    (hr2 : 2 ≤ distinctLetterCount u) (hrn : distinctLetterCount u - 1 ≤ n)
    (hLP : IsSatLPFeasible u n N x y) :
    (seqSat n u : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin N, x i j := by
  classical
  obtain ⟨hx01, hy01, hnot_cont, hy_cond1, _, hca, hcu, hda, hdu, hcol, hleft, hsp, hnontriv⟩ :=
    isSatLPFeasible_iff.mp hLP
  let r := distinctLetterCount u
  have hu2 : 2 ≤ u.length := hr2.trans (distinctLetterCount_le_length u)
  obtain ⟨s, hsN, hSx, hs_get, _, hsum_x_eq⟩ := extract_seq_of_lp_x hx01 hcol hleft
  have hsp_s : IsRSparse r s := by
    rw [isRSparse_iff_forall_lt]; intro p q hpq hdiff heq
    have hpN : p.1 < N := lt_of_lt_of_le p.isLt hsN
    have hqN : q.1 < N := lt_of_lt_of_le q.isLt hsN
    let S_win := Finset.univ.filter fun t : Fin N ↦ p.1 ≤ t.1 ∧ t.1 < p.1 + r
    have hp_mem : (⟨p.1, hpN⟩ : Fin N) ∈ S_win :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp; omega⟩
    have hq_mem : (⟨q.1, hqN⟩ : Fin N) ∈ S_win := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_of_lt hpq, by dsimp; have : q.1 - p.1 < r := hdiff; omega⟩
    have hqp : (⟨q.1, hqN⟩ : Fin N) ≠ ⟨p.1, hpN⟩ := Fin.ne_of_gt (Fin.lt_def.mpr hpq)
    have hx_p : x s[p] ⟨p.1, hpN⟩ = 1 := by
      rw [← hSx]; norm_cast; rw [seqToZeroOneMatrix_eq_one_iff]; exact ⟨p.isLt, rfl⟩
    have hx_q : x s[p] ⟨q.1, hqN⟩ = 1 := by
      rw [← hSx]; norm_cast; rw [seqToZeroOneMatrix_eq_one_iff]; exact ⟨q.isLt, heq.symm⟩
    have hnn : 0 ≤ ∑ t ∈ (S_win.erase ⟨p.1, hpN⟩).erase ⟨q.1, hqN⟩, x s[p] t :=
      Finset.sum_nonneg fun t _ ↦ by rcases hx01 s[p] t with h0 | h1 <;> linarith
    have hle_sum : x s[p] ⟨p.1, hpN⟩ + x s[p] ⟨q.1, hqN⟩ ≤ ∑ t ∈ S_win, x s[p] t := by
      rw [← Finset.add_sum_erase S_win (fun t ↦ x s[p] t) hp_mem,
        ← Finset.add_sum_erase (S_win.erase ⟨p.1, hpN⟩) (fun t ↦ x s[p] t)
          (Finset.mem_erase.mpr ⟨hqp, hq_mem⟩)]
      linarith [hnn]
    linarith [hsp s[p] ⟨p.1, hpN⟩]
  have hav_s : AvoidsSeq s u := fun hcont ↦ by
    obtain ⟨P', hP', hsub⟩ := (containsSeqCopy_iff_exists_uPatternPlacement_subset hsN u).mp hcont
    have hsum_eq := (sum_matrix_eq_length_iff_subset_matrixSupport
      (isZeroOneValued_seqToZeroOneMatrix n N s) (card_mem_uPatternPlacements hP')).mp hsub
    have hsum_real : ∑ p ∈ P', x p.1 p.2 = (u.length : ℝ) := by
      have : ∑ p ∈ P', x p.1 p.2 = ((∑ p ∈ P', seqToZeroOneMatrix n N s p.1 p.2 : ℕ) : ℝ) := by
        push_cast; simp_rw [hSx]
      rw [this, hsum_eq]
    linarith [hnot_cont P' hP']
  have hk_ge_1 : 1 ≤ s.length := by
    obtain ⟨hn0, hN0, hx00⟩ := hnontriv 0 (by omega)
    exact ((seqToZeroOneMatrix_eq_one_iff n N s ⟨0, hn0⟩ ⟨0, hN0⟩).mp
      (by exact_mod_cast (hSx _ _).trans hx00)).1
  have hy_erase : ∀ {P' : Finset (Fin n × Fin N)} {i : Fin n} {j : Fin N},
      P' ∈ uAllPatternPlacements u n N → y P' = 1 → (i, j) ∈ P' →
      seqToZeroOneMatrix n N s i j = 0 →
      P'.erase (i, j) ⊆ matrixSupport (seqToZeroOneMatrix n N s) :=
    fun {P' i j} hP' hy1 hij hA0 ↦ by
      have hle_nat := sum_nat_eq_length_sub_one_of_avoid hsN hav_s P' hP'
      have hge_real := hy_cond1 P' hP'; rw [hy1] at hge_real
      have hge_nat : u.length - 1 ≤ ∑ p ∈ P', seqToZeroOneMatrix n N s p.1 p.2 := by
        have hcast : ((u.length - 1 : ℕ) : ℝ) ≤
            ((∑ p ∈ P', seqToZeroOneMatrix n N s p.1 p.2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have : ∑ p ∈ P', x p.1 p.2 = ((∑ p ∈ P', seqToZeroOneMatrix n N s p.1 p.2 : ℕ) : ℝ) :=
            by push_cast; simp_rw [hSx]
          linarith
        exact_mod_cast hcast
      have hA01 := isZeroOneValued_seqToZeroOneMatrix n N s
      exact (sum_matrix_eq_length_sub_one_iff_erase_subset hA01
        (card_mem_uAllPatternPlacements hP') hij hA0).mpr (le_antisymm hle_nat hge_nat)
  have hcol_split : ∀ (i : Fin n) (j : Fin s.length), i ≠ s[j] →
      seqToZeroOneMatrix n N s i (Fin.castLE hsN j) = 0 ∧
      ((i < s[j] →
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ i < t), x t (Fin.castLE hsN j) = 1) ∧
       (s[j] < i →
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < i), x t (Fin.castLE hsN j) = 1)) :=
    fun i j hne ↦ by
      have hzero : ∀ t : Fin n, t ≠ s[j] →
          seqToZeroOneMatrix n N s t (Fin.castLE hsN j) = 0 := fun t ht ↦ by
        simp only [seqToZeroOneMatrix_apply, Fin.val_castLE, j.isLt, ↓reduceDIte, ite_eq_right_iff]
        intro heq; exact absurd heq.symm ht
      have hsum_of : ∀ (P : Fin n → Prop) [DecidablePred P], P s[j] →
          ∑ t ∈ Finset.univ.filter P, x t (Fin.castLE hsN j) = 1 := fun P _ hPs ↦ by
        have hfilt : Finset.univ.filter P = insert s[j] ((Finset.univ.filter P).erase s[j]) :=
          (Finset.insert_erase (Finset.mem_filter.mpr ⟨Finset.mem_univ s[j], hPs⟩)).symm
        rw [Finset.sum_congr rfl fun t _ ↦ (hSx t _).symm, hfilt,
          Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_eq_zero fun t ht ↦ by
            rw [Finset.mem_erase] at ht; rw [hzero t ht.1, Nat.cast_zero],
          add_zero, hs_get j, Nat.cast_one]
      exact ⟨hzero i hne, fun hlt ↦ hsum_of _ hlt, fun hgt ↦ hsum_of _ hgt⟩
  have hsat_u : ∀ {i : Fin n} {j : Fin s.length} {P'},
      P' ∈ uPatternPlacementsAt u n N (i, Fin.castLE hsN j) → y P' = 1 →
      seqToZeroOneMatrix n N s i (Fin.castLE hsN j) = 0 →
      ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ i) u ∧
      ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ i) u :=
    fun {i j P'} hP' hy1 hA0 ↦ by
      obtain ⟨hP'_in, hij⟩ := mem_uPatternPlacementsAt_iff.mp hP'
      exact containsSeqCopy_insertAt_before_and_after_of_uPatternPlacement hP'_in hij
        (hy_erase (mem_uAllPatternPlacements_iff.mpr (Or.inl hP'_in)) hy1 hij hA0) j.isLt
  have hsat_minus : ∀ {i : Fin n} {j : Fin s.length},
      seqToZeroOneMatrix n N s i (Fin.castLE hsN j) = 0 →
      0 < ∑ P' ∈ uPatternPlacementsAt u n N (i, Fin.castLE hsN j) ∪
          uMinusPatternPlacementsAt u n N (i, Fin.castLE hsN j), y P' →
      (i < s[j] → ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ i) u) ∧
      (s[j] < i → ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ i) u) := by
    intro i j hA0 hpos
    obtain ⟨P', hP'_mem, hy1⟩ := exists_one_of_sum_pos (fun P' hP' ↦ hy01 P'
      (mem_uAllPatternPlacements_iff.mpr ((Finset.mem_union.mp hP').elim
        (fun h ↦ Or.inl (mem_uPatternPlacementsAt_iff.mp h).1)
        (fun h ↦ Or.inr (Or.inr (mem_uMinusPatternPlacementsAt_iff.mp h).1))))) hpos
    rcases Finset.mem_union.mp hP'_mem with h1 | h2
    · have hc := hsat_u h1 hy1 hA0; exact ⟨fun _ ↦ hc.1, fun _ ↦ hc.2⟩
    · obtain ⟨hP'_in, hij⟩ := mem_uMinusPatternPlacementsAt_iff.mp h2
      exact (containsSeqCopy_insertAt_of_uMinusPatternPlacement_pinned hP'_in hij
        (hy_erase (mem_uAllPatternPlacements_iff.mpr (Or.inr (Or.inr hP'_in))) hy1 hij hA0)).2
  have hsat_plus : ∀ {i : Fin n} {j : Fin s.length},
      seqToZeroOneMatrix n N s i (Fin.castLE hsN j) = 0 →
      0 < ∑ P' ∈ uPatternPlacementsAt u n N (i, Fin.castLE hsN j) ∪
          uPlusPatternPlacementsAt u n N (i, Fin.castLE hsN j), y P' →
      (s[j] < i → ContainsSeqCopy (insertAt s ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ i) u) ∧
      (i < s[j] → ContainsSeqCopy (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ i) u) := by
    intro i j hA0 hpos
    obtain ⟨P', hP'_mem, hy1⟩ := exists_one_of_sum_pos (fun P' hP' ↦ hy01 P'
      (mem_uAllPatternPlacements_iff.mpr ((Finset.mem_union.mp hP').elim
        (fun h ↦ Or.inl (mem_uPatternPlacementsAt_iff.mp h).1)
        (fun h ↦ Or.inr (Or.inl (mem_uPlusPatternPlacementsAt_iff.mp h).1))))) hpos
    rcases Finset.mem_union.mp hP'_mem with h1 | h2
    · have hc := hsat_u h1 hy1 hA0; exact ⟨fun _ ↦ hc.1, fun _ ↦ hc.2⟩
    · obtain ⟨hP'_in, hij⟩ := mem_uPlusPatternPlacementsAt_iff.mp h2
      exact (containsSeqCopy_insertAt_of_uPlusPatternPlacement_pinned hP'_in hij
        (hy_erase (mem_uAllPatternPlacements_iff.mpr (Or.inr (Or.inl hP'_in))) hy1 hij hA0)).2
  have hwin_eq0 : ∀ (i : Fin n) (p : Fin (s.length + 1)) (hsp_p : IsRSparse r (insertAt s p i))
      (lo hi : ℤ) (hbd : ∀ t : Fin N, lo ≤ (t.1 : ℤ) ∧ (t.1 : ℤ) ≤ hi → t.1 < s.length →
        ((t.1 < p.1 → p.1 - t.1 < r) ∧ (p.1 ≤ t.1 → t.1 + 1 - p.1 < r))),
      ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ lo ≤ (t.1 : ℤ) ∧ (t.1 : ℤ) ≤ hi), x i t = 0 :=
    fun i p hsp_p lo hi hbd ↦ Finset.sum_eq_zero fun t ht ↦ by
      rw [Finset.mem_filter] at ht
      rcases hx01 i t with h0 | h1; · exact h0
      exfalso
      have hSt : seqToZeroOneMatrix n N s i t = 1 := by rw [← hSx] at h1; exact_mod_cast h1
      obtain ⟨ht_lt, hst⟩ := (seqToZeroOneMatrix_eq_one_iff n N s i t).mp hSt
      obtain ⟨h_lt, h_ge⟩ := hbd t ht.2 ht_lt
      by_cases htp : t.1 < p.1
      · apply (isRSparse_iff_forall_lt.mp hsp_p) ⟨t.1, by rw [length_insertAt]; omega⟩
          ⟨p.1, by rw [length_insertAt]; exact p.isLt⟩ (Fin.lt_def.mpr htp) (h_lt htp)
        rw [Fin.getElem_fin, Fin.getElem_fin, insertAt_getElem_lt s p i htp,
          insertAt_getElem_eq s p i]; exact hst
      · apply (isRSparse_iff_forall_lt.mp hsp_p) ⟨p.1, by rw [length_insertAt]; exact p.isLt⟩
          ⟨t.1 + 1, by rw [length_insertAt]; omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          (by dsimp; exact h_ge (Nat.le_of_not_lt htp))
        rw [Fin.getElem_fin, Fin.getElem_fin, insertAt_getElem_eq s p i]
        have hgt := insertAt_getElem_gt s p i (k := t.1 + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hgt; exact hgt.trans hst |>.symm
  have hsat : IsSeqSaturated Set.univ u s := by
    refine ⟨⟨hsp_s, fun _ _ ↦ trivial, fun p i _ ↦ ?_⟩, hav_s⟩
    by_cases hsp_p : IsRSparse r (insertAt s p i)
    · right
      by_cases hp_lt : p.1 < s.length
      · let j : Fin s.length := ⟨p.1, hp_lt⟩; let jN : Fin N := Fin.castLE hsN j
        have hne : i ≠ s[j] := fun heq ↦ by
          apply (isRSparse_iff_forall_lt.mp hsp_p) ⟨p.1, by rw [length_insertAt]; exact p.isLt⟩
            ⟨p.1 + 1, by rw [length_insertAt]; omega⟩ (by simp) (by dsimp; omega)
          rw [Fin.getElem_fin, Fin.getElem_fin, insertAt_getElem_eq s p i]
          have hgt := insertAt_getElem_gt s p i (k := p.1 + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hgt; exact (hgt.trans heq.symm).symm
        have hwin_zero := hwin_eq0 i p hsp_p ((jN.1 : ℤ) - r + 1) ((jN.1 : ℤ) + r - 2) fun t ht _ ↦
          ⟨fun _ ↦ by dsimp [jN, j] at ht ⊢; omega, fun _ ↦ by dsimp [jN, j] at ht ⊢; omega⟩
        obtain ⟨hA0, hlt_s, hgt_s⟩ := hcol_split i j hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hlt_s hlt; exact (hsat_minus hA0 (by linarith [hca i jN])).1 hlt
        · have := hgt_s hgt; exact (hsat_plus hA0 (by linarith [hcu i jN])).1 hgt
      · have hp_eq : p.1 = s.length := by have := p.isLt; omega
        let j : Fin s.length := ⟨s.length - 1, by omega⟩; let jN : Fin N := Fin.castLE hsN j
        have hp_eq' : (⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (s.length + 1)) = p :=
          Fin.ext (by dsimp [j]; omega)
        have hne : i ≠ s[j] := fun heq ↦ by
          apply (isRSparse_iff_forall_lt.mp hsp_p) ⟨j.1, by rw [length_insertAt]; omega⟩
            ⟨p.1, by rw [length_insertAt]; exact p.isLt⟩
            (Fin.lt_def.mpr (by dsimp [j]; omega)) (by dsimp [j]; omega)
          rw [Fin.getElem_fin, Fin.getElem_fin, insertAt_getElem_lt s p i (by dsimp [j]; omega),
            insertAt_getElem_eq s p i]; exact heq.symm
        have hwin_zero := hwin_eq0 i p hsp_p ((jN.1 : ℤ) - r + 2) ((jN.1 : ℤ) + r - 1) fun t ht _ ↦
          ⟨fun _ ↦ by dsimp [jN, j] at ht ⊢; omega, fun _ ↦ by omega⟩
        obtain ⟨hA0, hlt_s, hgt_s⟩ := hcol_split i j hne; rw [← hp_eq']
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hlt_s hlt; exact (hsat_plus hA0 (by linarith [hda i jN])).2 hlt
        · have := hgt_s hgt; exact (hsat_minus hA0 (by linarith [hdu i jN])).2 hgt
    · exact Or.inl hsp_p
  calc (seqSat n u : ℝ) ≤ (s.length : ℝ) := by
        exact_mod_cast seqSat_le_length_of_isSeqSaturated hsat
    _ = ∑ i : Fin n, ∑ j : Fin N, x i j := hsum_x_eq.symm

/-- Every `u`-saturated sequence on `Fin n` with `distinctLetterCount u - 1 ≤ n` has length at
least `distinctLetterCount u - 1`. -/
theorem distinctLetterCount_sub_one_le_length_of_isSeqSaturated {β : Type*} {n : ℕ} {u : List β}
    {s : List (Fin n)} (hrn : distinctLetterCount u - 1 ≤ n)
    (hs : IsSeqSaturated Set.univ u s) : distinctLetterCount u - 1 ≤ s.length := by
  classical
  by_contra hlt; push Not at hlt
  have hne_compl : (s.toFinsetᶜ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    have := List.toFinset_card_le s; omega
  obtain ⟨a, ha⟩ := hne_compl
  have hnd_s : s.Nodup :=
    (isRSparse_iff_nodup_of_length_le (by omega : s.length ≤ distinctLetterCount u)).mp hs.1.1
  have hsp_ins : IsRSparse (distinctLetterCount u) (insertAt s 0 a) :=
    (isRSparse_iff_nodup_of_length_le (by rw [length_insertAt]; omega)).mpr
      (by simpa using List.nodup_cons.mpr ⟨by simpa using ha, hnd_s⟩)
  have hav_ins : AvoidsSeq (insertAt s 0 a) u := avoidsSeq_of_distinctLetterCount_lt (by
    have := distinctLetterCount_le_length (insertAt s 0 a); rw [length_insertAt] at this; omega)
  exact (hs.1.2.2 0 a trivial).elim (· hsp_ins) hav_ins

private lemma exists_perm_prefix_eq {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (f : Fin m → Fin n), Function.Injective f →
      ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin m, σ (f k) = ⟨k.1, lt_of_lt_of_le k.isLt hm⟩
  | 0, _, _, _ => ⟨Equiv.refl _, fun k ↦ Fin.elim0 k⟩
  | m + 1, hm, f, hf => by
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_prefix_eq m (by omega) (fun k : Fin m ↦ f k.castSucc)
      (fun k₁ k₂ h ↦ Fin.ext (by simpa using congrArg Fin.val (hf h)))
    let tgt : Fin n := ⟨m, hm⟩; let cur : Fin n := σ₀ (f (Fin.last m))
    refine ⟨Equiv.swap cur tgt * σ₀, fun k ↦ ?_⟩
    by_cases hk : k.1 < m
    · let k' : Fin m := ⟨k.1, hk⟩
      have hk'_eq : σ₀ (f k'.castSucc) = ⟨k'.1, lt_of_lt_of_le k'.isLt (by omega)⟩ := hσ₀ k'
      have hne1 : (⟨k'.1, lt_of_lt_of_le k'.isLt (by omega)⟩ : Fin n) ≠ cur := fun h ↦ by
        have := congrArg Fin.val (hf (σ₀.injective (hk'_eq.trans h))); simp [k'] at this; omega
      have hne2 : (⟨k'.1, lt_of_lt_of_le k'.isLt (by omega)⟩ : Fin n) ≠ tgt := fun h ↦ by
        have := congrArg Fin.val h; dsimp [tgt, k'] at this; omega
      change Equiv.swap cur tgt (σ₀ (f k)) = ⟨k.1, lt_of_lt_of_le k.isLt hm⟩
      rw [show k = k'.castSucc from Fin.ext rfl, hk'_eq, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rfl
    · have hk_last : k = Fin.last m := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
      subst hk_last; simp [cur, tgt]

/-- **Attainment / Completeness**: whenever
`2 ≤ distinctLetterCount u`, `distinctLetterCount u - 1 ≤ n`, and `seqSat n u ≤ N`, there exists
an ILP-feasible pair `(x, y)` with objective sum equal to `seqSat n u`. -/
theorem exists_isSatLPFeasible_sum_eq_seqSat {β : Type*} {u : List β} {n N : ℕ}
    (hr2 : 2 ≤ distinctLetterCount u) (hrn : distinctLetterCount u - 1 ≤ n) (hN : seqSat n u ≤ N) :
    ∃ (x : Matrix (Fin n) (Fin N) ℝ) (y : Finset (Fin n × Fin N) → ℝ),
      IsSatLPFeasible u n N x y ∧ ∑ i : Fin n, ∑ j : Fin N, x i j = (seqSat n u : ℝ) := by
  classical
  let r := distinctLetterCount u
  have hu2 : 2 ≤ u.length := hr2.trans (distinctLetterCount_le_length u)
  have hr_pos : 0 < r := by omega
  obtain ⟨s₀, hs₀_len, hs₀⟩ := exists_isSeqSaturated_length_eq_seqSat (n := n) (u := u)
    (distinctLetterCount_pos_iff.mp hr_pos)
  have hs₀_ge : r - 1 ≤ s₀.length := distinctLetterCount_sub_one_le_length_of_isSeqSaturated hrn hs₀
  let f₀ : Fin (r - 1) → Fin n := fun k ↦ s₀[k.1]'(by omega)
  have hf₀_inj : Function.Injective f₀ := fun k₁ k₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (isRSparse_iff_forall_lt.mp hs₀.1.1) ⟨k₁.1, by omega⟩ ⟨k₂.1, by omega⟩ hlt
        (by dsimp; omega) heq
    · exact (isRSparse_iff_forall_lt.mp hs₀.1.1) ⟨k₂.1, by omega⟩ ⟨k₁.1, by omega⟩ hlt
        (by dsimp; omega) heq.symm
  obtain ⟨σ, hσ⟩ := exists_perm_prefix_eq (r - 1) hrn f₀ hf₀_inj
  let s : List (Fin n) := s₀.map σ
  have hs_len : s.length = seqSat n u := by simp [s, hs₀_len]
  have hs_ge : r - 1 ≤ s.length := by simp [s]; omega
  have hsN : s.length ≤ N := hs_len ▸ hN
  have hs : IsSeqSaturated Set.univ u s := hs₀.map_equiv σ (A₂ := Set.univ) (fun _ ↦ by simp)
  have hs_pref : ∀ i : Fin (r - 1), s[i.1]'(by omega) = ⟨i.1, by omega⟩ := fun i ↦ by
    simp only [s, List.getElem_map]; exact hσ i
  let A := seqToZeroOneMatrix n N s
  have hA01 := isZeroOneValued_seqToZeroOneMatrix n N s
  let x : Matrix (Fin n) (Fin N) ℝ := Matrix.of fun i j ↦ (A i j : ℝ)
  let y : Finset (Fin n × Fin N) → ℝ := fun P' ↦
    if ∑ p ∈ P', x p.1 p.2 = (u.length : ℝ) - 1 then 1 else 0
  refine ⟨x, y, isSatLPFeasible_iff.mpr ?_, ?_⟩
  · have hsum_x_eq : ∀ P' : Finset (Fin n × Fin N),
        ∑ p ∈ P', x p.1 p.2 = ((∑ p ∈ P', A p.1 p.2 : ℕ) : ℝ) := fun P' ↦ by simp [x]
    have hnot_cont_nat : ∀ P' ∈ uPatternPlacements u n N, ∑ p ∈ P', A p.1 p.2 < u.length :=
      fun P' hP' ↦ by
        have hle : ∑ p ∈ P', A p.1 p.2 ≤ u.length :=
          (Finset.sum_le_sum (g := fun _ ↦ 1) fun p _ ↦ by
            have hA : A p.1 p.2 = 0 ∨ A p.1 p.2 = 1 := hA01 p.1 p.2
            rcases hA with h | h <;> omega).trans (by simp [card_mem_uPatternPlacements hP'])
        by_contra hge
        have hge' : ∑ p ∈ P', seqToZeroOneMatrix n N s p.1 p.2 = u.length := by
          dsimp only [A] at hle hge; omega
        exact hs.2 ((containsSeqCopy_iff_exists_uPatternPlacement_subset hsN u).mpr ⟨P', hP',
          (sum_matrix_eq_length_iff_subset_matrixSupport hA01
            (card_mem_uPatternPlacements hP')).mpr hge'⟩)
    have hle_all : ∀ P' ∈ uAllPatternPlacements u n N, ∑ p ∈ P', A p.1 p.2 ≤ u.length - 1 :=
      sum_nat_eq_length_sub_one_of_avoid hsN hs.2
    have hrow_sum_eq : ∀ (i : Fin n) (j : Fin N) (hj : j.1 < s.length),
        (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ i < t), x t j = if i < s[j.1]'hj then 1 else 0)
        ∧ (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < i), x t j =
          if s[j.1]'hj < i then 1 else 0) := fun i j hj ↦ by
      have hterm : ∀ t : Fin n, x t j = if t = s[j.1]'hj then 1 else 0 := fun t ↦ by
        simp [x, A, seqToZeroOneMatrix_apply, hj, eq_comm]
      constructor <;> simp [hterm, Finset.sum_ite_eq']
    have hwin_hit : ∀ (i : Fin n) {p : Fin (s.length + 1)} (hnot : ¬ IsRSparse r (insertAt s p i))
        (W : Finset (Fin N)) (hW : ∀ t : Fin s.length,
          (t.1 < p.1 → p.1 - t.1 < r) → (p.1 ≤ t.1 → t.1 + 1 - p.1 < r) → Fin.castLE hsN t ∈ W),
        1 ≤ ∑ t ∈ W, x i t := fun i {p} hnot W hW ↦ by
      obtain ⟨t, hst, htp1, htp2⟩ := exists_mem_of_not_isRSparse_insertAt hs.1.1 p i hnot
      have hxt : x i (Fin.castLE hsN t) = 1 := by
        dsimp [x, A]; rw [(seqToZeroOneMatrix_eq_one_iff n N s i _).mpr ⟨t.isLt, hst⟩, Nat.cast_one]
      exact hxt ▸ Finset.single_le_sum (fun _ _ ↦ by dsimp [x]; positivity) (hW t htp1 htp2)
    have hy_one_of : ∀ {S : Finset (Finset (Fin n × Fin N))} {P' : Finset (Fin n × Fin N)}
        {i : Fin n} {j : Fin N}, P' ∈ S → P' ∈ uAllPatternPlacements u n N → (i, j) ∈ P' →
        A i j = 0 → P'.erase (i, j) ⊆ matrixSupport A → 1 ≤ ∑ Q' ∈ S, y Q' :=
      fun {S P' i j} hmem hP'_all hij hA0 hsub ↦ by
        have hsum_nat := (sum_matrix_eq_length_sub_one_iff_erase_subset hA01
          (card_mem_uAllPatternPlacements hP'_all) hij hA0).mp hsub
        have hyP : y P' = 1 := by
          dsimp only [y]; rw [ite_eq_left_iff]; intro hne; exfalso; apply hne
          rw [hsum_x_eq, hsum_nat, Nat.cast_sub (by omega), Nat.cast_one]
        exact hyP ▸ Finset.single_le_sum (fun _ _ ↦ by dsimp [y]; split_ifs <;> norm_num) hmem
    have hco_step : ∀ (i : Fin n) (j : Fin N) (p_fn : j.1 < s.length → Fin (s.length + 1))
        (S₂ T₂ : Finset (Finset (Fin n × Fin N))) (R : Finset (Fin n)) (W : Finset (Fin N))
        (C : j.1 < s.length → Prop) (hC_ne : ∀ hj, C hj → i ≠ s[j.1]'hj)
        (hR_lt : ∀ hj, (C hj → ∑ t ∈ R, x t j = 1) ∧ (¬ C hj → ∑ t ∈ R, x t j = 0))
        (hwin : ∀ hj, ¬ IsRSparse r (insertAt s (p_fn hj) i) → 1 ≤ ∑ t ∈ W, x i t)
        (hS₂ : ∀ Q' ∈ S₂, Q' ∈ uAllPatternPlacements u n N)
        (hT₂ : ∀ Q' ∈ S₂, (i, j) ∈ Q' → Q' ∈ T₂)
        (hbr : ∀ hj, C hj → ContainsSeqCopy (insertAt s (p_fn hj) i) u →
          ∃ P' ∈ uPatternPlacements u n N ∪ S₂, (i, Fin.castLE hsN ⟨j.1, hj⟩) ∈ P' ∧
            P'.erase (i, Fin.castLE hsN ⟨j.1, hj⟩) ⊆ matrixSupport A),
        0 ≤ ∑ P' ∈ uPatternPlacementsAt u n N (i, j) ∪ T₂, y P' -
          ∑ t ∈ R, x t j + ∑ t ∈ W, x i t :=
      fun i j p_fn S₂ T₂ R W C hC_ne hR_lt hwin hS₂ hT₂ hbr ↦ by
        have hy0 : 0 ≤ ∑ Q' ∈ uPatternPlacementsAt u n N (i, j) ∪ T₂, y Q' :=
          Finset.sum_nonneg fun _ _ ↦ by dsimp [y]; split_ifs <;> norm_num
        have hw0 : 0 ≤ ∑ t ∈ W, x i t := Finset.sum_nonneg fun _ _ ↦ by dsimp [x]; positivity
        by_cases hj : j.1 < s.length
        · by_cases hc : C hj
          · have h1 : 1 ≤ ∑ Q' ∈ uPatternPlacementsAt u n N (i, j) ∪ T₂, y Q' ∨
                1 ≤ ∑ t ∈ W, x i t := (hs.1.2.2 (p_fn hj) i trivial).elim
              (fun hnot ↦ Or.inr (hwin hj hnot)) fun hcopy ↦ Or.inl (by
                obtain ⟨P', hP', hij, hsub⟩ := hbr hj hc hcopy
                have hA0 : A i j = 0 := by
                  simp [A, seqToZeroOneMatrix_apply, hj, (hC_ne hj hc).symm]
                rcases Finset.mem_union.mp hP' with h1 | h2
                · exact hy_one_of (Finset.mem_union_left _
                    (mem_uPatternPlacementsAt_iff.mpr ⟨h1, hij⟩))
                    (mem_uAllPatternPlacements_iff.mpr (Or.inl h1)) hij hA0 hsub
                · exact hy_one_of (Finset.mem_union_right _ (hT₂ P' h2 hij))
                    (hS₂ P' h2) hij hA0 hsub)
            rcases h1 with h1 | h1 <;> linarith [(hR_lt hj).1 hc]
          · linarith [(hR_lt hj).2 hc]
        · have hR0 : ∑ t ∈ R, x t j = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by simp [x, A, seqToZeroOneMatrix_apply, hj]
          linarith
    have hwin_b : ∀ (i : Fin n) (j : Fin N) (hj : j.1 < s.length),
        ¬ IsRSparse r (insertAt s ⟨j.1, Nat.lt_succ_of_lt hj⟩ i) →
        1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 1 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 2), x i t := fun i j hj hnot ↦
      hwin_hit i hnot _ fun t h1 h2 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only at h1 h2; simp only [Fin.val_castLE]
        by_cases ht : t.1 < j.1 <;> [have := h1 ht; have := h2 (Nat.le_of_not_lt ht)] <;> omega⟩
    have hwin_a : ∀ (i : Fin n) (j : Fin N) (hj : j.1 < s.length),
        ¬ IsRSparse r (insertAt s ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ i) →
        1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin N ↦ (j.1 : ℤ) - r + 2 ≤ t.1 ∧
          (t.1 : ℤ) ≤ j.1 + r - 1), x i t := fun i j hj hnot ↦
      hwin_hit i hnot _ fun t h1 h2 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only at h1 h2; simp only [Fin.val_castLE]
        by_cases ht : t.1 < j.1 + 1 <;>
          [have := h1 ht; have := h2 (Nat.le_of_not_lt ht)] <;> omega⟩
    have hR1 : ∀ i j, ∀ hj : j.1 < s.length,
        (i < s[j.1]'hj → ∑ t ∈ Finset.univ.filter (i < ·), x t j = 1) ∧
        (¬ i < s[j.1]'hj → ∑ t ∈ Finset.univ.filter (i < ·), x t j = 0) := fun i j hj ↦
      ⟨fun h ↦ by simp [hrow_sum_eq i j hj, h], fun h ↦ by simp [hrow_sum_eq i j hj, h]⟩
    have hR2 : ∀ i j, ∀ hj : j.1 < s.length,
        (s[j.1]'hj < i → ∑ t ∈ Finset.univ.filter (· < i), x t j = 1) ∧
        (¬ s[j.1]'hj < i → ∑ t ∈ Finset.univ.filter (· < i), x t j = 0) := fun i j hj ↦
      ⟨fun h ↦ by simp [hrow_sum_eq i j hj, h], fun h ↦ by simp [hrow_sum_eq i j hj, h]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; have hA : A i j = 0 ∨ A i j = 1 := hA01 i j; rcases hA with h | h <;> simp [x, h]
    · intro P' _; dsimp [y]; split_ifs <;> simp
    · intro P' hP'; dsimp only; rw [hsum_x_eq]; exact_mod_cast hnot_cont_nat P' hP'
    · intro P' _; dsimp only [y]; split_ifs with heq
      · linarith
      · have hnn : 0 ≤ ∑ p ∈ P', x p.1 p.2 := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        linarith
    · intro P' hP'; dsimp only [y]; split_ifs with heq
      · linarith
      · have hle' := hle_all P' hP'; rw [hsum_x_eq] at heq ⊢
        have hne_nat : ∑ p ∈ P', A p.1 p.2 ≠ u.length - 1 := fun h ↦
          heq (by rw [h, Nat.cast_sub (by omega), Nat.cast_one])
        have hreal : ((∑ p ∈ P', A p.1 p.2 : ℕ) : ℝ) ≤ (u.length : ℝ) - 2 := by
          rw [← show ((u.length - 2 : ℕ) : ℝ) = (u.length : ℝ) - 2 by
            rw [Nat.cast_sub hu2]; norm_num]
          exact_mod_cast (by omega : ∑ p ∈ P', A p.1 p.2 ≤ u.length - 2)
        linarith
    · intro i j
      exact hco_step i j (fun hj ↦ ⟨j.1, Nat.lt_succ_of_lt hj⟩) _ _ _ _ (fun hj ↦ i < s[j.1]'hj)
        (fun _ h ↦ h.ne) (hR1 i j) (hwin_b i j)
        (fun _ h ↦ mem_uAllPatternPlacements_iff.mpr (Or.inr (Or.inr h)))
        (fun _ h hm ↦ mem_uMinusPatternPlacementsAt_iff.mpr ⟨h, hm⟩)
        fun hj hlt hc ↦ exists_uOrMinusPatternPlacement_of_containsSeqCopy_insertAt_before hs.2 hsN
          (j := ⟨j.1, hj⟩) hlt hc
    · intro i j
      exact hco_step i j (fun hj ↦ ⟨j.1, Nat.lt_succ_of_lt hj⟩) _ _ _ _ (fun hj ↦ s[j.1]'hj < i)
        (fun _ h ↦ h.ne') (hR2 i j) (hwin_b i j)
        (fun _ h ↦ mem_uAllPatternPlacements_iff.mpr (Or.inr (Or.inl h)))
        (fun _ h hm ↦ mem_uPlusPatternPlacementsAt_iff.mpr ⟨h, hm⟩)
        fun hj hgt hc ↦ exists_uOrPlusPatternPlacement_of_containsSeqCopy_insertAt_before hs.2 hsN
          (j := ⟨j.1, hj⟩) hgt hc
    · intro i j
      exact hco_step i j (fun hj ↦ ⟨j.1 + 1, Nat.succ_lt_succ hj⟩) _ _ _ _
        (fun hj ↦ i < s[j.1]'hj) (fun _ h ↦ h.ne) (hR1 i j) (hwin_a i j)
        (fun _ h ↦ mem_uAllPatternPlacements_iff.mpr (Or.inr (Or.inl h)))
        (fun _ h hm ↦ mem_uPlusPatternPlacementsAt_iff.mpr ⟨h, hm⟩)
        fun hj hlt hc ↦ exists_uOrPlusPatternPlacement_of_containsSeqCopy_insertAt_after hs.2 hsN
          (j := ⟨j.1, hj⟩) hlt hc
    · intro i j
      exact hco_step i j (fun hj ↦ ⟨j.1 + 1, Nat.succ_lt_succ hj⟩) _ _ _ _
        (fun hj ↦ s[j.1]'hj < i) (fun _ h ↦ h.ne') (hR2 i j) (hwin_a i j)
        (fun _ h ↦ mem_uAllPatternPlacements_iff.mpr (Or.inr (Or.inr h)))
        (fun _ h hm ↦ mem_uMinusPatternPlacementsAt_iff.mpr ⟨h, hm⟩)
        fun hj hgt hc ↦ exists_uOrMinusPatternPlacement_of_containsSeqCopy_insertAt_after hs.2 hsN
          (j := ⟨j.1, hj⟩) hgt hc
    · intro j; have h1 : (∑ i : Fin n, x i j) = ((∑ i : Fin n, A i j : ℕ) : ℝ) := by simp [x]
      rw [h1]; exact_mod_cast sum_col_seqToZeroOneMatrix_le_one n N s j
    · intro j
      have hc : ∀ c : Fin N, (∑ i : Fin n, x i c) = ((∑ i : Fin n, A i c : ℕ) : ℝ) :=
        fun _ ↦ by simp [x]
      rw [hc, hc]; norm_cast; dsimp only [A]
      by_cases hlt1 : j.1 + 1 < s.length
      · rw [sum_col_seqToZeroOneMatrix_eq_one_of_lt (n := n) (N := N) s hlt1,
          sum_col_seqToZeroOneMatrix_eq_one_of_lt (n := n) (N := N) s (Nat.lt_of_succ_lt hlt1)]
      · rw [sum_col_seqToZeroOneMatrix_eq_zero_of_ge (n := n) (N := N) s (Nat.le_of_not_lt hlt1)]
        omega
    · intro i j
      let S_win := Finset.univ.filter fun t : Fin N ↦ j.1 ≤ t.1 ∧ t.1 < j.1 + r
      have hsum_nat : ∑ t ∈ S_win, A i t = (S_win.filter fun t : Fin N ↦ A i t = 1).card := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rcases (by simpa [A] using hA01 i t : A i t = 0 ∨ A i t = 1) with h | h <;> simp [h]
      have hcard_le : (S_win.filter fun t : Fin N ↦ A i t = 1).card ≤ 1 := by
        rw [Finset.card_le_one]; intro t₁ ht₁ t₂ ht₂
        simp only [S_win, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have h1 := (seqToZeroOneMatrix_eq_one_iff n N s i t₁).mp ht₁.2
        have h2 := (seqToZeroOneMatrix_eq_one_iff n N s i t₂).mp ht₂.2
        by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact (isRSparse_iff_forall_lt.mp hs.1.1) ⟨t₁.1, h1.1⟩ ⟨t₂.1, h2.1⟩ hlt
            (by dsimp; omega) (h1.2.trans h2.2.symm)
        · exact (isRSparse_iff_forall_lt.mp hs.1.1) ⟨t₂.1, h2.1⟩ ⟨t₁.1, h1.1⟩ hlt
            (by dsimp; omega) (h2.2.trans h1.2.symm)
      rw [show (∑ t ∈ S_win, x i t) = ((∑ t ∈ S_win, A i t : ℕ) : ℝ) by simp [x], hsum_nat]
      exact_mod_cast hcard_le
    · intro i hi
      have hir : i < r - 1 := lt_of_lt_of_le hi (min_le_right _ _)
      have hi_len : i < s.length := lt_of_lt_of_le hir hs_ge
      refine ⟨lt_of_lt_of_le hi (min_le_left _ _), lt_of_lt_of_le hi_len hsN, ?_⟩
      dsimp [x, A]; rw [seqToZeroOneMatrix_apply]; simp [hi_len, hs_pref ⟨i, hir⟩]
  · rw [show (∑ i : Fin n, ∑ j : Fin N, x i j) = ((∑ i, ∑ j, A i j : ℕ) : ℝ) by simp [x],
      ← card_matrixSupport_eq_sum hA01, card_matrixSupport_seqToZeroOneMatrix_of_le hsN, hs_len]

/-- **Exact minimization**: for `2 ≤ distinctLetterCount u`,
`distinctLetterCount u - 1 ≤ n`, and `seqSat n u ≤ N`, the minimum objective `∑ x_{i, j}` over
all ILP-feasible `(x, y)` equals `seqSat n u`. -/
theorem isLeast_sum_isSatLPFeasible_eq_seqSat {β : Type*} {u : List β} {n N : ℕ}
    (hr2 : 2 ≤ distinctLetterCount u) (hrn : distinctLetterCount u - 1 ≤ n) (hN : seqSat n u ≤ N) :
    IsLeast {v : ℝ | ∃ (x : Matrix (Fin n) (Fin N) ℝ) (y : Finset (Fin n × Fin N) → ℝ),
      IsSatLPFeasible u n N x y ∧ ∑ i : Fin n, ∑ j : Fin N, x i j = v} (seqSat n u : ℝ) :=
  ⟨exists_isSatLPFeasible_sum_eq_seqSat hr2 hrn hN,
   fun _ ⟨_, _, hLP, hv⟩ ↦ hv ▸ seqSat_le_sum_of_isSatLPFeasible hr2 hrn hLP⟩

end LinearProgram

end Papers.arxiv_2512_17683
