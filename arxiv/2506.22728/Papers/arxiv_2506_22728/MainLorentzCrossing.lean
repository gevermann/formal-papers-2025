module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22728.PeriodicityRuns
public import Papers.arxiv_2506_22728.QueryModels

import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Main--Lorentz Local-Crossing Candidate Computation (Section 4 & Appendix A)

This module formalizes Lemma `lem:ml-crossing-representation` (`main.tex:738-791`) together with
the concrete equality-comparison prefix-scan implementation from Appendix A
(`main.tex:1195-1281`) of Umezaki et al. (`arXiv:2506.22728`).

## Main definitions

* `IsPGood`: a 1-based position `t ∈ [b, e - p]` satisfying `w[t] = w[t + p]` (`main.tex:746`).
* `IsMaxPGoodBlock`: a maximal consecutive block `[a, c]` of `p`-good positions inside `[b, e]`
  (`main.tex:747-748`).
* `IsLocalMaxCrossing`: an `I`-local maximal crossing periodic interval `w[i..j]` of period `p`
  with `j - i + 1 ≥ 2p` (`main.tex:732-734, 740`).
* `mlCrossingCandidatesM`: concrete Appendix A algorithm computing `Cand_p([b, e])` for all
  `1 ≤ p ≤ ⌊(e - b + 1) / 2⌋` in `FreeM (EqStepOp n) (Array (List Run))` using 4 equality-only
  Z-scans (`zScanEqM`) on `V#U`, `V#V`, `Ū#Ū`, and `Ū#V̄`.

## Main results

* `isLocalMaxCrossing_iff_exists_anchor_block`: the two-anchor characterization (`main.tex:751-761`)
  showing every `I`-local maximal crossing candidate is induced by the maximal `p`-good block
  containing `m - p + 1` or `m`.
* `lem_ml_crossing_representation`: Lemma `lem:ml-crossing-representation` (`main.tex:738-791`):
  exactness, deduplication, `|Cand_p(I)| ≤ 2`, total size `≤ 2 * |I|`, and `O(|I|)` RAM steps and
  equality queries only.
-/

public section

namespace Papers.arxiv_2506_22728

open Finset Cslib Cslib.Algorithms.Lean

/-! ### `p`-good positions, maximal `p`-good blocks, and `I`-local maximal crossing intervals -/

/-- A 1-based position `t ∈ [b, e - p]` is `p`-good in `w[b..e]` if `w[t] = w[t + p]`
(`main.tex:746`). -/
@[expose] def IsPGood {α : Type*} (w : List α) (b e p t : ℕ) : Prop :=
  b ≤ t ∧ t + p ≤ e ∧
    ∃ (h1 : t - 1 < w.length) (h2 : t - 1 + p < w.length), w[t - 1]'h1 = w[t - 1 + p]'h2

/-- `[a, c]` is a maximal consecutive block of `p`-good positions in `[b, e]` (`main.tex:747`). -/
@[expose] def IsMaxPGoodBlock {α : Type*} (w : List α) (b e p a c : ℕ) : Prop :=
  b ≤ a ∧ a ≤ c ∧ c + p ≤ e ∧
    (∀ t, a ≤ t → t ≤ c → IsPGood w b e p t) ∧
    (a = b ∨ ¬ IsPGood w b e p (a - 1)) ∧
    (c + p = e ∨ ¬ IsPGood w b e p (c + 1))

/-- A triple `r = ⟨i, j, p⟩` is an `I`-local maximal crossing periodic interval of period `p` in
`I = [b, e]` (`m = ⌊(b + e)/2⌋`) with `j - i + 1 ≥ 2p` (`main.tex:732-734, 740`). -/
@[expose] def IsLocalMaxCrossing {α : Type*} (w : List α) (b e : ℕ) (r : Run) : Prop :=
  b ≤ r.i ∧ r.i ≤ (b + e) / 2 ∧ (b + e) / 2 < r.j ∧ r.j ≤ e ∧
    1 ≤ r.p ∧ 2 * r.p ≤ r.j + 1 - r.i ∧
    HasPeriod (slice w r.i r.j) r.p ∧
    (r.i = b ∨ ¬ IsPGood w b e r.p (r.i - 1)) ∧
    (r.j = e ∨ ¬ IsPGood w b e r.p (r.j + 1 - r.p))

theorem isLocalMaxCrossing_period_le {α : Type*} {w : List α} {b e : ℕ} {r : Run}
    (h : IsLocalMaxCrossing w b e r) : r.p ≤ (e + 1 - b) / 2 := by
  rcases h with ⟨hbi, _, _, hje, _, h2p, _, _, _⟩
  omega

theorem isPGood_iff_of_bounds {α : Type*} {w : List α} {b e p t : ℕ}
    (hb : 1 ≤ b) (he : e ≤ w.length) (hbt : b ≤ t) (htp : t + p ≤ e) :
    IsPGood w b e p t ↔ w[t - 1]'(by omega) = w[t - 1 + p]'(by omega) := by
  unfold IsPGood
  constructor
  · rintro ⟨_, _, _, _, heq⟩; exact heq
  · intro heq; exact ⟨hbt, htp, by omega, by omega, heq⟩

theorem isLocalMaxCrossing_iff_block {α : Type*} {w : List α} {b e : ℕ} {r : Run}
    (hb : 1 ≤ b) (he : e ≤ w.length) :
    IsLocalMaxCrossing w b e r ↔
      1 ≤ r.p ∧ r.i ≤ (b + e) / 2 ∧ (b + e) / 2 < r.j ∧ 2 * r.p ≤ r.j + 1 - r.i ∧
      IsMaxPGoodBlock w b e r.p r.i (r.j - r.p) := by
  constructor
  · rintro ⟨hbi, him, hmj, hje, hp1, h2p, hper, hlmax, hrmax⟩
    refine ⟨hp1, him, hmj, h2p, hbi, by omega, by omega, ?_, hlmax, ?_⟩
    · intro t h1 h2
      rw [isPGood_iff_of_bounds hb he (by omega) (by omega)]
      have hlen : t - r.i + r.p < (slice w r.i r.j).length := by
        rw [length_slice w (by omega) (by omega) (by omega)]; omega
      have hpeq := hper.isPeriod (t - r.i) hlen
      rw [getElem_slice w (by omega) (by omega) (by omega),
        getElem_slice w (by omega) (by omega) (by omega)] at hpeq
      convert hpeq using 2 <;> omega
    · rcases hrmax with hjeq | hnot
      · left; omega
      · right; convert hnot using 2; omega
  · rintro ⟨hp1, him, hmj, h2p, hbi, hile, hjp, hgood, hlmax, hrmax⟩
    have hje : r.j ≤ e := by omega
    refine ⟨hbi, him, hmj, hje, hp1, h2p, ?_, hlmax, ?_⟩
    · refine ⟨hp1, by rw [length_slice w (by omega) (by omega) (by omega)]; omega, fun t ht => ?_⟩
      rw [length_slice w (by omega) (by omega) (by omega)] at ht
      rw [getElem_slice w (by omega) (by omega) (by omega),
        getElem_slice w (by omega) (by omega) (by omega)]
      have hg := hgood (r.i + t) (by omega) (by omega)
      rw [isPGood_iff_of_bounds hb he (by omega) (by omega)] at hg
      convert hg using 2 <;> omega
    · rcases hrmax with hjeq | hnot
      · left; omega
      · right; convert hnot using 2; omega

/-- Two maximal `p`-good blocks sharing a point `x` must be identical. -/
theorem isMaxPGoodBlock_unique {α : Type*} {w : List α} {b e p a₁ c₁ a₂ c₂ x : ℕ}
    (h1 : IsMaxPGoodBlock w b e p a₁ c₁) (h2 : IsMaxPGoodBlock w b e p a₂ c₂)
    (hx1 : a₁ ≤ x ∧ x ≤ c₁) (hx2 : a₂ ≤ x ∧ x ≤ c₂) : a₁ = a₂ ∧ c₁ = c₂ := by
  rcases h1 with ⟨hb1, hac1, hce1, hg1, hl1, hr1⟩
  rcases h2 with ⟨hb2, hac2, hce2, hg2, hl2, hr2⟩
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hl2 with rfl | hnot
      · omega
      · exact hnot (hg1 (a₂ - 1) (by omega) (by omega))
    · rcases hl1 with rfl | hnot
      · omega
      · exact hnot (hg2 (a₁ - 1) (by omega) (by omega))
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hr1 with heq | hnot
      · omega
      · exact hnot (hg2 (c₁ + 1) (by omega) (by omega))
    · rcases hr2 with heq | hnot
      · omega
      · exact hnot (hg1 (c₂ + 1) (by omega) (by omega))

/-- **Two-anchor characterization** (`main.tex:751-761`): every `I`-local maximal crossing periodic
interval of period `p` has its `p`-good block containing at least one of the two anchor positions
`m - p + 1` and `m`. -/
theorem isLocalMaxCrossing_iff_exists_anchor_block {α : Type*} {w : List α} {b e : ℕ} {r : Run}
    (hb : 1 ≤ b) (he : e ≤ w.length) :
    IsLocalMaxCrossing w b e r ↔
      1 ≤ r.p ∧ 2 * r.p ≤ r.j + 1 - r.i ∧
      IsMaxPGoodBlock w b e r.p r.i (r.j - r.p) ∧
      ((r.i ≤ (b + e) / 2 + 1 - r.p ∧ (b + e) / 2 + 1 - r.p ≤ r.j - r.p) ∨
       (r.i ≤ (b + e) / 2 ∧ (b + e) / 2 ≤ r.j - r.p)) := by
  rw [isLocalMaxCrossing_iff_block hb he]
  constructor
  · rintro ⟨hp1, him, hmj, h2p, hblk⟩
    refine ⟨hp1, h2p, hblk, ?_⟩
    by_cases h1 : r.i ≤ (b + e) / 2 + 1 - r.p
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨him, by omega⟩
  · rintro ⟨hp1, h2p, hblk, hanch⟩
    have hbp := hblk.1
    have hac := hblk.2.1
    have hce := hblk.2.2.1
    rcases hanch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hp1, by omega, by omega, h2p, hblk⟩
    · exact ⟨hp1, h1, by omega, h2p, hblk⟩

/-! ### Appendix A virtual-array Z-scan lemma -/

/-- Concatenate two virtual index arrays with a fresh separator `none` (`A # B`). -/
private def mkVirtualConcat {n : ℕ} (a b : Array (Fin n)) : Array (Option (Fin n)) :=
  a.map some ++ #[none] ++ b.map some

private theorem size_mkVirtualConcat {n : ℕ} (a b : Array (Fin n)) :
    (mkVirtualConcat a b).size = a.size + 1 + b.size := by
  simp [mkVirtualConcat]

private theorem toList_mkVirtualConcat {n : ℕ} (a b : Array (Fin n)) :
    (mkVirtualConcat a b).toList = a.toList.map some ++ [none] ++ b.toList.map some := by
  simp [mkVirtualConcat]

/-- The Z-value of `A # B` at position `|A| + 1 + t` equals `List.lcpLen A (B.drop t)`. -/
private theorem lcpLen_mkVirtualConcat {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    (a b : Array (Fin n)) (t : ℕ) :
    List.lcpLen ((mkVirtualConcat a b).toList.map (Option.map w))
        (((mkVirtualConcat a b).toList.map (Option.map w)).drop (a.size + 1 + t)) =
      List.lcpLen (a.toList.map w) ((b.toList.map w).drop t) := by
  set A := a.toList.map w
  set B := b.toList.map w
  have hAlen : A.length = a.size := by simp [A]
  have hBlen : B.length = b.size := by simp [B]
  have hfull : (mkVirtualConcat a b).toList.map (Option.map w) =
      A.map some ++ (none :: B.map some) := by
    rw [toList_mkVirtualConcat]
    simp [A, B, List.map_append, List.map_map, Function.comp_def]
  have hdrop : (A.map some ++ (none :: B.map some)).drop (a.size + 1 + t) =
      (B.drop t).map some := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [List.length_map, hAlen]; omega),
      List.nil_append, List.length_map, hAlen, show a.size + 1 + t - a.size = t + 1 by omega,
      List.drop_succ_cons, List.map_drop]
  rw [hfull, hdrop]
  clear_value A B
  apply le_antisymm
  · set k := List.lcpLen (A.map some ++ (none :: B.map some)) ((B.drop t).map some)
    have hk := List.le_lcpLen_iff.mp (le_refl k)
    have hk_le_B : k ≤ (B.drop t).length := by simpa [List.length_map] using hk.2.1
    have hk_le_A : k ≤ A.length := by
      by_contra hgt
      have hlt : A.length < k := Nat.lt_of_not_le hgt
      have hget : ((A.map some ++ (none :: B.map some)).take k)[A.length]'(by
            rw [List.length_take, List.length_append, List.length_cons, List.length_map]; omega) =
          (((B.drop t).map some).take k)[A.length]'(by
            rw [List.length_take, List.length_map]; omega) := by
        simp only [hk.2.2]
      simp only [List.getElem_take] at hget
      have hl : (A.map some ++ (none :: B.map some))[A.length]'(by
            rw [List.length_append, List.length_cons, List.length_map]; omega) = none := by
        rw [List.getElem_append_right (by rw [List.length_map])]
        simp
      have hr : ((B.drop t).map some)[A.length]'(by rw [List.length_map]; omega) =
          some ((B.drop t)[A.length]'(by omega)) := by
        rw [List.getElem_map]
      rw [hl, hr] at hget
      cases hget
    rw [List.le_lcpLen_iff]
    refine ⟨hk_le_A, hk_le_B, ?_⟩
    refine List.ext_getElem (by rw [List.length_take, List.length_take]; omega) fun r hr1 _ => ?_
    rw [List.length_take] at hr1
    have hget : ((A.map some ++ (none :: B.map some)).take k)[r]'(by
          rw [List.length_take, List.length_append, List.length_cons, List.length_map]; omega) =
        (((B.drop t).map some).take k)[r]'(by
          rw [List.length_take, List.length_map]; omega) := by
      simp only [hk.2.2]
    simp only [List.getElem_take] at hget ⊢
    rw [List.getElem_append_left (by rw [List.length_map]; omega),
      List.getElem_map, List.getElem_map] at hget
    exact Option.some.inj hget
  · set k := List.lcpLen A (B.drop t)
    have hk := List.le_lcpLen_iff.mp (le_refl k)
    rw [List.le_lcpLen_iff]
    refine ⟨by rw [List.length_append, List.length_cons, List.length_map]; omega,
      by rw [List.length_map]; exact hk.2.1, ?_⟩
    rw [List.take_append_of_le_length (by rw [List.length_map]; exact hk.1),
      ← List.map_take, ← List.map_take]
    exact congrArg (List.map some) hk.2.2

/-! ### Appendix A candidate-generation algorithm (`mlCrossingCandidatesM`) -/

/-- The 4 virtual index arrays `U, V, Ū, V̄` for recursion interval `[b, e]`. -/
private structure HalfArrays (n : ℕ) where
  arrU : Array (Fin n)
  arrV : Array (Fin n)
  arrURev : Array (Fin n)
  arrVRev : Array (Fin n)

/-- Build the 4 virtual index arrays `U, V, Ū, V̄` for recursion interval `[b, e]`
(`1 ≤ b < e ≤ n`). -/
private def mkHalfArrays (n b e : ℕ) (hb : 1 ≤ b) (hbe : b < e) (hen : e ≤ n) : HalfArrays n :=
  let m := (b + e) / 2
  let u := m + 1 - b
  let v := e - m
  { arrU := Array.ofFn fun r : Fin u => ⟨b - 1 + r.1, by omega⟩
    arrV := Array.ofFn fun r : Fin v => ⟨m + r.1, by omega⟩
    arrURev := Array.ofFn fun r : Fin u => ⟨m - 1 - r.1, by omega⟩
    arrVRev := Array.ofFn fun r : Fin v => ⟨e - 1 - r.1, by omega⟩ }

/-- Pure integer reconstruction of `Cand_p([b, e])` from the 4 prefix-scan lengths `α, β, γ, δ`. -/
private def candForPeriodVals (b e p α β γ δ : ℕ) : List Run :=
  let m := (b + e) / 2
  let c1? : Option Run :=
    if 0 < α then
      let lext := γ
      let rext := if α < p then α - 1 else p + β - 1
      let a := m + 1 - p - lext
      let c := m + 1 - p + rext
      if p ≤ c + 1 - a then some ⟨a, c + p, p⟩ else none
    else none
  let c2? : Option Run :=
    if 0 < δ then
      let rext := β
      let lext := if δ < p then δ - 1 else p + γ - 1
      let a := m - lext
      let c := m + rext
      if p ≤ c + 1 - a then some ⟨a, c + p, p⟩ else none
    else none
  match c1?, c2? with
  | none, none => []
  | some r1, none => [r1]
  | none, some r2 => [r2]
  | some r1, some r2 => if r1 = r2 then [r1] else [r1, r2]

/-- Pure constant-time candidate reconstruction for period `p` (`1 ≤ p ≤ v`) from the 4 Appendix A
prefix-scan arrays (`main.tex:1223-1280`). -/
private def candForPeriod (b e p : ℕ) (zVU zVV zUU zUV : Array ℕ) : List Run :=
  let m := (b + e) / 2
  let u := m + 1 - b
  let v := e - m
  let α := zVU.getD (v + 1 + (u - p)) 0
  let β := if p < v then zVV.getD (v + 1 + p) 0 else 0
  let γ := if p < u then zUU.getD (u + 1 + p) 0 else 0
  let δ := zUV.getD (u + 1 + (v - p)) 0
  candForPeriodVals b e p α β γ δ

/-- Assemble the array `[Cand_0, Cand_1, ..., Cand_P]` (`Cand_0 = []`) in `P + 1` steps. -/
private def buildCandArray (b e : ℕ) (zVU zVV zUU zUV : Array ℕ) : Array (List Run) :=
  let P := (e + 1 - b) / 2
  Array.ofFn fun idx : Fin (P + 1) =>
    if idx.1 = 0 then [] else candForPeriod b e idx.1 zVU zVV zUU zUV

/-- **Appendix A Main--Lorentz crossing computation** (`lem:ml-crossing-representation`,
`main.tex:738-791, 1195-1281`): computes `[Cand_0, Cand_1, ..., Cand_P]` (`P = ⌊|I|/2⌋`) for
recursion interval `I = [b, e]` (`1 ≤ b < e ≤ n`) in `O(|I|)` RAM steps using equality comparisons
only. -/
def mlCrossingCandidatesM (n b e : ℕ) (hb : 1 ≤ b) (hbe : b < e) (hen : e ≤ n) :
    FreeM (EqStepOp n) (Array (List Run)) :=
  let ha := mkHalfArrays n b e hb hbe hen
  ticksStep (e + 1 - b) >>= fun _ =>
    zScanEqM (mkVirtualConcat ha.arrV ha.arrU) >>= fun zVU =>
    zScanEqM (mkVirtualConcat ha.arrV ha.arrV) >>= fun zVV =>
    zScanEqM (mkVirtualConcat ha.arrURev ha.arrURev) >>= fun zUU =>
    zScanEqM (mkVirtualConcat ha.arrURev ha.arrVRev) >>= fun zUV =>
    ticksStep ((e + 1 - b) / 2 + 1) >>= fun _ =>
      pure (buildCandArray b e zVU zVV zUU zUV)

/-! ### Correctness and linear-time proof of Lemma `lem:ml-crossing-representation` -/

private theorem lcpLen_spec_iff {α : Type*} [DecidableEq α] (xs ys : List α) (k : ℕ) :
    List.lcpLen xs ys = k ↔
      k ≤ xs.length ∧ k ≤ ys.length ∧
      (∀ (r : ℕ) (h1 : r < xs.length) (h2 : r < ys.length), r < k → xs[r]'h1 = ys[r]'h2) ∧
      (∀ (h1 : k < xs.length) (h2 : k < ys.length), xs[k]'h1 ≠ ys[k]'h2) := by
  constructor
  · rintro rfl
    have hk := List.le_lcpLen_iff.mp (le_refl (List.lcpLen xs ys))
    refine ⟨hk.1, hk.2.1, fun r h1 h2 hr => ?_, fun h1 h2 heq => ?_⟩
    · have hget : (xs.take (List.lcpLen xs ys))[r]'(by rw [List.length_take]; omega) =
          (ys.take (List.lcpLen xs ys))[r]'(by rw [List.length_take]; omega) := by
        simp only [hk.2.2]
      simpa only [List.getElem_take] using hget
    · have hle : List.lcpLen xs ys + 1 ≤ List.lcpLen xs ys := by
        rw [List.le_lcpLen_iff]
        refine ⟨by omega, by omega, ?_⟩
        rw [List.take_add_one, List.take_add_one, hk.2.2,
          List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, heq]
      omega
  · rintro ⟨h1, h2, hmatch, hstop⟩
    apply le_antisymm
    · by_contra hgt
      have hlt : k < List.lcpLen xs ys := Nat.lt_of_not_le hgt
      have hk := List.le_lcpLen_iff.mp (le_refl (List.lcpLen xs ys))
      have hget : (xs.take (List.lcpLen xs ys))[k]'(by rw [List.length_take]; omega) =
          (ys.take (List.lcpLen xs ys))[k]'(by rw [List.length_take]; omega) := by
        simp only [hk.2.2]
      simp only [List.getElem_take] at hget
      exact hstop (by omega) (by omega) hget
    · rw [List.le_lcpLen_iff]
      refine ⟨h1, h2, List.ext_getElem (by rw [List.length_take, List.length_take]; omega)
        fun r hr1 _ => ?_⟩
      rw [List.length_take] at hr1
      simp only [List.getElem_take]
      exact hmatch r (by omega) (by omega) (by omega)

private theorem candForPeriodVals_correct {αT : Type*} (W : List αT)
    {b e p α β γ δ : ℕ} (hb : 1 ≤ b) (hbe : b < e) (he : e ≤ W.length)
    (hp1 : 1 ≤ p) (hpP : p ≤ (e + 1 - b) / 2)
    (hα_spec : α ≤ p ∧ (∀ r < α, IsPGood W b e p ((b + e) / 2 + 1 - p + r)) ∧
      (α < p → ¬ IsPGood W b e p ((b + e) / 2 + 1 - p + α)))
    (hβ_spec : β ≤ e - (b + e) / 2 - p ∧
      (∀ s < β, IsPGood W b e p ((b + e) / 2 + 1 + s)) ∧
      (β < e - (b + e) / 2 - p → ¬ IsPGood W b e p ((b + e) / 2 + 1 + β)))
    (hγ_spec : γ ≤ (b + e) / 2 + 1 - b - p ∧
      (∀ s < γ, IsPGood W b e p ((b + e) / 2 - p - s)) ∧
      (γ < (b + e) / 2 + 1 - b - p → ¬ IsPGood W b e p ((b + e) / 2 - p - γ)))
    (hδ_spec : δ ≤ p ∧ (∀ r < δ, IsPGood W b e p ((b + e) / 2 - r)) ∧
      (δ < p → ¬ IsPGood W b e p ((b + e) / 2 - δ))) :
    let L := candForPeriodVals b e p α β γ δ
    L.Nodup ∧ L.length ≤ 2 ∧ ∀ r : Run, r ∈ L ↔ r.p = p ∧ IsLocalMaxCrossing W b e r := by
  set m := (b + e) / 2
  set u := m + 1 - b
  set v := e - m
  have hpv : p ≤ v := by omega
  have hpu : p ≤ u := by omega
  set rext1 := if α < p then α - 1 else p + β - 1
  set a1 := m + 1 - p - γ
  set c1 := m + 1 - p + rext1
  set lext2 := if δ < p then δ - 1 else p + γ - 1
  set a2 := m - lext2
  set c2 := m + β
  set c1? : Option Run :=
    if 0 < α then if p ≤ c1 + 1 - a1 then some ⟨a1, c1 + p, p⟩ else none else none
  set c2? : Option Run :=
    if 0 < δ then if p ≤ c2 + 1 - a2 then some ⟨a2, c2 + p, p⟩ else none else none
  have hdef : candForPeriodVals b e p α β γ δ =
      match c1?, c2? with
      | none, none => ([] : List Run)
      | some r1, none => [r1]
      | none, some r2 => [r2]
      | some r1, some r2 => if r1 = r2 then [r1] else [r1, r2] := rfl
  dsimp only
  rw [hdef]
  have hrext1_le : rext1 ≤ p + β - 1 := by dsimp only [rext1]; split_ifs <;> omega
  have hlext2_le : lext2 ≤ p + γ - 1 := by dsimp only [lext2]; split_ifs <;> omega
  have hblk1 : 0 < α → IsMaxPGoodBlock W b e p a1 c1 ∧ a1 ≤ m + 1 - p ∧ m + 1 - p ≤ c1 := by
    intro hαpos
    refine ⟨⟨by omega, by omega, by omega, ?_, ?_, ?_⟩, by omega, by omega⟩
    · intro t ht1 ht2
      by_cases htm : t < m + 1 - p
      · have hs : m - p - t < γ := by omega
        have := hγ_spec.2.1 (m - p - t) hs
        convert this using 1; omega
      · by_cases hlt_p : α < p
        · have hre : rext1 = α - 1 := by dsimp only [rext1]; simp [hlt_p]
          have hr : t - (m + 1 - p) < α := by omega
          have := hα_spec.2.1 (t - (m + 1 - p)) hr
          convert this using 1; omega
        · have hre : rext1 = p + β - 1 := by dsimp only [rext1]; simp [hlt_p]
          by_cases htm2 : t ≤ m
          · have hr : t - (m + 1 - p) < α := by omega
            have := hα_spec.2.1 (t - (m + 1 - p)) hr
            convert this using 1; omega
          · have hs : t - (m + 1) < β := by omega
            have := hβ_spec.2.1 (t - (m + 1)) hs
            convert this using 1; omega
    · by_cases hγmax : γ = u - p
      · left; omega
      · right
        have := hγ_spec.2.2 (by omega)
        convert this using 2; omega
    · by_cases hlt_p : α < p
      · right
        have hre : rext1 = α - 1 := by dsimp only [rext1]; simp [hlt_p]
        have := hα_spec.2.2 hlt_p
        convert this using 2; omega
      · have hre : rext1 = p + β - 1 := by dsimp only [rext1]; simp [hlt_p]
        by_cases hβmax : β = v - p
        · left; omega
        · right
          have := hβ_spec.2.2 (by omega)
          convert this using 2; omega
  have hblk2 : 0 < δ → IsMaxPGoodBlock W b e p a2 c2 ∧ a2 ≤ m ∧ m ≤ c2 := by
    intro hδpos
    refine ⟨⟨by omega, by omega, by omega, ?_, ?_, ?_⟩, by omega, by omega⟩
    · intro t ht1 ht2
      by_cases htm : m < t
      · have hs : t - (m + 1) < β := by omega
        have := hβ_spec.2.1 (t - (m + 1)) hs
        convert this using 1; omega
      · by_cases hlt_p : δ < p
        · have hle : lext2 = δ - 1 := by dsimp only [lext2]; simp [hlt_p]
          have hr : m - t < δ := by omega
          have := hδ_spec.2.1 (m - t) hr
          convert this using 1; omega
        · have hle : lext2 = p + γ - 1 := by dsimp only [lext2]; simp [hlt_p]
          by_cases htm2 : m + 1 - p ≤ t
          · have hr : m - t < δ := by omega
            have := hδ_spec.2.1 (m - t) hr
            convert this using 1; omega
          · have hs : m - p - t < γ := by omega
            have := hγ_spec.2.1 (m - p - t) hs
            convert this using 1; omega
    · by_cases hlt_p : δ < p
      · right
        have hle : lext2 = δ - 1 := by dsimp only [lext2]; simp [hlt_p]
        have := hδ_spec.2.2 hlt_p
        convert this using 2; omega
      · have hle : lext2 = p + γ - 1 := by dsimp only [lext2]; simp [hlt_p]
        by_cases hγmax : γ = u - p
        · left; omega
        · right
          have := hγ_spec.2.2 (by omega)
          convert this using 2; omega
    · by_cases hβmax : β = v - p
      · left; omega
      · right
        have := hβ_spec.2.2 (by omega)
        convert this using 2; omega
  have hnodup_len :
      (match c1?, c2? with
        | none, none => ([] : List Run)
        | some r1, none => [r1]
        | none, some r2 => [r2]
        | some r1, some r2 => if r1 = r2 then [r1] else [r1, r2]).Nodup ∧
      (match c1?, c2? with
        | none, none => ([] : List Run)
        | some r1, none => [r1]
        | none, some r2 => [r2]
        | some r1, some r2 => if r1 = r2 then [r1] else [r1, r2]).length ≤ 2 := by
    cases c1? <;> cases c2? <;> simp only [List.nodup_nil, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, and_self, List.length_nil, List.length_cons, Nat.zero_le,
      Nat.reduceLeDiff]
    split_ifs with h
    · simp
    · simp [h]
  refine ⟨hnodup_len.1, hnodup_len.2, fun r => ?_⟩
  have hmem_match : r ∈ (match c1?, c2? with
        | none, none => ([] : List Run)
        | some r1, none => [r1]
        | none, some r2 => [r2]
        | some r1, some r2 => if r1 = r2 then [r1] else [r1, r2]) ↔
      c1? = some r ∨ c2? = some r := by
    cases c1? <;> cases c2? <;> simp only [List.not_mem_nil, List.mem_cons, or_false, false_or,
      Option.some.injEq, reduceCtorEq, eq_comm]
    split_ifs with h
    · subst h; simp
    · simp
  rw [hmem_match, isLocalMaxCrossing_iff_exists_anchor_block hb he]
  have hc1_iff : c1? = some r ↔
      r.p = p ∧ 2 * p ≤ r.j + 1 - r.i ∧ IsMaxPGoodBlock W b e p r.i (r.j - p) ∧
      r.i ≤ m + 1 - p ∧ m + 1 - p ≤ r.j - p := by
    constructor
    · intro hc
      dsimp only [c1?] at hc
      split_ifs at hc with hαpos hlen
      injection hc with hreq
      subst hreq
      obtain ⟨hb1, ha1, hc1m⟩ := hblk1 hαpos
      exact ⟨rfl, by dsimp only []; omega, by simpa only [Nat.add_sub_cancel] using hb1, ha1,
        by simpa only [Nat.add_sub_cancel] using hc1m⟩
    · rintro ⟨hrp, h2p, hblk, ha, hc⟩
      have hgood_anch : IsPGood W b e p (m + 1 - p) := hblk.2.2.2.1 _ ha hc
      have hαpos : 0 < α := by
        by_contra h0
        have hα0 : α = 0 := by omega
        exact hα_spec.2.2 (by omega) (by simpa [hα0] using hgood_anch)
      obtain ⟨hb1, ha1, hc1m⟩ := hblk1 hαpos
      obtain ⟨heq_a, heq_c⟩ := isMaxPGoodBlock_unique hb1 hblk ⟨ha1, hc1m⟩ ⟨ha, hc⟩
      have hj_eq : c1 + p = r.j := by rw [heq_c]; have := hblk.2.1; omega
      have hlen : p ≤ c1 + 1 - a1 := by rw [heq_a, heq_c]; omega
      dsimp only [c1?]
      simp only [hαpos, hlen, ↓reduceIte, Option.some.injEq]
      cases r; simp only [Run.mk.injEq] at *; exact ⟨heq_a, hj_eq, hrp.symm⟩
  have hc2_iff : c2? = some r ↔
      r.p = p ∧ 2 * p ≤ r.j + 1 - r.i ∧ IsMaxPGoodBlock W b e p r.i (r.j - p) ∧
      r.i ≤ m ∧ m ≤ r.j - p := by
    constructor
    · intro hc
      dsimp only [c2?] at hc
      split_ifs at hc with hδpos hlen
      injection hc with hreq
      subst hreq
      obtain ⟨hb2, ha2, hc2m⟩ := hblk2 hδpos
      exact ⟨rfl, by dsimp only []; omega, by simpa only [Nat.add_sub_cancel] using hb2, ha2,
        by simpa only [Nat.add_sub_cancel] using hc2m⟩
    · rintro ⟨hrp, h2p, hblk, ha, hc⟩
      have hgood_anch : IsPGood W b e p m := hblk.2.2.2.1 _ ha hc
      have hδpos : 0 < δ := by
        by_contra h0
        have hδ0 : δ = 0 := by omega
        exact hδ_spec.2.2 (by omega) (by simpa [hδ0] using hgood_anch)
      obtain ⟨hb2, ha2, hc2m⟩ := hblk2 hδpos
      obtain ⟨heq_a, heq_c⟩ := isMaxPGoodBlock_unique hb2 hblk ⟨ha2, hc2m⟩ ⟨ha, hc⟩
      have hj_eq : c2 + p = r.j := by rw [heq_c]; have := hblk.2.1; omega
      have hlen : p ≤ c2 + 1 - a2 := by rw [heq_a, heq_c]; omega
      dsimp only [c2?]
      simp only [hδpos, hlen, ↓reduceIte, Option.some.injEq]
      cases r; simp only [Run.mk.injEq] at *; exact ⟨heq_a, hj_eq, hrp.symm⟩
  rw [hc1_iff, hc2_iff]
  constructor
  · rintro (⟨hrp, h2p, hblk, ha, hc⟩ | ⟨hrp, h2p, hblk, ha, hc⟩)
    · exact ⟨hrp, by omega, by rw [hrp]; exact h2p, by rw [hrp]; exact hblk,
        Or.inl ⟨by rw [hrp]; exact ha, by rw [hrp]; exact hc⟩⟩
    · exact ⟨hrp, by omega, by rw [hrp]; exact h2p, by rw [hrp]; exact hblk,
        Or.inr ⟨ha, by rw [hrp]; exact hc⟩⟩
  · rintro ⟨hrp, _, h2p, hblk, (⟨ha, hc⟩ | ⟨ha, hc⟩)⟩
    · exact Or.inl ⟨hrp, by rw [← hrp]; exact h2p, by rw [← hrp]; exact hblk,
        by rw [← hrp]; exact ha, by rw [← hrp]; exact hc⟩
    · exact Or.inr ⟨hrp, by rw [← hrp]; exact h2p, by rw [← hrp]; exact hblk,
        ha, by rw [← hrp]; exact hc⟩

private theorem alpha_spec {n : ℕ} {αT : Type*} [DecidableEq αT] (w : Fin n → αT)
    {b e p : ℕ} (hb : 1 ≤ b) (hbe : b < e) (hen : e ≤ n)
    (hp1 : 1 ≤ p) (hpP : p ≤ (e + 1 - b) / 2) :
    let ha := mkHalfArrays n b e hb hbe hen
    let zVU := (zScanEqM (mkVirtualConcat ha.arrV ha.arrU)).eval (eqStepOracle w)
    let α := zVU.getD (e - (b + e) / 2 + 1 + ((b + e) / 2 + 1 - b - p)) 0
    α ≤ p ∧ (∀ r < α, IsPGood (List.ofFn w) b e p ((b + e) / 2 + 1 - p + r)) ∧
      (α < p → ¬ IsPGood (List.ofFn w) b e p ((b + e) / 2 + 1 - p + α)) := by
  dsimp only
  set m := (b + e) / 2
  set u := m + 1 - b
  set v := e - m
  set ha := mkHalfArrays n b e hb hbe hen
  set arrU := ha.arrU
  set arrV := ha.arrV
  set zVU := (zScanEqM (mkVirtualConcat arrV arrU)).eval (eqStepOracle w)
  have hszU : arrU.size = u := Array.size_ofFn
  have hszV : arrV.size = v := Array.size_ofFn
  have hgetU : ∀ (r : ℕ) (hr : r < u), (arrU.toList.map w)[r]'(by simp [hszU, hr]) =
      w ⟨b - 1 + r, by omega⟩ := fun r hr => by simp [arrU, ha, mkHalfArrays]
  have hgetV : ∀ (r : ℕ) (hr : r < v), (arrV.toList.map w)[r]'(by simp [hszV, hr]) =
      w ⟨m + r, by omega⟩ := fun r hr => by simp [arrV, ha, mkHalfArrays, m]
  have hidx : v + 1 + (u - p) < zVU.size := by
    rw [size_zScanEqM_eval, size_mkVirtualConcat, hszV, hszU]; omega
  have hα_lcp : zVU.getD (v + 1 + (u - p)) 0 =
      List.lcpLen (arrV.toList.map w) ((arrU.toList.map w).drop (u - p)) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some,
      getElem_zScanEqM_eval]
    have h2 : v + 1 + (u - p) = arrV.size + 1 + (u - p) := by rw [hszV]
    rw [h2, lcpLen_mkVirtualConcat w arrV arrU]
  generalize zVU.getD (v + 1 + (u - p)) 0 = α at hα_lcp ⊢
  obtain ⟨h1, h2, hmatch, hstop⟩ := (lcpLen_spec_iff _ _ α).mp hα_lcp.symm
  simp only [List.length_drop, List.length_map, Array.length_toList, hszU, hszV] at h1 h2
  have hWlen : (List.ofFn w).length = n := List.length_ofFn
  refine ⟨by omega, fun r hr => ?_, fun hlt => ?_⟩
  · rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega),
      List.getElem_ofFn, List.getElem_ofFn]
    have hm := hmatch r (by simp [hszV]; omega) (by simp [hszU]; omega) hr
    rw [List.getElem_drop, hgetV r (by omega), hgetU (u - p + r) (by omega)] at hm
    symm
    exact (congrArg w (Fin.ext (by dsimp only []; omega))).trans
      (hm.trans (congrArg w (Fin.ext (by dsimp only []; omega))))
  · rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega),
      List.getElem_ofFn, List.getElem_ofFn]
    intro heq
    apply hstop (by simp [hszV]; omega) (by simp [hszU]; omega)
    rw [List.getElem_drop, hgetV α (by omega), hgetU (u - p + α) (by omega)]
    exact (congrArg w (Fin.ext (by dsimp only []; omega))).trans
      (heq.symm.trans (congrArg w (Fin.ext (by dsimp only []; omega))))

private theorem beta_spec {n : ℕ} {αT : Type*} [DecidableEq αT] (w : Fin n → αT)
    {b e p : ℕ} (hb : 1 ≤ b) (hbe : b < e) (hen : e ≤ n) (hp1 : 1 ≤ p) :
    let ha := mkHalfArrays n b e hb hbe hen
    let zVV := (zScanEqM (mkVirtualConcat ha.arrV ha.arrV)).eval (eqStepOracle w)
    let β := if p < e - (b + e) / 2 then zVV.getD (e - (b + e) / 2 + 1 + p) 0 else 0
    β ≤ e - (b + e) / 2 - p ∧
      (∀ s < β, IsPGood (List.ofFn w) b e p ((b + e) / 2 + 1 + s)) ∧
      (β < e - (b + e) / 2 - p → ¬ IsPGood (List.ofFn w) b e p ((b + e) / 2 + 1 + β)) := by
  dsimp only
  set m := (b + e) / 2
  set v := e - m
  by_cases hpv' : p < v
  · simp only [hpv', ↓reduceIte]
    set ha := mkHalfArrays n b e hb hbe hen
    set arrV := ha.arrV
    set zVV := (zScanEqM (mkVirtualConcat arrV arrV)).eval (eqStepOracle w)
    have hszV : arrV.size = v := Array.size_ofFn
    have hgetV : ∀ (r : ℕ) (hr : r < v), (arrV.toList.map w)[r]'(by simp [hszV, hr]) =
        w ⟨m + r, by omega⟩ := fun r hr => by simp [arrV, ha, mkHalfArrays, m]
    have hidx : v + 1 + p < zVV.size := by
      rw [size_zScanEqM_eval, size_mkVirtualConcat, hszV]; omega
    have hβ_lcp : zVV.getD (v + 1 + p) 0 =
        List.lcpLen (arrV.toList.map w) ((arrV.toList.map w).drop p) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some,
        getElem_zScanEqM_eval]
      have h2 : v + 1 + p = arrV.size + 1 + p := by rw [hszV]
      rw [h2, lcpLen_mkVirtualConcat w arrV arrV]
    generalize zVV.getD (v + 1 + p) 0 = β at hβ_lcp ⊢
    obtain ⟨h1, h2, hmatch, hstop⟩ := (lcpLen_spec_iff _ _ β).mp hβ_lcp.symm
    simp only [List.length_drop, List.length_map, Array.length_toList, hszV] at h1 h2
    have hWlen : (List.ofFn w).length = n := List.length_ofFn
    refine ⟨h2, fun s hs => ?_, fun hlt => ?_⟩
    · rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega),
        List.getElem_ofFn, List.getElem_ofFn]
      have hm := hmatch s (by simp [hszV]; omega) (by simp [hszV]; omega) hs
      rw [List.getElem_drop, hgetV s (by omega), hgetV (p + s) (by omega)] at hm
      exact (congrArg w (Fin.ext (by dsimp only []; omega))).trans
        (hm.trans (congrArg w (Fin.ext (by dsimp only []; omega))))
    · rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega),
        List.getElem_ofFn, List.getElem_ofFn]
      intro heq
      apply hstop (by simp [hszV]; omega) (by simp [hszV]; omega)
      rw [List.getElem_drop, hgetV β (by omega), hgetV (p + β) (by omega)]
      exact (congrArg w (Fin.ext (by dsimp only []; omega))).trans
        (heq.trans (congrArg w (Fin.ext (by dsimp only []; omega))))
  · simp only [hpv', ↓reduceIte]
    exact ⟨Nat.zero_le _, fun _ h => by omega, fun h => by omega⟩

private theorem gamma_spec {n : ℕ} {αT : Type*} [DecidableEq αT] (w : Fin n → αT)
    {b e p : ℕ} (hb : 1 ≤ b) (hbe : b < e) (hen : e ≤ n) (hp1 : 1 ≤ p) :
    let ha := mkHalfArrays n b e hb hbe hen
    let zUU := (zScanEqM (mkVirtualConcat ha.arrURev ha.arrURev)).eval (eqStepOracle w)
    let γ := if p < (b + e) / 2 + 1 - b then zUU.getD ((b + e) / 2 + 1 - b + 1 + p) 0 else 0
    γ ≤ (b + e) / 2 + 1 - b - p ∧
      (∀ s < γ, IsPGood (List.ofFn w) b e p ((b + e) / 2 - p - s)) ∧
      (γ < (b + e) / 2 + 1 - b - p → ¬ IsPGood (List.ofFn w) b e p ((b + e) / 2 - p - γ)) := by
  dsimp only
  set m := (b + e) / 2
  set u := m + 1 - b
  by_cases hpu' : p < u
  · simp only [hpu', ↓reduceIte]
    set ha := mkHalfArrays n b e hb hbe hen
    set arrURev := ha.arrURev
    set zUU := (zScanEqM (mkVirtualConcat arrURev arrURev)).eval (eqStepOracle w)
    have hszUR : arrURev.size = u := Array.size_ofFn
    have hgetUR : ∀ (r : ℕ) (hr : r < u), (arrURev.toList.map w)[r]'(by simp [hszUR, hr]) =
        w ⟨m - 1 - r, by omega⟩ := fun r hr => by simp [arrURev, ha, mkHalfArrays, m]
    have hidx : u + 1 + p < zUU.size := by
      rw [size_zScanEqM_eval, size_mkVirtualConcat, hszUR]; omega
    have hγ_lcp : zUU.getD (u + 1 + p) 0 =
        List.lcpLen (arrURev.toList.map w) ((arrURev.toList.map w).drop p) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some,
        getElem_zScanEqM_eval]
      have h2 : u + 1 + p = arrURev.size + 1 + p := by rw [hszUR]
      rw [h2, lcpLen_mkVirtualConcat w arrURev arrURev]
    generalize zUU.getD (u + 1 + p) 0 = γ at hγ_lcp ⊢
    obtain ⟨h1, h2, hmatch, hstop⟩ := (lcpLen_spec_iff _ _ γ).mp hγ_lcp.symm
    simp only [List.length_drop, List.length_map, Array.length_toList, hszUR] at h1 h2
    have hWlen : (List.ofFn w).length = n := List.length_ofFn
    refine ⟨h2, fun s hs => ?_, fun hlt => ?_⟩
    · rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega),
        List.getElem_ofFn, List.getElem_ofFn]
      have hm := hmatch s (by simp [hszUR]; omega) (by simp [hszUR]; omega) hs
      rw [List.getElem_drop, hgetUR s (by omega), hgetUR (p + s) (by omega)] at hm
      exact (congrArg w (Fin.ext (by dsimp only []; omega))).trans
        (hm.symm.trans (congrArg w (Fin.ext (by dsimp only []; omega))))
    · rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega),
        List.getElem_ofFn, List.getElem_ofFn]
      intro heq
      apply hstop (by simp [hszUR]; omega) (by simp [hszUR]; omega)
      rw [List.getElem_drop, hgetUR γ (by omega), hgetUR (p + γ) (by omega)]
      exact (congrArg w (Fin.ext (by dsimp only []; omega))).trans
        (heq.symm.trans (congrArg w (Fin.ext (by dsimp only []; omega))))
  · simp only [hpu', ↓reduceIte]
    exact ⟨Nat.zero_le _, fun _ h => by omega, fun h => by omega⟩

private theorem delta_spec {n : ℕ} {αT : Type*} [DecidableEq αT] (w : Fin n → αT)
    {b e p : ℕ} (hb : 1 ≤ b) (hbe : b < e) (hen : e ≤ n)
    (hp1 : 1 ≤ p) (hpP : p ≤ (e + 1 - b) / 2) :
    let ha := mkHalfArrays n b e hb hbe hen
    let zUV := (zScanEqM (mkVirtualConcat ha.arrURev ha.arrVRev)).eval (eqStepOracle w)
    let δ := zUV.getD ((b + e) / 2 + 1 - b + 1 + (e - (b + e) / 2 - p)) 0
    δ ≤ p ∧ (∀ r < δ, IsPGood (List.ofFn w) b e p ((b + e) / 2 - r)) ∧
      (δ < p → ¬ IsPGood (List.ofFn w) b e p ((b + e) / 2 - δ)) := by
  dsimp only
  set m := (b + e) / 2
  set u := m + 1 - b
  set v := e - m
  set ha := mkHalfArrays n b e hb hbe hen
  set arrURev := ha.arrURev
  set arrVRev := ha.arrVRev
  set zUV := (zScanEqM (mkVirtualConcat arrURev arrVRev)).eval (eqStepOracle w)
  have hszUR : arrURev.size = u := Array.size_ofFn
  have hszVR : arrVRev.size = v := Array.size_ofFn
  have hgetUR : ∀ (r : ℕ) (hr : r < u), (arrURev.toList.map w)[r]'(by simp [hszUR, hr]) =
      w ⟨m - 1 - r, by omega⟩ := fun r hr => by simp [arrURev, ha, mkHalfArrays, m]
  have hgetVR : ∀ (r : ℕ) (hr : r < v), (arrVRev.toList.map w)[r]'(by simp [hszVR, hr]) =
      w ⟨e - 1 - r, by omega⟩ := fun r hr => by simp [arrVRev, ha, mkHalfArrays]
  have hidx : u + 1 + (v - p) < zUV.size := by
    rw [size_zScanEqM_eval, size_mkVirtualConcat, hszUR, hszVR]; omega
  have hδ_lcp : zUV.getD (u + 1 + (v - p)) 0 =
      List.lcpLen (arrURev.toList.map w) ((arrVRev.toList.map w).drop (v - p)) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some,
      getElem_zScanEqM_eval]
    have h2 : u + 1 + (v - p) = arrURev.size + 1 + (v - p) := by rw [hszUR]
    rw [h2, lcpLen_mkVirtualConcat w arrURev arrVRev]
  generalize zUV.getD (u + 1 + (v - p)) 0 = δ at hδ_lcp ⊢
  obtain ⟨h1, h2, hmatch, hstop⟩ := (lcpLen_spec_iff _ _ δ).mp hδ_lcp.symm
  simp only [List.length_drop, List.length_map, Array.length_toList, hszUR, hszVR] at h1 h2
  have hWlen : (List.ofFn w).length = n := List.length_ofFn
  refine ⟨by omega, fun r hr => ?_, fun hlt => ?_⟩
  · rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega),
      List.getElem_ofFn, List.getElem_ofFn]
    have hm := hmatch r (by simp [hszUR]; omega) (by simp [hszVR]; omega) hr
    rw [List.getElem_drop, hgetUR r (by omega), hgetVR (v - p + r) (by omega)] at hm
    exact (congrArg w (Fin.ext (by dsimp only []; omega))).trans
      (hm.trans (congrArg w (Fin.ext (by dsimp only []; omega))))
  · rw [isPGood_iff_of_bounds hb (by omega) (by omega) (by omega),
      List.getElem_ofFn, List.getElem_ofFn]
    intro heq
    apply hstop (by simp [hszUR]; omega) (by simp [hszVR]; omega)
    rw [List.getElem_drop, hgetUR δ (by omega), hgetVR (v - p + δ) (by omega)]
    exact (congrArg w (Fin.ext (by dsimp only []; omega))).trans
      (heq.trans (congrArg w (Fin.ext (by dsimp only []; omega))))

private theorem candForPeriod_correct {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    {b e p : ℕ} (hb : 1 ≤ b) (hbe : b < e) (hen : e ≤ n)
    (hp1 : 1 ≤ p) (hpP : p ≤ (e + 1 - b) / 2) :
    let ha := mkHalfArrays n b e hb hbe hen
    let zVU := (zScanEqM (mkVirtualConcat ha.arrV ha.arrU)).eval (eqStepOracle w)
    let zVV := (zScanEqM (mkVirtualConcat ha.arrV ha.arrV)).eval (eqStepOracle w)
    let zUU := (zScanEqM (mkVirtualConcat ha.arrURev ha.arrURev)).eval (eqStepOracle w)
    let zUV := (zScanEqM (mkVirtualConcat ha.arrURev ha.arrVRev)).eval (eqStepOracle w)
    let L := candForPeriod b e p zVU zVV zUU zUV
    L.Nodup ∧ L.length ≤ 2 ∧
    ∀ r : Run, r ∈ L ↔ r.p = p ∧ IsLocalMaxCrossing (List.ofFn w) b e r := by
  dsimp only
  unfold candForPeriod
  exact candForPeriodVals_correct (List.ofFn w) hb hbe (by rw [List.length_ofFn]; exact hen) hp1 hpP
    (alpha_spec w hb hbe hen hp1 hpP) (beta_spec w hb hbe hen hp1)
    (gamma_spec w hb hbe hen hp1) (delta_spec w hb hbe hen hp1 hpP)

/-- **Lemma `lem:ml-crossing-representation`** (`main.tex:738-791`, Appendix A):
for a recursion interval `I = [b, e]` (`1 ≤ b < e ≤ n`) with `P = ⌊|I|/2⌋`:
1. `Cand` has size `P + 1` with `Cand[0] = []`;
2. for every `1 ≤ p ≤ P`, `Cand[p]` is duplicate-free, has length `≤ 2`, and contains exactly all
   triples `⟨i, j, p⟩` that are `I`-local maximal crossing periodic intervals of period `p` with
   `j - i + 1 ≥ 2p`;
3. `mlCrossingCandidatesM` runs in `≤ 15 * |I| + 25` RAM steps and equality queries only. -/
theorem lem_ml_crossing_representation {n : ℕ} {α : Type*} [DecidableEq α] (w : Fin n → α)
    {b e : ℕ} (hb : 1 ≤ b) (hbe : b < e) (hen : e ≤ n) :
    let cand := (mlCrossingCandidatesM n b e hb hbe hen).eval (eqStepOracle w)
    cand.size = (e + 1 - b) / 2 + 1 ∧
    cand[0]'(by rw [show cand.size = (e + 1 - b) / 2 + 1 by
      simp [cand, mlCrossingCandidatesM, buildCandArray]]; omega) = [] ∧
    (∀ (p : ℕ), 1 ≤ p → ∀ (hpP : p ≤ (e + 1 - b) / 2),
      let lp := cand[p]'(by
        simp only [cand, mlCrossingCandidatesM, FreeM.eval_bind, FreeM.eval_pure,
          buildCandArray, Array.size_ofFn]; omega)
      lp.Nodup ∧ lp.length ≤ 2 ∧
      ∀ r : Run, r ∈ lp ↔ r.p = p ∧ IsLocalMaxCrossing (List.ofFn w) b e r) ∧
    ramStepCount w (mlCrossingCandidatesM n b e hb hbe hen) ≤ 15 * (e + 1 - b) + 25 ∧
    eqQueryCount w (mlCrossingCandidatesM n b e hb hbe hen) ≤ 15 * (e + 1 - b) + 25 := by
  have hram : ramStepCount w (mlCrossingCandidatesM n b e hb hbe hen) ≤ 15 * (e + 1 - b) + 25 := by
    unfold mlCrossingCandidatesM
    simp only [ramStepCount_bind, ramStepCount_ticksStep, ramStepCount_pure, Nat.add_zero]
    set ha := mkHalfArrays n b e hb hbe hen
    have h1 := zScanEqM_ramStepCount_le w (mkVirtualConcat ha.arrV ha.arrU)
    have h2 := zScanEqM_ramStepCount_le w (mkVirtualConcat ha.arrV ha.arrV)
    have h3 := zScanEqM_ramStepCount_le w (mkVirtualConcat ha.arrURev ha.arrURev)
    have h4 := zScanEqM_ramStepCount_le w (mkVirtualConcat ha.arrURev ha.arrVRev)
    have hs1 : ha.arrU.size = (b + e) / 2 + 1 - b := Array.size_ofFn
    have hs2 : ha.arrV.size = e - (b + e) / 2 := Array.size_ofFn
    have hs3 : ha.arrURev.size = (b + e) / 2 + 1 - b := Array.size_ofFn
    have hs4 : ha.arrVRev.size = e - (b + e) / 2 := Array.size_ofFn
    simp only [size_mkVirtualConcat, hs1, hs2, hs3, hs4] at h1 h2 h3 h4
    omega
  have heq : eqQueryCount w (mlCrossingCandidatesM n b e hb hbe hen) ≤ 15 * (e + 1 - b) + 25 :=
    (eqQueryCount_le_ramStepCount w _).trans hram
  refine ⟨?_, ?_, ?_, hram, heq⟩
  · simp [mlCrossingCandidatesM, buildCandArray]
  · simp [mlCrossingCandidatesM, buildCandArray]
  · intro p hp1 hpP
    simp only [mlCrossingCandidatesM, FreeM.eval_bind, FreeM.eval_pure,
      buildCandArray, Array.getElem_ofFn, show p ≠ 0 by omega, ↓reduceIte]
    exact candForPeriod_correct w hb hbe hen hp1 hpP

end Papers.arxiv_2506_22728
