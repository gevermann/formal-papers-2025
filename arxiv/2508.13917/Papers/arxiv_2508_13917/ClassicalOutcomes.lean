module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Ferreri, Pamela E. Harris, Lucy
   Martinez, Eric Swartz, "Enumerating Vector Parking Functions and their Outcomes Based on
   Specified Lucky Cars", arXiv:2508.13917, https://arxiv.org/abs/2508.13917. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13917.VectorOutcomeCharacterization
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Prod.Lex.Basic

/-!
# Outcomes of Classical Parking Functions with a Fixed Set of Lucky Cars

This module formalizes the classical parking outcome results in Section 2 (`L295–404`) of
Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`), enumerating the outcomes of classical parking
functions of length `n` with a fixed lucky car set `I : Finset (Fin n)`. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_13917.classicalLuckySet`, `Papers.arxiv_2508_13917.classicalOutcome`,
  `Papers.arxiv_2508_13917.classicalLuckyPF`, `Papers.arxiv_2508_13917.classicalOutcomeSet`:
  lucky car sets, classical one-line outcomes, and fixed-lucky-set outcome finsets.
* `Papers.arxiv_2508_13917.mem_classicalOutcomeSet_iff`,
  `classicalOutcomeSet_nonempty_iff`: Theorem 2.1, characterizing `classicalOutcomeSet n I`.
* `Papers.arxiv_2508_13917.card_classicalOutcomeSet`,
  `Papers.arxiv_2508_13917.card_classicalOutcomeSet_pow`,
  `Papers.arxiv_2508_13917.card_classicalOutcomeSet_pow_two`,
  `Papers.arxiv_2508_13917.example_classicalOutcomeSet_5_0_3`: Theorem 2.2
  (`\label{thm:count for outcomes}`, restated in Section 1 `L182–188`) and Example 2.3,
  enumerating `classicalOutcomeSet n I`.
* `Papers.arxiv_2508_13917.blockGapSizes`,
  `Papers.arxiv_2508_13917.card_classicalOutcomeSet_Iio_eq_sum_multinomial`,
  `Papers.arxiv_2508_13917.card_classicalOutcomeSet_Iio`,
  `example_classicalOutcomeSet_5_3`: Theorem 2.4, Corollary 2.4.1, and Example 2.5 for `I = {0,
  ..., k - 1}`.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`):
  - Section 1 (`L182–188`) and Section 2 (`L295–404`): Theorem 2.1, Theorem 2.2, Example 2.3,
    Theorem 2.4, Corollary 2.4.1, and Example 2.5.

## Formalization Notes

None in the formalized statements (`Article.tex:343` contains a typographical `1 < j < i - 1`
for `1 < j < i_1` in the proof body).
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Classical lucky car sets and outcome sets -/

section ClassicalDefs

/-- The set `Lucky(x)` of lucky cars of a classical parking function `x : Fin n → Fin n`. -/
noncomputable def classicalLuckySet {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) : Finset (Fin n) :=
  Finset.univ.filter (IsLuckyCar hx)

/-- Definitional unfolding of `classicalLuckySet`. -/
theorem classicalLuckySet_def {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    classicalLuckySet hx = Finset.univ.filter (IsLuckyCar hx) := by rfl

/-- Membership characterization for `classicalLuckySet`. -/
@[simp, grind =]
theorem mem_classicalLuckySet {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) (i : Fin n) :
    i ∈ classicalLuckySet hx ↔ IsLuckyCar hx i := by simp [classicalLuckySet_def]

/-- Car `0` always belongs to `classicalLuckySet hx` when `0 < n`. -/
theorem zero_mem_classicalLuckySet {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (hn : 0 < n) : ⟨0, hn⟩ ∈ classicalLuckySet hx :=
  (mem_classicalLuckySet hx ⟨0, hn⟩).mpr (isLuckyCar_zero hx hn)

/-- The one-line parking outcome `O(x) : Equiv.Perm (Fin n)`, mapping spot `s` to the car
`(parkingOutcome hx).symm s` parked in spot `s`. -/
noncomputable def classicalOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) : Equiv.Perm (Fin n) :=
  (parkingOutcome hx).symm

/-- Definitional unfolding of `classicalOutcome`. -/
theorem classicalOutcome_def {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    classicalOutcome hx = (parkingOutcome hx).symm := by rfl

/-- Pointwise evaluation of `classicalOutcome` at spot `s`. -/
@[simp, grind =]
theorem classicalOutcome_apply {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (s : Fin n) : classicalOutcome hx s = (parkingOutcome hx).symm s := by rfl

/-- The inverse of `classicalOutcome hx` is `parkingOutcome hx`. -/
@[simp, grind =]
theorem classicalOutcome_symm {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    (classicalOutcome hx).symm = parkingOutcome hx := by
  rw [classicalOutcome_def, Equiv.symm_symm]

/-- The finset `LuckyPF_n(I)` of classical parking functions of length `n` with lucky set `I`. -/
noncomputable def classicalLuckyPF (n : ℕ) (I : Finset (Fin n)) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter fun x ↦
    if hx : IsParkingFunction x then classicalLuckySet hx = I else False

/-- Definitional unfolding of `classicalLuckyPF`. -/
theorem classicalLuckyPF_def (n : ℕ) (I : Finset (Fin n)) :
    classicalLuckyPF n I = (parkingFunctions n).filter fun x ↦
      if hx : IsParkingFunction x then classicalLuckySet hx = I else False := by rfl

/-- Membership characterization for `classicalLuckyPF`. -/
@[simp, grind =]
theorem mem_classicalLuckyPF {n : ℕ} {I : Finset (Fin n)} {x : Fin n → Fin n} :
    x ∈ classicalLuckyPF n I ↔ ∃ hx : IsParkingFunction x, classicalLuckySet hx = I := by
  rw [classicalLuckyPF_def, Finset.mem_filter, mem_parkingFunctions]
  exact ⟨fun ⟨hx, hc⟩ ↦ ⟨hx, by simpa [hx] using hc⟩, fun ⟨hx, hI⟩ ↦ ⟨hx, by simp [hx, hI]⟩⟩

/-- Every element of `classicalLuckyPF n I` lies in `parkingFunctions n`. -/
theorem classicalLuckyPF_subset_parkingFunctions (n : ℕ) (I : Finset (Fin n)) :
    classicalLuckyPF n I ⊆ parkingFunctions n := Finset.filter_subset _ _

/-- The finset `O_n(I)` of classical parking outcomes with exact lucky car set `I`. -/
noncomputable def classicalOutcomeSet (n : ℕ) (I : Finset (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  (classicalLuckyPF n I).attach.image fun x ↦
    classicalOutcome (mem_parkingFunctions.mp (classicalLuckyPF_subset_parkingFunctions n I x.2))

/-- Definitional unfolding of `classicalOutcomeSet`. -/
theorem classicalOutcomeSet_def (n : ℕ) (I : Finset (Fin n)) :
    classicalOutcomeSet n I = (classicalLuckyPF n I).attach.image fun x ↦
      classicalOutcome
        (mem_parkingFunctions.mp (classicalLuckyPF_subset_parkingFunctions n I x.2)) := by rfl

/-- Membership characterization for `classicalOutcomeSet n I`. -/
@[simp, grind =]
theorem mem_classicalOutcomeSet {n : ℕ} {I : Finset (Fin n)} {π : Equiv.Perm (Fin n)} :
    π ∈ classicalOutcomeSet n I ↔
      ∃ (x : Fin n → Fin n) (hx : IsParkingFunction x),
        classicalLuckySet hx = I ∧ classicalOutcome hx = π := by
  rw [classicalOutcomeSet_def, Finset.mem_image]
  refine ⟨?_, fun ⟨x, hx, hI, hπ⟩ ↦ ⟨⟨x, mem_classicalLuckyPF.mpr ⟨hx, hI⟩⟩,
    Finset.mem_attach _ _, hπ⟩⟩
  rintro ⟨x, _, rfl⟩
  exact ⟨x.1, mem_parkingFunctions.mp (classicalLuckyPF_subset_parkingFunctions n I x.2),
    (mem_classicalLuckyPF.mp x.2).2, rfl⟩

end ClassicalDefs

/-! ### Characterization of `classicalOutcomeSet` (Theorem 2.1) -/

section Characterization

/-- For `0 < n` and any `I : Finset (Fin n)`, a permutation `π` belongs to
`classicalOutcomeSet n I` if and only if `π 0 ∈ I` and every descent of `π` lands in `I`. -/
theorem mem_classicalOutcomeSet_iff_one_three {n : ℕ} (hn : 0 < n) (I : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    π ∈ classicalOutcomeSet n I ↔
      π ⟨0, hn⟩ ∈ I ∧
        ∀ (s : Fin n) (h : s.1 + 1 < n), π ⟨s.1 + 1, h⟩ < π s → π ⟨s.1 + 1, h⟩ ∈ I := by
  rw [mem_classicalOutcomeSet]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    refine ⟨?_, fun s h hlt ↦ ?_⟩
    · rw [classicalOutcome_apply]
      exact (mem_classicalLuckySet hx _).mpr ((isLuckyCar_iff_parkingOutcome_eq hx _).mpr
        (le_antisymm (by rw [Equiv.apply_symm_apply]; exact Fin.le_def.mpr (Nat.zero_le _))
          (le_parkingOutcome hx _)))
    · rw [classicalOutcome_apply, mem_classicalLuckySet, isLuckyCar_iff_parkingOutcome_eq]
      by_contra hne
      let c := (parkingOutcome hx).symm ⟨s.1 + 1, h⟩
      have hc_out : parkingOutcome hx c = ⟨s.1 + 1, h⟩ := (parkingOutcome hx).apply_symm_apply _
      have hxs : x c ≤ s := by
        have hle : (x c).1 ≤ s.1 + 1 := by
          have := Fin.le_def.mp (le_parkingOutcome hx c); rwa [hc_out] at this
        have hne_val : (x c).1 ≠ s.1 + 1 := fun heq ↦ hne (hc_out.trans (Fin.ext heq.symm))
        exact Fin.le_def.mpr (by omega)
      have hslt : s < parkingOutcome hx c := by
        rw [hc_out]; exact Fin.lt_def.mpr (Nat.lt_succ_self s.1)
      exact absurd (parkingOutcome_symm_lt_of_lt hx hxs hslt) (not_lt_of_gt hlt)
  · rintro ⟨h1, h3⟩
    classical
    let x : Fin n → Fin n := fun c ↦
      if c ∈ I then π.symm c else ⟨(π.symm c).1 - 1, Nat.sub_lt_of_lt (π.symm c).2⟩
    have hx_le : ∀ c : Fin n, x c ≤ π.symm c := fun c ↦ by
      dsimp only [x]; split_ifs; · exact le_rfl
      · exact Fin.le_def.mpr (Nat.sub_le _ _)
    have hx : IsParkingFunction x :=
      (isParkingFunction_iff_exists_perm_le x).mpr ⟨π, fun s ↦ (hx_le (π s)).trans (by simp)⟩
    have hout : parkingOutcome hx = π.symm := by
      rw [parkingOutcome_eq_iff hx π.symm]
      refine ⟨hx_le, fun c s hxs hslt ↦ ?_⟩
      rw [Equiv.symm_symm]
      by_cases hcI : c ∈ I
      · simp only [x, hcI, ↓reduceIte] at hxs; exact absurd (hxs.trans_lt hslt) (lt_irrefl _)
      · have hc0 : (π.symm c).1 ≠ 0 := fun h0 ↦ hcI (by
          rw [← π.apply_symm_apply c, (Fin.ext h0 : π.symm c = ⟨0, hn⟩)]; exact h1)
        simp only [x, hcI, ↓reduceIte] at hxs
        have hs1 : s.1 + 1 < n := by
          have := (π.symm c).2; have := Fin.le_def.mp hxs; dsimp only at this; omega
        have hsucc : (⟨s.1 + 1, hs1⟩ : Fin n) = π.symm c := by
          apply Fin.ext
          have h1' := Fin.le_def.mp hxs; have h2' := Fin.lt_def.mp hslt
          dsimp only at h1' ⊢; omega
        have hge : π s ≤ c := not_lt.mp fun hlt ↦ hcI (by
          have hlt' : π ⟨s.1 + 1, hs1⟩ < π s := by rwa [hsucc, π.apply_symm_apply]
          have hm := h3 s hs1 hlt'; rwa [hsucc, π.apply_symm_apply] at hm)
        exact lt_of_le_of_ne hge fun h ↦ hslt.ne (by rw [← h, π.symm_apply_apply])
    refine ⟨x, hx, ?_, by rw [classicalOutcome_def, hout, Equiv.symm_symm]⟩
    ext c
    rw [mem_classicalLuckySet, isLuckyCar_iff_parkingOutcome_eq, hout]
    dsimp only [x]
    split_ifs with hcI
    · simp [hcI]
    · refine iff_of_false (fun heq ↦ ?_) hcI
      have h0 : (π.symm c).1 ≠ 0 := fun h0 ↦ hcI (by
        rw [← π.apply_symm_apply c, (Fin.ext h0 : π.symm c = ⟨0, hn⟩)]; exact h1)
      have := congrArg Fin.val heq; dsimp only at this; omega

/-- If `π : Equiv.Perm (Fin n)` satisfies `π 0 ∈ I` and `π (s + 1) < π s → π (s + 1) ∈ I`,
then `⟨0, hn⟩ ∈ I`. -/
theorem zero_mem_of_classicalOutcome_cond {n : ℕ} (hn : 0 < n) {I : Finset (Fin n)}
    {π : Equiv.Perm (Fin n)} (h1 : π ⟨0, hn⟩ ∈ I)
    (h3 : ∀ (s : Fin n) (h : s.1 + 1 < n), π ⟨s.1 + 1, h⟩ < π s → π ⟨s.1 + 1, h⟩ ∈ I) :
    ⟨0, hn⟩ ∈ I := by
  let p := π.symm ⟨0, hn⟩
  by_cases hp0 : p.1 = 0
  · have hp : p = ⟨0, hn⟩ := Fin.ext hp0
    have h0_eq : π ⟨0, hn⟩ = ⟨0, hn⟩ := (congrArg π hp.symm).trans (π.apply_symm_apply ⟨0, hn⟩)
    rwa [← h0_eq]
  · let prev : Fin n := ⟨p.1 - 1, by omega⟩
    have hprev : prev.1 + 1 < n := by dsimp only [prev]; omega
    have hsucc : (⟨prev.1 + 1, hprev⟩ : Fin n) = p := Fin.ext (by dsimp only [prev]; omega)
    have hne : (π prev).1 ≠ 0 := fun h ↦ by
      have heq : π prev = ⟨0, hn⟩ := Fin.ext h
      have := congrArg Fin.val (π.injective (heq.trans (π.apply_symm_apply ⟨0, hn⟩).symm))
      dsimp only [prev] at this; omega
    have hlt : π ⟨prev.1 + 1, hprev⟩ < π prev := by
      rw [hsucc, π.apply_symm_apply]; exact Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)
    have hm := h3 prev hprev hlt
    rwa [hsucc, π.apply_symm_apply] at hm

/-- For `0 < n`, `classicalOutcomeSet n I` is nonempty if and only if `⟨0, hn⟩ ∈ I`. -/
theorem classicalOutcomeSet_nonempty_iff {n : ℕ} (hn : 0 < n) (I : Finset (Fin n)) :
    (classicalOutcomeSet n I).Nonempty ↔ ⟨0, hn⟩ ∈ I := by
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_, fun h0 ↦ ⟨1, (mem_classicalOutcomeSet_iff_one_three hn I 1).mpr
    ⟨by simpa using h0, fun s _ hlt ↦
      absurd hlt (not_lt_of_ge (Fin.le_def.mpr (Nat.le_succ s.1)))⟩⟩⟩
  obtain ⟨h1, h3⟩ := (mem_classicalOutcomeSet_iff_one_three hn I π).mp hπ
  exact zero_mem_of_classicalOutcome_cond hn h1 h3

/-- For `0 < n` and any `I : Finset (Fin n)`, `π ∈ classicalOutcomeSet n I` if and only if
`π 0 ∈ I`, whenever `π s ∈ I` and `π (s + 1) ∉ I` we have `π s < π (s + 1)`, and whenever
`π (s + 1) < π s` we have `π (s + 1) ∈ I`. -/
theorem mem_classicalOutcomeSet_iff {n : ℕ} (hn : 0 < n) (I : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    π ∈ classicalOutcomeSet n I ↔
      π ⟨0, hn⟩ ∈ I ∧
        (∀ (s : Fin n) (h : s.1 + 1 < n), π s ∈ I → π ⟨s.1 + 1, h⟩ ∉ I →
          π s < π ⟨s.1 + 1, h⟩) ∧
        (∀ (s : Fin n) (h : s.1 + 1 < n), π ⟨s.1 + 1, h⟩ < π s → π ⟨s.1 + 1, h⟩ ∈ I) := by
  rw [mem_classicalOutcomeSet_iff_one_three hn I π]
  refine ⟨fun ⟨h1, h3⟩ ↦ ⟨h1, fun s h _ hsnot ↦ ?_, h3⟩, fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩⟩
  have hge : π s ≤ π ⟨s.1 + 1, h⟩ := not_lt.mp fun hlt ↦ hsnot (h3 s h hlt)
  exact lt_of_le_of_ne hge fun heq ↦ by
    have := congrArg Fin.val (π.injective heq); dsimp only at this; omega

end Characterization

/-! ### Enumeration of `classicalOutcomeSet n I` (Theorem 2.2) -/

section Enumeration

private lemma card_perm_filter_eq {n : ℕ} (I : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun s : Fin n ↦ π s ∈ I).card = I.card :=
  Finset.card_bij (fun s _ ↦ π s) (fun _ hs ↦ (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun x hx ↦ ⟨π.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩)

private lemma exists_preceding_I {n : ℕ} (hn : 0 < n) {I : Finset (Fin n)}
    {π : Equiv.Perm (Fin n)} (h1 : π ⟨0, hn⟩ ∈ I) (j : {j : Fin n // j ∉ I}) :
    (Finset.univ.filter fun s : Fin n ↦ s < π.symm j.1 ∧ π s ∈ I).Nonempty := by
  refine ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h1⟩⟩
  refine Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hp ↦ j.2 ?_)
  rw [← π.apply_symm_apply j.1, (Fin.ext hp : π.symm j.1 = ⟨0, hn⟩)]
  exact h1

private lemma mono_on_nonI_interval {n : ℕ} {I : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (h3 : ∀ (s : Fin n) (h : s.1 + 1 < n), π ⟨s.1 + 1, h⟩ < π s → π ⟨s.1 + 1, h⟩ ∈ I)
    {a b : Fin n} (hab : a ≤ b) (hnot : ∀ t : Fin n, a < t → t ≤ b → π t ∉ I) :
    π a ≤ π b := by
  have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
  have hstep : ∀ (m : ℕ) (hm : a.1 + m ≤ b.1),
      π a ≤ π ⟨a.1 + m, lt_of_le_of_lt hm b.2⟩ := fun m ↦ by
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      have hlt_n : (a.1 + m) + 1 < n := lt_of_le_of_lt hm b.2
      let t1 : Fin n := ⟨a.1 + m + 1, hlt_n⟩
      have ht1_not : π t1 ∉ I :=
        hnot t1 (Fin.lt_def.mpr (by dsimp [t1]; omega)) (Fin.le_def.mpr hm)
      exact (ih (Nat.le_of_succ_le hm)).trans
        (not_lt.mp fun hlt ↦ ht1_not (h3 ⟨a.1 + m, Nat.lt_of_succ_lt hlt_n⟩ hlt_n hlt))
  have hbeq : (⟨a.1 + (b.1 - a.1), lt_of_le_of_lt (by omega) b.2⟩ : Fin n) = b :=
    Fin.ext (by dsimp only; omega)
  exact hbeq ▸ hstep (b.1 - a.1) (by omega)

private noncomputable def runPartitionToFun {n : ℕ} (hn : 0 < n) (I : Finset (Fin n))
    (x : {π : Equiv.Perm (Fin n) // π ∈ classicalOutcomeSet n I}) :
    (Fin I.card ≃ {x : Fin n // x ∈ I}) ×
      (∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)}) :=
  let π := x.1
  let hcond := (mem_classicalOutcomeSet_iff_one_three hn I π).mp x.2
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ π s ∈ I
  let eS : Fin I.card ≃o S := S.orderIsoOfFin (card_perm_filter_eq I π)
  let σ : Fin I.card ≃ {x : Fin n // x ∈ I} :=
    { toFun := fun r ↦ ⟨π (eS r).1, (Finset.mem_filter.mp (eS r).2).2⟩
      invFun := fun y ↦ eS.symm ⟨π.symm y.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [y.2]⟩⟩
      left_inv := fun r ↦ by simp
      right_inv := fun y ↦ by simp }
  let f : ∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)} := fun j ↦
    let p := π.symm j.1
    let A : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ s < p ∧ π s ∈ I
    let hAne := exists_preceding_I hn hcond.1 j
    let s_j := A.max' hAne
    have hs_mem : s_j ∈ A := Finset.max'_mem A hAne
    have hnot : ∀ t : Fin n, s_j < t → t ≤ p → π t ∉ I := fun t hst htp htI ↦ by
      rcases eq_or_lt_of_le htp with rfl | htp_lt
      · exact j.2 (by simpa [p] using htI)
      · exact not_le_of_gt hst (Finset.le_max' A t
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htp_lt, htI⟩))
    have hle_j : π s_j ≤ j.1 := by
      simpa [p] using mono_on_nonI_interval hcond.2 (Finset.mem_filter.mp hs_mem).2.1.le hnot
    ⟨π s_j, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs_mem).2.2, hle_j⟩⟩
  (σ, f)

private def runRank {n k : ℕ} (I : Finset (Fin n)) (σ : Fin k ≃ {x : Fin n // x ∈ I})
    (f : ∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)}) (x : Fin n) : Fin k :=
  if hx : x ∈ I then σ.symm ⟨x, hx⟩
  else σ.symm ⟨(f ⟨x, hx⟩).1, (Finset.mem_filter.mp (f ⟨x, hx⟩).2).1⟩

private def runLexEmb {n k : ℕ} (I : Finset (Fin n)) (σ : Fin k ≃ {x : Fin n // x ∈ I})
    (f : ∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)})
    (x : Fin n) : Fin k ×ₗ Fin n :=
  toLex (runRank I σ f x, x)

private lemma runLexEmb_injective {n k : ℕ} (I : Finset (Fin n))
    (σ : Fin k ≃ {x : Fin n // x ∈ I})
    (f : ∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)}) :
    Function.Injective (runLexEmb I σ f) :=
  fun _ _ h ↦ congrArg (fun p ↦ (ofLex p).2) h

private lemma card_image_runLexEmb {n k : ℕ} (I : Finset (Fin n))
    (σ : Fin k ≃ {x : Fin n // x ∈ I})
    (f : ∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)}) :
    ((Finset.univ : Finset (Fin n)).image (runLexEmb I σ f)).card = n := by
  rw [Finset.card_image_of_injective _ (runLexEmb_injective I σ f), Finset.card_univ,
    Fintype.card_fin]

private noncomputable def runPartitionInvFun {n : ℕ} (hn : 0 < n) (I : Finset (Fin n))
    (p : (Fin I.card ≃ {x : Fin n // x ∈ I}) ×
      (∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)})) :
    {π : Equiv.Perm (Fin n) // π ∈ classicalOutcomeSet n I} := by
  classical
  let σ := p.1; let f := p.2; let emb := runLexEmb I σ f
  let S_lex := (Finset.univ : Finset (Fin n)).image emb
  let e_lex : Fin n ≃o S_lex := S_lex.orderIsoOfFin (card_image_runLexEmb I σ f)
  have hemb_ofLex : ∀ q : S_lex, emb (ofLex q.1).2 = q.1 := fun ⟨q, hq⟩ ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq; rfl
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun s ↦ (ofLex (e_lex s).1).2
      invFun := fun x ↦ e_lex.symm ⟨emb x, Finset.mem_image_of_mem emb (Finset.mem_univ x)⟩
      left_inv := fun s ↦ by
        dsimp only
        have h : (⟨emb (ofLex (e_lex s).1).2,
            Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ : S_lex) = e_lex s :=
          Subtype.ext (hemb_ofLex (e_lex s))
        rw [h, e_lex.symm_apply_apply]
      right_inv := fun x ↦ by dsimp only; simp [emb, runLexEmb] }
  have hlt_iff : ∀ s t : Fin n, s < t ↔ emb (π s) < emb (π t) := fun s t ↦ by
    have hs : e_lex s = ⟨emb (π s), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ :=
      Subtype.ext (hemb_ofLex (e_lex s)).symm
    have ht : e_lex t = ⟨emb (π t), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ :=
      Subtype.ext (hemb_ofLex (e_lex t)).symm
    rw [← e_lex.lt_iff_lt, hs, ht, Subtype.mk_lt_mk]
  have hπ : π ∈ classicalOutcomeSet n I := by
    rw [mem_classicalOutcomeSet_iff_one_three hn I π]
    refine ⟨?_, fun s hs hlt ↦ ?_⟩
    · by_contra h0
      let x := (f ⟨π ⟨0, hn⟩, h0⟩).1
      have hxI : x ∈ I := (Finset.mem_filter.mp (f ⟨π ⟨0, hn⟩, h0⟩).2).1
      have hx_lt : x < π ⟨0, hn⟩ :=
        lt_of_le_of_ne (Finset.mem_filter.mp (f ⟨π ⟨0, hn⟩, h0⟩).2).2 fun h ↦ h0 (h ▸ hxI)
      have hrank : runRank I σ f x = runRank I σ f (π ⟨0, hn⟩) := by simp [runRank, hxI, h0, x]
      have hemb_lt : emb x < emb (π ⟨0, hn⟩) :=
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hrank, hx_lt⟩)
      have hpos_lt : π.symm x < ⟨0, hn⟩ := by
        rw [← π.symm_apply_apply ⟨0, hn⟩, hlt_iff, π.apply_symm_apply, π.apply_symm_apply]
        exact hemb_lt
      exact absurd (Fin.lt_def.mp hpos_lt) (Nat.not_lt_zero _)
    · by_contra hnot
      let x := (f ⟨π ⟨s.1 + 1, hs⟩, hnot⟩).1
      have hxI : x ∈ I := (Finset.mem_filter.mp (f ⟨π ⟨s.1 + 1, hs⟩, hnot⟩).2).1
      have hx_lt : x < π ⟨s.1 + 1, hs⟩ :=
        lt_of_le_of_ne (Finset.mem_filter.mp (f ⟨π ⟨s.1 + 1, hs⟩, hnot⟩).2).2
          fun h ↦ hnot (h ▸ hxI)
      have hrank : runRank I σ f x = runRank I σ f (π ⟨s.1 + 1, hs⟩) := by
        simp [runRank, hxI, hnot, x]
      have hemb_lt : emb x < emb (π ⟨s.1 + 1, hs⟩) :=
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hrank, hx_lt⟩)
      have hpos_le : π.symm x ≤ s := by
        have h1 : π.symm x < ⟨s.1 + 1, hs⟩ := by
          rw [← π.symm_apply_apply ⟨s.1 + 1, hs⟩, hlt_iff, π.apply_symm_apply, π.apply_symm_apply]
          exact hemb_lt
        exact Fin.le_def.mpr (Nat.lt_succ_iff.mp h1)
      have hle_s : emb x ≤ emb (π s) := by
        rcases eq_or_lt_of_le hpos_le with heq | hlt_s
        · have hx_eq : x = π s := by rw [← heq, π.apply_symm_apply]
          rw [hx_eq]
        · have h1 := (hlt_iff (π.symm x) s).mp hlt_s; rw [π.apply_symm_apply] at h1; exact h1.le
      have hlt_s1 : emb (π s) < emb (π ⟨s.1 + 1, hs⟩) :=
        (hlt_iff s ⟨s.1 + 1, hs⟩).mp (Fin.lt_def.mpr (Nat.lt_succ_self s.1))
      have hreq : runRank I σ f (π s) = runRank I σ f (π ⟨s.1 + 1, hs⟩) :=
        le_antisymm (Prod.Lex.monotone_fst _ _ hlt_s1.le)
          (hrank ▸ Prod.Lex.monotone_fst _ _ hle_s)
      rcases Prod.Lex.toLex_lt_toLex.mp hlt_s1 with hfst | ⟨_, hsnd⟩
      · exact absurd hfst (not_lt_of_ge hreq.ge)
      · exact absurd hlt (not_lt_of_gt hsnd)
  exact ⟨π, hπ⟩

private lemma runPartition_left_inv {n : ℕ} (hn : 0 < n) (I : Finset (Fin n))
    (x : {π : Equiv.Perm (Fin n) // π ∈ classicalOutcomeSet n I}) :
    runPartitionInvFun hn I (runPartitionToFun hn I x) = x := by
  classical
  ext1; apply Equiv.ext
  let π := x.1; have hcond := (mem_classicalOutcomeSet_iff_one_three hn I π).mp x.2
  let pair := runPartitionToFun hn I x; let σ := pair.1; let f := pair.2
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ π s ∈ I
  let eS : Fin I.card ≃o S := S.orderIsoOfFin (card_perm_filter_eq I π)
  let emb := runLexEmb I σ f
  have hrank_eq : ∀ s : Fin n, (eS (runRank I σ f (π s))).1 ≤ s ∧
      ∀ t : Fin n, (eS (runRank I σ f (π s))).1 < t → t ≤ s → π t ∉ I := fun s ↦ by
    by_cases hsI : π s ∈ I
    · have hr : runRank I σ f (π s) =
          eS.symm ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsI⟩⟩ := by
        simp [runRank, hsI, σ, pair, runPartitionToFun, π, S, eS]
      rw [hr, OrderIso.apply_symm_apply]
      exact ⟨le_rfl, fun t h1 h2 ↦ absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)⟩
    · let A : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ t < π.symm (π s) ∧ π t ∈ I
      let s_j := A.max' (exists_preceding_I hn hcond.1 ⟨π s, hsI⟩)
      have hsj_mem : s_j ∈ A := Finset.max'_mem A _
      have hr : runRank I σ f (π s) = eS.symm ⟨s_j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsj_mem).2.2⟩⟩ := by
        simp [runRank, hsI, f, σ, pair, runPartitionToFun, A, s_j, π, S, eS]
      rw [hr, OrderIso.apply_symm_apply]
      have hlt_s : s_j < s := by simpa using (Finset.mem_filter.mp hsj_mem).2.1
      refine ⟨hlt_s.le, fun t h1 h2 htI ↦ ?_⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt2
      · exact hsI htI
      · exact not_le_of_gt h1 (Finset.le_max' A t
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt2, htI⟩))
  have hmono_emb : StrictMono (fun s : Fin n ↦ emb (π s)) := fun s₁ s₂ h12 ↦ by
    apply Prod.Lex.toLex_lt_toLex.mpr
    obtain ⟨h1_le, _⟩ := hrank_eq s₁; obtain ⟨h2_le, h2_not⟩ := hrank_eq s₂
    have hrank_le : runRank I σ f (π s₁) ≤ runRank I σ f (π s₂) := by
      by_contra hgt; push Not at hgt
      exact h2_not _ (eS.lt_iff_lt.mpr hgt) (h1_le.trans h12.le)
        (Finset.mem_filter.mp (eS (runRank I σ f (π s₁))).2).2
    rcases eq_or_lt_of_le hrank_le with heq | hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne (mono_on_nonI_interval hcond.2 h12.le fun t ht1 ht2 ↦
        h2_not t (heq ▸ h1_le.trans_lt ht1) ht2) (π.injective.ne h12.ne)⟩
    · exact Or.inl hlt
  have hemb_eq := Finset.orderEmbOfFin_unique (card_image_runLexEmb I σ f)
    (fun s ↦ Finset.mem_image_of_mem emb (Finset.mem_univ (π s))) hmono_emb
  exact fun s ↦ (congrArg (fun q ↦ (ofLex q).2) (congrFun hemb_eq s)).symm

private lemma runPartition_right_inv {n : ℕ} (hn : 0 < n) (I : Finset (Fin n))
    (p : (Fin I.card ≃ {x : Fin n // x ∈ I}) ×
      (∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)})) :
    runPartitionToFun hn I (runPartitionInvFun hn I p) = p := by
  classical
  rcases p with ⟨σ, f⟩
  let x := runPartitionInvFun hn I (σ, f); let π := x.1; let emb := runLexEmb I σ f
  let S_lex := (Finset.univ : Finset (Fin n)).image emb
  let e_lex : Fin n ≃o S_lex := S_lex.orderIsoOfFin (card_image_runLexEmb I σ f)
  have hlt_iff : ∀ s t : Fin n, s < t ↔ emb (π s) < emb (π t) := fun s t ↦ by
    have hemb : ∀ q : S_lex, emb (ofLex q.1).2 = q.1 := fun ⟨q, hq⟩ ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq; rfl
    have hs : e_lex s = ⟨emb (π s), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ :=
      Subtype.ext (hemb (e_lex s)).symm
    have ht : e_lex t = ⟨emb (π t), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ :=
      Subtype.ext (hemb (e_lex t)).symm
    rw [← e_lex.lt_iff_lt, hs, ht, Subtype.mk_lt_mk]
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ π s ∈ I
  let eS : Fin I.card ≃o S := S.orderIsoOfFin (card_perm_filter_eq I π)
  have hpos_mono : StrictMono (fun r : Fin I.card ↦ π.symm (σ r).1) := fun r₁ r₂ h12 ↦ by
    rw [hlt_iff, π.apply_symm_apply, π.apply_symm_apply]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by simp [runRank, (σ r₁).2, (σ r₂).2, h12]))
  have heS_eq : (fun r : Fin I.card ↦ (eS r).1) = fun r ↦ π.symm (σ r).1 :=
    (Finset.orderEmbOfFin_unique (card_perm_filter_eq I π)
      (fun r ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(σ r).2]⟩) hpos_mono).symm
  have hσ_eq : (runPartitionToFun hn I x).1 = σ := by
    apply Equiv.ext; intro r; apply Subtype.ext
    change π (eS r).1 = (σ r).1; rw [congrFun heS_eq r, π.apply_symm_apply]
  have hf_eq : (runPartitionToFun hn I x).2 = f := by
    funext j; apply Subtype.ext
    let lx := (f j).1; have hlx_I : lx ∈ I := (Finset.mem_filter.mp (f j).2).1
    have hlx_lt : lx < j.1 :=
      lt_of_le_of_ne (Finset.mem_filter.mp (f j).2).2 fun h ↦ j.2 (h ▸ hlx_I)
    have hrank : runRank I σ f lx = runRank I σ f j.1 := by simp [runRank, hlx_I, j.2, lx]
    have hlt_p : π.symm lx < π.symm j.1 := by
      rw [hlt_iff, π.apply_symm_apply, π.apply_symm_apply]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hrank, hlx_lt⟩)
    let A : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ s < π.symm j.1 ∧ π s ∈ I
    have hcond := (mem_classicalOutcomeSet_iff_one_three hn I π).mp x.2
    have hmax_eq : A.max' (exists_preceding_I hn hcond.1 j) = π.symm lx := by
      refine le_antisymm (Finset.max'_le _ _ _ fun t ht ↦ ?_)
        (Finset.le_max' A _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_p, by
          rw [π.apply_symm_apply]; exact hlx_I⟩))
      obtain ⟨htp, htI⟩ := (Finset.mem_filter.mp ht).2
      by_contra hlt_q; push Not at hlt_q
      have h1 : emb lx < emb (π t) := by rw [← π.apply_symm_apply lx, ← hlt_iff]; exact hlt_q
      have h2 : emb (π t) < emb j.1 := by rw [← π.apply_symm_apply j.1, ← hlt_iff]; exact htp
      have hreq : runRank I σ f (π t) = runRank I σ f lx :=
        le_antisymm (hrank ▸ Prod.Lex.monotone_fst _ _ h2.le) (Prod.Lex.monotone_fst _ _ h1.le)
      simp only [runRank, htI, hlx_I, ↓reduceDIte] at hreq
      have heq : π t = lx := congrArg Subtype.val (σ.symm.injective hreq)
      exact hlt_q.ne (by rw [← heq, π.symm_apply_apply])
    change π (A.max' _) = lx; rw [hmax_eq, π.apply_symm_apply]
  exact Prod.ext hσ_eq hf_eq

private noncomputable def runPartitionEquiv {n : ℕ} (hn : 0 < n) (I : Finset (Fin n)) :
    {π : Equiv.Perm (Fin n) // π ∈ classicalOutcomeSet n I} ≃
      (Fin I.card ≃ {x : Fin n // x ∈ I}) ×
        (∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)}) :=
  ⟨runPartitionToFun hn I, runPartitionInvFun hn I,
    runPartition_left_inv hn I, runPartition_right_inv hn I⟩

/-- Product formula for the cardinality of `classicalOutcomeSet n I` when `0 < n`:
`(classicalOutcomeSet n I).card = I.card ! * ∏ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card`. -/
theorem card_classicalOutcomeSet {n : ℕ} (hn : 0 < n) (I : Finset (Fin n)) :
    (classicalOutcomeSet n I).card =
      I.card.factorial * ∏ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card := by
  classical
  have hcard := Fintype.card_congr (runPartitionEquiv hn I)
  rw [Fintype.card_coe, Fintype.card_prod] at hcard
  have hperm : Fintype.card (Fin I.card ≃ {x : Fin n // x ∈ I}) = I.card.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (I.orderIsoOfFin rfl).symm.toEquiv),
      Fintype.card_perm, Fintype.card_fin]
  have hpi : Fintype.card (∀ j : {j : Fin n // j ∉ I}, {x : Fin n // x ∈ I.filter (· ≤ j.1)}) =
      ∏ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card := by
    rw [Fintype.card_pi]; simp only [Fintype.card_coe]
    let eJ : {j : Fin n // j ∉ I} ≃ ↥(Finset.univ \ I) :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
       fun j ↦ ⟨j.1, (Finset.mem_sdiff.mp j.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Equiv.prod_comp eJ (fun j : ↥(Finset.univ \ I) ↦ (I.filter (· ≤ j.1)).card)).trans
      (Finset.prod_coe_sort (Finset.univ \ I) fun j ↦ (I.filter (· ≤ j)).card)
  rw [hcard, hperm, hpi]

/-- Ordered-gap power formula for `(classicalOutcomeSet n I).card` when `⟨0, hn⟩ ∈ I`,
indexed over `Fin (I.card - 1)`. -/
theorem card_classicalOutcomeSet_pow {n : ℕ} (hn : 0 < n) {I : Finset (Fin n)}
    (h0 : ⟨0, hn⟩ ∈ I) :
    let k := I.card
    let i_ord : Fin k → ℕ := fun r ↦ (I.orderIsoOfFin rfl r).1 + 1
    (classicalOutcomeSet n I).card =
      (∏ r : Fin (k - 1),
          (r.1 + 1) ^ (i_ord ⟨r.1 + 1, Nat.add_lt_of_lt_sub r.2⟩ -
            i_ord ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le k 1)⟩)) *
        k ^ (n + 1 - i_ord
          ⟨k - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩) Nat.one_pos⟩) := by
  extract_lets k i_ord₀
  rw [card_classicalOutcomeSet hn I]
  have hk_pos : 0 < I.card := Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  let e : Fin (m + 1) ≃o I := I.orderIsoOfFin hm
  have he_eq : ∀ (r : Fin (m + 1)) (hr : r.1 < k), i_ord₀ ⟨r.1, hr⟩ = (e r).1.1 + 1 := by
    have hmono : StrictMono (fun r : Fin (m + 1) ↦ (I.orderIsoOfFin rfl ⟨r.1, by omega⟩).1) :=
      fun a b hab ↦ (I.orderIsoOfFin rfl).lt_iff_lt.mpr (Fin.lt_def.mpr hab)
    have huniq := Finset.orderEmbOfFin_unique hm
      (fun r ↦ (I.orderIsoOfFin rfl ⟨r.1, by omega⟩).2) hmono
    intro r hr; have hfin : (⟨r.1, hr⟩ : Fin k) = ⟨r.1, by omega⟩ := rfl
    dsimp only [i_ord₀]; rw [hfin]
    exact congrArg (· + 1) (congrArg Fin.val ((congrFun huniq r).trans
      (I.coe_orderIsoOfFin_apply hm r).symm))
  let i_ord : Fin (m + 1) → ℕ := fun r ↦ (e r).1.1 + 1
  have he0 : (e 0).1 = ⟨0, hn⟩ := by
    have hle : e 0 ≤ e (e.symm ⟨⟨0, hn⟩, h0⟩) := e.le_iff_le.mpr (Fin.zero_le _)
    rw [OrderIso.apply_symm_apply] at hle; exact le_antisymm hle (Fin.le_def.mpr (Nat.zero_le _))
  let S_r : Fin m → Finset (Fin n) := fun r ↦
    Finset.univ.filter fun j : Fin n ↦ (e r.castSucc).1 < j ∧ j < (e r.succ).1
  let S_last : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (e (Fin.last m)).1 < j
  have hpart : Finset.univ \ I = (Finset.univ.biUnion S_r) ∪ S_last := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_filter, S_r, S_last]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · let T : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦ (e r).1 < j
      have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        he0 ▸ Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hj ((Fin.ext h : j = ⟨0, hn⟩) ▸ h0))⟩⟩
      let r := T.max' hTne
      have hr_lt : (e r).1 < j := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
      by_cases hlast : r = Fin.last m
      · exact Or.inr (hlast ▸ hr_lt)
      · let r' : Fin m := ⟨r.1, lt_of_le_of_ne (Nat.le_sub_one_of_lt r.2)
          fun hv ↦ hlast (Fin.ext hv)⟩
        refine Or.inl ⟨r', hr_lt, ?_⟩
        have hnot : r'.succ ∉ T := fun hm' ↦ by
          have := Finset.le_max' T r'.succ hm'
          rw [Fin.le_def] at this; dsimp only [r', Fin.val_succ] at this; omega
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact lt_of_le_of_ne hnot fun h ↦ hj (h ▸ (e r'.succ).2)
    · rintro (⟨r, h1, h2⟩ | h1) hj
      · have hs1 : r.castSucc < e.symm ⟨j, hj⟩ :=
          e.lt_iff_lt.mp (by rw [OrderIso.apply_symm_apply]; exact h1)
        have hs2 : e.symm ⟨j, hj⟩ < r.succ :=
          e.lt_iff_lt.mp (by rw [OrderIso.apply_symm_apply]; exact h2)
        rw [Fin.lt_def] at hs1 hs2; simp at hs1 hs2; omega
      · have hs1 : Fin.last m < e.symm ⟨j, hj⟩ :=
          e.lt_iff_lt.mp (by rw [OrderIso.apply_symm_apply]; exact h1)
        exact absurd hs1 (not_lt_of_ge (Fin.le_last _))
  have hdisj_r : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S_r :=
    fun r₁ hr₁ r₂ hr₂ hne ↦ by
      change Disjoint (S_r r₁) (S_r r₂); rw [Finset.disjoint_left]; intro j hj₁ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_r] at hj₁ hj₂
      wlog h12 : r₁ < r₂ generalizing r₁ r₂
      · exact this r₂ hr₂ r₁ hr₁ hne.symm hj₂ hj₁ (lt_of_le_of_ne (not_lt.mp h12) hne.symm)
      have hle : (e r₁.succ).1 ≤ (e r₂.castSucc).1 :=
        e.le_iff_le.mpr (Fin.succ_le_castSucc_iff.mpr h12)
      exact absurd (hj₁.2.trans_le (hle.trans hj₂.1.le)) (lt_irrefl _)
  have hdisj_last : Disjoint (Finset.univ.biUnion S_r) S_last := by
    rw [Finset.disjoint_left]; intro j hj₁ hj₂
    obtain ⟨r, _, hjr⟩ := Finset.mem_biUnion.mp hj₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_r, S_last] at hjr hj₂
    have hle : (e r.succ).1 ≤ (e (Fin.last m)).1 := e.le_iff_le.mpr (Fin.le_last r.succ)
    exact absurd (hjr.2.trans_le (hle.trans hj₂.le)) (lt_irrefl _)
  have hcount_r : ∀ (r : Fin m) (j : Fin n), j ∈ S_r r → (I.filter (· ≤ j)).card = r.1 + 1 :=
    fun r j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_r] at hj
      rw [← Finset.card_fin (r.1 + 1)]
      refine Finset.card_bij (fun x hx ↦ ⟨(e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩).1, ?_⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective (Fin.ext (Fin.mk.inj h))))
        (fun s _ ↦ ⟨(e ⟨s.1, by omega⟩).1, Finset.mem_filter.mpr ⟨(e _).2, ?_⟩, by simp⟩)
      · by_contra hge; push Not at hge
        have hle : (e r.succ).1 ≤ (e (e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩)).1 :=
          e.le_iff_le.mpr (Fin.le_def.mpr hge)
        simp only [OrderIso.apply_symm_apply] at hle
        exact absurd (hle.trans (Finset.mem_filter.mp hx).2) (not_le_of_gt hj.2)
      · have hle : (e ⟨s.1, by omega⟩).1 ≤ (e r.castSucc).1 :=
          e.le_iff_le.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ s.2))
        exact hle.trans hj.1.le
  have hcount_last : ∀ j ∈ S_last, (I.filter (· ≤ j)).card = m + 1 := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_last] at hj
    have hfull : I.filter (· ≤ j) = I := Finset.filter_eq_self.mpr fun x hx ↦ by
      have hle : (e (e.symm ⟨x, hx⟩)).1 ≤ (e (Fin.last m)).1 := e.le_iff_le.mpr (Fin.le_last _)
      simp only [OrderIso.apply_symm_apply] at hle; exact hle.trans hj.le
    rw [hfull, hm]
  have hcard_Sr : ∀ r : Fin m, (S_r r).card = i_ord r.succ - i_ord r.castSucc - 1 := fun r ↦ by
    rw [show i_ord r.succ - i_ord r.castSucc - 1 =
        (Finset.Ioo (e r.castSucc).1.1 (e r.succ).1.1).card by
      rw [Nat.card_Ioo]; dsimp only [i_ord]; omega]
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ioo.mpr (by simpa [S_r] using hj)) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_Ioo.mp ha).2.trans (e r.succ).1.2⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_Ioo.mp ha).1,
          Fin.lt_def.mpr (Finset.mem_Ioo.mp ha).2⟩, rfl⟩)
  have hcard_Slast : S_last.card = n - i_ord (Fin.last m) := by
    rw [show n - i_ord (Fin.last m) = (Finset.Ioo (e (Fin.last m)).1.1 n).card by
      rw [Nat.card_Ioo]; dsimp only [i_ord]; omega]
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ioo.mpr ⟨by simpa [S_last] using hj, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_Ioo.mp ha).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_Ioo.mp ha).1⟩, rfl⟩)
  have hprod : ∏ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card =
      (∏ r : Fin m, (r.1 + 1) ^ (i_ord r.succ - i_ord r.castSucc - 1)) *
        (m + 1) ^ (n - i_ord (Fin.last m)) := by
    rw [hpart, Finset.prod_union hdisj_last, Finset.prod_biUnion hdisj_r]; congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Finset.prod_congr rfl (fun j hj ↦ hcount_r r j hj), Finset.prod_const, hcard_Sr r]
    · rw [Finset.prod_congr rfl (fun j hj ↦ hcount_last j hj), Finset.prod_const, hcard_Slast]
  have hfact : I.card.factorial = (∏ r : Fin m, (r.1 + 1)) * (m + 1) := by
    rw [hm, ← Finset.prod_range_add_one_eq_factorial, ← Fin.prod_univ_eq_prod_range,
      Fin.prod_univ_castSucc]; rfl
  rw [hprod, hfact, mul_assoc, mul_left_comm (m + 1), ← mul_assoc, ← Finset.prod_mul_distrib]
  have hpow : (∏ r : Fin m, (r.1 + 1) * (r.1 + 1) ^ (i_ord r.succ - i_ord r.castSucc - 1)) *
      ((m + 1) * (m + 1) ^ (n - i_ord (Fin.last m))) =
      (∏ r : Fin m, (r.1 + 1) ^ (i_ord r.succ - i_ord r.castSucc)) *
        (m + 1) ^ (n + 1 - i_ord (Fin.last m)) := by
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hlt := Fin.lt_def.mp (e.lt_iff_lt.mpr (Fin.castSucc_lt_succ (i := r)))
      rw [← pow_succ']; congr 1; dsimp only [i_ord]; omega
    · rw [← pow_succ']; congr 1; dsimp only [i_ord]; have := (e (Fin.last m)).1.2; omega
  rw [hpow]; congr 1
  · refine Finset.prod_bij (fun r _ ↦ ⟨r.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun s _ ↦ ⟨⟨s.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun r _ ↦ ?_
    dsimp only [i_ord]
    have h1 := he_eq r.succ (by dsimp; omega); have h2 := he_eq r.castSucc (by dsimp; omega)
    dsimp only [Fin.val_succ, Fin.val_castSucc] at h1 h2; rw [← h1, ← h2]
  · have hm' : m + 1 = k := hm.symm; rw [hm']; congr 2
    have hlast_eq := he_eq (Fin.last m) (by dsimp [Fin.last]; omega)
    dsimp only [Fin.val_last] at hlast_eq
    have hfin : (⟨m, by omega⟩ : Fin k) =
        ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hfin] at hlast_eq; exact hlast_eq.symm

/-- Ordered-gap power formula for `(classicalOutcomeSet n I).card` when `⟨0, hn⟩ ∈ I` and
`2 ≤ I.card`, starting the product at base `2`. -/
theorem card_classicalOutcomeSet_pow_two {n : ℕ} (hn : 0 < n) {I : Finset (Fin n)}
    (h0 : ⟨0, hn⟩ ∈ I) (hk2 : 2 ≤ I.card) :
    let k := I.card
    let i_ord : Fin k → ℕ := fun r ↦ (I.orderIsoOfFin rfl r).1 + 1
    (classicalOutcomeSet n I).card =
      (∏ r : Fin (k - 2),
          (r.1 + 2) ^ (i_ord ⟨r.1 + 2, by omega⟩ - i_ord ⟨r.1 + 1, by omega⟩)) *
        k ^ (n - (i_ord ⟨k - 1, by omega⟩ - 1)) := by
  extract_lets k i_ord; rw [card_classicalOutcomeSet_pow hn h0]
  change (∏ r : Fin (k - 1), (r.1 + 1) ^
      (i_ord ⟨r.1 + 1, Nat.add_lt_of_lt_sub r.2⟩ -
        i_ord ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le k 1)⟩)) *
      k ^ (n + 1 - i_ord ⟨k - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩) Nat.one_pos⟩) = _
  congr 1
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
    let e : Fin (k - 1) ≃ Fin (m + 1) := finCongr hm
    let e2 : Fin (k - 2) ≃ Fin m := finCongr (by omega : k - 2 = m)
    rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
    have h0_pow : ((e.symm 0).1 + 1) ^
        (i_ord ⟨(e.symm 0).1 + 1, Nat.add_lt_of_lt_sub (e.symm 0).2⟩ -
          i_ord ⟨(e.symm 0).1, lt_of_lt_of_le (e.symm 0).2 (Nat.sub_le k 1)⟩) = 1 := by
      convert one_pow _ using 2; simp [e]
    rw [h0_pow, one_mul, ← Equiv.prod_comp e2.symm]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hr1 : (e.symm r.succ).1 = r.1 + 1 := by simp [e]
    have hr2 : (e2.symm r).1 = r.1 := by simp [e2]
    have h1 : i_ord ⟨(e.symm r.succ).1 + 1, Nat.add_lt_of_lt_sub (e.symm r.succ).2⟩ =
        i_ord ⟨(e2.symm r).1 + 2, by omega⟩ := congrArg i_ord (Fin.ext (by dsimp only; omega))
    have h2 : i_ord ⟨(e.symm r.succ).1, lt_of_lt_of_le (e.symm r.succ).2 (Nat.sub_le k 1)⟩ =
        i_ord ⟨(e2.symm r).1 + 1, by omega⟩ := congrArg i_ord (Fin.ext (by dsimp only; omega))
    rw [h1, h2, show (e.symm r.succ).1 + 1 = (e2.symm r).1 + 2 by omega]
  · congr 1; change n + 1 - i_ord ⟨k - 1, by omega⟩ = n - (i_ord ⟨k - 1, by omega⟩ - 1)
    dsimp only [i_ord]; have := (I.orderIsoOfFin rfl ⟨k - 1, by omega⟩).1.2; omega

/-- For `n = 5` and `I = {0, 3}`, `(classicalOutcomeSet 5 {0, 3}).card = 4`. -/
theorem example_classicalOutcomeSet_5_0_3 :
    (classicalOutcomeSet 5 ({0, 3} : Finset (Fin 5))).card = 4 := by
  rw [card_classicalOutcomeSet (by decide : 0 < 5)]; decide

end Enumeration

/-! ### Prefix lucky set `I = {0, ..., k - 1}` (Theorem 2.4 and Corollary 2.4.1) -/

section PrefixLucky

/-- Given `J : Finset (Fin n)`, `blockGapSizes J` lists the `J.card` run-interior gap counts
`(j_{r+1} - j_r - 1, ..., n - 1 - j_{k-1})` between consecutive elements of `J` and the end of
`Fin n`. -/
def blockGapSizes {n : ℕ} (J : Finset (Fin n)) (r : Fin J.card) : ℕ :=
  let e := J.orderIsoOfFin rfl
  if hr : r.1 + 1 < J.card then (e ⟨r.1 + 1, hr⟩).1.1 - (e r).1.1 - 1 else n - 1 - (e r).1.1

/-- Definitional unfolding of `blockGapSizes`. -/
theorem blockGapSizes_def {n : ℕ} (J : Finset (Fin n)) (r : Fin J.card) :
    blockGapSizes J r =
      let e := J.orderIsoOfFin rfl
      if hr : r.1 + 1 < J.card then (e ⟨r.1 + 1, hr⟩).1.1 - (e r).1.1 - 1
      else n - 1 - (e r).1.1 := by rfl

private def gapsOf {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) (r : Fin k) : ℕ :=
  let e := J.orderIsoOfFin hJ
  if hr : r.1 + 1 < k then (e ⟨r.1 + 1, hr⟩).1.1 - (e r).1.1 - 1 else n - 1 - (e r).1.1

private lemma multinomial_blockGapSizes_eq_gapsOf {n k : ℕ} {J : Finset (Fin n)}
    (hJ : J.card = k) :
    Nat.multinomial Finset.univ (blockGapSizes J) =
      Nat.multinomial Finset.univ (gapsOf J hJ) := by subst hJ; rfl

private lemma index_le_orderIsoOfFin {n k : ℕ} {J : Finset (Fin n)} (hJ : J.card = k)
    (r : Fin k) : r.1 ≤ (J.orderIsoOfFin hJ r).1.1 := by
  have haux : ∀ (a : ℕ) (ha : a < k), a ≤ (J.orderIsoOfFin hJ ⟨a, ha⟩).1.1 := fun a ↦ by
    induction a with
    | zero => intro _; exact Nat.zero_le _
    | succ a ih =>
      intro ha; have ha' := ih (Nat.lt_of_succ_lt ha)
      have hlt : (J.orderIsoOfFin hJ ⟨a, Nat.lt_of_succ_lt ha⟩).1.1 <
          (J.orderIsoOfFin hJ ⟨a + 1, ha⟩).1.1 :=
        Fin.lt_def.mp ((J.orderIsoOfFin hJ).lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self a)))
      omega
  exact haux r.1 r.2

private lemma sum_gapsOf {n m : ℕ} {J : Finset (Fin n)} (hJ : J.card = m + 1)
    (h0 : ⟨0, lt_of_lt_of_le (Nat.succ_pos m) (by
      have := Finset.card_le_univ J; simp only [Fintype.card_fin] at this; omega)⟩ ∈ J) :
    ∑ r : Fin (m + 1), gapsOf J hJ r = n - (m + 1) := by
  let e := J.orderIsoOfFin hJ
  have hn : 0 < n := by
    have := Finset.card_le_univ J; simp only [Fintype.card_fin] at this; omega
  have he0 : (e 0).1.1 = 0 := by
    have hle : e 0 ≤ e (e.symm ⟨⟨0, hn⟩, h0⟩) := e.le_iff_le.mpr (Fin.zero_le _)
    rw [OrderIso.apply_symm_apply] at hle; exact Nat.eq_zero_of_le_zero (Fin.le_def.mp hle)
  have htel : ∀ (p : ℕ) (hp : p < m + 1),
      (∑ r ∈ Finset.univ.filter fun r : Fin (m + 1) ↦ r.1 < p, gapsOf J hJ r) =
        (e ⟨p, hp⟩).1.1 - p := fun p ↦ by
    induction p with
    | zero => intro hp; simp [he0]
    | succ p ih =>
      intro hp; have hp' : p < m + 1 := Nat.lt_of_succ_lt hp
      have hsplit : (Finset.univ.filter fun r : Fin (m + 1) ↦ r.1 < p + 1) =
          insert ⟨p, hp'⟩ (Finset.univ.filter fun r : Fin (m + 1) ↦ r.1 < p) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih hp']
      have hgap : gapsOf J hJ ⟨p, hp'⟩ = (e ⟨p + 1, hp⟩).1.1 - (e ⟨p, hp'⟩).1.1 - 1 := by
        simp [gapsOf, hp, e]
      have hlt_e : (e ⟨p, hp'⟩).1.1 < (e ⟨p + 1, hp⟩).1.1 :=
        Fin.lt_def.mp (e.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self p)))
      have hge_p : p ≤ (e ⟨p, hp'⟩).1.1 := index_le_orderIsoOfFin hJ ⟨p, hp'⟩
      rw [hgap]; omega
  rw [Fin.sum_univ_castSucc]
  have hcast : ∑ i : Fin m, gapsOf J hJ i.castSucc =
      ∑ r ∈ Finset.univ.filter fun r : Fin (m + 1) ↦ r.1 < m, gapsOf J hJ r :=
    Finset.sum_bij (fun i _ ↦ i.castSucc)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
      (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hcast, htel m (Nat.lt_succ_self m)]
  change (e (Fin.last m)).1.1 - m + gapsOf J hJ (Fin.last m) = n - (m + 1)
  have hlast : gapsOf J hJ (Fin.last m) = n - 1 - (e (Fin.last m)).1.1 := by simp [gapsOf, e]
  have hge_m : m ≤ (e (Fin.last m)).1.1 := index_le_orderIsoOfFin hJ (Fin.last m)
  have hlt_n : (e (Fin.last m)).1.1 < n := (e (Fin.last m)).1.2
  rw [hlast]; omega

/-- For `1 ≤ k ≤ n` and the prefix lucky set `I = {0, ..., k - 1}`,
`(classicalOutcomeSet n I).card = k.factorial * k ^ (n - k)`. -/
theorem card_classicalOutcomeSet_Iio {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (classicalOutcomeSet n (Finset.univ.filter fun j : Fin n ↦ j.1 < k)).card =
      k.factorial * k ^ (n - k) := by
  let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn
  have hIcard : I.card = k := by
    rw [← Finset.card_range k]
    exact Finset.card_bij (fun j _ ↦ j.1)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hkn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [card_classicalOutcomeSet hn I, hIcard]; congr 1
  have hprod : ∀ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card = k := fun j hj ↦ by
    have hj_not : ¬ j.1 < k := by simpa [I] using (Finset.mem_sdiff.mp hj).2
    have hfull : I.filter (· ≤ j) = I := Finset.filter_eq_self.mpr fun x hx ↦
      Fin.le_def.mpr (by have := (Finset.mem_filter.mp hx).2; omega)
    rw [hfull, hIcard]
  rw [Finset.prod_congr rfl hprod, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, hIcard]

/-- Summing `k! * multinomial (blockGapSizes J)` over all `k`-element subsets `J ⊆ Fin n`
containing `0` equals `k! * k ^ (n - k)`. -/
theorem sum_multinomial_powersetCard_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (∑ J ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun J ↦ ⟨0, lt_of_lt_of_le hk1 hkn⟩ ∈ J),
        k.factorial * Nat.multinomial Finset.univ (blockGapSizes J)) =
      k.factorial * k ^ (n - k) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let hn : 0 < n := lt_of_lt_of_le hk1 hkn
  let P := Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) (n - (m + 1))
  rw [← Finset.mul_sum]; congr 1
  have hpow : (m + 1) ^ (n - (m + 1)) = ∑ d ∈ P, Nat.multinomial Finset.univ d := by
    simpa [P] using Finset.sum_pow_eq_sum_piAntidiag
      (Finset.univ : Finset (Fin (m + 1))) (fun _ ↦ (1 : ℕ)) (n - (m + 1))
  rw [hpow]
  refine Finset.sum_bij
    (fun J hJ ↦ gapsOf J (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2)
    (fun J hJ ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_) (fun d hd ↦ ?_) (fun J hJ ↦ ?_)
  · have hJ' := Finset.mem_filter.mp hJ
    exact Finset.mem_piAntidiag.mpr
      ⟨sum_gapsOf (Finset.mem_powersetCard.mp hJ'.1).2 hJ'.2, fun _ _ ↦ Finset.mem_univ _⟩
  · have hJ₁' := Finset.mem_filter.mp hJ₁; have hJ₂' := Finset.mem_filter.mp hJ₂
    let e₁ := J₁.orderIsoOfFin (Finset.mem_powersetCard.mp hJ₁'.1).2
    let e₂ := J₂.orderIsoOfFin (Finset.mem_powersetCard.mp hJ₂'.1).2
    have he_eq : ∀ r : Fin (m + 1), (e₁ r).1 = (e₂ r).1 := fun r ↦ by
      induction r using Fin.induction with
      | zero =>
        have h1 : (e₁ 0).1 ≤ ⟨0, hn⟩ := by
          have := e₁.le_iff_le.mpr (Fin.zero_le (e₁.symm ⟨⟨0, hn⟩, hJ₁'.2⟩))
          rwa [OrderIso.apply_symm_apply] at this
        have h2 : (e₂ 0).1 ≤ ⟨0, hn⟩ := by
          have := e₂.le_iff_le.mpr (Fin.zero_le (e₂.symm ⟨⟨0, hn⟩, hJ₂'.2⟩))
          rwa [OrderIso.apply_symm_apply] at this
        exact (le_antisymm h1 (Fin.le_def.mpr (Nat.zero_le _))).trans
          (le_antisymm h2 (Fin.le_def.mpr (Nat.zero_le _))).symm
      | succ r ih =>
        apply Fin.ext
        have hgap := congrFun heq r.castSucc
        have hr_lt : r.castSucc.1 + 1 < m + 1 := Nat.succ_lt_succ r.2
        simp only [gapsOf, hr_lt, ↓reduceDIte] at hgap
        change (e₁ r.succ).1.1 - (e₁ r.castSucc).1.1 - 1 =
          (e₂ r.succ).1.1 - (e₂ r.castSucc).1.1 - 1 at hgap
        have hlt₁ := Fin.lt_def.mp (e₁.lt_iff_lt.mpr (Fin.castSucc_lt_succ (i := r)))
        have hlt₂ := Fin.lt_def.mp (e₂.lt_iff_lt.mpr (Fin.castSucc_lt_succ (i := r)))
        have hih := congrArg Fin.val ih
        change (e₁ r.castSucc).1.1 = (e₂ r.castSucc).1.1 at hih
        change (e₁ r.succ).1.1 = (e₂ r.succ).1.1; omega
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [← show (e₁ (e₁.symm ⟨x, hx⟩)).1 = x by simp, he_eq]; exact (e₂ _).2
    · rw [← show (e₂ (e₂.symm ⟨x, hx⟩)).1 = x by simp, ← he_eq]; exact (e₁ _).2
  · obtain ⟨hd_sum, _⟩ := Finset.mem_piAntidiag.mp hd
    let pos : Fin (m + 1) → ℕ := fun r ↦ r.1 + ∑ s ∈ Finset.univ.filter (· < r), d s
    have hpos_lt : ∀ r : Fin (m + 1), pos r < n := fun r ↦ by
      have hle_sum : ∑ s ∈ Finset.univ.filter (· < r), d s ≤ ∑ s : Fin (m + 1), d s :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [hd_sum] at hle_sum; have hr_le : r.1 ≤ m := Nat.le_sub_one_of_lt r.2
      dsimp only [pos]; omega
    let emb : Fin (m + 1) → Fin n := fun r ↦ ⟨pos r, hpos_lt r⟩
    have hemb_mono : StrictMono emb := fun r₁ r₂ h12 ↦ by
      have hsub : (Finset.univ.filter (· < r₁)) ⊆ (Finset.univ.filter (· < r₂)) := fun s hs ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.trans h12⟩
      have hsum_le := Finset.sum_le_sum_of_subset hsub (f := d)
      exact Fin.lt_def.mpr (by dsimp only [emb, pos]; omega)
    let J := (Finset.univ : Finset (Fin (m + 1))).image emb
    have hJc : J.card = m + 1 := by
      rw [Finset.card_image_of_injective _ hemb_mono.injective,
        Finset.card_univ, Fintype.card_fin]
    have h0J : ⟨0, hn⟩ ∈ J :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext (by simp [emb, pos])⟩
    refine ⟨J, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJc⟩, h0J⟩, ?_⟩
    have he_eq : emb = J.orderEmbOfFin hJc :=
      Finset.orderEmbOfFin_unique hJc (fun r ↦ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        hemb_mono
    funext r; dsimp only [gapsOf]; split_ifs with hr
    · rw [Finset.coe_orderIsoOfFin_apply, Finset.coe_orderIsoOfFin_apply, ← he_eq]
      dsimp only [emb, pos]
      have hsub : (Finset.univ.filter fun s : Fin (m + 1) ↦ s < ⟨r.1 + 1, hr⟩) =
          insert r (Finset.univ.filter fun s : Fin (m + 1) ↦ s < r) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff]; omega
      rw [hsub, Finset.sum_insert (by simp)]; omega
    · rw [Finset.coe_orderIsoOfFin_apply, ← he_eq]; dsimp only [emb, pos]
      have hreq : r = Fin.last m := Fin.ext (by have := r.2; dsimp only [Fin.val_last]; omega)
      have hcompl : (Finset.univ.filter fun s : Fin (m + 1) ↦ s < r) ∪ {r} = Finset.univ := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true, Fin.lt_def, Fin.ext_iff]; omega
      have hsum_split := Finset.sum_union
        (by simp : Disjoint (Finset.univ.filter fun s : Fin (m + 1) ↦ s < r) {r}) (f := d)
      rw [hcompl, Finset.sum_singleton, hd_sum] at hsum_split
      have hr_val : r.1 = m := by simp [hreq]
      omega
  · exact multinomial_blockGapSizes_eq_gapsOf
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2

/-- For `1 ≤ k ≤ n` and `I = {0, ..., k - 1}`, `(classicalOutcomeSet n I).card` equals the
multinomial sum of `k! * multinomial (blockGapSizes J)` over `k`-element subsets `J ⊆ Fin n`
containing `0`. -/
theorem card_classicalOutcomeSet_Iio_eq_sum_multinomial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (classicalOutcomeSet n (Finset.univ.filter fun j : Fin n ↦ j.1 < k)).card =
      ∑ J ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun J ↦ ⟨0, lt_of_lt_of_le hk1 hkn⟩ ∈ J),
        k.factorial * Nat.multinomial Finset.univ (blockGapSizes J) := by
  rw [card_classicalOutcomeSet_Iio hk1 hkn, sum_multinomial_powersetCard_eq hk1 hkn]

/-- For `n = 5` and `I = {0, 1, 2}`, `(classicalOutcomeSet 5 I).card = 54`. -/
theorem example_classicalOutcomeSet_5_3 :
    (classicalOutcomeSet 5 (Finset.univ.filter fun j : Fin 5 ↦ j.1 < 3)).card = 54 := by
  rw [card_classicalOutcomeSet_Iio (by decide : 1 ≤ 3) (by decide : 3 ≤ 5)]; decide
end PrefixLucky
end Papers.arxiv_2508_13917
