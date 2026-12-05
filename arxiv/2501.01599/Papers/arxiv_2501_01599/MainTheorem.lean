module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.Defs
public import Papers.arxiv_2501_01599.MainTheoremRefutation
public import Papers.arxiv_2501_01599.Tools
public import Papers.arxiv_2501_01599.MonotoneFibers
public import Papers.arxiv_2501_01599.SymmetricCycles
public import Mathlib.Tactic.FinCases

/-!
# Main Theorems of `arXiv:2501.01599` (Sections 1 & 3)

This module unifies and exports the complete Section 1 & Section 3 formalization of
`"Reflexive Digraph Reconfiguration by Orientation Strings"` (`arXiv:2501.01599`),
strictly inside `namespace Papers.arxiv_2501_01599`:

- **Section 1 & 3 Foundations**: `fact_1_1_symmetric_cycles`, `fact_1_3_wind_invariance`,
  `fact_1_4_monotone_wind_one`, `fact_1_5_monotone_wind_w`, `remark_1_2_wind_scaling`,
  `remark_1_4_reverse_wind`, `fact_3_1_mon_zero_iso`, `fact_3_5_mon_fiber_connected`,
  `fact_3_6_mon_red_easy`, and `prop_3_7_mon_reduction`.
- **Repaired `Theorem 1.3` (`theorem_1_3_repaired`)** and its 5 component cases
  (`theorem_1_3_wind_zero`, `theorem_1_3_cyclic_case`, `theorem_1_3_noncyclic_case`,
  `theorem_1_3_exceptional_case`, `theorem_1_3_empty_case`). Note the indexing convention:
  in 0-based `ZMod s`, the next symbol after `σ^i(√D)` (`i : ZMod s`) is `(rootY i)`, matching
  `y_{i+1}` in 1-based notation (`main.tex:314, 320-322`) and `y_i` in 0-based notation
  (`main.tex:548, 572, 584`).
- **Case-2 Refutation & Counterexamples**: re-exports `Theorem1_3LiteralStatement`,
  `standing_hypotheses_nonvacuous`, `theorem_1_3_counterexample_r_gt_1`, and
  `theorem_1_3_refuted` (`0`-`sorry`, standard Lean axioms only), together with
  `theorem_1_3_counterexample_r_eq_1` (exhibiting `r = 1` counterexamples for `m = n = 4`
  and `m = 6 > n = 5`).
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-- **Repaired Theorem 1.3 (`\label{thm:wind_components}`, `main.tex:313-330`)**:
For reflexive digraph cycles `C` (`3 ≤ m`) and `D = (√D)^r` (`3 ≤ n`, `4 ≤ n` or directed
`3`-cycle, so `D` is non-contractible), with `s = primitivePeriod y`, `r = n / s`, and
`R = maxRepeatR x y`:
1. If `w = 0`, `Hom_0(C, D)` consists of a single cyclic component containing a copy of `D`.
2. In the exceptional case (`D` symmetric and `C` directed) with `0 < w * r ≤ R`,
   `Hom_w(C, D)` consists of a single cyclic component.
3. Outside the exceptional case:
   - if `0 < w` and (`w * r < R` or (`w * r = R` and `shiftExtendSet = Finset.univ`)),
     `Hom_w(C, D)` consists of a single cyclic component;
   - if `0 < w`, `w * r = R`, and `shiftExtendSet ≠ Finset.univ`, `Hom_w(C, D)` is NOT cyclic
     and has `r * #{i : ZMod s | σ^i(√D)^(wr) ≤* C ∧ σ^i(√D)^(wr) y_{i+1} ≰* C}` connected
     components (using 0-based indexing `y_i` for 1-based `y_{i+1}`).
4. If `R < w * r`, `Hom_w(C, D)` is empty. -/
theorem theorem_1_3_repaired {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (w : ℕ) :
    let s := primitivePeriod y
    let r := n / s
    let R := maxRepeatR x y
    let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
    (w = 0 →
      Nonempty (homWindSubgraph x y 0).WCC ∧
      Subsingleton (homWindSubgraph x y 0).WCC ∧
      IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = 0} ∧
      Nonempty ((monZeroSubgraph x y).Iso (reflexiveCycle n y))) ∧
    (((∀ j : ZMod n, y j = .sym) ∧ ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd))) →
      0 < w → w * r ≤ R →
      Nonempty (homWindSubgraph x y w).WCC ∧
      Subsingleton (homWindSubgraph x y w).WCC ∧
      IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w}) ∧
    (¬ ((∀ j : ZMod n, y j = .sym) ∧
        ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd))) →
      (0 < w → (w * r < R ∨ (w * r = R ∧ shiftExtendSet x y w r = Finset.univ)) →
        Nonempty (homWindSubgraph x y w).WCC ∧
        Subsingleton (homWindSubgraph x y w).WCC ∧
        IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w}) ∧
      (0 < w → w * r = R → shiftExtendSet x y w r ≠ Finset.univ →
        Nat.card (homWindSubgraph x y w).WCC =
          r * (Finset.univ.filter fun i : ZMod s ↦
            SubwordStar (fun k : Fin (w * r * s) ↦ shiftStr i rootY (k.val : ZMod s))
              (fun k : Fin m ↦ x (k.val : ZMod m)) ∧
            i ∉ shiftExtendSet x y w r).card ∧
        ¬ IsCyclicSubgraph
          {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w})) ∧
    (R < w * r →
      IsEmpty {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = w}) := by
  refine ⟨fun hw0 ↦ ?_, fun ⟨hys, hxdir⟩ hw hle ↦ ?_, fun hnonexc ↦ ⟨?_, ?_⟩, ?_⟩
  · subst hw0; exact theorem_1_3_wind_zero hm hn x y hnc
  · exact theorem_1_3_exceptional_case hm hn x y hnc hys hxdir hw hle
  · intro hw hcond; exact theorem_1_3_cyclic_case hm hn x y hnc hw hcond
  · intro hw heq hnot; exact theorem_1_3_noncyclic_case hm hn x y hnc hnonexc hw heq hnot
  · intro hlt; exact theorem_1_3_empty_case hm hn x y hnc w hlt

private lemma card_filter_period_eq {m n : ℕ} [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    {s : ℕ} [NeZero s] (hs : primitivePeriod y = s) :
    (Finset.univ.filter fun i : ZMod (primitivePeriod y) ↦
      SubwordStar (fun k : Fin (1 * (n / primitivePeriod y) * primitivePeriod y) ↦
        shiftStr i (fun j ↦ y (j.val : ZMod n)) (k.val : ZMod (primitivePeriod y)))
        (fun k : Fin m ↦ x (k.val : ZMod m)) ∧
      i ∉ shiftExtendSet x y 1 (n / primitivePeriod y)).card =
    (Finset.univ.filter fun i : ZMod s ↦
      SubwordStar (fun k : Fin (1 * (n / s) * s) ↦
        shiftStr i (fun j : ZMod s ↦ y (j.val : ZMod n)) (k.val : ZMod s))
        (fun k : Fin m ↦ x (k.val : ZMod m)) ∧
      i ∉ shiftExtendSetWith (s := s) x y 1 (n / s)).card := by
  subst hs
  rfl

private lemma primitivePeriod_y4CE :
    let y4 : ZMod 4 → OrientationSym := fun i ↦ if i = 3 then .bwd else .fwd
    primitivePeriod y4 = 4 := by
  intro y4
  rw [primitivePeriod_def, Nat.find_eq_iff]
  refine ⟨⟨by decide, fun j ↦ ?_⟩, fun k hk ⟨_, hper⟩ ↦ ?_⟩
  · have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
    rw [h4, add_zero]
  · have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl
    · exact absurd (hper 2) (by decide)
    · exact absurd (hper 1) (by decide)
    · exact absurd (hper 0) (by decide)

private lemma primitivePeriod_y5CE' : primitivePeriod y5CE = 5 := by
  rw [primitivePeriod_def, Nat.find_eq_iff]
  refine ⟨⟨by decide, fun j ↦ ?_⟩, fun k hk ⟨_, hper⟩ ↦ ?_⟩
  · have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
    rw [h5, add_zero]
  · have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact absurd (hper 2) (by decide)
    · exact absurd (hper 1) (by decide)
    · exact absurd (hper 0) (by decide)
    · exact absurd (hper 0) (by decide)

/-- Explicit counterexamples with `r = 1` (`primitivePeriod y = n`) refuting literal
`Theorem 1.3(3)`:
1. For `C = D = +++-` (`m = n = 4, s = 4, r = 1, w = 1, R = 1`), `Finset.univ \ Γ` has size `4`,
   yet `Hom_1(C, D)` has `1` connected component (`1 ≠ 4`).
2. For `C = +++--+` (`m = 6`) and `D = +++--` (`n = 5, s = 5, r = 1, w = 1, R = 1`),
   `Finset.univ \ Γ` has size `4`, yet `Hom_1(C, D)` has `1` connected component (`1 ≠ 4`). -/
theorem theorem_1_3_counterexample_r_eq_1 :
    (let y4 : ZMod 4 → OrientationSym := fun i ↦ if i = 3 then .bwd else .fwd
     (Finset.univ \ shiftExtendSet y4 y4 1 (4 / primitivePeriod y4)).card = 4 ∧
     Nat.card (homWindSubgraph y4 y4 1).WCC = 1) ∧
    ((Finset.univ \ shiftExtendSet x6CE y5CE 1 (5 / primitivePeriod y5CE)).card = 4 ∧
     Nat.card (homWindSubgraph x6CE y5CE 1).WCC = 1) := by
  constructor
  · intro y4
    have hp4 : primitivePeriod y4 = 4 := primitivePeriod_y4CE
    have hR4 : maxRepeatR y4 y4 = 1 := by
      rw [maxRepeatR_eq_with y4 y4 hp4, maxRepeatRWith_def]
      apply le_antisymm
      · refine Finset.sup_le fun R _ ↦ ?_
        split_ifs with h
        · by_contra hgt
          have h2 : 2 ≤ R := by omega
          rcases h with ⟨_, α, _⟩
          have hle : R * 4 ≤ 4 := by
            simpa [Fintype.card_fin] using Fintype.card_le_of_injective α α.injective
          omega
        · exact Nat.zero_le _
      · refine Finset.le_sup_of_le (b := 1) (Finset.mem_range.mpr (by decide)) ?_
        have h1 : SubwordStar (fun k : Fin (1 * 4) ↦
            shiftStr (0 : ZMod 4) (fun j : ZMod 4 ↦ y4 (j.val : ZMod 4)) (k.val : ZMod 4))
            (fun k : Fin 4 ↦ y4 (k.val : ZMod 4)) :=
          ⟨OrderEmbedding.ofStrictMono id (fun _ _ h ↦ h), fun k ↦ by fin_cases k <;> decide⟩
        rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd ⟨0, h1⟩ hn')]
    have hemp4 : shiftExtendSetWith (s := 4) y4 y4 1 (4 / 4) = ∅ := by
      ext i; simp only [mem_shiftExtendSetWith, Finset.notMem_empty, iff_false]
      rintro ⟨α, _⟩
      have hle : 1 * (4 / 4) * 4 + 1 ≤ 4 := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective α α.injective
      omega
    have hdiff4 : (Finset.univ \ shiftExtendSet y4 y4 1 (4 / primitivePeriod y4)).card = 4 := by
      rw [card_sdiff_shiftExtendSet_eq y4 y4 1 (4 / primitivePeriod y4) hp4, hp4, hemp4]
      rw [Finset.sdiff_empty, Finset.card_univ, ZMod.card]
    have hnc4 : 4 ≤ 4 ∨ (4 = 3 ∧ ((∀ j, y4 j = .fwd) ∨ (∀ j, y4 j = .bwd))) := .inl (by decide)
    have hnonexc4 : ¬ ((∀ j : ZMod 4, y4 j = .sym) ∧
        ((∀ i : ZMod 4, y4 i = .fwd) ∨ (∀ i : ZMod 4, y4 i = .bwd))) := by decide
    have hnot_all4 : shiftExtendSet y4 y4 1 (4 / primitivePeriod y4) ≠ Finset.univ := by
      intro hu
      have h0 : (Finset.univ \ shiftExtendSet y4 y4 1 (4 / primitivePeriod y4)).card = 0 := by
        rw [hu, Finset.sdiff_self, Finset.card_empty]
      omega
    have hres := theorem_1_3_noncyclic_case (by decide) (by decide) y4 y4 hnc4 hnonexc4
      (le_refl 1) (by rw [hp4, hR4]) hnot_all4
    have hcard_eq := hres.1
    have hr1 : 4 / primitivePeriod y4 = 1 := by rw [hp4]
    have h_filt4 : (Finset.univ.filter fun i : ZMod 4 ↦
        SubwordStar (fun k : Fin (1 * (4 / 4) * 4) ↦
          shiftStr i (fun j : ZMod 4 ↦ y4 (j.val : ZMod 4)) (k.val : ZMod 4))
          (fun k : Fin 4 ↦ y4 (k.val : ZMod 4)) ∧
        i ∉ shiftExtendSetWith (s := 4) y4 y4 1 (4 / 4)) = {(0 : ZMod 4)} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hemp4, Finset.mem_singleton]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
      rcases hi with rfl | rfl | rfl | rfl
      · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨OrderEmbedding.ofStrictMono
            (fun k : Fin (1 * (4 / 4) * 4) ↦ ⟨k.val, by have := k.isLt; omega⟩)
            (fun _ _ h ↦ h),
          fun k ↦ by fin_cases k <;> decide⟩, Finset.notMem_empty _⟩⟩
      · refine ⟨fun ⟨⟨α, hα⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
        let f0 : Fin (1 * (4 / 4) * 4) := ⟨0, by decide⟩
        let f1 : Fin (1 * (4 / 4) * 4) := ⟨1, by decide⟩
        let f2 : Fin (1 * (4 / 4) * 4) := ⟨2, by decide⟩
        let f3 : Fin (1 * (4 / 4) * 4) := ⟨3, by decide⟩
        have h01 := Fin.lt_def.mp (α.strictMono (by decide : f0 < f1))
        have h12 := Fin.lt_def.mp (α.strictMono (by decide : f1 < f2))
        have h23 := Fin.lt_def.mp (α.strictMono (by decide : f2 < f3))
        have h3lt := (α f3).isLt
        have h2 := hα f2
        rw [show α f2 = (⟨2, by decide⟩ : Fin 4) from
          Fin.ext (show (α f2).val = 2 by omega)] at h2
        revert h2; decide
      · refine ⟨fun ⟨⟨α, hα⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
        let f0 : Fin (1 * (4 / 4) * 4) := ⟨0, by decide⟩
        let f1 : Fin (1 * (4 / 4) * 4) := ⟨1, by decide⟩
        let f2 : Fin (1 * (4 / 4) * 4) := ⟨2, by decide⟩
        let f3 : Fin (1 * (4 / 4) * 4) := ⟨3, by decide⟩
        have h01 := Fin.lt_def.mp (α.strictMono (by decide : f0 < f1))
        have h12 := Fin.lt_def.mp (α.strictMono (by decide : f1 < f2))
        have h23 := Fin.lt_def.mp (α.strictMono (by decide : f2 < f3))
        have h3lt := (α f3).isLt
        have h1' := hα f1
        rw [show α f1 = (⟨1, by decide⟩ : Fin 4) from
          Fin.ext (show (α f1).val = 1 by omega)] at h1'
        revert h1'; decide
      · refine ⟨fun ⟨⟨α, hα⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
        let f0 : Fin (1 * (4 / 4) * 4) := ⟨0, by decide⟩
        let f1 : Fin (1 * (4 / 4) * 4) := ⟨1, by decide⟩
        let f2 : Fin (1 * (4 / 4) * 4) := ⟨2, by decide⟩
        let f3 : Fin (1 * (4 / 4) * 4) := ⟨3, by decide⟩
        have h01 := Fin.lt_def.mp (α.strictMono (by decide : f0 < f1))
        have h12 := Fin.lt_def.mp (α.strictMono (by decide : f1 < f2))
        have h23 := Fin.lt_def.mp (α.strictMono (by decide : f2 < f3))
        have h3lt := (α f3).isLt
        have h0' := hα f0
        rw [show α f0 = (⟨0, by decide⟩ : Fin 4) from
          Fin.ext (show (α f0).val = 0 by omega)] at h0'
        revert h0'; decide
    have hgb1 : (Finset.univ.filter fun i : ZMod (primitivePeriod y4) ↦
        SubwordStar (fun k : Fin (1 * (4 / primitivePeriod y4) * primitivePeriod y4) ↦
          shiftStr i (fun j ↦ y4 (j.val : ZMod 4)) (k.val : ZMod (primitivePeriod y4)))
          (fun k : Fin 4 ↦ y4 (k.val : ZMod 4)) ∧
        i ∉ shiftExtendSet y4 y4 1 (4 / primitivePeriod y4)).card = 1 := by
      rw [card_filter_period_eq y4 y4 hp4, h_filt4, Finset.card_singleton]
    rw [hgb1, hr1, mul_one] at hcard_eq
    exact ⟨hdiff4, hcard_eq⟩
  · have hp5 : primitivePeriod y5CE = 5 := primitivePeriod_y5CE'
    have hR5 : maxRepeatR x6CE y5CE = 1 := by
      rw [maxRepeatR_eq_with x6CE y5CE hp5, maxRepeatRWith_def]
      apply le_antisymm
      · refine Finset.sup_le fun R _ ↦ ?_
        split_ifs with h
        · by_contra hgt
          have h2 : 2 ≤ R := by omega
          rcases h with ⟨_, α, _⟩
          have hle : R * 5 ≤ 6 := by
            simpa [Fintype.card_fin] using Fintype.card_le_of_injective α α.injective
          omega
        · exact Nat.zero_le _
      · refine Finset.le_sup_of_le (b := 1) (Finset.mem_range.mpr (by decide)) ?_
        have h1 : SubwordStar (fun k : Fin (1 * 5) ↦
            shiftStr (0 : ZMod 5) (fun j : ZMod 5 ↦ y5CE (j.val : ZMod 5)) (k.val : ZMod 5))
            (fun k : Fin 6 ↦ x6CE (k.val : ZMod 6)) :=
          ⟨OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by omega⟩) (fun _ _ h ↦ h),
            fun k ↦ by fin_cases k <;> decide⟩
        rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd ⟨0, h1⟩ hn')]
    have h_shift5 : shiftExtendSetWith (s := 5) x6CE y5CE 1 (5 / 5) = {(0 : ZMod 5)} := by
      ext i
      simp only [mem_shiftExtendSetWith, Finset.mem_singleton]
      constructor
      · rintro ⟨α, hα⟩
        let f0 : Fin (1 * (5 / 5) * 5 + 1) := ⟨0, by decide⟩
        let f1 : Fin (1 * (5 / 5) * 5 + 1) := ⟨1, by decide⟩
        let f2 : Fin (1 * (5 / 5) * 5 + 1) := ⟨2, by decide⟩
        let f3 : Fin (1 * (5 / 5) * 5 + 1) := ⟨3, by decide⟩
        let f4 : Fin (1 * (5 / 5) * 5 + 1) := ⟨4, by decide⟩
        let f5 : Fin (1 * (5 / 5) * 5 + 1) := ⟨5, by decide⟩
        have h01 := Fin.lt_def.mp (α.strictMono (by decide : f0 < f1))
        have h12 := Fin.lt_def.mp (α.strictMono (by decide : f1 < f2))
        have h23 := Fin.lt_def.mp (α.strictMono (by decide : f2 < f3))
        have h34 := Fin.lt_def.mp (α.strictMono (by decide : f3 < f4))
        have h45 := Fin.lt_def.mp (α.strictMono (by decide : f4 < f5))
        have h5lt := (α f5).isLt
        have hi : ∀ j : ZMod 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
        rcases hi i with rfl | rfl | rfl | rfl | rfl
        · rfl
        · have hk := hα f2
          rw [show α f2 = (⟨2, by decide⟩ : Fin 6) from
            Fin.ext (show (α f2).val = 2 by omega)] at hk
          revert hk; decide
        · have hk := hα f1
          rw [show α f1 = (⟨1, by decide⟩ : Fin 6) from
            Fin.ext (show (α f1).val = 1 by omega)] at hk
          revert hk; decide
        · have hk := hα f0
          rw [show α f0 = (⟨0, by decide⟩ : Fin 6) from
            Fin.ext (show (α f0).val = 0 by omega)] at hk
          revert hk; decide
        · have hk := hα f3
          rw [show α f3 = (⟨3, by decide⟩ : Fin 6) from
            Fin.ext (show (α f3).val = 3 by omega)] at hk
          revert hk; decide
      · rintro rfl
        refine ⟨OrderEmbedding.ofStrictMono (fun k ↦ ⟨k.val, by omega⟩) (fun _ _ h ↦ h),
          fun k ↦ by fin_cases k <;> decide⟩
    have hdiff5 : (Finset.univ \ shiftExtendSet x6CE y5CE 1 (5 / primitivePeriod y5CE)).card =
        4 := by
      rw [card_sdiff_shiftExtendSet_eq x6CE y5CE 1 (5 / primitivePeriod y5CE) hp5, hp5, h_shift5]
      decide
    have hnc5 : 4 ≤ 5 ∨ (5 = 3 ∧ ((∀ j, y5CE j = .fwd) ∨ (∀ j, y5CE j = .bwd))) :=
      .inl (by decide)
    have hnonexc5 : ¬ ((∀ j : ZMod 5, y5CE j = .sym) ∧
        ((∀ i : ZMod 6, x6CE i = .fwd) ∨ (∀ i : ZMod 6, x6CE i = .bwd))) := by decide
    have hnot_all5 : shiftExtendSet x6CE y5CE 1 (5 / primitivePeriod y5CE) ≠ Finset.univ := by
      intro hu
      have h0 : (Finset.univ \ shiftExtendSet x6CE y5CE 1 (5 / primitivePeriod y5CE)).card = 0 := by
        rw [hu, Finset.sdiff_self, Finset.card_empty]
      omega
    have hres := theorem_1_3_noncyclic_case (by decide) (by decide) x6CE y5CE hnc5 hnonexc5
      (le_refl 1) (by rw [hp5, hR5]) hnot_all5
    have hcard_eq := hres.1
    have hr1 : 5 / primitivePeriod y5CE = 1 := by rw [hp5]
    have h_filt5 : (Finset.univ.filter fun i : ZMod 5 ↦
        SubwordStar (fun k : Fin (1 * (5 / 5) * 5) ↦
          shiftStr i (fun j : ZMod 5 ↦ y5CE (j.val : ZMod 5)) (k.val : ZMod 5))
          (fun k : Fin 6 ↦ x6CE (k.val : ZMod 6)) ∧
        i ∉ shiftExtendSetWith (s := 5) x6CE y5CE 1 (5 / 5)) = {(1 : ZMod 5)} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_shift5, Finset.mem_singleton]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun ⟨_, h0⟩ ↦ absurd rfl h0, fun h ↦ absurd h (by decide)⟩
      · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨⟨OrderEmbedding.ofStrictMono
            (fun k : Fin (1 * (5 / 5) * 5) ↦ ⟨k.val + 1, by have := k.isLt; omega⟩)
            (fun a b hab ↦ Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hab) 1)),
          fun k ↦ by fin_cases k <;> decide⟩, by decide⟩⟩
      · refine ⟨fun ⟨⟨α, hα⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
        let f0 : Fin (1 * (5 / 5) * 5) := ⟨0, by decide⟩
        let f1 : Fin (1 * (5 / 5) * 5) := ⟨1, by decide⟩
        let f2 : Fin (1 * (5 / 5) * 5) := ⟨2, by decide⟩
        let f3 : Fin (1 * (5 / 5) * 5) := ⟨3, by decide⟩
        let f4 : Fin (1 * (5 / 5) * 5) := ⟨4, by decide⟩
        have h01 := Fin.lt_def.mp (α.strictMono (by decide : f0 < f1))
        have h12 := Fin.lt_def.mp (α.strictMono (by decide : f1 < f2))
        have h23 := Fin.lt_def.mp (α.strictMono (by decide : f2 < f3))
        have h34 := Fin.lt_def.mp (α.strictMono (by decide : f3 < f4))
        have h4lt := (α f4).isLt
        have h1 := hα f1
        rcases (by omega : (α f1).val = 1 ∨ (α f1).val = 2) with hv | hv
        · rw [show α f1 = (⟨1, by decide⟩ : Fin 6) from Fin.ext hv] at h1
          revert h1; decide
        · rw [show α f1 = (⟨2, by decide⟩ : Fin 6) from Fin.ext hv] at h1
          revert h1; decide
      · refine ⟨fun ⟨⟨α, hα⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
        let f0 : Fin (1 * (5 / 5) * 5) := ⟨0, by decide⟩
        let f1 : Fin (1 * (5 / 5) * 5) := ⟨1, by decide⟩
        let f2 : Fin (1 * (5 / 5) * 5) := ⟨2, by decide⟩
        let f3 : Fin (1 * (5 / 5) * 5) := ⟨3, by decide⟩
        let f4 : Fin (1 * (5 / 5) * 5) := ⟨4, by decide⟩
        have h01 := Fin.lt_def.mp (α.strictMono (by decide : f0 < f1))
        have h12 := Fin.lt_def.mp (α.strictMono (by decide : f1 < f2))
        have h23 := Fin.lt_def.mp (α.strictMono (by decide : f2 < f3))
        have h34 := Fin.lt_def.mp (α.strictMono (by decide : f3 < f4))
        have h4lt := (α f4).isLt
        have h0 := hα f0
        rcases (by omega : (α f0).val = 0 ∨ (α f0).val = 1) with hv | hv
        · rw [show α f0 = (⟨0, by decide⟩ : Fin 6) from Fin.ext hv] at h0
          revert h0; decide
        · rw [show α f0 = (⟨1, by decide⟩ : Fin 6) from Fin.ext hv] at h0
          revert h0; decide
      · refine ⟨fun ⟨⟨α, hα⟩, _⟩ ↦ ?_, fun h ↦ absurd h (by decide)⟩
        let f0 : Fin (1 * (5 / 5) * 5) := ⟨0, by decide⟩
        let f1 : Fin (1 * (5 / 5) * 5) := ⟨1, by decide⟩
        let f2 : Fin (1 * (5 / 5) * 5) := ⟨2, by decide⟩
        let f3 : Fin (1 * (5 / 5) * 5) := ⟨3, by decide⟩
        let f4 : Fin (1 * (5 / 5) * 5) := ⟨4, by decide⟩
        have h01 := Fin.lt_def.mp (α.strictMono (by decide : f0 < f1))
        have h12 := Fin.lt_def.mp (α.strictMono (by decide : f1 < f2))
        have h23 := Fin.lt_def.mp (α.strictMono (by decide : f2 < f3))
        have h34 := Fin.lt_def.mp (α.strictMono (by decide : f3 < f4))
        have h4lt := (α f4).isLt
        have h0 := hα f0
        rcases (by omega : (α f0).val = 0 ∨ (α f0).val = 1) with hv | hv
        · rw [show α f0 = (⟨0, by decide⟩ : Fin 6) from Fin.ext hv] at h0
          revert h0; decide
        · rw [show α f0 = (⟨1, by decide⟩ : Fin 6) from Fin.ext hv] at h0
          revert h0; decide
    have hgb1 : (Finset.univ.filter fun i : ZMod (primitivePeriod y5CE) ↦
        SubwordStar (fun k : Fin (1 * (5 / primitivePeriod y5CE) * primitivePeriod y5CE) ↦
          shiftStr i (fun j ↦ y5CE (j.val : ZMod 5)) (k.val : ZMod (primitivePeriod y5CE)))
          (fun k : Fin 6 ↦ x6CE (k.val : ZMod 6)) ∧
        i ∉ shiftExtendSet x6CE y5CE 1 (5 / primitivePeriod y5CE)).card = 1 := by
      rw [card_filter_period_eq x6CE y5CE hp5, h_filt5, Finset.card_singleton]
    rw [hgb1, hr1, mul_one] at hcard_eq
    exact ⟨hdiff5, hcard_eq⟩

end Papers.arxiv_2501_01599
