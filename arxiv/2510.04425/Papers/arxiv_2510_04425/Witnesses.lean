module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Ankang Sun, Zunyu Wang, Yu Zhou,
   "Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness",
   arXiv:2510.04425, https://arxiv.org/abs/2510.04425. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04425.CoveringCardinal
public import Papers.arxiv_2510_04425.CoveringOrdinal
public import Papers.arxiv_2510_04425.PackingOrdinal

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lone Divider Counterexample and Non-Vacuity Witnesses

This module formalizes the Lone Divider failure example from Section 3 (`main.tex:547-555`) of
Bo Li, Ankang Sun, Zunyu Wang, and Yu Zhou, *Bin Packing and Covering: Pushing the Frontier on the
Maximin Share Fairness* (`arXiv:2510.04425`), together with non-degenerate intended-domain
non-vacuity witnesses for Theorems 1–3.

## Main results

* `lone_divider_fails_two_thirds_cmms`: explicit 20-agent, 180-item instance (`main.tex:550-555`)
  where `κ_n = 3`, none of the first 19 allocated bundles can cover 3 bins of threshold `2 / 3`,
  and the remaining 20th bundle also cannot cover 3 bins of threshold `2 / 3`.
* `nondegenerate_heterogeneous_witness`: concrete 3-agent, 6-item heterogeneous (non-IDO) instance
  with strictly positive `coverMMS` and `packMMS`, instantiating Theorems 1, 2, and 3.
-/

public section

namespace Papers.arxiv_2510_04425

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Section 3 Lone Divider Failure Example (`main.tex:547-555`) -/

section LoneDividerExample

/-- **Lone Divider failure example** (`main.tex:547-555`): for any `0 < ε < 1 / 180`, there exists
a 20-agent, 180-item bin covering instance and a complete allocation `A` such that for agent
`a_19`, `κ_{19} = 3`, none of the first 19 bundles `A.bundle 0, …, A.bundle 18` can cover 3 bins
of threshold `2 / 3` (so Lone Divider can allocate them to the first 19 agents without satisfying
`a_19`), and the remaining bundle `A.bundle 19` also cannot cover 3 bins of threshold `2 / 3`. -/
theorem lone_divider_fails_two_thirds_cmms {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 180) :
    ∃ (I : FairAllocationInstance 20 180) (A : BundleAllocation 20 180),
      A.IsComplete ∧
      I.coverMMS (by omega) ⟨19, by omega⟩ = 3 ∧
      ∀ j : Fin 20, ¬ CanCover (2 / 3) (I.size ⟨19, by omega⟩) (A.bundle j) 3 := by
  let s : Fin 180 → ℝ := fun e =>
    if e.val < 60 then 2 / 3 - ε
    else if e.val < 120 then 1 / 3 - ε
    else 2 * ε
  let I : FairAllocationInstance 20 180 := {
    size := fun _ e => s e
    size_pos := fun _ e => by dsimp only [s]; split_ifs <;> linarith
    size_le_one := fun _ e => by dsimp only [s]; split_ifs <;> linarith
  }
  -- Assign items to 20 bundles:
  --   bundles `0..11`: 5 items each from `[0, 60)` (indices `5j .. 5j + 4`),
  --   bundles `12..18`: 8 items each from `[60, 116)` (indices `60 + 8(j - 12) .. 67 + 8(j - 12)`),
  --   bundle `19`: the remaining 4 items `[116, 120)` plus all 60 items `[120, 180)`.
  let owner : Fin 180 → Fin 20 := fun e =>
    if h1 : e.val < 60 then ⟨e.val / 5, by omega⟩
    else if h2 : e.val < 116 then ⟨12 + (e.val - 60) / 8, by omega⟩
    else ⟨19, by omega⟩
  let A : BundleAllocation 20 180 := BundleAllocation.ofAssignment owner
  have hAcomp : A.IsComplete := BundleAllocation.isComplete_ofAssignment owner
  have hmemA : ∀ (j : Fin 20) (e : Fin 180), e ∈ A.bundle j ↔ owner e = j := fun j e => by
    simp [A, BundleAllocation.ofAssignment]
  -- Step 1: Prove `I.coverMMS _ ⟨19, _⟩ = 3`.
  have htotal : I.bundleSize ⟨19, by omega⟩ Finset.univ = 60 := by
    have hbij : ∀ (a b : ℕ), a ≤ b → b ≤ 180 →
        (Finset.univ.filter fun e : Fin 180 => a ≤ e.val ∧ e.val < b).card = b - a := by
      intro a b hab hb
      have hcard : (Finset.univ.filter fun e : Fin 180 => a ≤ e.val ∧ e.val < b).card =
          (Finset.range (b - a)).card := by
        refine Finset.card_bij (fun e _ => e.val - a) ?_ ?_ ?_
        · intro e he; have := (Finset.mem_filter.1 he).2; exact Finset.mem_range.2 (by omega)
        · intro x hx y hy h
          have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2
          exact Fin.ext (by omega)
        · intro k hk
          have hk' := Finset.mem_range.1 hk
          exact ⟨⟨a + k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by dsimp; omega⟩
      rw [hcard, Finset.card_range]
    let S0 := Finset.univ.filter fun e : Fin 180 => 0 ≤ e.val ∧ e.val < 60
    let S1 := Finset.univ.filter fun e : Fin 180 => 60 ≤ e.val ∧ e.val < 120
    let S2 := Finset.univ.filter fun e : Fin 180 => 120 ≤ e.val ∧ e.val < 180
    have h01 : Disjoint S0 S1 := Finset.disjoint_left.2 fun e h1 h2 => by
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    have h01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.2 fun e h1 h2 => by
      have := (Finset.mem_filter.1 h2).2
      rcases Finset.mem_union.1 h1 with ha | hb
      · have := (Finset.mem_filter.1 ha).2; omega
      · have := (Finset.mem_filter.1 hb).2; omega
    have hunion : (S0 ∪ S1) ∪ S2 = Finset.univ := by
      ext e; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    have hsum0 : ∑ e ∈ S0, s e = 60 * (2 / 3 - ε) := by
      calc ∑ e ∈ S0, s e = ∑ _e ∈ S0, (2 / 3 - ε) := Finset.sum_congr rfl fun e he => by
              have := (Finset.mem_filter.1 he).2; simp [s, this.2]
        _ = (S0.card : ℝ) * (2 / 3 - ε) := by simp; ring
        _ = 60 * (2 / 3 - ε) := by rw [hbij 0 60 (by omega) (by omega)]; norm_num
    have hsum1 : ∑ e ∈ S1, s e = 60 * (1 / 3 - ε) := by
      calc ∑ e ∈ S1, s e = ∑ _e ∈ S1, (1 / 3 - ε) := Finset.sum_congr rfl fun e he => by
              have h := (Finset.mem_filter.1 he).2
              simp [s, show ¬ e.val < 60 by omega, h.2]
        _ = (S1.card : ℝ) * (1 / 3 - ε) := by simp; ring
        _ = 60 * (1 / 3 - ε) := by rw [hbij 60 120 (by omega) (by omega)]; norm_num
    have hsum2 : ∑ e ∈ S2, s e = 60 * (2 * ε) := by
      calc ∑ e ∈ S2, s e = ∑ _e ∈ S2, (2 * ε) := Finset.sum_congr rfl fun e he => by
              have h := (Finset.mem_filter.1 he).2
              simp [s, show ¬ e.val < 60 by omega, show ¬ e.val < 120 by omega]
        _ = (S2.card : ℝ) * (2 * ε) := by simp
        _ = 60 * (2 * ε) := by rw [hbij 120 180 (by omega) (by omega)]; norm_num
    change ∑ e : Fin 180, s e = 60
    rw [← hunion, Finset.sum_union h01_2, Finset.sum_union h01, hsum0, hsum1, hsum2]
    ring
  have hmms : I.coverMMS (by omega) ⟨19, by omega⟩ = 3 := by
    apply le_antisymm
    · have hle := I.coverMMS_mul_le_totalSize (by omega) ⟨19, by omega⟩
      rw [htotal] at hle
      have hreal : (I.coverMMS (by omega) ⟨19, by omega⟩ : ℝ) ≤ 3 := by
        have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
        rw [h20] at hle; linarith
      exact_mod_cast hreal
    · -- Explicit MMS partition: bundle `j` gets `{3j+t, 60+3j+t, 120+3j+t}` for `t = 0, 1, 2`.
      let mmsOwner : Fin 180 → Fin 20 := fun e => ⟨(e.val % 60) / 3, by omega⟩
      refine I.le_coverMMS_of_partition (by omega) ⟨19, by omega⟩
        (BundleAllocation.isComplete_ofAssignment mmsOwner) fun j => ?_
      rw [I.le_coverVal_iff]
      let B : Fin 3 → Finset (Fin 180) := fun t =>
        {⟨3 * j.val + t.val, by omega⟩, ⟨60 + 3 * j.val + t.val, by omega⟩,
         ⟨120 + 3 * j.val + t.val, by omega⟩}
      refine ⟨B, ?_, ?_, ?_⟩
      · intro t e he
        simp only [BundleAllocation.ofAssignment, Finset.mem_filter, Finset.mem_univ, true_and,
          mmsOwner, Fin.ext_iff]
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
        have hj := j.isLt; have ht := t.isLt
        rcases he with rfl | rfl | rfl <;> (dsimp; omega)
      · intro a b hab
        refine Finset.disjoint_left.2 fun e ha hb => ?_
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha hb
        have hj := j.isLt; have ha' := a.isLt; have hb' := b.isLt
        rcases ha with rfl | rfl | rfl <;> rcases hb with hEq | hEq | hEq <;>
          (have := congrArg Fin.val hEq; dsimp at this; exact hab (Fin.ext (by omega)))
      · intro t
        have hj := j.isLt; have ht := t.isLt
        have h12 : (⟨3 * j.val + t.val, by omega⟩ : Fin 180) ≠ ⟨60 + 3 * j.val + t.val, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h13 : (⟨3 * j.val + t.val, by omega⟩ : Fin 180) ≠
          ⟨120 + 3 * j.val + t.val, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have h23 : (⟨60 + 3 * j.val + t.val, by omega⟩ : Fin 180) ≠
          ⟨120 + 3 * j.val + t.val, by omega⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp at this; omega
        change 1 ≤ ∑ e ∈ B t, s e
        simp only [B]
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
        dsimp only [s]
        have hc1 : 3 * j.val + t.val < 60 := by omega
        have hc2a : ¬ (60 + 3 * j.val + t.val < 60) := by omega
        have hc2b : 60 + 3 * j.val + t.val < 120 := by omega
        have hc3a : ¬ (120 + 3 * j.val + t.val < 60) := by omega
        have hc3b : ¬ (120 + 3 * j.val + t.val < 120) := by omega
        simp only [hc1, hc2a, hc2b, hc3a, hc3b, ↓reduceIte]
        linarith
  refine ⟨I, A, hAcomp, hmms, fun j hcov => ?_⟩
  rcases hcov with ⟨B, hBsub, hBdisj, hBval⟩
  by_cases hj12 : j.val < 12
  · -- Each of the first 12 bundles has 5 items of size `2 / 3 - ε`, so 3 bins need ≥ 6 items!
    have hcardA : (A.bundle j).card ≤ 5 := by
      have hsub : (A.bundle j).image (fun e => e.val - 5 * j.val) ⊆ Finset.range 5 := by
        intro v hv
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
        have ho := (hmemA j e).1 he
        dsimp only [owner] at ho
        split_ifs at ho with h1 h2
        · have hv' : e.val / 5 = j.val := congrArg Fin.val ho
          exact Finset.mem_range.2 (by omega)
        · have hv' : 12 + (e.val - 60) / 8 = j.val := congrArg Fin.val ho; omega
        · have hv' : 19 = j.val := congrArg Fin.val ho; omega
      have hinj : Set.InjOn (fun e : Fin 180 => e.val - 5 * j.val) (A.bundle j) := by
        intro a ha b hb hEq
        dsimp only at hEq
        have ha' := (hmemA j a).1 ha; have hb' := (hmemA j b).1 hb
        dsimp only [owner] at ha' hb'
        split_ifs at ha' <;> split_ifs at hb' <;>
          (have h1 := congrArg Fin.val ha'; have h2 := congrArg Fin.val hb';
           dsimp at h1 h2; exact Fin.ext (by omega))
      calc (A.bundle j).card = ((A.bundle j).image (fun e => e.val - 5 * j.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 5).card := Finset.card_le_card hsub
        _ = 5 := Finset.card_range 5
    have hBge2 : ∀ t : Fin 3, 2 ≤ (B t).card := by
      intro t
      by_contra hlt
      have hle1 : (B t).card ≤ 1 := by omega
      have hsum_le : ∑ e ∈ B t, s e ≤ 2 / 3 - ε := by
        calc ∑ e ∈ B t, s e ≤ ∑ _e ∈ B t, (2 / 3 - ε) := Finset.sum_le_sum fun e _ => by
                dsimp only [s]; split_ifs <;> linarith
          _ = ((B t).card : ℝ) * (2 / 3 - ε) := by simp; ring
          _ ≤ 1 * (2 / 3 - ε) := by
              have : ((B t).card : ℝ) ≤ 1 := by exact_mod_cast hle1
              nlinarith
          _ = 2 / 3 - ε := by ring
      have hv := hBval t
      change (2 / 3 : ℝ) ≤ ∑ e ∈ B t, s e at hv
      linarith
    have hcard_ge6 : 6 ≤ (A.bundle j).card := by
      calc 6 = ∑ _t : Fin 3, 2 := by decide
        _ ≤ ∑ t : Fin 3, (B t).card := Finset.sum_le_sum fun t _ => hBge2 t
        _ = (Finset.univ.biUnion B).card :=
            (Finset.card_biUnion (fun a _ b _ hab => hBdisj hab)).symm
        _ ≤ (A.bundle j).card := Finset.card_le_card (Finset.biUnion_subset.2 fun t _ => hBsub t)
    omega
  · by_cases hj19 : j.val < 19
    · -- Bundles `12..18` each have 8 items of size `1 / 3 - ε`, so 3 bins need ≥ 9 items!
      have hcardA : (A.bundle j).card ≤ 8 := by
        have hsub : (A.bundle j).image (fun e => e.val - (60 + 8 * (j.val - 12))) ⊆
            Finset.range 8 := by
          intro v hv
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
          have ho := (hmemA j e).1 he
          dsimp only [owner] at ho
          split_ifs at ho with h1 h2
          · have hv' : e.val / 5 = j.val := congrArg Fin.val ho; omega
          · have hv' : 12 + (e.val - 60) / 8 = j.val := congrArg Fin.val ho
            exact Finset.mem_range.2 (by omega)
          · have hv' : 19 = j.val := congrArg Fin.val ho; omega
        have hinj : Set.InjOn (fun e : Fin 180 => e.val - (60 +
          8 * (j.val - 12))) (A.bundle j) := by
          intro a ha b hb hEq
          dsimp only at hEq
          have ha' := (hmemA j a).1 ha; have hb' := (hmemA j b).1 hb
          dsimp only [owner] at ha' hb'
          split_ifs at ha' <;> split_ifs at hb' <;>
            (have h1 := congrArg Fin.val ha'; have h2 := congrArg Fin.val hb';
             dsimp at h1 h2; exact Fin.ext (by omega))
        calc (A.bundle j).card
            = ((A.bundle j).image (fun e => e.val - (60 + 8 * (j.val - 12)))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range 8).card := Finset.card_le_card hsub
          _ = 8 := Finset.card_range 8
      have hAll_le : ∀ e ∈ A.bundle j, s e ≤ 1 / 3 - ε := by
        intro e he
        have ho := (hmemA j e).1 he
        dsimp only [owner] at ho
        split_ifs at ho with h1 h2
        · have hv' : e.val / 5 = j.val := congrArg Fin.val ho; omega
        · dsimp only [s]; rw [ite_eq_right h1, ite_eq_left (by omega)]
        · have hv' : 19 = j.val := congrArg Fin.val ho; omega
      have hBge3 : ∀ t : Fin 3, 3 ≤ (B t).card := by
        intro t
        by_contra hlt
        have hle2 : (B t).card ≤ 2 := by omega
        have hsum_le : ∑ e ∈ B t, s e ≤ 2 * (1 / 3 - ε) := by
          calc ∑ e ∈ B t, s e
              ≤ ∑ _e ∈ B t, (1 / 3 - ε) := Finset.sum_le_sum fun e he => hAll_le e (hBsub t he)
            _ = ((B t).card : ℝ) * (1 / 3 - ε) := by simp; ring
            _ ≤ 2 * (1 / 3 - ε) := by
                have : ((B t).card : ℝ) ≤ 2 := by exact_mod_cast hle2
                nlinarith
        have hv := hBval t
        change (2 / 3 : ℝ) ≤ ∑ e ∈ B t, s e at hv
        linarith
      have hcard_ge9 : 9 ≤ (A.bundle j).card := by
        calc 9 = ∑ _t : Fin 3, 3 := by decide
          _ ≤ ∑ t : Fin 3, (B t).card := Finset.sum_le_sum fun t _ => hBge3 t
          _ = (Finset.univ.biUnion B).card :=
              (Finset.card_biUnion (fun a _ b _ hab => hBdisj hab)).symm
          _ ≤ (A.bundle j).card := Finset.card_le_card (Finset.biUnion_subset.2 fun t _ => hBsub t)
      omega
    · -- Bundle `19`: 4 items of size `1 / 3 - ε` and 60 items of size `2 * ε`, total `< 2`!
      have hjEq : j.val = 19 := by have := j.isLt; omega
      let remM := Finset.univ.filter fun e : Fin 180 => 116 ≤ e.val ∧ e.val < 120
      let remS := Finset.univ.filter fun e : Fin 180 => 120 ≤ e.val
      have hA19_eq : A.bundle j = remM ∪ remS := by
        ext e
        rw [hmemA]
        simp only [owner, remM, remS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        split_ifs with h1 h2
        · constructor
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · omega
        · constructor
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · omega
        · constructor
          · intro _; omega
          · intro _; exact Fin.ext (by dsimp; omega)
      have hdisj_MS : Disjoint remM remS := Finset.disjoint_left.2 fun e h1 h2 => by
        have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
      have hcardM : remM.card = 4 := by
        have hbij : remM.card = (Finset.range 4).card := by
          refine Finset.card_bij (fun e _ => e.val - 116) ?_ ?_ ?_
          · intro e he; have := (Finset.mem_filter.1 he).2; exact Finset.mem_range.2 (by omega)
          · intro a ha b hb h
            have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2
            exact Fin.ext (by omega)
          · intro k hk
            have hk' := Finset.mem_range.1 hk
            exact ⟨⟨116 + k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩,
              by dsimp; omega⟩
        rw [hbij, Finset.card_range]
      have hcardS : remS.card = 60 := by
        have hbij : remS.card = (Finset.range 60).card := by
          refine Finset.card_bij (fun e _ => e.val - 120) ?_ ?_ ?_
          · intro e he; have := (Finset.mem_filter.1 he).2; exact Finset.mem_range.2 (by omega)
          · intro a ha b hb h
            have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2
            exact Fin.ext (by omega)
          · intro k hk
            have hk' := Finset.mem_range.1 hk
            exact ⟨⟨120 + k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩,
              by dsimp; omega⟩
        rw [hbij, Finset.card_range]
      have hsum19 : ∑ e ∈ A.bundle j, s e = 4 * (1 / 3 - ε) + 60 * (2 * ε) := by
        rw [hA19_eq, Finset.sum_union hdisj_MS]
        have h1 : ∑ e ∈ remM, s e = 4 * (1 / 3 - ε) := by
          calc ∑ e ∈ remM, s e = ∑ _e ∈ remM, (1 / 3 - ε) := Finset.sum_congr rfl fun e he => by
                  have h := (Finset.mem_filter.1 he).2
                  simp [s, show ¬ e.val < 60 by omega, h.2]
            _ = (remM.card : ℝ) * (1 / 3 - ε) := by simp; ring
            _ = 4 * (1 / 3 - ε) := by rw [hcardM]; norm_num
        have h2 : ∑ e ∈ remS, s e = 60 * (2 * ε) := by
          calc ∑ e ∈ remS, s e = ∑ _e ∈ remS, (2 * ε) := Finset.sum_congr rfl fun e he => by
                  have h := (Finset.mem_filter.1 he).2
                  simp [s, show ¬ e.val < 60 by omega, show ¬ e.val < 120 by omega]
            _ = (remS.card : ℝ) * (2 * ε) := by simp
            _ = 60 * (2 * ε) := by rw [hcardS]; norm_num
        rw [h1, h2]
      have hge2 : (2 : ℝ) ≤ ∑ e ∈ A.bundle j, s e := by
        have hmul := CanCover.mul_le_sum (I.size_nonneg ⟨19, by omega⟩) ⟨B, hBsub, hBdisj, hBval⟩
        change (3 : ℝ) * (2 / 3 : ℝ) ≤ ∑ e ∈ A.bundle j, s e at hmul
        linarith
      linarith

end LoneDividerExample

/-! ### Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete 3-agent, 6-item heterogeneous (non-IDO) instance with distinct agent rankings:
* Agent 0 sizes: `(1, 1/2, 1/2, 1/2, 1/2, 1)` (total 4, `coverMMS = 1`, `packMMS = 2`).
* Agent 1 sizes: `(1/2, 1, 1/2, 1/2, 1, 1/2)` (total 4, `coverMMS = 1`, `packMMS = 2`).
* Agent 2 sizes: `(1/2, 1/2, 1, 1, 1/2, 1/2)` (total 4, `coverMMS = 1`, `packMMS = 2`). -/
noncomputable def witnessInstance : FairAllocationInstance 3 6 where
  size i e :=
    if (i.val = 0 ∧ (e.val = 0 ∨ e.val = 5)) ∨
       (i.val = 1 ∧ (e.val = 1 ∨ e.val = 4)) ∨
       (i.val = 2 ∧ (e.val = 2 ∨ e.val = 3)) then 1 else 1 / 2
  size_pos i e := by split_ifs <;> norm_num
  size_le_one i e := by split_ifs <;> norm_num

/-- Non-degeneracy witness for `witnessInstance`: not IDO, strictly positive `coverMMS` and
`packMMS` for all 3 agents, and simultaneous instantiation of Theorems 1, 2, and 3. -/
theorem nondegenerate_heterogeneous_witness :
    ¬ witnessInstance.IsIDO ∧
    (∀ i : Fin 3, 1 ≤ witnessInstance.coverMMS (by omega) i) ∧
    (∀ i : Fin 3, 1 ≤ witnessInstance.packMMS (by omega) i) ∧
    (∃ A₁, witnessInstance.IsCoveringCMMS (by omega) (2 / 3) A₁) ∧
    (∃ A₂, witnessInstance.IsCoveringOMMS (by omega) (3 / 4) (7 / 4) A₂) ∧
    (∃ A₃, witnessInstance.IsPackingOMMS (by omega) (4 / 3) (4 / 3) A₃) := by
  refine ⟨?_, ?_, ?_,
    exists_two_thirds_coveringCMMS witnessInstance (by omega),
    exists_three_quarters_coveringOMMS witnessInstance (by omega),
    exists_four_thirds_packingOMMS witnessInstance (by omega)⟩
  · intro hido
    have h := hido ⟨1, by omega⟩ (show (⟨0, by omega⟩ : Fin 6) ≤ ⟨1, by omega⟩ by decide)
    norm_num [witnessInstance] at h
  · intro i
    -- Partition items into 3 pairs `{0, 1}, {2, 3}, {4, 5}`: each pair has size `≥ 1` for every
    -- agent!
    let owner : Fin 6 → Fin 3 := fun e => ⟨e.val / 2, by omega⟩
    refine witnessInstance.le_coverMMS_of_partition (by omega) i
      (BundleAllocation.isComplete_ofAssignment owner) fun j => ?_
    rw [witnessInstance.le_coverVal_iff]
    refine ⟨fun _ => {⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩}, ?_,
      fun a b hab => (hab (Subsingleton.elim a b)).elim, ?_⟩
    · intro _ e he
      simp only [BundleAllocation.ofAssignment, Finset.mem_filter, Finset.mem_univ, true_and,
        owner, Fin.ext_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> (dsimp; omega)
    · intro _
      have hne : (⟨2 * j.val, by omega⟩ : Fin 6) ≠ ⟨2 * j.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.sum_pair hne]
      have hge : ∀ e : Fin 6, (1 / 2 : ℝ) ≤ witnessInstance.size i e := fun e => by
        dsimp [witnessInstance]; split_ifs <;> norm_num
      linarith [hge ⟨2 * j.val, by omega⟩, hge ⟨2 * j.val + 1, by omega⟩]
  · intro i
    by_contra h0
    have hzero : witnessInstance.packMMS (by omega) i = 0 := by omega
    have htot := witnessInstance.totalSize_le_packMMS_mul (by omega) i
    rw [hzero] at htot
    have hpos : (0 : ℝ) < witnessInstance.bundleSize i Finset.univ := by
      have hle : witnessInstance.size i ⟨0, by omega⟩ ≤
        witnessInstance.bundleSize i Finset.univ := by
        rw [← witnessInstance.bundleSize_singleton]
        exact witnessInstance.bundleSize_mono i (Finset.singleton_subset_iff.2 (Finset.mem_univ _))
      linarith [witnessInstance.size_pos i ⟨0, by omega⟩]
    simp at htot; linarith

end NonVacuityWitnesses

end Papers.arxiv_2510_04425
