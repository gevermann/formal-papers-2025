module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.GirthEightCageScaffold

import Mathlib.Tactic.FinCases

/-!
# Girth Eight and Uniqueness of Tutte's `8`-Cage

This module completes the girth-`8` uniqueness proof of Krystal Guo and Gordon F. Royle, *"Cubic
graphs with no eigenvalues in the interval (-2,0)"* (`arXiv:2506.05861v1`, `hardpart.tex:158-479`),
proving that every connected finite cubic graph `G` of girth `8` with no adjacency eigenvalues in
`(-2, 0)` is isomorphic to Tutte's `8`-cage (`tutteEightCage`).

Starting from an `8`-cycle `u : ZMod 8 → V` (`exists_cycleMap_of_isCycle`), we reconstruct the
`20`-vertex configuration (`\label{fig:20vertex}`, `p_0..p_3`), the `28`-vertex configuration with
chords `w_j ~ w_{j+3}` (`\label{fig:partialtutte0}`, `\label{fig:partialtutte1}`, via the cycles
`D_i`), the `30`-vertex configuration with `a ~ p_2`, `b ~ p_3`, and `a ~ b`
(`\label{fig:partialtutte2}`, via `D_0`, `D_1`, and `E`), and finally promote the injective
homomorphism `tutteModelGraph → G` to `G ≃g tutteEightCage`.

## Main declarations

- `Papers.«arxiv-2506.05861».nonempty_iso_tutteEightCage_of_eight_cycle`: reconstructs
  `G ≃g tutteEightCage` from any `8`-cycle when `(8 : ℕ∞) ≤ G.egirth` and
  `NoEigenvaluesInOpenNegTwoZero G`.
- `Papers.«arxiv-2506.05861».nonempty_iso_tutteEightCage_of_girth_eight`: main girth-`8` uniqueness
  theorem (`G.girth = 8 → NoEigenvaluesInOpenNegTwoZero G → Nonempty (G ≃g tutteEightCage)`).

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

/-! ### 1. Finite Stage Subgraph Distance Witnesses (`20`, `28`, `29`, `30` Vertices) -/

section StageWitnesses

private def adjStage20 (x y : Fin 20) : Bool :=
  tutteModelDirAdj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ||
    tutteModelDirAdj ⟨y.val, by omega⟩ ⟨x.val, by omega⟩

private def dist20Rows : Array ℕ := #[
  0x71a4e38d129c688, 0x8d371c68a4e3441, 0x69c8e345371a20a, 0x4e371a29c8d1053, 0x71a8d14e368829c,
  0x8d368a71c4414e3, 0x69c4538e320a71a, 0x4e329c71a0538d1, 0x96172ab184e38d1, 0xb0c9558c371c68a,
  0x865aac61c8e3453, 0x32c5630e571a29c, 0x961b1872a8d14e3, 0xb0c8c395568a71c, 0x86561caac4538e3,
  0x32c0e556329c71a, 0xba896196171a71a, 0xd45b0cb0c8d38d3, 0xa2e86586569c69c, 0x17532c32c4e34e3]

private def dist20 (s t : Fin 20) : ℕ := (dist20Rows.getD s.val 0 >>> (3 * t.val)) &&& 7

private lemma stage20_step_witness :
    (List.finRange 20).all (fun s ↦ (List.finRange 20).all (fun t ↦
      if s == t then dist20 s t == 0
      else 1 ≤ dist20 s t && dist20 s t ≤ 7 &&
        (List.finRange 20).any (fun m ↦ adjStage20 s m && dist20 m t + 1 == dist20 s t))) =
      true := by decide

private def adjStage28Tree (x y : Fin 28) : Bool :=
  (tutteModelDirAdj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ||
    tutteModelDirAdj ⟨y.val, by omega⟩ ⟨x.val, by omega⟩) &&
    !(20 ≤ x.val && 20 ≤ y.val)

private def dist28Rows : Array ℕ := #[
  0x72cb1a71a4e38d129c688, 0x9658d38d371c68a4e3441, 0xb2c69c69c8e345371a20a,
  0x9634e54e371a29c8d1053, 0xb1a72c71a8d14e368829c, 0x8d39658d368a71c4414e3,
  0x69cb2c69c4538e320a71a, 0x4e59634e329c71a0538d1, 0x973d6196172ab184e38d1,
  0xb9eb0cb0c9558c371c68a, 0xcf5865865aac61c8e3453, 0x7ac32e32c5630e571a29c,
  0xd61973961b1872a8d14e3, 0xb0cb9eb0c8c395568a71c, 0x865cf586561caac4538e3,
  0x32e7ac32c0e556329c71a, 0xbaabaaba896196171a71a, 0xd55d55d45b0cb0c8d38d3,
  0xaaeaaea2e86586569c69c, 0x57557517532c32c4e34e3, 0xbbcfa8baa973d6172cb1a,
  0xde7d45d55b9eb0c9658d3, 0xf3ea2eaaecf5865b2c69c, 0x9f51775757ac32e9634e5,
  0xfa8bbcbaad61973b1a72c, 0xd45de7d55b0cb9e8d3965, 0xa2ef3eaae865cf569cb2c,
  0x1779f557532e7ac4e5963]

private def dist28 (s t : Fin 28) : ℕ := (dist28Rows.getD s.val 0 >>> (3 * t.val)) &&& 7

private lemma stage28_step_witness :
    (List.finRange 28).all (fun s ↦ (List.finRange 28).all (fun t ↦
      if s == t then dist28 s t == 0
      else 1 ≤ dist28 s t && dist28 s t ≤ 7 &&
        (List.finRange 28).any (fun m ↦ adjStage28Tree s m && dist28 m t + 1 == dist28 s t))) =
      true := by decide

private def adjStage29 (x y : Fin 29) : Bool :=
  (tutteModelDirAdj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ||
    tutteModelDirAdj ⟨y.val, by omega⟩ ⟨x.val, by omega⟩) &&
    !((x.val == 28 && y.val == 18) || (y.val == 28 && x.val == 18))

private def dist29Rows : Array ℕ := #[
  0x371c71a71a4e38d129c688, 0x48e38d38d371c68a4e3441, 0x571c69c69c8e345371a20a,
  0x48e34e34e371a29c8d1053, 0x371a71c71a8d14e368829c, 0x48d38e38d368a71c4414e3,
  0x569c71c69c4538e320a71a, 0x44e38e34e329c71a0538d1, 0x28d34e196171a7184e38d1,
  0x569a70cb0c8d38c371c68a, 0x64d386386569c61c8e3453, 0x569c31a32c4e30e371a29c,
  0x24e18d396171871a8d14e3, 0x570c69ab0c8c38d368a71c, 0x68634d386561c69c4538e3,
  0x531a69c32c0e34e329c71a, 0x171a71aba896196171a71a, 0x68d38d3d45b0cb0c8d38d3,
  0x769c69ca2e86586569c69c, 0x64e34e317532c32c4e34e3, 0x368c29871a8d34e171c71a,
  0x44614c38d369a70c8e38d3, 0x530a61a69c4d386371c69c, 0x48530d14e369c31a8e34e3,
  0x329868c71a4e18d371a71c, 0x44c34618d370c69a8d38e3, 0x561a30a69c8634d369c71c,
  0x40d18534e331a69c4e38e3, 0x963963df1baabaa963963]

private def dist29 (s t : Fin 29) : ℕ := (dist29Rows.getD s.val 0 >>> (3 * t.val)) &&& 7

private lemma stage29_step_witness :
    (List.finRange 29).all (fun s ↦ (List.finRange 29).all (fun t ↦
      if s == t then dist29 s t == 0
      else 1 ≤ dist29 s t && dist29 s t ≤ 7 &&
        (List.finRange 29).any (fun m ↦ adjStage29 s m && dist29 m t + 1 == dist29 s t))) =
      true := by decide

private def adjStage30 (x y : Fin 30) : Bool :=
  (tutteModelDirAdj x y || tutteModelDirAdj y x) &&
    !((x.val == 29 && (y.val == 19 || y.val == 28)) ||
      (y.val == 29 && (x.val == 19 || x.val == 28)))

private def dist30Rows : Array ℕ := #[
  0x2371c71a71a4e38d129c688, 0x1c8e38d38d371c68a4e3441, 0x2371c69c69c8e345371a20a,
  0x2c8e34e34e371a29c8d1053, 0x2371a71c71a8d14e368829c, 0x1c8d38e38d368a71c4414e3,
  0x2369c71c69c4538e320a71a, 0x2c4e38e34e329c71a0538d1, 0x2a8d34e18e171a7184e38d1,
  0x1569a70cb0c8d38c371c68a, 0x2a4d386386369c61c8e3453, 0x3569c31a32c4e30e371a29c,
  0x2a4e18d38e171871a8d14e3, 0x1570c69ab0c8c38d368a71c, 0x2a8634d386361c69c4538e3,
  0x3531a69c32c0e34e329c71a, 0x3171a71aaa88e18e171a71a, 0xe8d38d3d45b0cb0c8d38d3,
  0x3169c69ca2a86386369c69c, 0x3e4e34e317532c32c4e34e3, 0x2368c29871a8d34e171c71a,
  0x1c4614c38d369a70c8e38d3, 0x2330a61a69c4d386371c69c, 0x2c8530d14e369c31a8e34e3,
  0x2329868c71a4e18d371a71c, 0x1c4c34618d370c69a8d38e3, 0x2361a30a69c8634d369c71c,
  0x2c0d18534e331a69c4e38e3, 0x388e38e3c71aaaaaa8e38e3, 0x7b1cb1cf8ed55d55b1cb1c]

private def dist30 (s t : Fin 30) : ℕ := (dist30Rows.getD s.val 0 >>> (3 * t.val)) &&& 7

private lemma stage30_step_witness :
    (List.finRange 30).all (fun s ↦ (List.finRange 30).all (fun t ↦
      if s == t then dist30 s t == 0
      else 1 ≤ dist30 s t && dist30 s t ≤ 7 &&
        (List.finRange 30).any (fun m ↦ adjStage30 s m && dist30 m t + 1 == dist30 s t))) =
      true := by decide

private lemma adjStage20_symm (x y : Fin 20) (h : adjStage20 x y = true) :
    adjStage20 y x = true := by revert x y h; decide
private lemma adjStage28Tree_symm (x y : Fin 28) (h : adjStage28Tree x y = true) :
    adjStage28Tree y x = true := by revert x y h; decide
private lemma adjStage29_symm (x y : Fin 29) (h : adjStage29 x y = true) :
    adjStage29 y x = true := by revert x y h; decide
private lemma adjStage30_symm (x y : Fin 30) (h : adjStage30 x y = true) :
    adjStage30 y x = true := by revert x y h; decide

private lemma adjStage20_cases {x y : Fin 20} (h : adjStage20 x y = true) :
    ∃ k : Fin 8,
      (x.val = k.val ∧ y.val = (k.val + 1) % 8) ∨ (y.val = k.val ∧ x.val = (k.val + 1) % 8) ∨
      (x.val = k.val ∧ y.val = 8 + k.val) ∨ (y.val = k.val ∧ x.val = 8 + k.val) ∨
      (x.val = 8 + k.val ∧ y.val = 16 + k.val % 4) ∨
      (y.val = 8 + k.val ∧ x.val = 16 + k.val % 4) := by revert x y h; decide

private lemma adjStage20_loc_cases {x y z : Fin 20} (hyz : y ≠ z)
    (hxy : adjStage20 x y = true) (hxz : adjStage20 x z = true) :
    (∃ a b : Fin 8, a ≠ b ∧ y.val = a.val ∧ z.val = b.val) ∨
    (∃ a b : Fin 8, a ≠ b ∧ y.val = 8 + a.val ∧ z.val = 8 + b.val) ∨
    (∃ a b : Fin 8,
      (y.val = a.val ∧ z.val = 8 + b.val) ∨ (z.val = a.val ∧ y.val = 8 + b.val)) ∨
    (∃ (a : Fin 8) (r : Fin 4),
      (y.val = a.val ∧ z.val = 16 + r.val) ∨ (z.val = a.val ∧ y.val = 16 + r.val)) := by
  revert x y z hyz hxy hxz; decide

private lemma adjStage28Tree_cases {x y : Fin 28} (h : adjStage28Tree x y = true) :
    (∃ x' y' : Fin 20, x.val = x'.val ∧ y.val = y'.val ∧ adjStage20 x' y' = true) ∨
    (∃ k : Fin 8,
      (x.val = 8 + k.val ∧ y.val = 20 + k.val) ∨
      (y.val = 8 + k.val ∧ x.val = 20 + k.val)) := by revert x y h; decide

private lemma adjStage28Tree_loc_cases {x y z : Fin 28} (hyz : y ≠ z)
    (hxy : adjStage28Tree x y = true) (hxz : adjStage28Tree x z = true) :
    (y.val < 20 ∧ z.val < 20) ∨
    (∃ k : Fin 8,
      (y.val = 20 + k.val ∧ z.val = k.val) ∨ (z.val = 20 + k.val ∧ y.val = k.val) ∨
      (y.val = 20 + k.val ∧ z.val = 16 + k.val % 4) ∨
      (z.val = 20 + k.val ∧ y.val = 16 + k.val % 4)) := by revert x y z hyz hxy hxz; decide

private lemma adjStage29_cases {x y : Fin 29} (h : adjStage29 x y = true) :
    (∃ x' y' : Fin 28, x.val = x'.val ∧ y.val = y'.val ∧ adjStage28Tree x' y' = true) ∨
    (∃ k : Fin 8,
      (x.val = 20 + k.val ∧ y.val = 20 + (k.val + 3) % 8) ∨
      (y.val = 20 + k.val ∧ x.val = 20 + (k.val + 3) % 8)) ∨
    (x = 16 ∧ y = 28) ∨ (x = 28 ∧ y = 16) := by revert x y h; decide

private lemma adjStage29_loc_cases {x y z : Fin 29} (hyz : y ≠ z)
    (hxy : adjStage29 x y = true) (hxz : adjStage29 x z = true) :
    (y.val < 28 ∧ z.val < 28) ∨
    (y = 28 ∧ (z = 8 ∨ z = 12)) ∨ (z = 28 ∧ (y = 8 ∨ y = 12)) := by
  revert x y z hyz hxy hxz; decide

private lemma adjStage30_cases {x y : Fin 30} (h : adjStage30 x y = true) :
    (∃ x' y' : Fin 29, x.val = x'.val ∧ y.val = y'.val ∧ adjStage29 x' y' = true) ∨
    (x = 28 ∧ y = 18) ∨ (x = 18 ∧ y = 28) ∨
    (x = 17 ∧ y = 29) ∨ (x = 29 ∧ y = 17) := by revert x y h; decide

private lemma adjStage30_loc_cases {x y z : Fin 30} (hyz : y ≠ z)
    (hxy : adjStage30 x y = true) (hxz : adjStage30 x z = true) :
    (y.val < 29 ∧ z.val < 29) ∨
    (y = 29 ∧ (z = 9 ∨ z = 13)) ∨ (z = 29 ∧ (y = 9 ∨ y = 13)) := by
  revert x y z hyz hxy hxz; decide

private lemma tutteModelGraph_cases {x y : Fin 30} (h : tutteModelGraph.Adj x y) :
    adjStage30 x y = true ∨ (x = 28 ∧ y = 29) ∨ (x = 29 ∧ y = 28) ∨
    (x = 29 ∧ y = 19) ∨ (x = 19 ∧ y = 29) := by
  rw [tutteModelGraph_def] at h; revert x y h; decide

end StageWitnesses

/-! ### 2. Reconstruction of Tutte's `8`-Cage and Girth-Eight Uniqueness -/

section CageReconstruction

private def uIdx (i : ZMod 8) : Fin 28 := ⟨i.val, ZMod.val_lt i |>.trans (by decide)⟩
private def vIdx (i : ZMod 8) : Fin 28 := ⟨8 + i.val, by have := ZMod.val_lt i; omega⟩
private def pIdx (r : Fin 4) : Fin 28 := ⟨16 + r.val, by omega⟩
private def wIdx (i : ZMod 8) : Fin 28 := ⟨20 + i.val, by have := ZMod.val_lt i; omega⟩

private def secondCycleIdx (i t : ZMod 8) : Fin 28 :=
  match t.val with
  | 0 => uIdx i | 1 => vIdx i | 2 => pIdx ⟨i.val % 4, by omega⟩ | 3 => vIdx (i + 4)
  | 4 => uIdx (i + 4) | 5 => uIdx (i + 5) | 6 => uIdx (i + 6) | _ => uIdx (i + 7)

private lemma secondCycleIdx_injective (i : ZMod 8) : Function.Injective (secondCycleIdx i) := by
  intro a b hab; revert i a b hab; decide

private lemma secondCycleIdx_adj (i t : ZMod 8) :
    adjStage28Tree (secondCycleIdx i t) (secondCycleIdx i (t + 1)) = true := by revert i t; decide

private def thirdCycleIdx (t : ZMod 8) : Fin 30 :=
  match t.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 10
  | 4 => 18 | 5 => 28 | 6 => 16 | _ => 8

private lemma thirdCycleIdx_injective : Function.Injective thirdCycleIdx := by
  intro a b hab; revert a b hab; decide

private lemma thirdCycleIdx_adj (t : ZMod 8) :
    adjStage30 (thirdCycleIdx t) (thirdCycleIdx (t + 1)) = true := by revert t; decide

private def shortSixIdx (i : ZMod 8) : ℕ → Fin 28
  | 0 => vIdx (i + 4) | 1 => wIdx (i + 4) | 2 => pIdx ⟨(i + 7).val % 4, by omega⟩
  | 3 => vIdx (i + 3) | 4 => uIdx (i + 3) | 5 => uIdx (i + 4) | _ => vIdx (i + 4)

private lemma shortSixIdx_ne_skip (i : ZMod 8) (k : ℕ) (hk : k + 2 ≤ 6) :
    shortSixIdx i k ≠ shortSixIdx i (k + 2) := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> (revert i; decide)

private lemma shortSixIdx_adj_tree (i : ZMod 8) (k : ℕ) (hk : k < 6) (hk1 : k ≠ 1) :
    adjStage28Tree (shortSixIdx i k) (shortSixIdx i (k + 1)) = true := by
  have hk_cases : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> (revert i; decide)

private lemma zmod8_sub_one_ne_add_one (j : ZMod 8) : j - 1 ≠ j + 1 := by revert j; decide
private lemma wIdx_ne_secondCycle_2 (i : ZMod 8) : wIdx (i + 4) ≠ secondCycleIdx i (3 - 1) := by
  revert i; decide
private lemma wIdx_ne_secondCycle_4 (i : ZMod 8) : wIdx (i + 4) ≠ secondCycleIdx i (3 + 1) := by
  revert i; decide
private lemma vIdx_ne_secondCycle_6 (i : ZMod 8) : vIdx (i + 7) ≠ secondCycleIdx i (7 - 1) := by
  revert i; decide
private lemma vIdx_ne_secondCycle_0 (i : ZMod 8) : vIdx (i + 7) ≠ secondCycleIdx i (7 + 1) := by
  revert i; decide
private lemma vIdx_ne_secondCycle_5 (i : ZMod 8) : vIdx (i + 6) ≠ secondCycleIdx i (6 - 1) := by
  revert i; decide
private lemma vIdx_ne_secondCycle_7 (i : ZMod 8) : vIdx (i + 6) ≠ secondCycleIdx i (6 + 1) := by
  revert i; decide
private lemma wIdx_ne_uIdx_any (i j : ZMod 8) : wIdx i ≠ uIdx j := by revert i j; decide
private lemma wIdx_ne_vIdx_any (i j : ZMod 8) : wIdx i ≠ vIdx j := by revert i j; decide
private lemma wIdx_add3_ne_sub3 (j : ZMod 8) : wIdx (j + 3) ≠ wIdx (j - 3) := by revert j; decide

private lemma thirdNeighbor_eight_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {C : ZMod 8 → V} (hC_inj : Function.Injective C)
    (hC_adj : ∀ t : ZMod 8, G.Adj (C t) (C (t + 1))) (t : ZMod 8) {x : V}
    (hadj : G.Adj (C t) x) (hprev : x ≠ C (t - 1)) (hnext : x ≠ C (t + 1)) :
    thirdNeighbor G hreg (by decide : 3 ≤ 8) C hC_inj hC_adj t = x := by
  classical
  exact (existsUnique_thirdNeighbor hreg (by decide : 3 ≤ 8) C hC_inj hC_adj t).unique
    ((existsUnique_thirdNeighbor hreg (by decide : 3 ≤ 8) C hC_inj hC_adj t).choose_spec.1)
    ⟨hadj, hprev, hnext⟩

/-- Starting from any `8`-cycle `u : ZMod 8 → V` in a connected finite cubic graph `G` satisfying
`(8 : ℕ∞) ≤ G.egirth` and `NoEigenvaluesInOpenNegTwoZero G`, `G` is isomorphic to Tutte's `8`-cage
(`tutteEightCage`, `hardpart.tex:218-479`). -/
theorem nonempty_iso_tutteEightCage_of_eight_cycle
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (heg8 : (8 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    (u : ZMod 8 → V) (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 8, G.Adj (u t) (u (t + 1))) :
    Nonempty (G ≃g tutteEightCage) := by
  let v : ZMod 8 → V := thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj
  have hv_adj : ∀ i : ZMod 8, G.Adj (u i) (v i) :=
    thirdNeighbor_adj hreg (by decide : 3 ≤ 8) hu_inj hu_adj
  have hv_ext : ∀ i : ZMod 8, v i ∉ Set.range u :=
    thirdNeighbor_notMem_range_of_egirth hreg (by decide : 3 ≤ 8) heg8 hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth hreg (by decide : 5 ≤ 8) heg8 hu_inj hu_adj
  -- Step 1: Antipodal common neighbors p 0..p 3 (`v_{04}, v_{15}, v_{26}, v_{37}`) and 20 vertices
  let p : Fin 4 → V := fun r ↦
    (existsUnique_commonNeighbor_antipodal_thirdNeighbor hreg heg8 hno hu_inj hu_adj
      (r.val : ZMod 8)).choose
  have hp_spec : ∀ r : Fin 4,
      G.Adj (v (r.val : ZMod 8)) (p r) ∧ G.Adj (v ((r.val : ZMod 8) + 4)) (p r) := fun r ↦
    (existsUnique_commonNeighbor_antipodal_thirdNeighbor hreg heg8 hno hu_inj hu_adj
      (r.val : ZMod 8)).choose_spec.1
  have hp_ext : ∀ r : Fin 4, p r ∉ Set.range u := fun r ↦
    (commonNeighbor_thirdNeighbor_imp_of_five_le_egirth hreg (by decide : 5 ≤ 8) heg8 hu_inj hu_adj
      (by fin_cases r <;> decide) (hp_spec r).1 (hp_spec r).2).1
  have hvp_adj : ∀ i : ZMod 8, G.Adj (v i) (p ⟨i.val % 4, by omega⟩) := fun i ↦ by
    fin_cases i
    exacts [(hp_spec 0).1, (hp_spec 1).1, (hp_spec 2).1, (hp_spec 3).1,
      (hp_spec 0).2, (hp_spec 1).2, (hp_spec 2).2, (hp_spec 3).2]
  let f20 : Fin 20 → V := fun x ↦
    if x.val < 8 then u (x.val : ZMod 8)
    else if x.val < 16 then v ((x.val - 8 : ℕ) : ZMod 8)
    else p ⟨x.val - 16, by omega⟩
  have hf20_u_val : ∀ (x : Fin 20) (k : Fin 8), x.val = k.val → f20 x = u (k.val : ZMod 8) :=
    fun x k hx ↦ by simp [f20, hx, k.isLt]
  have hf20_v_val : ∀ (x : Fin 20) (k : Fin 8),
      x.val = 8 + k.val → f20 x = v (k.val : ZMod 8) := fun x k hx ↦ by
    simp [f20, show ¬ x.val < 8 by omega, show x.val < 16 by omega, show x.val - 8 = k.val by omega]
  have hf20_p_val : ∀ (x : Fin 20) (r : Fin 4), x.val = 16 + r.val → f20 x = p r := fun x r hx ↦ by
    have hfin : (⟨x.val - 16, by omega⟩ : Fin 4) = r := by apply Fin.ext; dsimp; omega
    simp only [f20, show ¬ x.val < 8 by omega, show ¬ x.val < 16 by omega, ↓reduceIte, hfin]
  have hf20_hom : ∀ x y : Fin 20, adjStage20 x y = true → G.Adj (f20 x) (f20 y) := by
    have hadj_next : ∀ k : Fin 8,
        G.Adj (u (k.val : ZMod 8)) (u (((k.val + 1) % 8 : ℕ) : ZMod 8)) := fun k ↦ by
      have hcast : (((k.val + 1) % 8 : ℕ) : ZMod 8) = (k.val : ZMod 8) + 1 := by revert k; decide
      rw [hcast]; exact hu_adj _
    intro x y h
    obtain ⟨k, ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ :=
      adjStage20_cases h
    · rw [hf20_u_val x k hx, hf20_u_val y ⟨(k.val + 1) % 8, by omega⟩ hy]; exact hadj_next k
    · rw [hf20_u_val y k hy, hf20_u_val x ⟨(k.val + 1) % 8, by omega⟩ hx]; exact (hadj_next k).symm
    · rw [hf20_u_val x k hx, hf20_v_val y k hy]; exact hv_adj _
    · rw [hf20_u_val y k hy, hf20_v_val x k hx]; exact (hv_adj _).symm
    · rw [hf20_v_val x k hx, hf20_p_val y ⟨k.val % 4, by omega⟩ hy]
      simpa [ZMod.val_natCast_of_lt k.isLt] using hvp_adj (k.val : ZMod 8)
    · rw [hf20_v_val y k hy, hf20_p_val x ⟨k.val % 4, by omega⟩ hx]
      exact (show G.Adj (v (k.val : ZMod 8)) (p ⟨k.val % 4, by omega⟩) from by
        simpa [ZMod.val_natCast_of_lt k.isLt] using hvp_adj (k.val : ZMod 8)).symm
  have hf20_loc : ∀ x y z : Fin 20,
      adjStage20 x y = true → adjStage20 x z = true → f20 y = f20 z → y = z := by
    have fin8_cast_inj : ∀ a b : Fin 8, (a.val : ZMod 8) = (b.val : ZMod 8) → a = b := by
      intro a b h; revert a b h; decide
    intro x y z hxy hxz heq
    by_contra hyz
    rcases adjStage20_loc_cases hyz hxy hxz with
      ⟨a, b, hab, hy, hz⟩ | ⟨a, b, hab, hy, hz⟩ |
      ⟨a, b, ⟨hy, hz⟩ | ⟨hz, hy⟩⟩ | ⟨a, r, ⟨hy, hz⟩ | ⟨hz, hy⟩⟩
    · rw [hf20_u_val y a hy, hf20_u_val z b hz] at heq; exact hab (fin8_cast_inj a b (hu_inj heq))
    · rw [hf20_v_val y a hy, hf20_v_val z b hz] at heq; exact hab (fin8_cast_inj a b (hv_inj heq))
    · rw [hf20_u_val y a hy, hf20_v_val z b hz] at heq; exact hv_ext _ ⟨_, heq⟩
    · rw [hf20_u_val z a hz, hf20_v_val y b hy] at heq; exact hv_ext _ ⟨_, heq.symm⟩
    · rw [hf20_u_val y a hy, hf20_p_val z r hz] at heq; exact hp_ext r ⟨_, heq⟩
    · rw [hf20_u_val z a hz, hf20_p_val y r hy] at heq; exact hp_ext r ⟨_, heq.symm⟩
  have hf20_inj : Function.Injective f20 :=
    injective_of_bounded_step_witness heg8 adjStage20 adjStage20_symm dist20 stage20_step_witness
      f20 hf20_hom hf20_loc
  -- Step 2: Third neighbors w 0..w 7 of v 0..v 7 and 28-vertex distinctness
  have hup_ne_zmod : ∀ i : ZMod 8, u i ≠ p ⟨i.val % 4, by omega⟩ :=
    fun i h ↦ hp_ext ⟨i.val % 4, by omega⟩ ⟨i, h⟩
  let w : ZMod 8 → V := fun i ↦
    (existsUnique_thirdNeighbor_of_two_adj hreg (hv_adj i).symm (hvp_adj i) (hup_ne_zmod i)).choose
  have hw_spec : ∀ i : ZMod 8,
      G.Adj (v i) (w i) ∧ w i ≠ u i ∧ w i ≠ p ⟨i.val % 4, by omega⟩ := fun i ↦
    (existsUnique_thirdNeighbor_of_two_adj hreg (hv_adj i).symm (hvp_adj i)
      (hup_ne_zmod i)).choose_spec.1
  let f28 : Fin 28 → V := fun x ↦
    if h20 : x.val < 20 then f20 ⟨x.val, h20⟩ else w ((x.val - 20 : ℕ) : ZMod 8)
  have hf28_u : ∀ i : ZMod 8, f28 (uIdx i) = u i := fun i ↦ by fin_cases i <;> rfl
  have hf28_v : ∀ i : ZMod 8, f28 (vIdx i) = v i := fun i ↦ by fin_cases i <;> rfl
  have hf28_p : ∀ r : Fin 4, f28 (pIdx r) = p r := fun r ↦ by fin_cases r <;> rfl
  have hf28_w : ∀ i : ZMod 8, f28 (wIdx i) = w i := fun i ↦ by fin_cases i <;> rfl
  have hf28_u_val : ∀ (x : Fin 28) (k : Fin 8), x.val = k.val → f28 x = u (k.val : ZMod 8) :=
    fun x k hx ↦ by simp only [f28, show x.val < 20 by omega, ↓reduceDIte]; exact hf20_u_val _ k hx
  have hf28_v_val : ∀ (x : Fin 28) (k : Fin 8),
      x.val = 8 + k.val → f28 x = v (k.val : ZMod 8) := fun x k hx ↦ by
    simp only [f28, show x.val < 20 by omega, ↓reduceDIte]; exact hf20_v_val _ k hx
  have hf28_p_val : ∀ (x : Fin 28) (r : Fin 4), x.val = 16 + r.val → f28 x = p r := fun x r hx ↦ by
    simp only [f28, show x.val < 20 by omega, ↓reduceDIte]; exact hf20_p_val _ r hx
  have hf28_w_val : ∀ (x : Fin 28) (k : Fin 8),
      x.val = 20 + k.val → f28 x = w (k.val : ZMod 8) := fun x k hx ↦ by
    simp [f28, show ¬ x.val < 20 by omega, show x.val - 20 = k.val by omega]
  have hf28_hom : ∀ x y : Fin 28, adjStage28Tree x y = true → G.Adj (f28 x) (f28 y) := by
    intro x y h
    rcases adjStage28Tree_cases h with ⟨x', y', hx, hy, h20⟩ | ⟨k, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · rw [show f28 x = f20 x' by simp [f28, hx, x'.isLt],
        show f28 y = f20 y' by simp [f28, hy, y'.isLt]]
      exact hf20_hom x' y' h20
    · rw [hf28_v_val x k hx, hf28_w_val y k hy]; exact (hw_spec _).1
    · rw [hf28_w_val x k hx, hf28_v_val y k hy]; exact (hw_spec _).1.symm
  have hf28_loc : ∀ x y z : Fin 28,
      adjStage28Tree x y = true → adjStage28Tree x z = true → f28 y = f28 z → y = z := by
    intro x y z hxy hxz heq
    by_contra hyz
    rcases adjStage28Tree_loc_cases hyz hxy hxz with
      ⟨hy20, hz20⟩ | ⟨k, ⟨hy, hz⟩ | ⟨hz, hy⟩ | ⟨hy, hz⟩ | ⟨hz, hy⟩⟩
    · have heq20 : f20 ⟨y.val, hy20⟩ = f20 ⟨z.val, hz20⟩ := by simpa [f28, hy20, hz20] using heq
      exact hyz (Fin.ext (Fin.mk.inj_iff.mp (hf20_inj heq20)))
    · rw [hf28_w_val y k hy, hf28_u_val z k hz] at heq; exact (hw_spec _).2.1 heq
    · rw [hf28_u_val y k hy, hf28_w_val z k hz] at heq; exact (hw_spec _).2.1 heq.symm
    · rw [hf28_w_val y k hy, hf28_p_val z ⟨k.val % 4, by omega⟩ hz] at heq
      exact (hw_spec (k.val : ZMod 8)).2.2 (by simpa [ZMod.val_natCast_of_lt k.isLt] using heq)
    · rw [hf28_p_val y ⟨k.val % 4, by omega⟩ hy, hf28_w_val z k hz] at heq
      exact (hw_spec (k.val : ZMod 8)).2.2 (by simpa [ZMod.val_natCast_of_lt k.isLt] using heq.symm)
  have hf28_inj : Function.Injective f28 :=
    injective_of_bounded_step_witness heg8 adjStage28Tree adjStage28Tree_symm dist28
      stage28_step_witness f28 hf28_hom hf28_loc
  have hv_nb : ∀ j : ZMod 8,
      G.neighborFinset (v j) = {u j, p ⟨j.val % 4, by omega⟩, w j} := fun j ↦
    neighborFinset_eq_of_three_adj hreg (hv_adj j).symm (hvp_adj j) (hw_spec j).1
      (hup_ne_zmod j) (hw_spec j).2.1.symm (hw_spec j).2.2.symm
  have hu_nb : ∀ j : ZMod 8,
      G.neighborFinset (u j) = {u (j - 1), u (j + 1), v j} := fun j ↦
    neighborFinset_eq_of_three_adj hreg
      (by simpa [sub_add_cancel] using (hu_adj (j - 1)).symm) (hu_adj j) (hv_adj j)
      (fun h ↦ zmod8_sub_one_ne_add_one j (hu_inj h))
      (thirdNeighbor_ne_prev hreg (by decide : 3 ≤ 8) hu_inj hu_adj j).symm
      (thirdNeighbor_ne_next hreg (by decide : 3 ≤ 8) hu_inj hu_adj j).symm
  -- Step 3: Second 8-cycle D_i and chords w j ~ w (j + 3)
  let D : ZMod 8 → ZMod 8 → V := fun i t ↦ f28 (secondCycleIdx i t)
  have hD_inj : ∀ i : ZMod 8, Function.Injective (D i) := fun i ↦
    hf28_inj.comp (secondCycleIdx_injective i)
  have hD_adj : ∀ i t : ZMod 8, G.Adj (D i t) (D i (t + 1)) := fun i t ↦
    hf28_hom _ _ (secondCycleIdx_adj i t)
  have hD_third3 : ∀ i : ZMod 8,
      thirdNeighbor G hreg (by decide : 3 ≤ 8) (D i) (hD_inj i) (hD_adj i) 3 = w (i + 4) := fun i ↦
    thirdNeighbor_eight_eq hreg (hD_inj i) (hD_adj i) 3
      ((show D i 3 = v (i + 4) from hf28_v (i + 4)) ▸ (hw_spec (i + 4)).1)
      (fun h ↦ wIdx_ne_secondCycle_2 i (hf28_inj (by rw [hf28_w]; exact h)))
      (fun h ↦ wIdx_ne_secondCycle_4 i (hf28_inj (by rw [hf28_w]; exact h)))
  have hD_third7 : ∀ i : ZMod 8,
      thirdNeighbor G hreg (by decide : 3 ≤ 8) (D i) (hD_inj i) (hD_adj i) 7 = v (i + 7) := fun i ↦
    thirdNeighbor_eight_eq hreg (hD_inj i) (hD_adj i) 7
      ((show D i 7 = u (i + 7) from hf28_u (i + 7)) ▸ hv_adj (i + 7))
      (fun h ↦ vIdx_ne_secondCycle_6 i (hf28_inj (by rw [hf28_v]; exact h)))
      (fun h ↦ vIdx_ne_secondCycle_0 i (hf28_inj (by rw [hf28_v]; exact h)))
  have hD_third6 : ∀ i : ZMod 8,
      thirdNeighbor G hreg (by decide : 3 ≤ 8) (D i) (hD_inj i) (hD_adj i) 6 = v (i + 6) := fun i ↦
    thirdNeighbor_eight_eq hreg (hD_inj i) (hD_adj i) 6
      ((show D i 6 = u (i + 6) from hf28_u (i + 6)) ▸ hv_adj (i + 6))
      (fun h ↦ vIdx_ne_secondCycle_5 i (hf28_inj (by rw [hf28_v]; exact h)))
      (fun h ↦ vIdx_ne_secondCycle_7 i (hf28_inj (by rw [hf28_v]; exact h)))
  have hw_chord_aux : ∀ i : ZMod 8, G.Adj (w (i + 4)) (w (i + 7)) := by
    intro i
    obtain ⟨z, ⟨hz1, hz2⟩, _⟩ :=
      existsUnique_commonNeighbor_antipodal_thirdNeighbor hreg heg8 hno (hD_inj i) (hD_adj i) 3
    rw [hD_third3 i] at hz1
    rw [show (3 : ZMod 8) + 4 = 7 by decide, hD_third7 i] at hz2
    have hz_mem : z ∈ G.neighborFinset (v (i + 7)) := (G.mem_neighborFinset _ _).mpr hz2
    rw [hv_nb (i + 7)] at hz_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl | rfl
    · exfalso
      have hw_mem : w (i + 4) ∈ G.neighborFinset (u (i + 7)) :=
        (G.mem_neighborFinset _ _).mpr hz1.symm
      rw [hu_nb (i + 7)] at hw_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with h | h | h
      · exact wIdx_ne_uIdx_any _ _ (hf28_inj (by rw [hf28_w, hf28_u]; exact h))
      · exact wIdx_ne_uIdx_any _ _ (hf28_inj (by rw [hf28_w, hf28_u]; exact h))
      · exact wIdx_ne_vIdx_any _ _ (hf28_inj (by rw [hf28_w, hf28_v]; exact h))
    · exfalso
      refine not_closed_walk_of_eight_le_egirth heg8 (by decide : 1 ≤ 6) (by decide : 6 ≤ 7)
        (fun k ↦ f28 (shortSixIdx i k)) rfl (fun k hk ↦ ?_)
        (fun k hk heq ↦ shortSixIdx_ne_skip i k hk (hf28_inj heq))
      by_cases hk1 : k = 1
      · subst hk1; simpa only [shortSixIdx, hf28_w, hf28_p] using hz1
      · exact hf28_hom _ _ (shortSixIdx_adj_tree i k hk hk1)
    · exact hz1
  have hw_chord : ∀ j : ZMod 8, G.Adj (w j) (w (j + 3)) := fun j ↦ by
    have h := hw_chord_aux (j - 4)
    rwa [sub_add_cancel j 4, show j - 4 + 7 = j + 3 by ring] at h
  have hw_nb : ∀ j : ZMod 8,
      G.neighborFinset (w j) = {v j, w (j + 3), w (j - 3)} := fun j ↦
    neighborFinset_eq_of_three_adj hreg (hw_spec j).1.symm (hw_chord j)
      (by simpa [sub_add_cancel] using (hw_chord (j - 3)).symm)
      (fun h ↦ (wIdx_ne_vIdx_any _ _).symm (hf28_inj (by rw [hf28_v, hf28_w]; exact h)))
      (fun h ↦ (wIdx_ne_vIdx_any _ _).symm (hf28_inj (by rw [hf28_v, hf28_w]; exact h)))
      (fun h ↦ wIdx_add3_ne_sub3 j (hf28_inj (by rw [hf28_w, hf28_w]; exact h)))
  -- Step 4: Vertex a, 29-vertex distinctness, and edge a ~ p 2 (`v_{26}`) via D_0
  have hv04_ne : v 0 ≠ v 4 := fun h ↦ absurd (hv_inj h) (by decide)
  let a : V := (existsUnique_thirdNeighbor_of_two_adj hreg (hp_spec 0).1.symm (hp_spec 0).2.symm
    hv04_ne).choose
  have ha_spec : G.Adj (p 0) a ∧ a ≠ v 0 ∧ a ≠ v 4 :=
    (existsUnique_thirdNeighbor_of_two_adj hreg (hp_spec 0).1.symm (hp_spec 0).2.symm
      hv04_ne).choose_spec.1
  let f29 : Fin 29 → V := fun x ↦ if h28 : x.val < 28 then f28 ⟨x.val, h28⟩ else a
  have hf29_lt28 : ∀ x : Fin 28, f29 ⟨x.val, by omega⟩ = f28 x := fun x ↦ by simp [f29, x.isLt]
  have hf29_hom : ∀ x y : Fin 29, adjStage29 x y = true → G.Adj (f29 x) (f29 y) := by
    have hww_dir : ∀ k : Fin 8,
        G.Adj (w (k.val : ZMod 8)) (w (((k.val + 3) % 8 : ℕ) : ZMod 8)) := fun k ↦ by
      have hcast : (((k.val + 3) % 8 : ℕ) : ZMod 8) = (k.val : ZMod 8) + 3 := by revert k; decide
      rw [hcast]; exact hw_chord _
    intro x y h
    rcases adjStage29_cases h with
      ⟨x', y', hx, hy, h28⟩ | ⟨k, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show f29 x = f28 x' by simp [f29, hx, x'.isLt],
        show f29 y = f28 y' by simp [f29, hy, y'.isLt]]
      exact hf28_hom x' y' h28
    · rw [show f29 x = w (k.val : ZMod 8) by
          simp only [f29, show x.val < 28 by omega, ↓reduceDIte]; exact hf28_w_val _ k hx,
        show f29 y = w (((k.val + 3) % 8 : ℕ) : ZMod 8) by
          simp only [f29, show y.val < 28 by omega, ↓reduceDIte]
          exact hf28_w_val _ ⟨(k.val + 3) % 8, by omega⟩ hy]
      exact hww_dir k
    · rw [show f29 y = w (k.val : ZMod 8) by
          simp only [f29, show y.val < 28 by omega, ↓reduceDIte]; exact hf28_w_val _ k hy,
        show f29 x = w (((k.val + 3) % 8 : ℕ) : ZMod 8) by
          simp only [f29, show x.val < 28 by omega, ↓reduceDIte]
          exact hf28_w_val _ ⟨(k.val + 3) % 8, by omega⟩ hx]
      exact (hww_dir k).symm
    · exact ha_spec.1
    · exact ha_spec.1.symm
  have hf29_loc : ∀ x y z : Fin 29,
      adjStage29 x y = true → adjStage29 x z = true → f29 y = f29 z → y = z := by
    intro x y z hxy hxz heq
    by_contra hyz
    rcases adjStage29_loc_cases hyz hxy hxz with
      ⟨hy28, hz28⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have heq28 : f28 ⟨y.val, hy28⟩ = f28 ⟨z.val, hz28⟩ := by simpa [f29, hy28, hz28] using heq
      exact hyz (Fin.ext (Fin.mk.inj_iff.mp (hf28_inj heq28)))
    · exact ha_spec.2.1 heq
    · exact ha_spec.2.2 heq
    · exact ha_spec.2.1 heq.symm
    · exact ha_spec.2.2 heq.symm
  have hf29_inj : Function.Injective f29 :=
    injective_of_bounded_step_witness heg8 adjStage29 adjStage29_symm dist29
      stage29_step_witness f29 hf29_hom hf29_loc
  have ha_ne28 : ∀ x : Fin 28, a ≠ f28 x := fun x h ↦ by
    have hval := congrArg Fin.val (hf29_inj (show f29 28 = f29 ⟨x.val, by omega⟩ by
      rw [hf29_lt28]; exact h))
    change 28 = x.val at hval; omega
  have not_adj_uw_of_ne28 : ∀ {q : V}, (∀ x : Fin 28, q ≠ f28 x) →
      (∀ j : ZMod 8, ¬ G.Adj (u j) q) ∧ (∀ j : ZMod 8, ¬ G.Adj (w j) q) := by
    intro q hq; refine ⟨fun j hadj ↦ ?_, fun j hadj ↦ ?_⟩
    · have hmem : q ∈ G.neighborFinset (u j) := (G.mem_neighborFinset _ _).mpr hadj
      rw [hu_nb j] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact hq (uIdx (j - 1)) (by rw [hf28_u]; exact h)
      · exact hq (uIdx (j + 1)) (by rw [hf28_u]; exact h)
      · exact hq (vIdx j) (by rw [hf28_v]; exact h)
    · have hmem : q ∈ G.neighborFinset (w j) := (G.mem_neighborFinset _ _).mpr hadj
      rw [hw_nb j] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact hq (vIdx j) (by rw [hf28_v]; exact h)
      · exact hq (wIdx (j + 3)) (by rw [hf28_w]; exact h)
      · exact hq (wIdx (j - 3)) (by rw [hf28_w]; exact h)
  obtain ⟨ha_nadj_u, ha_nadj_w⟩ := not_adj_uw_of_ne28 ha_ne28
  have ha_p2 : G.Adj a (p 2) := by
    have hD0_2 := thirdNeighbor_eight_eq hreg (hD_inj 0) (hD_adj 0) 2 ha_spec.1
      ha_spec.2.1 ha_spec.2.2
    obtain ⟨z, ⟨hz1, hz2⟩, _⟩ :=
      existsUnique_commonNeighbor_antipodal_thirdNeighbor hreg heg8 hno (hD_inj 0) (hD_adj 0) 2
    rw [hD0_2] at hz1; rw [show (2 : ZMod 8) + 4 = 6 by decide, hD_third6 0] at hz2
    have hz_mem : z ∈ G.neighborFinset (v 6) := (G.mem_neighborFinset _ _).mpr hz2
    rw [hv_nb 6] at hz_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl | rfl
    · exact (ha_nadj_u 6 hz1.symm).elim
    · exact hz1
    · exact (ha_nadj_w 6 hz1.symm).elim
  -- Step 5: Vertex b, 30-vertex distinctness, and edge b ~ p 3 (`v_{37}`) via D_1
  have hv15_ne : v 1 ≠ v 5 := fun h ↦ absurd (hv_inj h) (by decide)
  let b : V := (existsUnique_thirdNeighbor_of_two_adj hreg (hp_spec 1).1.symm (hp_spec 1).2.symm
    hv15_ne).choose
  have hb_spec : G.Adj (p 1) b ∧ b ≠ v 1 ∧ b ≠ v 5 :=
    (existsUnique_thirdNeighbor_of_two_adj hreg (hp_spec 1).1.symm (hp_spec 1).2.symm
      hv15_ne).choose_spec.1
  let f30 : Fin 30 → V := fun x ↦ if h29 : x.val < 29 then f29 ⟨x.val, h29⟩ else b
  have hf30_lt28 : ∀ x : Fin 28, f30 ⟨x.val, by omega⟩ = f28 x := fun x ↦ by
    simp [f30, f29, show x.val < 29 by omega, x.isLt]
  have hf30_hom_stage : ∀ x y : Fin 30, adjStage30 x y = true → G.Adj (f30 x) (f30 y) := by
    intro x y h
    rcases adjStage30_cases h with
      ⟨x', y', hx, hy, h29⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show f30 x = f29 x' by simp [f30, hx, x'.isLt],
        show f30 y = f29 y' by simp [f30, hy, y'.isLt]]
      exact hf29_hom x' y' h29
    · exact ha_p2
    · exact ha_p2.symm
    · exact hb_spec.1
    · exact hb_spec.1.symm
  have hf30_loc : ∀ x y z : Fin 30,
      adjStage30 x y = true → adjStage30 x z = true → f30 y = f30 z → y = z := by
    intro x y z hxy hxz heq
    by_contra hyz
    rcases adjStage30_loc_cases hyz hxy hxz with
      ⟨hy29, hz29⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have heq29 : f29 ⟨y.val, hy29⟩ = f29 ⟨z.val, hz29⟩ := by simpa [f30, hy29, hz29] using heq
      exact hyz (Fin.ext (Fin.mk.inj_iff.mp (hf29_inj heq29)))
    · exact hb_spec.2.1 heq
    · exact hb_spec.2.2 heq
    · exact hb_spec.2.1 heq.symm
    · exact hb_spec.2.2 heq.symm
  have hf30_inj : Function.Injective f30 :=
    injective_of_bounded_step_witness heg8 adjStage30 adjStage30_symm dist30
      stage30_step_witness f30 hf30_hom_stage hf30_loc
  have hb_ne28 : ∀ x : Fin 28, b ≠ f28 x := fun x h ↦ by
    have hval := congrArg Fin.val (hf30_inj (show f30 29 = f30 ⟨x.val, by omega⟩ by
      rw [hf30_lt28]; exact h))
    change 29 = x.val at hval; omega
  obtain ⟨hb_nadj_u, hb_nadj_w⟩ := not_adj_uw_of_ne28 hb_ne28
  have hb_p3 : G.Adj b (p 3) := by
    have hD1_2 := thirdNeighbor_eight_eq hreg (hD_inj 1) (hD_adj 1) 2 hb_spec.1
      hb_spec.2.1 hb_spec.2.2
    obtain ⟨z, ⟨hz1, hz2⟩, _⟩ :=
      existsUnique_commonNeighbor_antipodal_thirdNeighbor hreg heg8 hno (hD_inj 1) (hD_adj 1) 2
    rw [hD1_2] at hz1; rw [show (2 : ZMod 8) + 4 = 6 by decide, hD_third6 1] at hz2
    have hz_mem : z ∈ G.neighborFinset (v 7) := (G.mem_neighborFinset _ _).mpr hz2
    rw [hv_nb 7] at hz_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl | rfl
    · exact (hb_nadj_u 7 hz1.symm).elim
    · exact hz1
    · exact (hb_nadj_w 7 hz1.symm).elim
  -- Step 6: Third 8-cycle E = (u 0, u 1, u 2, v 2, p 2, a, p 0, v 0) and final edge a ~ b
  have hp02_ne : p 0 ≠ p 2 := fun h ↦
    absurd (hf28_inj (show f28 (pIdx 0) = f28 (pIdx 2) by rw [hf28_p, hf28_p]; exact h)) (by decide)
  let a' : V :=
    (existsUnique_thirdNeighbor_of_two_adj hreg ha_spec.1.symm ha_p2 hp02_ne).choose
  have ha'_spec : G.Adj a a' ∧ a' ≠ p 0 ∧ a' ≠ p 2 :=
    (existsUnique_thirdNeighbor_of_two_adj hreg ha_spec.1.symm ha_p2 hp02_ne).choose_spec.1
  let E : ZMod 8 → V := fun t ↦ f30 (thirdCycleIdx t)
  have hE_inj : Function.Injective E := hf30_inj.comp thirdCycleIdx_injective
  have hE_adj : ∀ t : ZMod 8, G.Adj (E t) (E (t + 1)) := fun t ↦
    hf30_hom_stage _ _ (thirdCycleIdx_adj t)
  have hE_1 : thirdNeighbor G hreg (by decide : 3 ≤ 8) E hE_inj hE_adj 1 = v 1 :=
    thirdNeighbor_eight_eq hreg hE_inj hE_adj 1 (hv_adj 1)
      (fun h ↦ absurd (hf28_inj (show f28 (vIdx 1) = f28 (uIdx 0) by rw [hf28_v, hf28_u]; exact h))
        (by decide))
      (fun h ↦ absurd (hf28_inj (show f28 (vIdx 1) = f28 (uIdx 2) by rw [hf28_v, hf28_u]; exact h))
        (by decide))
  have hE_5 : thirdNeighbor G hreg (by decide : 3 ≤ 8) E hE_inj hE_adj 5 = a' :=
    thirdNeighbor_eight_eq hreg hE_inj hE_adj 5 ha'_spec.1 ha'_spec.2.2 ha'_spec.2.1
  have hab : G.Adj a b := by
    obtain ⟨y, ⟨hy1, hy2⟩, _⟩ :=
      existsUnique_commonNeighbor_antipodal_thirdNeighbor hreg heg8 hno hE_inj hE_adj 1
    rw [hE_1] at hy1; rw [show (1 : ZMod 8) + 4 = 5 by decide, hE_5] at hy2
    have hy_mem : y ∈ G.neighborFinset (v 1) := (G.mem_neighborFinset _ _).mpr hy1
    rw [hv_nb 1] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    have ha'_ne_v : ∀ j : ZMod 8, a' ≠ v j := fun j h ↦ by
      have hmem : a ∈ G.neighborFinset (v j) :=
        (G.mem_neighborFinset _ _).mpr (h ▸ ha'_spec.1.symm)
      rw [hv_nb j] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1 | h1
      · exact ha_ne28 (uIdx j) (by rw [hf28_u]; exact h1)
      · exact ha_ne28 (pIdx ⟨j.val % 4, by omega⟩) (by rw [hf28_p]; exact h1)
      · exact ha_ne28 (wIdx j) (by rw [hf28_w]; exact h1)
    rcases hy_mem with rfl | rfl | rfl
    · exfalso
      have ha'_mem : a' ∈ G.neighborFinset (u 1) := (G.mem_neighborFinset _ _).mpr hy2.symm
      rw [hu_nb 1] at ha'_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at ha'_mem
      rcases ha'_mem with h | h | h
      · exact ha_nadj_u (1 - 1) (h ▸ ha'_spec.1.symm)
      · exact ha_nadj_u (1 + 1) (h ▸ ha'_spec.1.symm)
      · exact ha'_ne_v 1 h
    · have hp1_nb : G.neighborFinset (p 1) = {v 1, v 5, b} :=
        neighborFinset_eq_of_three_adj hreg (hp_spec 1).1.symm (hp_spec 1).2.symm hb_spec.1
          hv15_ne hb_spec.2.1.symm hb_spec.2.2.symm
      have ha'_mem : a' ∈ G.neighborFinset (p 1) := (G.mem_neighborFinset _ _).mpr hy2.symm
      rw [hp1_nb] at ha'_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at ha'_mem
      rcases ha'_mem with h | h | h
      · exact (ha'_ne_v 1 h).elim
      · exact (ha'_ne_v 5 h).elim
      · exact h ▸ ha'_spec.1
    · exfalso
      have ha'_mem : a' ∈ G.neighborFinset (w 1) := (G.mem_neighborFinset _ _).mpr hy2.symm
      rw [hw_nb 1] at ha'_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at ha'_mem
      rcases ha'_mem with h | h | h
      · exact ha'_ne_v 1 h
      · exact ha_nadj_w (1 + 3) (h ▸ ha'_spec.1.symm)
      · exact ha_nadj_w (1 - 3) (h ▸ ha'_spec.1.symm)
  -- Step 7: Full homomorphism tutteModelGraph → G and RegularIdentification
  have hf30_hom : ∀ x y : Fin 30, tutteModelGraph.Adj x y → G.Adj (f30 x) (f30 y) := by
    intro x y hadj
    rcases tutteModelGraph_cases hadj with
      hst | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hf30_hom_stage x y hst
    · exact hab
    · exact hab.symm
    · exact hb_p3
    · exact hb_p3.symm
  obtain ⟨e₁⟩ := nonempty_iso_of_hom_injective_of_isRegularOfDegree
    isRegularOfDegree_tutteModelGraph hreg hconn f30 hf30_inj hf30_hom
  obtain ⟨e₂⟩ := nonempty_iso_tutteModelGraph_tutteEightCage
  exact ⟨e₁.symm.trans e₂⟩

/-- **Girth-Eight Uniqueness Theorem** (`hardpart.tex:158-479`): every connected finite cubic graph
`G` of girth `8` with no adjacency eigenvalues in `(-2, 0)` is isomorphic to Tutte's `8`-cage
(`tutteEightCage`). -/
theorem nonempty_iso_tutteEightCage_of_girth_eight
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (hgirth : G.girth = 8) (hno : NoEigenvaluesInOpenNegTwoZero G) :
    Nonempty (G ≃g tutteEightCage) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨_, heg, v₀, c, hc, hlen⟩ := three_le_girth_of_isRegularOfDegree_three G hreg
  have heg8 : (8 : ℕ∞) ≤ G.egirth := by rw [← heg, hgirth]; rfl
  have hc8 : c.length = 8 := hlen.trans hgirth
  obtain ⟨_, u₀, hu₀_inj, hu₀_adj⟩ := exists_cycleMap_of_isCycle hc
  let eqv : ZMod 8 ≃+* ZMod c.length := ZMod.ringEquivCongr hc8.symm
  let u : ZMod 8 → V := fun t ↦ u₀ (eqv t)
  have hu_inj : Function.Injective u := hu₀_inj.comp eqv.injective
  have hu_adj : ∀ t : ZMod 8, G.Adj (u t) (u (t + 1)) := fun t ↦ by
    change G.Adj (u₀ (eqv t)) (u₀ (eqv (t + 1)))
    rw [map_add, map_one]
    exact hu₀_adj (eqv t)
  exact nonempty_iso_tutteEightCage_of_eight_cycle G hreg hconn heg8 hno u hu_inj hu_adj

end CageReconstruction

end Papers.arxiv_2506_05861
