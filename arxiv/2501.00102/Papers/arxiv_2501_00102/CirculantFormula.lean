module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Abundancy of $z$-\v
   Solt\'es' digraphs", arXiv:2501.00102 (v1), https://arxiv.org/abs/2501.00102v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2501_00102.BaseAndFull

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Circulant Vertex-Deletion Distances and Detour Identities

Vertex-deletion distance formulas, exact detour sums (`sum_detours_circulant_Icc`,
`rat_totalDist_deleteVert_sub_circulant_Icc`), and gapped `W(D) - W(D \ v)` shift formulas
(`totalDist_sub_deleteVert_circulantBaseSet`) for circulant digraphs from Section 2 of Stijn
Cambie, *"Abundancy of $z$-\v Solt\'es' digraphs"* (`arXiv:2501.00102v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2501_00102.dist_deleteVert_circulant_Icc`,
  `Papers.arxiv_2501_00102.sum_detours_circulant_Icc`,
  `Papers.arxiv_2501_00102.totalDist_sub_deleteVert_circulant_Icc`,
  `Papers.arxiv_2501_00102.rat_totalDist_deleteVert_sub_circulant_Icc`
- `Papers.arxiv_2501_00102.sum_detours_circulantBaseSet`,
  `Papers.arxiv_2501_00102.totalDist_sub_deleteVert_circulantBaseSet`

## Source correspondence

- `SD.tex`: Section 2 (lines 242–293).

## Formalization Notes

In the proof of Claim 8 (`SD.tex`, lines 286–290), discarding `{m - ℓ + 1, ..., m - 2}` from
`[1, m]` increases both `σ⁺(v)` and the detour sum by `binom(ℓ - 1, 2)` rather than `binom(ℓ, 2)`
and `ℓ - 2`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

/-! ### Section 3: Vertex-Deletion Distances and Detour Identities -/

section DeletedDistancesAndDetours

private lemma zmod_val_pos_cf {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) :
    1 ≤ x.val :=
  Nat.pos_of_ne_zero fun h ↦ hx (ZMod.val_injective n (h.trans ZMod.val_zero.symm))

/-- Exact shortest-path distance from `u` to `w` (`1 ≤ u, w ≤ n - 1`) in
`D(n, circulantBaseSet m ℓ) \ 0`. -/
def dDelBase (m ℓ n u w : ℕ) : ℕ :=
  if u ≤ w then forwardSteps m ℓ (w - u) else min (u - w) (wrapCostBase m ℓ n u w)

lemma dDelBase_def (m ℓ n u w : ℕ) :
    dDelBase m ℓ n u w =
      if u ≤ w then forwardSteps m ℓ (w - u) else min (u - w) (wrapCostBase m ℓ n u w) := rfl

private lemma dDelBase_self {m ℓ n u : ℕ} (hm : 1 ≤ m) : dDelBase m ℓ n u u = 0 := by
  simp [dDelBase, forwardSteps_zero hm]

private lemma dDelBase_pos_of_ne {m ℓ n u w : ℕ} (hm : 2 ≤ m) (hℓm : ℓ ≤ m) (hun : u < n)
    (hw1 : 1 ≤ w) (hne : w ≠ u) : 1 ≤ dDelBase m ℓ n u w := by
  simp only [dDelBase]; split_ifs with hle
  · exact (forwardSteps_pos_iff hm hℓm).mpr (by omega)
  · exact le_min (by omega) (wrapCostBase_pos hm hℓm (by omega))

private lemma wrapCostBase_step_dec {m ℓ n u x : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (hun : u < n) (hx2 : 2 ≤ x) :
    wrapCostBase m ℓ n u (x - 1) ≤ wrapCostBase m ℓ n u x + 1 := by
  have hℓ_le_m : ℓ ≤ m := by omega
  have hk := (wrapCostBase_le_iff hm hℓ hℓm hun (by omega) (wrapCostBase m ℓ n u x)).mp le_rfl
  rw [wrapCostBase_le_iff hm hℓ hℓm hun (by omega) (wrapCostBase m ℓ n u x + 1)]
  generalize wrapCostBase m ℓ n u x = k at hk ⊢
  rcases hk with ⟨hfs, _, _⟩
  have hfs_k := (forwardSteps_le_iff hm hℓ_le_m (n + x - u) k).mp hfs
  have hle_km : n + x - u ≤ k * m := by rcases hfs_k with ⟨_, h0⟩ | ⟨_, h1 | ⟨_, h2⟩⟩ <;> omega
  have hkm : (k + 1) * m = k * m + m := by ring
  refine ⟨?_, by omega, fun ⟨_, _, hkℓ, heq, _⟩ ↦ ?_⟩
  · rw [show n + (x - 1) - u = n + x - u - 1 by omega]
    exact le_trans (forwardSteps_step_sub_one hm hℓ_le_m (by omega)) (by omega)
  · have : (k + 1) * (m - 1) = k * m + m - (k + 1) := by rw [Nat.mul_sub_one, hkm]
    omega

private lemma wrapCostBase_step_add {m ℓ n u x s : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (hun : u < n) (hx1 : 1 ≤ x)
    (hs : s ∈ circulantBaseSet m ℓ) :
    wrapCostBase m ℓ n u (x + s) ≤ wrapCostBase m ℓ n u x + 1 := by
  have hℓ_le_m : ℓ ≤ m := by omega
  have hk := (wrapCostBase_le_iff hm hℓ hℓm hun hx1 (wrapCostBase m ℓ n u x)).mp le_rfl
  rw [wrapCostBase_le_iff hm hℓ hℓm hun (by omega) (wrapCostBase m ℓ n u x + 1)]
  generalize wrapCostBase m ℓ n u x = k at hk ⊢
  rcases hk with ⟨hfs, hn1, hn2⟩
  have hfs_k := (forwardSteps_le_iff hm hℓ_le_m (n + x - u) k).mp hfs
  have hle_km : n + x - u ≤ k * m := by rcases hfs_k with ⟨_, h0⟩ | ⟨_, h1 | ⟨_, h2⟩⟩ <;> omega
  have hs_le_m : s ≤ m := by rw [mem_circulantBaseSet_iff] at hs; omega
  have hkm : (k + 1) * m = k * m + m := by ring
  refine ⟨?_, fun ⟨heq, hdvdA⟩ ↦ hn1 ⟨by omega, hdvdA⟩, ?_⟩
  · rw [show n + (x + s) - u = (n + x - u) + s by omega]
    exact le_trans (forwardSteps_step_add hm hℓ_le_m hs) (by omega)
  · rintro ⟨hℓ3, _, hkℓ, heq, hdvdA⟩
    have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
    have hkm1 : (k + 1) * (m - 1) = k * (m - 1) + (m - 1) := by ring
    have hkm1_sub : (k + 1) * (m - 1) = (k + 1) * m - (k + 1) := Nat.mul_sub_one _ _
    have hm_km1 : m ≤ (k + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    rcases hfs_k with ⟨_, h0⟩ | ⟨_, hxl | ⟨hxr1, hxr2⟩⟩
    · omega
    · omega
    · rw [mem_circulantBaseSet_iff] at hs
      rcases hs with ⟨_, hsm⟩ | hs1 | hs2
      · omega
      · have heq_k : n + x - u = k * (m - 1) := by omega
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk_eq : k = 1 := by omega
          rw [hk_eq, one_mul] at heq_k
          exact absurd (Nat.le_of_dvd (by omega) hdvdA) (by omega)
        exact hn2 ⟨hℓ3, hk2, by omega, heq_k, hdvdA⟩
      · omega

private lemma wrapCostBase_step_wrap {m ℓ n u x s : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (hux : u ≤ x) (hxn : x < n)
    (hs : s ∈ circulantBaseSet m ℓ) (hwrap : n < x + s) :
    wrapCostBase m ℓ n u (x + s - n) ≤ forwardSteps m ℓ (x - u) + 1 := by
  have hℓ_le_m : ℓ ≤ m := by omega
  have hs_le_m : s ≤ m := by rw [mem_circulantBaseSet_iff] at hs; omega
  let y := x + s - n
  have hy1 : 1 ≤ y := by dsimp only [y]; omega
  have hy_lt_m : y < m := by dsimp only [y]; omega
  have hstep := forwardSteps_step_add hm hℓ_le_m (x := x - u) hs
  rw [wrapCostBase_le_iff hm hℓ hℓm (by omega) hy1 (forwardSteps m ℓ (x - u) + 1)]
  have hfs_k := (forwardSteps_le_iff hm hℓ_le_m (x - u) (forwardSteps m ℓ (x - u))).mp le_rfl
  generalize forwardSteps m ℓ (x - u) = k at hstep hfs_k ⊢
  have hsum : n + y - u = (x - u) + s := by dsimp only [y]; omega
  refine ⟨hsum ▸ hstep, fun ⟨heq, hdvdA⟩ ↦ ?_, fun ⟨hℓ3, _, hkℓ, heq, hdvdA⟩ ↦ ?_⟩
  · have hdvdS : m ∣ (n - u) + y := ⟨k + 1, by
      rw [show (n - u) + y = n + y - u by omega, heq]; ring⟩
    exact absurd (Nat.le_of_dvd hy1 ((Nat.dvd_add_right hdvdA).mp hdvdS)) (by omega)
  · have hdvdS : (m - 1) ∣ (n - u) + y := ⟨k + 1, by
      rw [show (n - u) + y = n + y - u by omega, heq]; ring⟩
    have hy_eq : y = m - 1 :=
      le_antisymm (by omega) (Nat.le_of_dvd hy1 ((Nat.dvd_add_right hdvdA).mp hdvdS))
    have hx_eq : x = n - 1 := by dsimp only [y] at hy_eq; omega
    have hs_eq : s = m := by dsimp only [y] at hy_eq; omega
    have hkm1 : (k + 1) * (m - 1) = k * (m - 1) + (m - 1) := by ring
    rcases hfs_k with ⟨hk0, _⟩ | ⟨hk1, hxl | ⟨hxr1, _⟩⟩
    · subst hk0; dsimp only [y] at heq; omega
    · have hmul := Nat.mul_sub_one k m
      have hmk := Nat.le_mul_of_pos_left m hk1
      dsimp only [y] at heq; omega
    · have hpos := Nat.mul_pos hk1 (by omega : 0 < m - 1)
      dsimp only [y] at heq; omega

private def ValidWrapPred (m ℓ A B k s : ℕ) : Prop :=
  s ∈ circulantBaseSet m ℓ ∧ s ≤ A + B ∧ s ≠ B ∧
    forwardSteps m ℓ (A + B - s) ≤ k - 1 ∧
    (s < B → ¬ (A + B - s = (k - 1) * m ∧ m ∣ A) ∧
      ¬ (3 ≤ ℓ ∧ 2 ≤ k - 1 ∧ k - 1 ≤ ℓ - 1 ∧ A + B - s = (k - 1) * (m - 1) ∧ (m - 1) ∣ A))

private lemma validWrapPred_of_le_gap {m ℓ A B k s : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : ℓ ≤ m)
    (hk2 : 2 ≤ k) (hs : s ∈ circulantBaseSet m ℓ) (hs_le : s ≤ A + B) (hs_ne : s ≠ B)
    (hgap : A + B - s ≤ (k - 1) * m - ℓ) : ValidWrapPred m ℓ A B k s := by
  have hm_km1 : m ≤ (k - 1) * m := by simpa using Nat.mul_le_mul_right m (by omega : 1 ≤ k - 1)
  refine ⟨hs, hs_le, hs_ne,
    (forwardSteps_le_iff hm hℓm _ (k - 1)).mpr (.inr ⟨by omega, .inl hgap⟩), fun _ ↦ ⟨by omega, ?_⟩⟩
  rintro ⟨_, _, hkℓ, heq2, _⟩
  have hmul := Nat.mul_sub_one (k - 1) m; omega

private lemma wrapCostBase_pred_high {m ℓ A B k : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (hA1 : 1 ≤ A) (hk2 : 2 ≤ k)
    (hn1_k : ¬ (A + B = k * m ∧ m ∣ A))
    (hn2_k : ¬ (3 ≤ ℓ ∧ 2 ≤ k ∧ k ≤ ℓ - 1 ∧ A + B = k * (m - 1) ∧ (m - 1) ∣ A))
    (hxr1 : k * (m - 1) ≤ A + B) (hxr2 : A + B ≤ k * m) :
    ∃ s, ValidWrapPred m ℓ A B k s := by
  have hℓ_le_m : ℓ ≤ m := by omega
  have hk10 : k - 1 + 1 = k := by omega
  have hkm : (k - 1) * m + m = k * m :=
    calc (k - 1) * m + m = (k - 1 + 1) * m := by ring
      _ = k * m := by rw [hk10]
  have hkm1 : (k - 1) * (m - 1) + (m - 1) = k * (m - 1) :=
    calc (k - 1) * (m - 1) + (m - 1) = (k - 1 + 1) * (m - 1) := by ring
      _ = k * (m - 1) := by rw [hk10]
  have hm_km1 : m ≤ (k - 1) * m := by simpa using Nat.mul_le_mul_right m (by omega : 1 ≤ k - 1)
  have hm1_km1 : m - 1 ≤ (k - 1) * (m - 1) := by
    simpa using Nat.mul_le_mul_right (m - 1) (by omega : 1 ≤ k - 1)
  have hsub_le : (k - 1) * (m - 1) ≤ (k - 1) * m := Nat.mul_le_mul_left (k - 1) (by omega)
  by_cases htop : A + B = k * m
  · have hBm : B ≠ m := fun hB_eq ↦ hn1_k ⟨htop, ⟨k - 1, by
      have hA_eq : A = (k - 1) * m := by omega
      rw [hA_eq, mul_comm]⟩⟩
    refine ⟨m, by simp [mem_circulantBaseSet_iff], by omega, hBm.symm, ?_,
      fun _ ↦ ⟨fun ⟨_, hdvdA⟩ ↦ hn1_k ⟨htop, hdvdA⟩, fun ⟨hℓ3, _, hkℓ, heq2, _⟩ ↦ ?_⟩⟩
    · rw [show A + B - m = (k - 1) * m by omega, forwardSteps_mul_m hm hℓ_le_m (by omega)]
    · have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
      exact not_dvd_mul_sub_one (r := k - 1) hm (by omega) (by omega)
        ⟨k - 1, by rw [mul_comm m (k - 1)]; omega⟩
  · by_cases hsub1_dvd : A + B = k * m - 1 ∧ m ∣ A
    · rcases hsub1_dvd with ⟨hsum1, hdvdA⟩
      have hBm : B ≠ m := by
        intro hB_eq
        obtain ⟨q, hq⟩ : m ∣ (k - 1) * m - 1 := (show A = (k - 1) * m - 1 by omega) ▸ hdvdA
        have hq_lt : q < k - 1 := by
          by_contra hge
          have h1 := Nat.mul_le_mul_left m (not_lt.mp hge)
          have h2 := mul_comm (k - 1) m
          omega
        have : m * (q + 1) ≤ (k - 1) * m := by
          rw [mul_comm]; exact Nat.mul_le_mul_right m (by omega)
        have : m * (q + 1) = m * q + m := by ring
        omega
      have hmul : (k - 1) * (m - 1) = (k - 1) * m - (k - 1) := Nat.mul_sub_one _ _
      refine ⟨m, by simp [mem_circulantBaseSet_iff], by omega, hBm.symm,
        (forwardSteps_le_iff hm hℓ_le_m _ (k - 1)).mpr (.inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩),
        fun _ ↦ ⟨by omega, fun ⟨hℓ3, _, hkℓ, heq2, _⟩ ↦ ?_⟩⟩
      have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega); omega
    · by_cases hBm1 : B = m - 1
      · subst hBm1
        refine ⟨m, by simp [mem_circulantBaseSet_iff], by omega, by omega, ?_, fun hlt ↦ by omega⟩
        rw [forwardSteps_le_iff hm hℓ_le_m _ (k - 1)]
        by_cases hsum_eq : A + (m - 1) = k * (m - 1)
        · have hℓk : ℓ ≤ k := by
            by_contra hlt_ℓ; have hA_eq : A = (k - 1) * (m - 1) := by omega
            exact hn2_k ⟨by omega, hk2, by omega, hsum_eq, ⟨k - 1, by rw [hA_eq]; ring⟩⟩
          have hmul := Nat.mul_sub_one (k - 1) m
          exact .inr ⟨by omega, .inl (by omega)⟩
        · exact .inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩
      · by_cases hkℓ_dvd : 3 ≤ ℓ ∧ k = ℓ ∧ A + B = k * (m - 1) ∧ (m - 1) ∣ A
        · rcases hkℓ_dvd with ⟨hℓ3, hk_eq_ℓ, hsum_m1, hdvdA⟩
          have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
          have hBm : B ≠ m := fun hB_eq ↦ by
            have hdvdB : (m - 1) ∣ B := (Nat.dvd_add_right hdvdA).mp ⟨k, by rw [hsum_m1]; ring⟩
            rw [show B = (m - 1) + 1 by omega] at hdvdB
            exact absurd (Nat.le_of_dvd (by omega)
              ((Nat.dvd_add_right (dvd_refl (m - 1))).mp hdvdB)) (by omega)
          have hmul_k : k * (m - 1) = (k - 1) * m + m - k := by rw [Nat.mul_sub_one, ← hkm]
          exact ⟨m, validWrapPred_of_le_gap hm hℓ hℓ_le_m hk2
            (by simp [mem_circulantBaseSet_iff]) (by omega) hBm.symm (by omega)⟩
        · refine ⟨m - 1, by simp [mem_circulantBaseSet_iff], by omega, Ne.symm hBm1,
            (forwardSteps_le_iff hm hℓ_le_m _ (k - 1)).mpr
              (.inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩),
            fun _ ↦ ⟨fun ⟨heq1, hdvdA⟩ ↦ hsub1_dvd ⟨by omega, hdvdA⟩,
              fun ⟨hℓ3, hk3, hkℓ, heq2, hdvdA⟩ ↦ ?_⟩⟩
          have hsum_m1 : A + B = k * (m - 1) := by omega
          rcases eq_or_lt_of_le (by omega : k ≤ ℓ) with hk_eq | hk_lt
          · exact hkℓ_dvd ⟨hℓ3, hk_eq, hsum_m1, hdvdA⟩
          · exact hn2_k ⟨hℓ3, hk2, by omega, hsum_m1, hdvdA⟩

private lemma wrapCostBase_pred_exists {m ℓ n u y : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (hun : u < n) (hy1 : 1 ≤ y)
    (hlt : wrapCostBase m ℓ n u y < u - y) :
    ∃ s, ValidWrapPred m ℓ (n - u) y (wrapCostBase m ℓ n u y) s := by
  have hℓ_le_m : ℓ ≤ m := by omega
  let A := n - u; let B := y
  have hA1 : 1 ≤ A := by omega
  have hAB : n + y - u = A + B := by omega
  have hwc_le := (wrapCostBase_le_iff hm hℓ hℓm hun hy1 (wrapCostBase m ℓ n u y)).mp le_rfl
  have hwc_not : ¬ wrapCostBase m ℓ n u y ≤ wrapCostBase m ℓ n u y - 1 := by
    have := wrapCostBase_pos hm hℓ_le_m (n := n) (u := u) (w := y) (by omega)
    omega
  rw [wrapCostBase_le_iff hm hℓ hℓm hun hy1] at hwc_not
  generalize wrapCostBase m ℓ n u y = k at hlt hwc_le hwc_not ⊢
  rw [hAB] at hwc_le hwc_not
  rcases hwc_le with ⟨hfs_k, hn1_k, hn2_k⟩
  have hk1 : 1 ≤ k := by have := (forwardSteps_pos_iff hm hℓ_le_m).mpr (by omega : 0 < A + B); omega
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have hfs1 := (forwardSteps_le_iff hm hℓ_le_m (A + B) 1).mp hfs_k
    refine ⟨A + B, by rw [mem_circulantBaseSet_iff]; rcases hfs1 with ⟨h0, _⟩ | ⟨_, h1 | ⟨h2, h3⟩⟩
      <;> omega, le_rfl, by omega, ?_, fun h ↦ by omega⟩
    rw [Nat.sub_self, forwardSteps_zero (by omega)]
  · have hk2 : 2 ≤ k := by omega
    have hk10 : k - 1 + 1 = k := by omega
    have hkm : (k - 1) * m + m = k * m :=
      calc (k - 1) * m + m = (k - 1 + 1) * m := by ring
        _ = k * m := by rw [hk10]
    have hm_km1 : m ≤ (k - 1) * m := by simpa using Nat.mul_le_mul_right m (by omega : 1 ≤ k - 1)
    by_cases he1 : A + B = (k - 1) * m ∧ m ∣ A
    · rcases he1 with ⟨hsum, hdvdA⟩
      have hBm : m ≤ B := Nat.le_of_dvd hy1 ((Nat.dvd_add_right hdvdA).mp ⟨k - 1, by
        rw [hsum]; ring⟩)
      have hk3 : 3 ≤ k := by
        have hAm : m ≤ A := Nat.le_of_dvd hA1 hdvdA
        by_contra hlt3; have hk_2 : k = 2 := by omega
        rw [hk_2, show (2 - 1) * m = m from one_mul m] at hsum; omega
      have hk21 : k - 2 + 1 = k - 1 := by omega
      have hkm2 : (k - 2) * m + m = (k - 1) * m :=
        calc (k - 2) * m + m = (k - 2 + 1) * m := by ring
          _ = (k - 1) * m := by rw [hk21]
      have hm_km2 : m ≤ (k - 2) * m := by simpa using Nat.mul_le_mul_right m (by omega : 1 ≤ k - 2)
      rcases eq_or_lt_of_le hm with rfl | hm3
      · exact ⟨2 - 1, by simp [mem_circulantBaseSet_iff], by omega, by omega,
          (forwardSteps_le_iff hm hℓ_le_m _ (k - 1)).mpr
            (.inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩), fun _ ↦ ⟨by omega, by omega⟩⟩
      · exact ⟨m - 1, validWrapPred_of_le_gap hm hℓ hℓ_le_m hk2
          (by simp [mem_circulantBaseSet_iff]) (by omega) (by omega) (by omega)⟩
    · by_cases he2 : 3 ≤ ℓ ∧ 2 ≤ k - 1 ∧ k - 1 ≤ ℓ - 1 ∧
          A + B = (k - 1) * (m - 1) ∧ (m - 1) ∣ A
      · rcases he2 with ⟨hℓ3, hk3, hkℓ, hsum, hdvdA⟩
        have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
        have hBm1 : m - 1 ≤ B := Nat.le_of_dvd hy1 ((Nat.dvd_add_right hdvdA).mp ⟨k - 1, by
          rw [hsum]; ring⟩)
        have hmul1 : (k - 1) * (m - 1) = (k - 1) * m - (k - 1) := Nat.mul_sub_one _ _
        have hk21 : k - 2 + 1 = k - 1 := by omega
        have hmul2 : (k - 2) * (m - 1) + (m - 1) = (k - 1) * (m - 1) :=
          calc (k - 2) * (m - 1) + (m - 1) = (k - 2 + 1) * (m - 1) := by ring
            _ = (k - 1) * (m - 1) := by rw [hk21]
        have hm1_pos : m - 1 ≤ (k - 2) * (m - 1) := by
          simpa using Nat.mul_le_mul_right (m - 1) (by omega : 1 ≤ k - 2)
        exact ⟨m - ℓ, validWrapPred_of_le_gap hm hℓ hℓ_le_m hk2
          (by simp [mem_circulantBaseSet_iff]; omega) (by omega) (by omega) (by omega)⟩
      · have hfs_not : ¬ forwardSteps m ℓ (A + B) ≤ k - 1 := fun h ↦ hwc_not ⟨h, he1, he2⟩
        have hfs_le := (forwardSteps_le_iff hm hℓ_le_m (A + B) k).mp hfs_k
        have hS_not_base : A + B ∉ circulantBaseSet m ℓ := fun hmem ↦ by
          have h1 := forwardSteps_step_add hm hℓ_le_m (x := 0) hmem
          rw [zero_add, forwardSteps_zero (by omega)] at h1; exact hfs_not (by omega)
        rw [mem_circulantBaseSet_iff] at hS_not_base
        by_cases hSm2 : A + B ≤ m - 2
        · have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
          have hk_eq2 : k = 2 := by
            by_contra hne2; apply hfs_not
            have : 2 * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
            exact (forwardSteps_le_iff hm hℓ_le_m (A + B) (k - 1)).mpr
              (.inr ⟨by omega, .inl (by omega)⟩)
          have hk1_m : (k - 1) * m = m := by rw [hk_eq2, show 2 - 1 = 1 from rfl, one_mul]
          by_cases hB_ne : B ≠ m - ℓ
          · exact ⟨m - ℓ, validWrapPred_of_le_gap hm hℓ hℓ_le_m hk2
              (by simp [mem_circulantBaseSet_iff]; omega) (by omega) hB_ne.symm (by omega)⟩
          · push Not at hB_ne
            exact ⟨B - 1, validWrapPred_of_le_gap hm hℓ hℓ_le_m hk2
              (by simp [mem_circulantBaseSet_iff]; omega) (by omega) (by omega) (by omega)⟩
        · rcases hfs_le with ⟨_, _⟩ | ⟨_, hxl | ⟨hxr1, hxr2⟩⟩
          · omega
          · by_cases hBm : B ≠ m
            · exact ⟨m, validWrapPred_of_le_gap hm hℓ hℓ_le_m hk2
                (by simp [mem_circulantBaseSet_iff]) (by omega) hBm.symm (by omega)⟩
            · push Not at hBm
              by_cases hA_top : A = (k - 1) * m - ℓ
              · have hm_gt_ℓ : ℓ + 1 ≤ m := by
                  by_contra hle_ℓ; have hk21 : k - 2 + 1 = k - 1 := by omega
                  have hkm2 : (k - 2) * m + m = (k - 1) * m :=
                    calc (k - 2) * m + m = (k - 2 + 1) * m := by ring
                      _ = (k - 1) * m := by rw [hk21]
                  exact he1 ⟨by omega, ⟨k - 2, by rw [mul_comm]; omega⟩⟩
                refine ⟨m - ℓ, by simp [mem_circulantBaseSet_iff]; omega, by omega, by omega, ?_,
                  fun _ ↦ ⟨fun ⟨_, hdvdA⟩ ↦ ?_, fun ⟨hℓ3, _, hkℓ, heq2, _⟩ ↦ ?_⟩⟩
                · rw [show A + B - (m - ℓ) = (k - 1) * m by omega,
                    forwardSteps_mul_m hm hℓ_le_m (by omega)]
                · have hdvdℓ : m ∣ ℓ := (Nat.dvd_add_right hdvdA).mp
                    ((show A + ℓ = (k - 1) * m by omega) ▸ dvd_mul_left m (k - 1))
                  exact absurd (Nat.le_of_dvd (by omega) hdvdℓ) (by omega)
                · have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
                  exact not_dvd_mul_sub_one (r := k - 1) hm (by omega) (by omega)
                    ⟨k - 1, by rw [mul_comm m (k - 1)]; omega⟩
              · exact ⟨m - 1, validWrapPred_of_le_gap hm hℓ hℓ_le_m hk2
                  (by simp [mem_circulantBaseSet_iff]) (by omega) (by omega) (by omega)⟩
          · exact wrapCostBase_pred_high hm hℓ hℓm hA1 hk2 hn1_k hn2_k hxr1 hxr2

private def mkNeZero {n : ℕ} (t : ℕ) (ht1 : 1 ≤ t) (htn : t < n) :
    {z : ZMod n // z ≠ 0} :=
  ⟨(t : ZMod n), fun h0 ↦ by
    have hv := ZMod.val_natCast_of_lt htn; rw [h0, ZMod.val_zero] at hv; omega⟩

@[simp] private lemma mkNeZero_val {n : ℕ} (t : ℕ) (ht1 : 1 ≤ t) (htn : t < n) :
    (mkNeZero t ht1 htn).1.val = t := ZMod.val_natCast_of_lt htn

/-- Exact distance in `deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0` for
`n = a * (m + 1) + 1 + r` (`2 ≤ m`, `ℓ = 2 ∨ 2 * ℓ ≤ m - 1`, `1 ≤ a`). -/
theorem dist_deleteVert_circulantBaseSet {m ℓ a r : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (ha : 1 ≤ a)
    (u w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0}) :
    (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) 0).dist u w =
      dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val w.1.val := by
  let n := a * (m + 1) + 1 + r
  have hn_ge : m + 2 ≤ a * (m + 1) + 1 + r := by nlinarith
  have : NeZero n := ⟨by dsimp only [n]; omega⟩
  have hℓ_le_m : ℓ ≤ m := by omega
  have hu1 : 1 ≤ u.1.val := zmod_val_pos_cf u.2
  have hult : u.1.val < a * (m + 1) + 1 + r := u.1.val_lt
  have hstep_fn : ∀ x y : {z : ZMod n // z ≠ 0},
      (deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0).Adj x y →
      dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val y.1.val ≤
        dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val x.1.val + 1 := by
    intro x y hadj
    have hx1 : 1 ≤ x.1.val := zmod_val_pos_cf x.2
    have hxlt : x.1.val < a * (m + 1) + 1 + r := x.1.val_lt
    have hy1 : 1 ≤ y.1.val := zmod_val_pos_cf y.2
    rw [deleteVert_adj, circulantDigraph_adj] at hadj
    rcases hadj with hdec | ⟨s, hs, hadd⟩
    · have hval := zmod_val_sub_one' (n := n) (by dsimp only [n]; omega) x.1
      rw [← hdec] at hval; dsimp only [n] at hval
      have hy_eq : y.1.val = x.1.val - 1 := by split_ifs at hval <;> omega
      have hx2 : 2 ≤ x.1.val := by split_ifs at hval <;> omega
      rw [hy_eq]
      rcases lt_trichotomy u.1.val x.1.val with hlt_ux | heq_ux | hgt_ux
      · simp only [dDelBase, show u.1.val ≤ x.1.val - 1 by omega, show u.1.val ≤ x.1.val by omega,
          ↓reduceIte, show x.1.val - 1 - u.1.val = x.1.val - u.1.val - 1 by omega]
        exact forwardSteps_step_sub_one hm hℓ_le_m (by omega)
      · rw [← heq_ux, dDelBase_self (by omega)]
        simp only [dDelBase, show ¬ u.1.val ≤ u.1.val - 1 by omega, ↓reduceIte]
        exact le_trans (min_le_left _ _) (by omega)
      · simp only [dDelBase, show ¬ u.1.val ≤ x.1.val - 1 by omega,
          show ¬ u.1.val ≤ x.1.val by omega, ↓reduceIte]
        have hwc := wrapCostBase_step_dec hm hℓ hℓm hult hx2
        exact min_le_iff.mpr (Or.elim
          (le_total (u.1.val - x.1.val) (wrapCostBase m ℓ (a * (m + 1) + 1 + r) u.1.val x.1.val))
          (fun h ↦ .inl (by rw [min_eq_left h]; omega))
          (fun h ↦ .inr (by rw [min_eq_right h]; omega)))
    · have hs_le_m : s ≤ m := by rw [mem_circulantBaseSet_iff] at hs; omega
      have hval := zmod_val_add_nat' (n := n) (k := s) (by dsimp only [n]; omega) x.1
      rw [← hadd] at hval; dsimp only [n] at hval
      split_ifs at hval with hlt_n
      · rw [hval]
        rcases le_or_gt u.1.val x.1.val with hux | hxu
        · simp only [dDelBase, show u.1.val ≤ x.1.val + s by omega, hux, ↓reduceIte,
            show x.1.val + s - u.1.val = (x.1.val - u.1.val) + s by omega]
          exact forwardSteps_step_add hm hℓ_le_m hs
        · rcases le_or_gt u.1.val (x.1.val + s) with huxs | hxsu
          · have hdx_pos := dDelBase_pos_of_ne hm hℓ_le_m hult hx1 (by omega)
            have hfs2 :=
              forwardSteps_le_two_of_lt hm hℓ_le_m (x := x.1.val + s - u.1.val) (by omega)
            have hgoal : forwardSteps m ℓ (x.1.val + s - u.1.val) ≤
                dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val x.1.val + 1 := by omega
            simpa only [dDelBase, huxs, ↓reduceIte] using hgoal
          · simp only [dDelBase, show ¬ u.1.val ≤ x.1.val + s by omega,
              show ¬ u.1.val ≤ x.1.val by omega, ↓reduceIte]
            have hwc := wrapCostBase_step_add hm hℓ hℓm hult hx1 hs
            exact min_le_iff.mpr (Or.elim
              (le_total (u.1.val - x.1.val)
                (wrapCostBase m ℓ (a * (m + 1) + 1 + r) u.1.val x.1.val))
              (fun h ↦ .inl (by rw [min_eq_left h]; omega))
              (fun h ↦ .inr (by rw [min_eq_right h]; omega)))
      · have hwrap : a * (m + 1) + 1 + r < x.1.val + s := by omega
        rw [hval]
        rcases le_or_gt u.1.val (x.1.val + s - (a * (m + 1) + 1 + r)) with huy | hyu
        · have hdx_pos := dDelBase_pos_of_ne hm hℓ_le_m hult hx1 (by omega)
          have hfs2 := forwardSteps_le_two_of_lt hm hℓ_le_m
            (x := x.1.val + s - (a * (m + 1) + 1 + r) - u.1.val) (by omega)
          have hgoal : forwardSteps m ℓ (x.1.val + s - (a * (m + 1) + 1 + r) - u.1.val) ≤
              dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val x.1.val + 1 := by omega
          simpa only [dDelBase, huy, ↓reduceIte] using hgoal
        · rcases le_or_gt u.1.val x.1.val with hux | hxu
          · simp only [dDelBase, show ¬ u.1.val ≤ x.1.val + s - (a * (m + 1) + 1 + r) by omega,
              hux, ↓reduceIte]
            exact le_trans (min_le_right _ _) (wrapCostBase_step_wrap hm hℓ hℓm hux hxlt hs hwrap)
          · have hdx_pos := dDelBase_pos_of_ne hm hℓ_le_m hult hx1 (by omega)
            have hwc2 : wrapCostBase m ℓ (a * (m + 1) + 1 + r) u.1.val
                (x.1.val + s - (a * (m + 1) + 1 + r)) ≤ 2 := by
              rw [wrapCostBase_le_iff hm hℓ hℓm hult (by rw [← hval]; exact hy1) 2]
              refine ⟨forwardSteps_le_two_of_lt hm hℓ_le_m (by omega), by omega, ?_⟩
              rintro ⟨_, _, _, heq, _⟩; have := Nat.mul_sub_one 2 m; omega
            have hgoal : min (u.1.val - (x.1.val + s - (a * (m + 1) + 1 + r)))
                (wrapCostBase m ℓ (a * (m + 1) + 1 + r) u.1.val
                  (x.1.val + s - (a * (m + 1) + 1 + r))) ≤
                dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val x.1.val + 1 :=
              le_trans (min_le_right _ _) (by omega)
            simpa only [dDelBase, show ¬ u.1.val ≤ x.1.val + s - (a * (m + 1) + 1 + r) by omega,
              ↓reduceIte] using hgoal
  apply dist_eq_of_step_and_pred
    (d := fun y : {z : ZMod n // z ≠ 0} ↦ dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val y.1.val)
  · exact dDelBase_self (by omega)
  · exact hstep_fn
  · intro y hy_ne
    have hy1 : 1 ≤ y.1.val := zmod_val_pos_cf y.2
    have hylt : y.1.val < a * (m + 1) + 1 + r := y.1.val_lt
    have hne_val : y.1.val ≠ u.1.val := fun h ↦ hy_ne (Subtype.ext (ZMod.val_injective n h))
    suffices hex : ∃ x : {z : ZMod n // z ≠ 0},
        (deleteVert (circulantDigraph n (circulantBaseSet m ℓ)) 0).Adj x y ∧
        dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val x.1.val ≤
          dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val y.1.val - 1 by
      obtain ⟨x, hadj, hle⟩ := hex
      have hdy_pos := dDelBase_pos_of_ne hm hℓ_le_m hult hy1 hne_val
      have hst := hstep_fn x y hadj
      exact ⟨x, hadj, by omega⟩
    rcases lt_or_gt_of_ne hne_val with hyu | huy
    · by_cases hlin : u.1.val - y.1.val ≤
          wrapCostBase m ℓ (a * (m + 1) + 1 + r) u.1.val y.1.val
      · refine ⟨mkNeZero (n := n) (y.1.val + 1) (by omega) (by dsimp only [n]; omega), ?_, ?_⟩
        · rw [deleteVert_adj, circulantDigraph_adj]
          exact .inl (by simp only [mkNeZero]; rw [Nat.cast_add, ZMod.natCast_zmod_val,
            Nat.cast_one, add_sub_cancel_right])
        · rw [mkNeZero_val, show dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val y.1.val =
            u.1.val - y.1.val by simp only [dDelBase, show ¬ u.1.val ≤ y.1.val by omega,
              ↓reduceIte, min_eq_left hlin]]
          rcases eq_or_lt_of_le (by omega : y.1.val + 1 ≤ u.1.val) with heq1 | hlt1
          · rw [heq1, dDelBase_self (by omega)]; omega
          · simp only [dDelBase, show ¬ u.1.val ≤ y.1.val + 1 by omega, ↓reduceIte]
            exact le_trans (min_le_left _ _) (by omega)
      · obtain ⟨s, hs, hs_le, hs_ne, hfs_le, hcond⟩ :=
          wrapCostBase_pred_exists hm hℓ hℓm hult hy1 (not_le.mp hlin)
        have hs_le_m : s ≤ m := by rw [mem_circulantBaseSet_iff] at hs; omega
        have hdy_eq : dDelBase m ℓ (a * (m + 1) + 1 + r) u.1.val y.1.val =
            wrapCostBase m ℓ (a * (m + 1) + 1 + r) u.1.val y.1.val := by
          simp only [dDelBase, show ¬ u.1.val ≤ y.1.val by omega, ↓reduceIte]
          exact min_eq_right (le_of_lt (not_le.mp hlin))
        rcases lt_or_gt_of_ne hs_ne with hsy | hys
        · refine ⟨mkNeZero (n := n) (y.1.val - s) (by omega) (by dsimp only [n]; omega), ?_, ?_⟩
          · rw [deleteVert_adj, circulantDigraph_adj]
            exact .inr ⟨s, hs, by simp only [mkNeZero]; rw [← Nat.cast_add,
              Nat.sub_add_cancel (le_of_lt hsy), ZMod.natCast_zmod_val]⟩
          · rw [mkNeZero_val, hdy_eq]
            simp only [dDelBase, show ¬ u.1.val ≤ y.1.val - s by omega, ↓reduceIte]
            refine le_trans (min_le_right _ _) ?_
            rw [wrapCostBase_le_iff hm hℓ hℓm hult (by omega) _,
              show a * (m + 1) + 1 + r + (y.1.val - s) - u.1.val =
                a * (m + 1) + 1 + r - u.1.val + y.1.val - s by omega]
            exact ⟨hfs_le, (hcond hsy).1, (hcond hsy).2⟩
        · let xnat := a * (m + 1) + 1 + r + y.1.val - s
          have hx_lt : xnat < a * (m + 1) + 1 + r := by dsimp only [xnat]; omega
          have hux : u.1.val ≤ xnat := by dsimp only [xnat]; omega
          refine ⟨mkNeZero (n := n) xnat (by omega) (by dsimp only [n]; exact hx_lt), ?_, ?_⟩
          · rw [deleteVert_adj, circulantDigraph_adj]
            exact .inr ⟨s, hs, by simp only [mkNeZero]; rw [← Nat.cast_add,
              show xnat + s = n + y.1.val by dsimp only [xnat, n]; omega,
              Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]⟩
          · rw [mkNeZero_val, hdy_eq]
            simp only [dDelBase, hux, ↓reduceIte,
              show xnat - u.1.val = a * (m + 1) + 1 + r - u.1.val + y.1.val - s by
                dsimp only [xnat]; omega]
            exact hfs_le
    · obtain ⟨s, hs, hsw, hpred⟩ := forwardSteps_pred hm hℓ hℓm (x := y.1.val - u.1.val) (by omega)
      refine ⟨mkNeZero (n := n) (y.1.val - s) (by omega) (by dsimp only [n]; omega), ?_, ?_⟩
      · rw [deleteVert_adj, circulantDigraph_adj]
        exact .inr ⟨s, hs, by simp only [mkNeZero]; rw [← Nat.cast_add,
          Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]⟩
      · rw [mkNeZero_val]
        simp only [dDelBase, show u.1.val ≤ y.1.val - s by omega, show u.1.val ≤ y.1.val by omega,
          ↓reduceIte, show y.1.val - s - u.1.val = y.1.val - u.1.val - s by omega]
        omega

/-- Exact distance in `deleteVert (circulantDigraph n (Finset.Icc 1 m)) 0` for
`n = a * (m + 1) + 1 + r` (`2 ≤ m`, `1 ≤ a`). -/
theorem dist_deleteVert_circulant_Icc {m a r : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a)
    (u w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0}) :
    (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) 0).dist u w =
      if u.1.val ≤ w.1.val then (w.1.val - u.1.val + m - 1) / m
      else min (u.1.val - w.1.val)
        ((a * (m + 1) + 1 + r + w.1.val - u.1.val + m - 1) / m +
          if m ∣ (a * (m + 1) + 1 + r - u.1.val) ∧ m ∣ w.1.val then 1 else 0) := by
  rw [← circulantBaseSet_two hm,
    dist_deleteVert_circulantBaseSet hm le_rfl (.inl rfl) ha u w]
  simp only [dDelBase, forwardSteps_two, wrapCostBase_two]

private lemma zmod_sub_val {n : ℕ} [NeZero n] (u w : ZMod n) :
    (w - u).val = if u.val ≤ w.val then w.val - u.val else n + w.val - u.val := by
  have hu := u.val_lt; have hw := w.val_lt
  split_ifs with hle
  · rw [show w - u = ((w.val - u.val : ℕ) : ZMod n) by
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
      ZMod.val_natCast_of_lt (by omega)]
  · rw [show w - u = ((n + w.val - u.val : ℕ) : ZMod n) by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
      ZMod.val_natCast_of_lt (by omega)]

private lemma sum_ne_zero_zmod_prod {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (f : ℕ → ℕ → M) :
    (∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0}, f u.1.val w.1.val) =
      ∑ p ∈ Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1), f p.1 p.2 := by
  have h1 : ∀ g : ℕ → M, (∑ u : {x : ZMod n // x ≠ 0}, g u.1.val) =
      ∑ t ∈ Finset.Icc 1 (n - 1), g t := fun g ↦
    Finset.sum_bij (fun u _ ↦ u.1.val)
      (fun u _ ↦ Finset.mem_Icc.mpr ⟨zmod_val_pos_cf u.2,
        Nat.le_sub_one_of_lt u.1.val_lt⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (ZMod.val_injective n h))
      (fun t ht ↦ ⟨mkNeZero t (Finset.mem_Icc.mp ht).1 (by
        have hle := (Finset.mem_Icc.mp ht).2
        have hne := NeZero.ne n
        omega), Finset.mem_univ _, mkNeZero_val _ _ _⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_product]
  trans ∑ u : {x : ZMod n // x ≠ 0}, ∑ b ∈ Finset.Icc 1 (n - 1), f u.1.val b
  · exact Finset.sum_congr rfl fun u _ ↦ h1 (f u.1.val)
  · exact h1 fun a ↦ ∑ b ∈ Finset.Icc 1 (n - 1), f a b

private lemma card_div_triangle {n M K : ℕ} (hM : 1 ≤ M) (hKn : K * M < n) :
    ((Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)).filter fun p : ℕ × ℕ ↦
      p.2 < p.1 ∧ M ∣ (n - p.1) ∧ M ∣ p.2 ∧ (n - p.1) / M + p.2 / M ≤ K).card = K.choose 2 := by
  rcases le_or_gt K 1 with hK1 | hK2
  · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)]
    · rcases K with _ | _ | K <;> first | rfl | omega
    · rintro ⟨u, w⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨_, hu2⟩, ⟨hw1, _⟩⟩, _, ⟨a, ha⟩, ⟨b, hb⟩, hle⟩
      have ha1 : 1 ≤ a := by rcases a with _ | a <;> omega
      have hb1 : 1 ≤ b := by rcases b with _ | b <;> omega
      rw [ha, mul_comm, Nat.mul_div_cancel _ hM, hb, mul_comm, Nat.mul_div_cancel _ hM] at hle
      omega
  · let T := (Finset.range (K - 1)).sigma fun i ↦ Finset.range (K - 1 - i)
    have hcardT : T.card = K.choose 2 := by
      simp only [T, Finset.card_sigma, Finset.card_range, sum_range_sub_choose_two]
      congr 1; omega
    rw [← hcardT]; symm
    refine Finset.card_bij (fun q _ ↦ (n - (q.1 + 1) * M, (q.2 + 1) * M)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hq
      simp only [T, Finset.mem_sigma, Finset.mem_range] at hq
      have hij : (i + 1 + (j + 1)) * M ≤ K * M := Nat.mul_le_mul_right M (by omega)
      have hiM : 1 ≤ (i + 1) * M := Nat.mul_pos (by omega) hM
      have hjM : 1 ≤ (j + 1) * M := Nat.mul_pos (by omega) hM
      have hadd : (i + 1) * M + (j + 1) * M = (i + 1 + (j + 1)) * M := by ring
      have hsub : n - (n - (i + 1) * M) = (i + 1) * M := by omega
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨hjM, by omega⟩⟩, by omega, ⟨i + 1, by rw [hsub]; ring⟩,
        ⟨j + 1, by ring⟩, ?_⟩
      rw [hsub, Nat.mul_div_cancel _ hM, Nat.mul_div_cancel _ hM]; omega
    · rintro ⟨i₁, j₁⟩ hq₁ ⟨i₂, j₂⟩ hq₂ heq
      simp only [T, Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
      simp only [Prod.mk.injEq] at heq
      have hi₁ : (i₁ + 1) * M ≤ K * M := Nat.mul_le_mul_right M (by omega)
      have hi₂ : (i₂ + 1) * M ≤ K * M := Nat.mul_le_mul_right M (by omega)
      have eq1 : i₁ + 1 = i₂ + 1 := Nat.eq_of_mul_eq_mul_right hM (by omega)
      have eq2 : j₁ + 1 = j₂ + 1 := Nat.eq_of_mul_eq_mul_right hM heq.2
      have h1 : i₁ = i₂ := by omega
      have h2 : j₁ = j₂ := by omega
      subst h1; subst h2; rfl
    · rintro ⟨u, w⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨_, hu2⟩, ⟨hw1, _⟩⟩, _, ⟨a, ha⟩, ⟨b, hb⟩, hle⟩
      have ha1 : 1 ≤ a := by rcases a with _ | a <;> omega
      have hb1 : 1 ≤ b := by rcases b with _ | b <;> omega
      rw [ha, mul_comm, Nat.mul_div_cancel _ hM, hb, mul_comm, Nat.mul_div_cancel _ hM] at hle
      refine ⟨⟨a - 1, b - 1⟩, ?_, ?_⟩
      · simp only [T, Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩
      · simp only [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1, mul_comm a M, mul_comm b M,
          ← ha, ← hb]
        exact Prod.ext (by omega) rfl

private theorem sum_detours_circulantBaseSet_eq {m ℓ a r : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m) :
    (∑ u : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
      ∑ w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
        ((deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) 0).dist u w -
          (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)).dist u.1 w.1)) =
      (∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.Icc 1 (a - i),
        ((a * (m + 1) + 1 + r - j - i + m - 1) / m - (j + i))) +
        a.choose 2 + (ℓ - 1).choose 2 := by
  have hn_ge : m + 2 ≤ a * (m + 1) + 1 + r := by nlinarith
  have : NeZero (a * (m + 1) + 1 + r) := ⟨by omega⟩
  have hℓ_le_m : ℓ ≤ m := by omega
  let F : ℕ → ℕ → ℕ := fun u w ↦
    (if u ≤ w ∧ a * m + r + 1 ≤ w - u then
      (w - u + m - 1) / m - (a * (m + 1) + 1 + r - (w - u)) else 0) +
    (if w < u ∧ m ∣ (a * (m + 1) + 1 + r - u) ∧ m ∣ w ∧
      (a * (m + 1) + 1 + r - u) / m + w / m ≤ a then 1 else 0) +
    (if 3 ≤ ℓ ∧ w < u ∧ (m - 1) ∣ (a * (m + 1) + 1 + r - u) ∧
      (m - 1) ∣ w ∧ (a * (m + 1) + 1 + r - u) / (m - 1) + w / (m - 1) ≤ ℓ - 1 then 1 else 0)
  have hpt : ∀ u w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
      (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) 0).dist u w -
        (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)).dist u.1 w.1 =
        F u.1.val w.1.val := by
    intro u w
    have hu1 := zmod_val_pos_cf u.2; have hult := u.1.val_lt
    have hw1 := zmod_val_pos_cf w.2; have hwlt := w.1.val_lt
    have hshift := (circulantShiftIso (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ) (-u.1)).dist_eq
      u.1 w.1
    simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hshift
    rw [dist_deleteVert_circulantBaseSet hm hℓ hℓm ha u w, ← hshift,
      dist_circulantBaseSet_zero_aux hm hℓ hℓm ha hℓa hr (w.1 - u.1), zmod_sub_val u.1 w.1]
    dsimp only [F]
    by_cases hle : u.1.val ≤ w.1.val
    · simp only [dDelBase, hle, ↓reduceIte, show ¬ w.1.val < u.1.val by omega, false_and,
        and_false, add_zero, true_and]
      by_cases hcut : a * m + r + 1 ≤ w.1.val - u.1.val
      · simp only [hcut, ↓reduceIte]
        rw [min_eq_right (le_of_lt
          (sub_lt_forwardSteps_of_gt_cutoff hm hℓ_le_m hcut (by omega)))]
        congr 1
        by_cases hgap : 0 < w.1.val - u.1.val ∧
            ((w.1.val - u.1.val + m - 1) / m) * m - ℓ < w.1.val - u.1.val ∧
            w.1.val - u.1.val < ((w.1.val - u.1.val + m - 1) / m) * (m - 1)
        · rcases hgap with ⟨ht0, hg1, hg2⟩
          obtain ⟨hq1, _, _⟩ := ceilDiv_bounds (m := m) (by omega) ht0
          generalize (w.1.val - u.1.val + m - 1) / m = q at hg1 hg2 hq1
          have hmul := Nat.mul_sub_one q m
          have hqa : q * m ≤ (a - 1) * m := Nat.mul_le_mul_right m (by omega)
          have ham : (a - 1) * m + m = a * m := calc
            (a - 1) * m + m = (a - 1 + 1) * m := by ring
            _ = a * m := by rw [Nat.sub_add_cancel ha]
          omega
        · exact forwardSteps_eq_ceilDiv_of_not_gap hgap
      · simp only [hcut, ↓reduceIte]
        rw [min_eq_left (forwardSteps_le_sub_of_le_cutoff hm hℓ_le_m hℓa hr (by omega)),
          Nat.sub_self]
    · simp only [dDelBase, hle, ↓reduceIte, false_and, zero_add, show w.1.val < u.1.val by omega,
        true_and]
      rw [show a * (m + 1) + 1 + r - (a * (m + 1) + 1 + r + w.1.val - u.1.val) =
        u.1.val - w.1.val by omega, wrapCostBase_def]
      let A := a * (m + 1) + 1 + r - u.1.val
      have hAB : a * (m + 1) + 1 + r + w.1.val - u.1.val = A + w.1.val := by dsimp only [A]; omega
      have huw : u.1.val - w.1.val = a * (m + 1) + 1 + r - (A + w.1.val) := by
        dsimp only [A]; omega
      rw [hAB]
      change min (u.1.val - w.1.val) (forwardSteps m ℓ (A + w.1.val) +
          (if m ∣ A ∧ m ∣ w.1.val then 1 else 0) +
          (if 3 ≤ ℓ ∧ (m - 1) ∣ A ∧ (m - 1) ∣ w.1.val ∧ A / (m - 1) + w.1.val / (m - 1) ≤ ℓ - 1
            then 1 else 0)) -
        min (forwardSteps m ℓ (A + w.1.val)) (u.1.val - w.1.val) =
        (if m ∣ A ∧ m ∣ w.1.val ∧ A / m + w.1.val / m ≤ a then 1 else 0) +
        (if 3 ≤ ℓ ∧ (m - 1) ∣ A ∧ (m - 1) ∣ w.1.val ∧ A / (m - 1) + w.1.val / (m - 1) ≤ ℓ - 1
          then 1 else 0)
      by_cases hp1 : m ∣ A ∧ m ∣ w.1.val
      · have ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hp1
        have hc1 : 1 ≤ c := by rcases c with _ | c <;> dsimp only [A] at hc <;> omega
        have hd1 : 1 ≤ d := by rcases d with _ | d <;> omega
        have hsum_m : A + w.1.val = (c + d) * m := by rw [hc, hd]; ring
        have hfs_cd : forwardSteps m ℓ (A + w.1.val) = c + d := by
          rw [hsum_m, forwardSteps_mul_m hm hℓ_le_m (by omega)]
        have hdiv_cd : A / m + w.1.val / m = c + d := by
          rw [hc, mul_comm m c, Nat.mul_div_cancel _ (by omega),
            hd, mul_comm m d, Nat.mul_div_cancel _ (by omega)]
        have hp2_not : ¬ (3 ≤ ℓ ∧ (m - 1) ∣ A ∧ (m - 1) ∣ w.1.val ∧
            A / (m - 1) + w.1.val / (m - 1) ≤ ℓ - 1) := by
          rintro ⟨hℓ3, ⟨e, he⟩, ⟨f, hf⟩, hef⟩
          have he1 : 1 ≤ e := by rcases e with _ | e <;> dsimp only [A] at he <;> omega
          have hf1 : 1 ≤ f := by rcases f with _ | f <;> omega
          rw [he, mul_comm (m - 1) e, Nat.mul_div_cancel _ (by omega),
            hf, mul_comm (m - 1) f, Nat.mul_div_cancel _ (by omega)] at hef
          have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
          exact not_dvd_mul_sub_one (r := e + f) hm (by omega) (by omega)
            ⟨c + d, by rw [show (e + f) * (m - 1) = A + w.1.val by rw [he, hf]; ring, hsum_m]; ring⟩
        have hiff : c + d < u.1.val - w.1.val ↔ c + d ≤ a := by
          rw [huw, hsum_m]
          constructor <;> intro h
          · by_contra hgt
            have h1 : (a + 1) * (m + 1) ≤ (c + d) * (m + 1) :=
              Nat.mul_le_mul_right (m + 1) (by omega)
            have h2 : (c + d) * (m + 1) = (c + d) * m + (c + d) := by ring
            have h3 : (a + 1) * (m + 1) = a * (m + 1) + m + 1 := by ring
            omega
          · have h1 : (c + d) * (m + 1) ≤ a * (m + 1) := Nat.mul_le_mul_right (m + 1) h
            have h2 : (c + d) * (m + 1) = (c + d) * m + (c + d) := by ring
            omega
        simp only [hp1, and_self, hp2_not, ↓reduceIte, hfs_cd, add_zero, true_and, hdiv_cd]
        by_cases hca : c + d ≤ a
        · have := hiff.mpr hca; simp only [hca, ↓reduceIte]; omega
        · have := not_lt.mp (mt hiff.mp hca); simp only [hca, ↓reduceIte]; omega
      · have hp1' : ¬ (m ∣ A ∧ m ∣ w.1.val ∧ A / m + w.1.val / m ≤ a) :=
          fun ⟨h1, h2, _⟩ ↦ hp1 ⟨h1, h2⟩
        simp only [hp1, hp1', ↓reduceIte, add_zero, zero_add]
        by_cases hp2 : 3 ≤ ℓ ∧ (m - 1) ∣ A ∧ (m - 1) ∣ w.1.val ∧
            A / (m - 1) + w.1.val / (m - 1) ≤ ℓ - 1
        · have ⟨hℓ3, ⟨c, hc⟩, ⟨d, hd⟩, hcd⟩ := hp2
          have hc1 : 1 ≤ c := by rcases c with _ | c <;> dsimp only [A] at hc <;> omega
          have hd1 : 1 ≤ d := by rcases d with _ | d <;> omega
          rw [hc, mul_comm (m - 1) c, Nat.mul_div_cancel _ (by omega),
            hd, mul_comm (m - 1) d, Nat.mul_div_cancel _ (by omega)] at hcd
          have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
          have hsum_m1 : A + w.1.val = (c + d) * (m - 1) := by rw [hc, hd]; ring
          have hfs_cd : forwardSteps m ℓ (A + w.1.val) = c + d := by
            rw [hsum_m1, forwardSteps_mul_m_sub_one hm hℓ3 h2ℓ (by omega) hcd]
          have hS_le : A + w.1.val ≤ a * m := by
            rw [hsum_m1]
            exact le_trans (Nat.mul_le_mul_right (m - 1) (le_trans hcd hℓa))
              (Nat.mul_le_mul_left a (by omega))
          have huw_ge : c + d + 1 ≤ u.1.val - w.1.val := by
            have : a * (m + 1) = a * m + a := by ring
            omega
          simp only [hp2, and_self, ↓reduceIte, hfs_cd]; omega
        · simp only [hp2, ↓reduceIte, add_zero, min_comm, Nat.sub_self]
  simp_rw [hpt]
  rw [sum_ne_zero_zmod_prod (a * (m + 1) + 1 + r) F]
  dsimp only [F]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [← Finset.sum_filter_of_ne
        (p := fun p : ℕ × ℕ ↦ p.1 ≤ p.2 ∧ a * m + r + 1 ≤ p.2 - p.1)
        (fun p _ hne ↦ by by_contra h; exact hne (ite_eq_right_iff.mpr (fun hp ↦ absurd hp h))),
        Finset.sum_sigma']
      symm
      refine Finset.sum_bij (fun q _ ↦ (q.1, a * (m + 1) + 1 + r - q.2)) ?_ ?_ ?_ ?_
      · rintro ⟨i, j⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
        have hn_exp : a * (m + 1) + 1 + r = a * m + a + 1 + r := by ring
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩
      · rintro ⟨i₁, j₁⟩ hq₁ ⟨i₂, j₂⟩ hq₂ heq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hq₁ hq₂
        simp only [Prod.mk.injEq] at heq
        have hn_exp : a * (m + 1) + 1 + r = a * m + a + 1 + r := by ring
        have h1 : i₁ = i₂ := heq.1
        have h2 : j₁ = j₂ := by omega
        subst h1; subst h2; rfl
      · rintro ⟨u, w⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hn_exp : a * (m + 1) + 1 + r = a * m + a + 1 + r := by ring
        exact ⟨⟨u, a * (m + 1) + 1 + r - w⟩,
          by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega,
          Prod.ext rfl (by dsimp only; omega)⟩
      · rintro ⟨i, j⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
        have hn_exp : a * (m + 1) + 1 + r = a * m + a + 1 + r := by ring
        have hcond : i ≤ a * (m + 1) + 1 + r - j ∧
            a * m + r + 1 ≤ a * (m + 1) + 1 + r - j - i := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceIte,
          show a * (m + 1) + 1 + r - (a * (m + 1) + 1 + r - j - i) = j + i by omega]
    · rw [← Finset.card_filter]
      exact card_div_triangle (by omega) (by nlinarith)
  · rcases eq_or_lt_of_le hℓ with rfl | hℓ3
    · simp
    · simp only [show 3 ≤ ℓ by omega, true_and, ← Finset.card_filter]
      exact card_div_triangle (by omega) (by
        have h1 : (ℓ - 1) * (m - 1) ≤ a * (m - 1) := Nat.mul_le_mul_right (m - 1) hℓa
        have h2 : a * (m - 1) ≤ a * m := Nat.mul_le_mul_left a (by omega)
        have h3 : a * m ≤ a * (m + 1) := Nat.mul_le_mul_left a (by omega)
        omega)

/-- **Exact detour-sum identity**: on `circulantDigraph n (Finset.Icc 1 m)` at
`n = a * (m + 1) + 1 + r` (`2 ≤ m`, `1 ≤ a`, `r ≤ m`), the sum of vertex-deletion distance
increases over `u, w ≠ 0` equals the double ceiling sum plus `a.choose 2`. -/
theorem sum_detours_circulant_Icc {m a r : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) (hr : r ≤ m) :
    (∑ u : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
      ∑ w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
        ((deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) 0).dist u w -
          (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)).dist u.1 w.1)) =
      (∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.Icc 1 (a - i),
        ((a * (m + 1) + 1 + r - j - i + m - 1) / m - (j + i))) + a.choose 2 := by
  simpa [circulantBaseSet_two hm] using
    sum_detours_circulantBaseSet_eq hm le_rfl (.inl rfl) ha (by omega) hr

/-- Replacing `[1, m]` by `circulantBaseSet m ℓ = [1, m - ℓ] ∪ {m - 1, m}` increases the vertex
deletion detour sum by `(ℓ - 1).choose 2`. -/
theorem sum_detours_circulantBaseSet {m ℓ a r : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m) :
    (∑ u : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
      ∑ w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
        ((deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) 0).dist u w -
          (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)).dist u.1 w.1)) =
      (∑ u : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
        ∑ w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
          ((deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) 0).dist u w -
            (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)).dist u.1 w.1)) +
        (ℓ - 1).choose 2 := by
  rw [sum_detours_circulantBaseSet_eq hm hℓ hℓm ha hℓa hr, sum_detours_circulant_Icc hm ha hr]

private theorem totalDist_sub_deleteVert_circulantBaseSet_eq {m ℓ a r : ℕ} (hm : 2 ≤ m)
    (hℓ : 2 ≤ ℓ) (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m)
    (v : ZMod (a * (m + 1) + 1 + r)) :
    (totalDist (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) v) :
        ℤ) =
      2 * (((m + 1) * (a + 1).choose 2 + r * (a + 1) : ℕ) : ℤ) -
        (((∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.Icc 1 (a - i),
          ((a * (m + 1) + 1 + r - j - i + m - 1) / m - (j + i))) + a.choose 2 : ℕ) : ℤ) +
        ((ℓ - 1).choose 2 : ℤ) := by
  have hn_ge : m + 2 ≤ a * (m + 1) + 1 + r := by nlinarith
  have : NeZero (a * (m + 1) + 1 + r) := ⟨by omega⟩
  have hvt := isVertexTransitive_circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)
  have hsc : Digraph.IsStronglyConnected
      (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) 0) :=
    isStronglyConnected_deleteVert_circulantDigraph (by omega)
      ⟨m, by simp [mem_circulantBaseSet_iff]⟩
      (fun k hk ↦ by rw [mem_circulantBaseSet_iff] at hk; omega) 0
  rw [totalDist_deleteVert_eq_of_isVertexTransitive hvt v 0,
    totalDist_sub_totalDist_deleteVert_of_isVertexTransitive hvt 0,
    outTransmission_circulantBaseSet hm hℓ hℓm ha hℓa hr 0, outTransmission_circulant_Icc hm ha hr]
  have hdet : (∑ u : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
      ∑ w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
        (((deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) 0).dist u w :
          ℤ) -
          ((circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)).dist u.1 w.1 : ℤ))) =
      ((∑ u : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
        ∑ w : {x : ZMod (a * (m + 1) + 1 + r) // x ≠ 0},
          ((deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) 0).dist u w -
            (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)).dist u.1 w.1) : ℕ) :
        ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
      (Int.ofNat_sub (dist_le_dist_deleteVert hsc u w)).symm
  rw [hdet, sum_detours_circulantBaseSet_eq hm hℓ hℓm ha hℓa hr]
  push_cast; ring

/-- Exact integer formula for `W(D) - W(D \ v)` on `D = circulantDigraph n (Finset.Icc 1 m)` at
`n = a * (m + 1) + 1 + r` (`2 ≤ m`, `1 ≤ a`, `r ≤ m`). -/
theorem totalDist_sub_deleteVert_circulant_Icc {m a r : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) (hr : r ≤ m)
    (v : ZMod (a * (m + 1) + 1 + r)) :
    (totalDist (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) v) : ℤ) =
      2 * (((m + 1) * (a + 1).choose 2 + r * (a + 1) : ℕ) : ℤ) -
        (((∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.Icc 1 (a - i),
          ((a * (m + 1) + 1 + r - j - i + m - 1) / m - (j + i))) + a.choose 2 : ℕ) : ℤ) := by
  simpa [circulantBaseSet_two hm] using
    totalDist_sub_deleteVert_circulantBaseSet_eq hm le_rfl (.inl rfl) ha (by omega) hr v

/-- **Net gapped shift formula**: replacing `[1, m]` by `circulantBaseSet m ℓ` increases
`W(D) - W(D \ v)` by `(ℓ - 1).choose 2`. -/
theorem totalDist_sub_deleteVert_circulantBaseSet {m ℓ a r : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m)
    (v : ZMod (a * (m + 1) + 1 + r)) :
    (totalDist (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) : ℤ) -
      (totalDist (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) v) :
        ℤ) =
      (totalDist (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) v) : ℤ) +
        ((ℓ - 1).choose 2 : ℤ) := by
  rw [totalDist_sub_deleteVert_circulantBaseSet_eq hm hℓ hℓm ha hℓa hr v,
    totalDist_sub_deleteVert_circulant_Icc hm ha hr v]

/-- **Rational detour-sum identity**:
`W(D \ v) - ((n - 2) / n) W(D)` equals the exact detour sum for `D = D(n, [1, m])`. -/
theorem rat_totalDist_deleteVert_sub_circulant_Icc {m a r : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a)
    (hr : r ≤ m) (v : ZMod (a * (m + 1) + 1 + r)) :
    (totalDist (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) v) : ℚ) -
      (((a * (m + 1) + 1 + r : ℚ) - 2) / (a * (m + 1) + 1 + r : ℚ)) *
        (totalDist (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) : ℚ) =
      (((∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.Icc 1 (a - i),
        ((a * (m + 1) + 1 + r - j - i + m - 1) / m - (j + i))) + a.choose 2 : ℕ) : ℚ) := by
  have : NeZero (a * (m + 1) + 1 + r) := ⟨by nlinarith⟩
  let S : ℚ := (((m + 1) * (a + 1).choose 2 + r * (a + 1) : ℕ) : ℚ)
  let R : ℚ := (((∑ i ∈ Finset.Icc 1 a, ∑ j ∈ Finset.Icc 1 (a - i),
    ((a * (m + 1) + 1 + r - j - i + m - 1) / m - (j + i))) + a.choose 2 : ℕ) : ℚ)
  let N : ℚ := ((a * (m + 1) + 1 + r : ℕ) : ℚ)
  have hN_cast : (a * (m + 1) + 1 + r : ℚ) = N := by dsimp only [N]; push_cast; rfl
  have hN_ne : N ≠ 0 := by dsimp only [N]; exact_mod_cast (by nlinarith : a * (m + 1) + 1 + r ≠ 0)
  have hW := totalDist_eq_card_mul_outTransmission
    (isVertexTransitive_circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m))
    (0 : ZMod (a * (m + 1) + 1 + r))
  rw [ZMod.card, outTransmission_circulant_Icc hm ha hr 0] at hW
  have hWq : (totalDist (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) : ℚ) =
      N * S := by dsimp only [N, S]; exact_mod_cast hW
  have hdiff : (totalDist (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) : ℚ) -
      (totalDist (deleteVert (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) v) : ℚ) =
      2 * S - R := by
    dsimp only [S, R]; exact_mod_cast totalDist_sub_deleteVert_circulant_Icc hm ha hr v
  rw [hN_cast, hWq]
  rw [hWq] at hdiff
  field_simp [hN_ne]
  linear_combination -hdiff

private lemma gapped_shift_counterexample_aux {n : ℕ} [NeZero n]
    (hn : n = 137 * (23 + 1) + 1 + 17) :
    outTransmission (circulantDigraph n (circulantBaseSet 23 8)) 0 =
        outTransmission (circulantDigraph n (Finset.Icc 1 23)) 0 + 21 ∧
      outTransmission (circulantDigraph n (circulantBaseSet 23 8)) 0 ≠
        outTransmission (circulantDigraph n (Finset.Icc 1 23)) 0 + Nat.choose 8 2 ∧
      (∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0},
        ((deleteVert (circulantDigraph n (circulantBaseSet 23 8)) 0).dist u w -
          (circulantDigraph n (circulantBaseSet 23 8)).dist u.1 w.1)) ≠
        (∑ u : {x : ZMod n // x ≠ 0}, ∑ w : {x : ZMod n // x ≠ 0},
          ((deleteVert (circulantDigraph n (Finset.Icc 1 23)) 0).dist u w -
            (circulantDigraph n (Finset.Icc 1 23)).dist u.1 w.1)) + (8 - 2) ∧
      ((totalDist (circulantDigraph n (circulantBaseSet 23 8)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph n (circulantBaseSet 23 8)) 0) : ℤ)) -
      ((totalDist (circulantDigraph n (Finset.Icc 1 23)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph n (Finset.Icc 1 23)) 0) : ℤ)) = 21 := by
  subst hn
  have hout := outTransmission_circulantBaseSet (m := 23) (ℓ := 8) (a := 137) (r := 17)
    (by omega) (by omega) (.inr (by omega)) (by omega) (by omega) (by omega) 0
  have hdet := sum_detours_circulantBaseSet (m := 23) (ℓ := 8) (a := 137) (r := 17)
    (by omega) (by omega) (.inr (by omega)) (by omega) (by omega) (by omega)
  have htot := totalDist_sub_deleteVert_circulantBaseSet (m := 23) (ℓ := 8) (a := 137) (r := 17)
    (by omega) (by omega) (.inr (by omega)) (by omega) (by omega) (by omega) 0
  have hc7 : (8 - 1).choose 2 = 21 := by decide
  have hc8 : Nat.choose 8 2 = 28 := by decide
  rw [hc7] at hout hdet htot
  exact ⟨hout, by rw [hout, hc8]; omega, by rw [hdet]; omega, by push_cast at htot; linarith⟩

/-- Concrete benchmark at `(m, ℓ, a, r) = (23, 8, 137, 17)` (`n = 3306`): replacing `[1, 23]` by
`circulantBaseSet 23 8 = [1, 15] ∪ {22, 23}` increases `outTransmission` by
`(8 - 1).choose 2 = 21` (strictly less than `Nat.choose 8 2 = 28`), increases the vertex-deletion
detour sum by `21` (strictly greater than `8 - 2 = 6`), and increases `W(D) - W(D \ 0)` by `+21`
(distinct from `2 * (Nat.choose 8 2 : ℤ) - 8 = 48`). -/
theorem gapped_shift_counterexample_3306 :
    outTransmission (circulantDigraph 3306 (circulantBaseSet 23 8)) 0 =
        outTransmission (circulantDigraph 3306 (Finset.Icc 1 23)) 0 + 21 ∧
      outTransmission (circulantDigraph 3306 (circulantBaseSet 23 8)) 0 ≠
        outTransmission (circulantDigraph 3306 (Finset.Icc 1 23)) 0 + Nat.choose 8 2 ∧
      (∑ u : {x : ZMod 3306 // x ≠ 0}, ∑ w : {x : ZMod 3306 // x ≠ 0},
        ((deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0).dist u w -
          (circulantDigraph 3306 (circulantBaseSet 23 8)).dist u.1 w.1)) ≠
        (∑ u : {x : ZMod 3306 // x ≠ 0}, ∑ w : {x : ZMod 3306 // x ≠ 0},
          ((deleteVert (circulantDigraph 3306 (Finset.Icc 1 23)) 0).dist u w -
            (circulantDigraph 3306 (Finset.Icc 1 23)).dist u.1 w.1)) + (8 - 2) ∧
      ((totalDist (circulantDigraph 3306 (circulantBaseSet 23 8)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph 3306 (circulantBaseSet 23 8)) 0) : ℤ)) -
      ((totalDist (circulantDigraph 3306 (Finset.Icc 1 23)) : ℤ) -
        (totalDist (deleteVert (circulantDigraph 3306 (Finset.Icc 1 23)) 0) : ℤ)) = 21 :=
  gapped_shift_counterexample_aux (by norm_num)

end DeletedDistancesAndDetours

end Papers.arxiv_2501_00102
