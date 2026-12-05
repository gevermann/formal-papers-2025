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

public import Papers.arxiv_2506_05861.GirthFourSubmatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Corona Trichotomy and `K₃,₃` Identification (`lem:girth4-k33-edge`) for `arXiv:2506.05861v1`

This module formalizes the `4`-cycle corona trichotomy (`fig:corona4`) and the `K₃,₃`
identification lemma (`lem:girth4-k33-edge`) for cubic graphs of girth `4` with no eigenvalues in
`(-2, 0)` (`arXiv:2506.05861v1`, `girth4NEW.tex:5-132`).

## Main declarations

- `Papers.«arxiv-2506.05861».IsCoronaC3`, `Papers.«arxiv-2506.05861».IsCoronaC2`,
  `Papers.«arxiv-2506.05861».IsCoronaC1`: corona classifications `C₃`, `C₂`, `C₁` (`fig:corona4`).
- `Papers.«arxiv-2506.05861».thirdNeighbor_ne_add_one_of_four_le_egirth`,
  `Papers.«arxiv-2506.05861».thirdNeighbor_ne_sub_one_of_four_le_egirth`,
  `Papers.«arxiv-2506.05861».injective_sumElim_of_isCoronaC1`,
  `Papers.«arxiv-2506.05861».corona_trichotomy`: consecutive third-neighbor distinctness and
  trichotomy into `C₃`, `C₂`, `C₁`.
- `Papers.«arxiv-2506.05861».cycle_neighborFinset_eq`: explicit cubic neighborhoods along a
  `4`-cycle.
- `Papers.«arxiv-2506.05861».iso_completeEquipartiteGraph_two_three_of_isCoronaC3_of_egirth`,
  `Papers.«arxiv-2506.05861».iso_completeEquipartiteGraph_two_three_of_isCoronaC3`,
  `Papers.«arxiv-2506.05861».completeEquipartiteTwoThreeIsoCompleteBipartite`,
  `Papers.«arxiv-2506.05861».iso_completeBipartiteGraph_three_three_of_isCoronaC3`: Lemma
  `lem:girth4-k33-edge` (`C₃` forces `G ≃g K₃,₃`).

## Source correspondence

- `girth4NEW.tex` (`5-101`, `\label{fig:corona4}`): `IsCoronaC3`, `IsCoronaC2`, `IsCoronaC1`,
  `corona_trichotomy`.
- `girth4NEW.tex` (`103-132`, `\label{lem:girth4-k33-edge}`):
  `iso_completeEquipartiteGraph_two_three_of_isCoronaC3`.

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

/-! ### 1. Corona Trichotomy for `4`-Cycles -/

section CoronaTrichotomy

/-- Corona type `C₃` of `fig:corona4`: `v 0 = v 2 ∧ v 1 = v 3`. -/
def IsCoronaC3 {V : Type*} (v : ZMod 4 → V) : Prop :=
  v 0 = v 2 ∧ v 1 = v 3

/-- Definitional unfolding of `IsCoronaC3`. -/
theorem isCoronaC3_def {V : Type*} (v : ZMod 4 → V) :
    IsCoronaC3 v ↔ v 0 = v 2 ∧ v 1 = v 3 := Iff.rfl

/-- Characterization of `IsCoronaC3`. -/
@[simp, grind =]
theorem isCoronaC3_iff {V : Type*} (v : ZMod 4 → V) :
    IsCoronaC3 v ↔ v 0 = v 2 ∧ v 1 = v 3 := Iff.rfl

/-- Corona type `C₂` of `fig:corona4`: `(v 0 = v 2 ∧ v 1 ≠ v 3) ∨ (v 1 = v 3 ∧ v 0 ≠ v 2)`. -/
def IsCoronaC2 {V : Type*} (v : ZMod 4 → V) : Prop :=
  (v 0 = v 2 ∧ v 1 ≠ v 3) ∨ (v 1 = v 3 ∧ v 0 ≠ v 2)

/-- Definitional unfolding of `IsCoronaC2`. -/
theorem isCoronaC2_def {V : Type*} (v : ZMod 4 → V) :
    IsCoronaC2 v ↔ (v 0 = v 2 ∧ v 1 ≠ v 3) ∨ (v 1 = v 3 ∧ v 0 ≠ v 2) := Iff.rfl

/-- Characterization of `IsCoronaC2`. -/
@[simp, grind =]
theorem isCoronaC2_iff {V : Type*} (v : ZMod 4 → V) :
    IsCoronaC2 v ↔ (v 0 = v 2 ∧ v 1 ≠ v 3) ∨ (v 1 = v 3 ∧ v 0 ≠ v 2) := Iff.rfl

/-- Corona type `C₁` of `fig:corona4`: `v 0 ≠ v 2 ∧ v 1 ≠ v 3`. -/
def IsCoronaC1 {V : Type*} (v : ZMod 4 → V) : Prop :=
  v 0 ≠ v 2 ∧ v 1 ≠ v 3

/-- Definitional unfolding of `IsCoronaC1`. -/
theorem isCoronaC1_def {V : Type*} (v : ZMod 4 → V) :
    IsCoronaC1 v ↔ v 0 ≠ v 2 ∧ v 1 ≠ v 3 := Iff.rfl

/-- Characterization of `IsCoronaC1`. -/
@[simp, grind =]
theorem isCoronaC1_iff {V : Type*} (v : ZMod 4 → V) :
    IsCoronaC1 v ↔ v 0 ≠ v 2 ∧ v 1 ≠ v 3 := Iff.rfl

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Along any `4`-cycle in a cubic graph of girth `≥ 4`, consecutive third neighbors `v i` and
`v (i + 1)` are distinct. -/
theorem thirdNeighbor_ne_add_one_of_four_le_egirth
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) (i : ZMod 4) :
    thirdNeighbor G hreg (by decide) u hu_inj hu_adj i ≠
      thirdNeighbor G hreg (by decide) u hu_inj hu_adj (i + 1) := by
  intro heq
  rcases eq_or_add_two_of_thirdNeighbor_eq hreg (by decide) hegirth hu_inj hu_adj heq with
    h | ⟨_, h⟩
  · have h0 : (1 : ZMod 4) = 0 := by
      calc (1 : ZMod 4) = (i + 1) - i := by ring
        _ = i - i := by rw [← h]
        _ = 0 := sub_self i
    exact absurd h0 (by decide)
  · have h0 : (1 : ZMod 4) = 0 := by
      calc (1 : ZMod 4) = (i + 2) - (i + 1) := by ring
        _ = (i + 1) - (i + 1) := by rw [← h]
        _ = 0 := sub_self _
    exact absurd h0 (by decide)

/-- Along any `4`-cycle in a cubic graph of girth `≥ 4`, consecutive third neighbors `v i` and
`v (i - 1)` are distinct. -/
theorem thirdNeighbor_ne_sub_one_of_four_le_egirth
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) (i : ZMod 4) :
    thirdNeighbor G hreg (by decide) u hu_inj hu_adj i ≠
      thirdNeighbor G hreg (by decide) u hu_inj hu_adj (i - 1) := by
  simpa [sub_add_cancel] using
    (thirdNeighbor_ne_add_one_of_four_le_egirth hreg hegirth hu_inj hu_adj (i - 1)).symm

/-- When a `4`-cycle in a cubic graph of girth `≥ 4` has corona `C₁`, all `8` vertices `u 0..3`,
`v 0..3` are pairwise distinct (`Function.Injective (Sum.elim u v)`). -/
theorem injective_sumElim_of_isCoronaC1
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1)))
    (hc1 : IsCoronaC1 (thirdNeighbor G hreg (by decide) u hu_inj hu_adj)) :
    Function.Injective (Sum.elim u (thirdNeighbor G hreg (by decide) u hu_inj hu_adj)) := by
  let v := thirdNeighbor G hreg (by decide) u hu_inj hu_adj
  have hc1' := (isCoronaC1_iff v).mp hc1
  have hv_inj : Function.Injective v := by
    intro i j hij
    rcases eq_or_add_two_of_thirdNeighbor_eq hreg (by decide) hegirth hu_inj hu_adj hij with
      rfl | ⟨_, hj⟩
    · rfl
    · subst hj
      fin_cases i
      · exact absurd hij hc1'.1
      · exact absurd hij hc1'.2
      · exact absurd hij.symm hc1'.1
      · exact absurd hij.symm hc1'.2
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hu_inj h)
  · exact absurd ⟨i, h⟩
      (thirdNeighbor_notMem_range_of_egirth hreg (by decide) hegirth hu_inj hu_adj j)
  · exact absurd ⟨j, h.symm⟩
      (thirdNeighbor_notMem_range_of_egirth hreg (by decide) hegirth hu_inj hu_adj i)
  · exact congrArg Sum.inr (hv_inj h)

/-- Corona trichotomy (`girth4NEW.tex:5-101`, `fig:corona4`): for any `4`-cycle `u` in a cubic
graph `G` with `(4 : ℕ∞) ≤ G.egirth`, consecutive third neighbors satisfy `v i ≠ v (i ± 1)`, and
the corona falls into `C₃`, `C₂`, or `C₁` (with `8` pairwise distinct vertices). -/
theorem corona_trichotomy
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) :
    let v := thirdNeighbor G hreg (by decide) u hu_inj hu_adj
    (∀ i : ZMod 4, v i ≠ v (i + 1) ∧ v i ≠ v (i - 1)) ∧
      (IsCoronaC3 v ∨ IsCoronaC2 v ∨ (IsCoronaC1 v ∧ Function.Injective (Sum.elim u v))) := by
  intro v
  refine ⟨fun i ↦ ⟨thirdNeighbor_ne_add_one_of_four_le_egirth hreg hegirth hu_inj hu_adj i,
    thirdNeighbor_ne_sub_one_of_four_le_egirth hreg hegirth hu_inj hu_adj i⟩, ?_⟩
  by_cases h02 : v 0 = v 2 <;> by_cases h13 : v 1 = v 3
  · exact Or.inl ((isCoronaC3_iff v).mpr ⟨h02, h13⟩)
  · exact Or.inr (Or.inl ((isCoronaC2_iff v).mpr (Or.inl ⟨h02, h13⟩)))
  · exact Or.inr (Or.inl ((isCoronaC2_iff v).mpr (Or.inr ⟨h13, h02⟩)))
  · refine Or.inr (Or.inr ⟨(isCoronaC1_iff v).mpr ⟨h02, h13⟩,
      injective_sumElim_of_isCoronaC1 hreg hegirth hu_inj hu_adj
        ((isCoronaC1_iff v).mpr ⟨h02, h13⟩)⟩)

end CoronaTrichotomy

/-! ### 2. `K₃,₃` Identification (`lem:girth4-k33-edge`) -/

section K33Identification

/-- Exact cubic neighborhood `G.neighborFinset (u i) = {u (i - 1), u (i + 1), v i}` along a
`4`-cycle `u`. -/
theorem cycle_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) (i : ZMod 4) :
    G.neighborFinset (u i) =
      {u (i - 1), u (i + 1), thirdNeighbor G hreg (by decide) u hu_inj hu_adj i} := by
  refine neighborFinset_eq_of_three_adj hreg ?_ (hu_adj i)
    (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj i)
    (hu_inj.ne (by fin_cases i <;> decide))
    (thirdNeighbor_ne_prev hreg (by decide) hu_inj hu_adj i).symm
    (thirdNeighbor_ne_next hreg (by decide) hu_inj hu_adj i).symm
  simpa [sub_add_cancel] using (hu_adj (i - 1)).symm

/-- Lemma `lem:girth4-k33-edge` (`girth4NEW.tex:103-132`, extended-girth version): if a finite
connected cubic graph `G` with `(4 : ℕ∞) ≤ G.egirth` and `NoEigenvaluesInOpenNegTwoZero G` has a
`4`-cycle with corona `C₃`, then `G ≃g SimpleGraph.completeEquipartiteGraph 2 3`. -/
theorem iso_completeEquipartiteGraph_two_three_of_isCoronaC3_of_egirth
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1)))
    (hc3 : IsCoronaC3 (thirdNeighbor G hreg (by decide) u hu_inj hu_adj)) :
    Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph 2 3) := by
  let v := thirdNeighbor G hreg (by decide) u hu_inj hu_adj
  obtain ⟨hv02, hv13⟩ := (isCoronaC3_iff v).mp hc3
  have hv_adj : ∀ i : ZMod 4, G.Adj (u i) (v i) :=
    thirdNeighbor_adj hreg (by decide) hu_inj hu_adj
  have hv_out : ∀ i : ZMod 4, v i ∉ Set.range u :=
    thirdNeighbor_notMem_range_of_egirth hreg (by decide) hegirth hu_inj hu_adj
  have hv0_ne1 : v 0 ≠ v 1 :=
    thirdNeighbor_ne_add_one_of_four_le_egirth hreg hegirth hu_inj hu_adj 0
  have hu0_v0 : G.Adj (u 0) (v 0) := hv_adj 0
  have hu2_v0 : G.Adj (u 2) (v 0) := hv02 ▸ hv_adj 2
  have hu1_v1 : G.Adj (u 1) (v 1) := hv_adj 1
  have hu3_v1 : G.Adj (u 3) (v 1) := hv13 ▸ hv_adj 3
  by_cases hadj01 : G.Adj (v 0) (v 1)
  · let f : Fin 2 × Fin 3 → V
      | (0, 0) => u 0
      | (0, 1) => u 2
      | (0, 2) => v 1
      | (1, 0) => u 1
      | (1, 1) => u 3
      | (1, 2) => v 0
    have hf_inj : Function.Injective f := by
      have hv_ne_u : ∀ i j, v i ≠ u j := fun i j h ↦ hv_out i ⟨j, h.symm⟩
      have hu_ne_v : ∀ i j, u j ≠ v i := fun i j h ↦ hv_out i ⟨j, h⟩
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        dsimp only [f] at h
      all_goals
        first
        | rfl
        | exact absurd (hu_inj h) (by decide)
        | exact absurd h (hu_ne_v _ _)
        | exact absurd h (hv_ne_u _ _)
        | exact absurd h hv0_ne1.symm
        | exact absurd h hv0_ne1
    have hf_hom : ∀ p q : Fin 2 × Fin 3,
        (SimpleGraph.completeEquipartiteGraph 2 3).Adj p q → G.Adj (f p) (f q) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      rw [SimpleGraph.completeEquipartiteGraph_adj] at h
      fin_cases i₁ <;> fin_cases i₂
      · exact absurd rfl h
      · fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [f]
        · exact hu_adj 0
        · exact (hu_adj 3).symm
        · exact hu0_v0
        · exact (hu_adj 1).symm
        · exact hu_adj 2
        · exact hu2_v0
        · exact hu1_v1.symm
        · exact hu3_v1.symm
        · exact hadj01.symm
      · fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [f]
        · exact (hu_adj 0).symm
        · exact hu_adj 1
        · exact hu1_v1
        · exact hu_adj 3
        · exact (hu_adj 2).symm
        · exact hu3_v1
        · exact hu0_v0.symm
        · exact hu2_v0.symm
        · exact hadj01
      · exact absurd rfl h
    obtain ⟨iso⟩ := nonempty_iso_of_hom_injective_of_isRegularOfDegree
      isRegularOfDegree_completeEquipartiteGraph_two_three hreg hconn f hf_inj hf_hom
    exact ⟨iso.symm⟩
  · exfalso
    have hnb_u0 : G.neighborFinset (u 0) = {u 3, u 1, v 0} := by
      rw [cycle_neighborFinset_eq hreg hu_inj hu_adj 0,
        show (0 : ZMod 4) - 1 = 3 by decide, show (0 : ZMod 4) + 1 = 1 by decide]
    have hnb_u1 : G.neighborFinset (u 1) = {u 0, u 2, v 1} := by
      rw [cycle_neighborFinset_eq hreg hu_inj hu_adj 1,
        show (1 : ZMod 4) - 1 = 0 by decide, show (1 : ZMod 4) + 1 = 2 by decide]
    have hnb_u2 : G.neighborFinset (u 2) = {u 1, u 3, v 0} := by
      rw [cycle_neighborFinset_eq hreg hu_inj hu_adj 2, hv02,
        show (2 : ZMod 4) - 1 = 1 by decide, show (2 : ZMod 4) + 1 = 3 by decide]
    have hnb_u3 : G.neighborFinset (u 3) = {u 2, u 0, v 1} := by
      rw [cycle_neighborFinset_eq hreg hu_inj hu_adj 3, hv13,
        show (3 : ZMod 4) - 1 = 2 by decide, show (3 : ZMod 4) + 1 = 0 by decide]
    have hv0_not_u1 : ¬ G.Adj (v 0) (u 1) := fun h ↦
      not_adj_of_neighborFinset_eq_triple hnb_u1
        (fun heq ↦ hv_out 0 ⟨0, heq.symm⟩) (fun heq ↦ hv_out 0 ⟨2, heq.symm⟩) hv0_ne1 h.symm
    have hv0_not_u3 : ¬ G.Adj (v 0) (u 3) := fun h ↦
      not_adj_of_neighborFinset_eq_triple hnb_u3
        (fun heq ↦ hv_out 0 ⟨2, heq.symm⟩) (fun heq ↦ hv_out 0 ⟨0, heq.symm⟩) hv0_ne1 h.symm
    have hv1_not_u0 : ¬ G.Adj (v 1) (u 0) := fun h ↦
      not_adj_of_neighborFinset_eq_triple hnb_u0
        (fun heq ↦ hv_out 1 ⟨3, heq.symm⟩) (fun heq ↦ hv_out 1 ⟨1, heq.symm⟩) hv0_ne1.symm h.symm
    have hv1_not_u2 : ¬ G.Adj (v 1) (u 2) := fun h ↦
      not_adj_of_neighborFinset_eq_triple hnb_u2
        (fun heq ↦ hv_out 1 ⟨1, heq.symm⟩) (fun heq ↦ hv_out 1 ⟨3, heq.symm⟩) hv0_ne1.symm h.symm
    obtain ⟨v01, ⟨hv01_adj, hv01_ne0, hv01_ne2⟩, _⟩ :=
      existsUnique_thirdNeighbor_of_two_adj hreg hu0_v0.symm hu2_v0.symm (hu_inj.ne (by decide))
    have hnb_v0 : G.neighborFinset (v 0) = {u 0, u 2, v01} :=
      neighborFinset_eq_of_three_adj hreg hu0_v0.symm hu2_v0.symm hv01_adj
        (hu_inj.ne (by decide)) hv01_ne0.symm hv01_ne2.symm
    have hv01_ne_v1 : v01 ≠ v 1 := fun h ↦ hadj01 (h ▸ hv01_adj)
    have hv01_ne_u3 : v01 ≠ u 3 := fun h ↦ hv0_not_u3 (h ▸ hv01_adj)
    have hu0_not_v01 : ¬ G.Adj (u 0) v01 := fun h ↦
      not_adj_of_common_neighbor_of_four_le_egirth hegirth hu0_v0 hv01_adj h.symm
    have hu2_not_v01 : ¬ G.Adj (u 2) v01 := fun h ↦
      not_adj_of_common_neighbor_of_four_le_egirth hegirth hu2_v0 hv01_adj h.symm
    have hu1_not_v01 : ¬ G.Adj (u 1) v01 :=
      not_adj_of_neighborFinset_eq_triple hnb_u1 hv01_ne0 hv01_ne2 hv01_ne_v1
    have hu3_not_v01 : ¬ G.Adj (u 3) v01 :=
      not_adj_of_neighborFinset_eq_triple hnb_u3 hv01_ne2 hv01_ne0 hv01_ne_v1
    have not_adj_symm : ∀ {x y : V}, ¬ G.Adj x y → ¬ G.Adj y x := fun h h' ↦ h h'.symm
    by_cases hv1_v01 : G.Adj (v 1) v01
    · refine not_noEigenvalues_five_A hreg (x₀ := u 0) (x₁ := u 3) (x₂ := v 0) (x₃ := v 1)
        (x₄ := v01) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hspec
      · exact mMatrix_adj_of_egirth G hegirth (hu_adj 3).symm
      · exact mMatrix_adj_of_egirth G hegirth hu0_v0
      · rw [mMatrix_apply_of_ne_of_not_adj G (fun h ↦ hv_out 1 ⟨0, h⟩) (not_adj_symm hv1_not_u0),
          card_inter_neighborFinset_of_eq_triple hnb_u0 (hu_inj.ne (by decide))
            (fun h ↦ hv_out 0 ⟨3, h⟩) (fun h ↦ hv_out 0 ⟨1, h⟩)]
        simp [hu3_v1.symm, hu1_v1.symm, not_adj_symm hadj01]
      · rw [mMatrix_apply_of_ne_of_not_adj G hv01_ne0.symm hu0_not_v01,
          card_inter_neighborFinset_of_eq_triple hnb_u0 (hu_inj.ne (by decide))
            (fun h ↦ hv_out 0 ⟨3, h⟩) (fun h ↦ hv_out 0 ⟨1, h⟩)]
        simp [not_adj_symm hu3_not_v01, not_adj_symm hu1_not_v01, hv01_adj.symm]
      · rw [mMatrix_apply_of_ne_of_not_adj G (fun h ↦ hv_out 0 ⟨3, h⟩) (not_adj_symm hv0_not_u3),
          card_inter_neighborFinset_of_eq_triple hnb_u3 (hu_inj.ne (by decide))
            (fun h ↦ hv_out 1 ⟨2, h⟩) (fun h ↦ hv_out 1 ⟨0, h⟩)]
        simp [hu2_v0.symm, hu0_v0.symm, hadj01]
      · exact mMatrix_adj_of_egirth G hegirth hu3_v1
      · rw [mMatrix_apply_of_ne_of_not_adj G hv01_ne_u3.symm hu3_not_v01,
          card_inter_neighborFinset_of_eq_triple hnb_u3 (hu_inj.ne (by decide))
            (fun h ↦ hv_out 1 ⟨2, h⟩) (fun h ↦ hv_out 1 ⟨0, h⟩)]
        simp [not_adj_symm hu2_not_v01, not_adj_symm hu0_not_v01, hv1_v01.symm]
      · rw [mMatrix_apply_of_ne_of_not_adj G hv0_ne1 hadj01,
          card_inter_neighborFinset_of_eq_triple hnb_v0 (hu_inj.ne (by decide)) hv01_ne0.symm
            hv01_ne2.symm]
        simp [hv1_not_u0, hv1_not_u2, hv1_v01]
      · exact mMatrix_adj_of_egirth G hegirth hv01_adj
      · exact mMatrix_adj_of_egirth G hegirth hv1_v01
    · refine not_noEigenvalues_four_k33 hreg (x₀ := u 0) (x₁ := u 1) (x₂ := v 0) (x₃ := v 1)
        ?_ ?_ ?_ ?_ ?_ ?_ hspec
      · exact mMatrix_adj_of_egirth G hegirth (hu_adj 0)
      · exact mMatrix_adj_of_egirth G hegirth hu0_v0
      · rw [mMatrix_apply_of_ne_of_not_adj G (fun h ↦ hv_out 1 ⟨0, h⟩) (not_adj_symm hv1_not_u0),
          card_inter_neighborFinset_of_eq_triple hnb_u0 (hu_inj.ne (by decide))
            (fun h ↦ hv_out 0 ⟨3, h⟩) (fun h ↦ hv_out 0 ⟨1, h⟩)]
        simp [hu3_v1.symm, hu1_v1.symm, not_adj_symm hadj01]
      · rw [mMatrix_apply_of_ne_of_not_adj G (fun h ↦ hv_out 0 ⟨1, h⟩) (not_adj_symm hv0_not_u1),
          card_inter_neighborFinset_of_eq_triple hnb_u1 (hu_inj.ne (by decide))
            (fun h ↦ hv_out 1 ⟨0, h⟩) (fun h ↦ hv_out 1 ⟨2, h⟩)]
        simp [hu0_v0.symm, hu2_v0.symm, hadj01]
      · exact mMatrix_adj_of_egirth G hegirth hu1_v1
      · rw [mMatrix_apply_of_ne_of_not_adj G hv0_ne1 hadj01,
          card_inter_neighborFinset_of_eq_triple hnb_v0 (hu_inj.ne (by decide)) hv01_ne0.symm
            hv01_ne2.symm]
        simp [hv1_not_u0, hv1_not_u2, hv1_v01]

/-- Lemma `lem:girth4-k33-edge` (`girth4NEW.tex:103-132`, `G.girth = 4` form): if a finite
connected cubic graph `G` of girth `4` with `NoEigenvaluesInOpenNegTwoZero G` has a `4`-cycle
with corona `C₃`, then `G ≃g SimpleGraph.completeEquipartiteGraph 2 3`. -/
theorem iso_completeEquipartiteGraph_two_three_of_isCoronaC3
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) (hgirth : G.girth = 4)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1)))
    (hc3 : IsCoronaC3 (thirdNeighbor G hreg (by decide) u hu_inj hu_adj)) :
    Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph 2 3) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨_, heq, _⟩ := three_le_girth_of_isRegularOfDegree_three G hreg
  have hegirth : (4 : ℕ∞) ≤ G.egirth := by simp [← heq, hgirth]
  exact iso_completeEquipartiteGraph_two_three_of_isCoronaC3_of_egirth hreg hconn hegirth hspec
    hu_inj hu_adj hc3

/-- Canonical isomorphism between `SimpleGraph.completeEquipartiteGraph 2 3` and
`completeBipartiteGraph (Fin 3) (Fin 3)`. -/
def completeEquipartiteTwoThreeIsoCompleteBipartite :
    SimpleGraph.completeEquipartiteGraph 2 3 ≃g completeBipartiteGraph (Fin 3) (Fin 3) where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (0, ·) (1, ·)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> rfl
  right_inv q := by rcases q with j | j <;> rfl
  map_rel_iff' := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> simp [completeBipartiteGraph_adj]

/-- Version of `iso_completeEquipartiteGraph_two_three_of_isCoronaC3` targeting
`completeBipartiteGraph (Fin 3) (Fin 3)`. -/
theorem iso_completeBipartiteGraph_three_three_of_isCoronaC3
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected) (hgirth : G.girth = 4)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1)))
    (hc3 : IsCoronaC3 (thirdNeighbor G hreg (by decide) u hu_inj hu_adj)) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  obtain ⟨e⟩ := iso_completeEquipartiteGraph_two_three_of_isCoronaC3 hreg hconn hgirth hspec
    hu_inj hu_adj hc3
  exact ⟨e.trans completeEquipartiteTwoThreeIsoCompleteBipartite⟩

end K33Identification

end Papers.arxiv_2506_05861
