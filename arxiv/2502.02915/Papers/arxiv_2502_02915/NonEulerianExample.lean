module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02915.FinSerreEval

import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Eulerian Graph Example (`G₁`)

Formalizes Section 5, Example 1 (`Figure 1(a)`, `Example E:non-eulerian`) of the source paper,
constructing the non-Eulerian Serre graph `exampleG1` (`7` vertices, `9` edges, genus `3`),
its reference orientation and spanning tree `T`, verifying `ec(G₁) = 0`, `ρ_T⁻¹(𝟙_T) = 𝟙_T ≠ 𝟙`,
the non-zero co-tree trace sums `N_2(ρ_T⁻¹(𝟙_T), 9) = 6` and `N~_2(ρ_T⁻¹(𝟙_T), 9) = 3282`,
explicit circuit/closed-walk witnesses (`exampleG1OuterCircuit`, `exampleG1BacktrackWalk`),
and the vanishing full-edge counts `N_{2, E(G₁)}(𝟙, 9) = N~_{2, E(G₁)}(𝟙, 9) = 0`.

## Main declarations

* `exampleG1Src`, `exampleG1`, `exampleG1Orientation`, `hExampleG1Orientation`,
  `exampleG1Tree`, `exampleG1_connected`, `card_exampleG1_edge`, `genus_exampleG1`: graph `G₁`.
* `vertexDeg_exampleG1`, `not_nonempty_eulerianCircuit_exampleG1`, `ec_exampleG1`,
  `rhoT_symm_allOnesT_exampleG1`, `allOnesOTChain_exampleG1_ne_allOnes`: non-Eulerian invariants.
* `circuitCountFull_exampleG1_coTree`, `closedWalkCountFull_exampleG1_coTree`,
  `coTree_counts_exampleG1`, `exampleG1OuterCircuit`, `not_step_typo_backtrack_exampleG1`,
  `exampleG1BacktrackWalk`, `not_isCircuit_exampleG1BacktrackWalk`,
  `walkAb_exampleG1_explicit_walks`, `circuitCount_exampleG1_allOnes`,
  `closedWalkCount_exampleG1_allOnes`: Example `E:non-eulerian` trace counts and explicit walks.

## Source correspondence

Source file: `CountingEuerian.tex`, lines 478–584.

## Formalization Notes

* Line 577 states that none of the vertices of `G₁` have even degree; in Figure 1(a), `v₁, v₂, v₃`
  have even degree `2` while `v₀, v₄, v₅, v₆` have odd degree `3` (`vertexDeg_exampleG1`).
* Line 580 writes `e₆ e₆⁻¹ e₆ e₇ e₇⁻¹ e₇ e₈ e₈⁻¹ e₈` with `e₇` and `e₈` transposed
  (`not_step_typo_backtrack_exampleG1`); `exampleG1BacktrackWalk` gives the valid closed walk
  `e₆ e₆⁻¹ e₆ e₈ e₈⁻¹ e₈ e₇ e₇⁻¹ e₇`.
-/

public section

open scoped BigOperators Nat Papers.arxiv_2502_02915

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix TauCeti TauCeti.SerreGraph

/-- Source table for the 18 oriented darts of `exampleG1` (`0..8` positive, `9..17` reverse). -/
@[expose] def exampleG1Src : Fin 18 → Fin 7 :=
  ![0, 0, 0, 1, 2, 3, 4, 6, 5, 1, 2, 3, 4, 5, 6, 5, 4, 6]

/-- Concrete non-Eulerian Serre graph `G₁` on `7` vertices and `9` edges (Figure 1(a),
Example `E:non-eulerian`). -/
abbrev exampleG1 : SerreGraph := mkFinSerreGraph 7 9 18 rfl exampleG1Src

/-- Reference orientation `O = {0..8}` of `exampleG1` from Figure 1(a). -/
@[expose] def exampleG1Orientation : Set exampleG1.E := {d : Fin 18 | d.1 < 9}

/-- Unfolding characterization of `exampleG1Orientation`. -/
theorem exampleG1Orientation_def : exampleG1Orientation = {d : Fin 18 | d.1 < 9} := (rfl)

@[simp]
theorem mem_exampleG1Orientation_iff (d : exampleG1.E) :
    d ∈ exampleG1Orientation ↔ Fin.val d < 9 := Iff.rfl

/-- Scoped decidable membership in `exampleG1Orientation`. -/
scoped instance instDecidablePredExampleG1Orientation :
    DecidablePred (· ∈ exampleG1Orientation) :=
  fun d => decidable_of_iff' _ (mem_exampleG1Orientation_iff d)

/-- `exampleG1Orientation` is a valid Serre orientation of `exampleG1`. -/
theorem hExampleG1Orientation : exampleG1.IsOrientation exampleG1Orientation := by
  rw [exampleG1.isOrientation_iff]; intro (d : Fin 18); fin_cases d <;> decide

private def exampleG1OrientationEquivFin9 : exampleG1Orientation ≃ Fin 9 where
  toFun d := ⟨Fin.val d.1, (mem_exampleG1Orientation_iff d.1).mp d.2⟩
  invFun i := ⟨⟨i.1, by omega⟩, (mem_exampleG1Orientation_iff _).mpr i.2⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

@[simp]
theorem card_exampleG1_edge : Fintype.card exampleG1.Edge = 9 := by
  rw [← Fintype.card_congr (orientationEdgeEquiv exampleG1 hExampleG1Orientation),
    Fintype.card_congr exampleG1OrientationEquivFin9, Fintype.card_fin]

@[simp]
theorem genus_exampleG1 : genus exampleG1 = 3 := by rw [genus_def, card_exampleG1_edge]; rfl

/-- Spanning tree `T` of `exampleG1` with edges `{e₀..e₅}` and co-tree `{e₆, e₇, e₈}`. -/
def exampleG1Tree : exampleG1.SpanningTree :=
  let subTo : Fin 12 → Fin 18 := fun i => if i.1 < 6 then ⟨i.1, by omega⟩ else ⟨i.1 + 3, by omega⟩
  mkFinSpanningTree exampleG1 {d : Fin 18 | d.1 % 9 < 6}
    (fun (e : Fin 18) he => by
      have he' : e.1 % 9 < 6 := he; clear he; revert he'; fin_cases e <;> decide)
    (0 : Fin 7) ![0, 1, 1, 1, 2, 2, 2] subTo (by decide)
    (fun ⟨(e : Fin 18), he⟩ => by
      dsimp; have he' : e.1 % 9 < 6 := he; clear he; revert he'; fin_cases e <;> decide)
    (by decide) (fun v hv => by
      have hp : ∀ w : Fin 7, w ≠ 0 → ∃ i : Fin 12, exampleG1.src (exampleG1.rev (subTo i)) = w ∧
          (![0, 1, 1, 1, 2, 2, 2] : Fin 7 → ℕ) (exampleG1.src (subTo i)) + 1 =
            (![0, 1, 1, 1, 2, 2, 2] : Fin 7 → ℕ) w := by decide
      exact hp v hv)
    (by decide) (by decide)

/-- Unfolding characterization of `exampleG1Tree.darts`. -/
theorem exampleG1Tree_darts : exampleG1Tree.darts = {d : Fin 18 | d.1 % 9 < 6} := by
  unfold exampleG1Tree; exact mkFinSpanningTree_darts ..

@[simp]
theorem mem_exampleG1Tree_darts_iff (d : exampleG1.E) :
    d ∈ exampleG1Tree.darts ↔ Fin.val d % 9 < 6 := by
  rw [exampleG1Tree_darts]; exact Iff.rfl

/-- Scoped decidable membership in `exampleG1Tree.darts`. -/
scoped instance instDecidablePredExampleG1Tree :
    DecidablePred (· ∈ exampleG1Tree.darts) :=
  fun d => decidable_of_iff' _ (mem_exampleG1Tree_darts_iff d)

/-- `exampleG1` is connected. -/
theorem exampleG1_connected : exampleG1.Connected :=
  exampleG1.nonempty_spanningTree_iff.mp ⟨exampleG1Tree⟩

/-- Vertex degrees of `exampleG1`: `v₀, v₄, v₅, v₆` have degree `3` and `v₁, v₂, v₃` degree `2`. -/
theorem vertexDeg_exampleG1 : vertexDeg exampleG1 = ![3, 2, 2, 2, 3, 3, 3] := by
  funext (v : Fin 7); rw [vertexDeg_def]; fin_cases v <;> decide

/-- `exampleG1` admits no Eulerian circuit since `v₀` has odd degree `3`. -/
theorem not_nonempty_eulerianCircuit_exampleG1 : ¬ Nonempty (EulerianCircuit exampleG1) := by
  intro heul
  have h12 : Nonempty (EulerianCircuit exampleG1) ↔ ∀ v, Even (vertexDeg exampleG1 v) :=
    (tfae_eulerian exampleG1 exampleG1_connected hExampleG1Orientation).out 1 2
  have heven := h12.mp heul (0 : Fin 7)
  rw [congrFun vertexDeg_exampleG1 (0 : Fin 7)] at heven; exact absurd heven (by decide)

/-- The Eulerian cycle count of `exampleG1` vanishes (`ec(G₁) = 0`). -/
theorem ec_exampleG1 : ec exampleG1 = 0 :=
  (nonEulerian_ec_and_trace_coTree exampleG1 not_nonempty_eulerianCircuit_exampleG1 (by simp)
    hExampleG1Orientation exampleG1Tree).1

/-- On `exampleG1`, `ρ_T⁻¹(𝟙_T) = 𝟙_T` because `e₆, e₈, e₇` form a closed cycle. -/
theorem rhoT_symm_allOnesT_exampleG1 :
    ((rhoT exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2)).symm
      (allOnesT exampleG1 exampleG1Orientation exampleG1Tree)).1 =
      allOnesOTChain exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2) := by
  classical
  let α := allOnesOTChain exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2)
  have hcoord : ∀ e : exampleG1Orientation,
      chainEquivFun exampleG1 hExampleG1Orientation (ZMod 2) α e =
        if 6 ≤ Fin.val e.1 then 1 else 0 := fun e => by
    dsimp only [α]; rw [allOnesOTChain_def]
    have hlt : Fin.val e.1 < 9 := (mem_exampleG1Orientation_iff e.1).mp e.2
    by_cases he : e.1 ∈ exampleG1Orientation \ exampleG1Tree.darts
    · rw [chainEquivFun_chainRestrict_of_mem exampleG1 hExampleG1Orientation (ZMod 2) _ he,
        chainEquivFun_allOnesO]
      have hmod := mt (mem_exampleG1Tree_darts_iff e.1).mpr he.2
      rw [Nat.mod_eq_of_lt hlt] at hmod; simp [show 6 ≤ Fin.val e.1 by omega]
    · rw [chainEquivFun_chainRestrict_of_notMem exampleG1 hExampleG1Orientation (ZMod 2) _ he]
      have hlt6 : ¬ 6 ≤ Fin.val e.1 := fun h6 =>
        he ⟨e.2, by rw [mem_exampleG1Tree_darts_iff, Nat.mod_eq_of_lt hlt]; omega⟩
      simp [hlt6]
  have hmem : α ∈ Homology₁ exampleG1 (ZMod 2) := by
    rw [mem_homology₁_iff exampleG1 hExampleG1Orientation (ZMod 2)]; intro (v : Fin 7)
    have hbij : ∀ P : exampleG1.E → Prop, [DecidablePred P] →
        (∑ e ∈ Finset.univ.filter (fun e : exampleG1Orientation => P e.1),
          chainEquivFun exampleG1 hExampleG1Orientation (ZMod 2) α e) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 9 => P (⟨i.1, by omega⟩ : Fin 18)),
          (if 6 ≤ i.1 then (1 : ZMod 2) else 0) := fun P _ =>
      Finset.sum_bij (fun e _ => exampleG1OrientationEquivFin9 e)
        (fun _ he => by simpa [exampleG1OrientationEquivFin9] using he)
        (fun _ _ _ _ h => exampleG1OrientationEquivFin9.injective h)
        (fun i hi => ⟨exampleG1OrientationEquivFin9.symm i,
          by simpa [exampleG1OrientationEquivFin9] using hi,
          exampleG1OrientationEquivFin9.apply_symm_apply i⟩)
        (fun e _ => hcoord e)
    simp_rw [exampleG1.tgt_def]
    rw [hbij (fun d => exampleG1.src (exampleG1.rev d) = v), hbij (fun d => exampleG1.src d = v)]
    fin_cases v <;> decide
  have hrho : rhoT exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2) ⟨α, hmem⟩ =
      allOnesT exampleG1 exampleG1Orientation exampleG1Tree := by
    ext e; rw [rhoT_apply, allOnesT_def]; dsimp only [α]
    rw [allOnesOTChain_def,
      chainEquivFun_chainRestrict_of_mem exampleG1 hExampleG1Orientation (ZMod 2) _ e.2,
      chainEquivFun_allOnesO]
  exact congrArg Subtype.val
    ((LinearEquiv.symm_apply_eq (rhoT exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2))).mpr
      hrho.symm)

/-- On `exampleG1`, `𝟙_T ≠ 𝟙` because tree coordinates vanish on `𝟙_T`. -/
theorem allOnesOTChain_exampleG1_ne_allOnes :
    allOnesOTChain exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2) ≠ allOnes exampleG1 := by
  rw [← rhoT_symm_allOnesT_exampleG1]
  exact (nonEulerian_ec_and_trace_coTree exampleG1 not_nonempty_eulerianCircuit_exampleG1
    (by simp) hExampleG1Orientation exampleG1Tree).2.2.2.2.1

private def g1CoEquiv : Fin 3 ≃ ↥(exampleG1Orientation \ exampleG1Tree.darts) where
  toFun j := ⟨(⟨j.1 + 6, by omega⟩ : Fin 18), by
    rw [Set.mem_sdiff, mem_exampleG1Orientation_iff, mem_exampleG1Tree_darts_iff]
    fin_cases j <;> decide⟩
  invFun e := ⟨Fin.val e.1 - 6, by
    have hd₁ := (mem_exampleG1Orientation_iff e.1).mp e.2.1
    have hd₂ := mt (mem_exampleG1Tree_darts_iff e.1).mpr e.2.2
    rw [Nat.mod_eq_of_lt hd₁] at hd₂; omega⟩
  left_inv j := by fin_cases j <;> rfl
  right_inv e := Subtype.ext (Fin.ext (by
    have hd₁ := (mem_exampleG1Orientation_iff e.1).mp e.2.1
    have hd₂ := mt (mem_exampleG1Tree_darts_iff e.1).mpr e.2.2
    rw [Nat.mod_eq_of_lt hd₁] at hd₂; dsimp; omega))

private def g1CoLookup (i : Fin 9) : Option (Fin 3) :=
  if h : 6 ≤ i.1 then some ⟨i.1 - 6, by omega⟩ else none

private def g1BitEquiv : Fin 8 ≃ (Fin 3 → ZMod 2) where
  toFun x j := if maskBit 8 3 x j then 1 else 0
  invFun f := ⟨(f 0).val + 2 * (f 1).val + 4 * (f 2).val, by
    have := (f 0).val_lt; have := (f 1).val_lt; have := (f 2).val_lt; omega⟩
  left_inv := by decide
  right_inv := by decide

private abbrev g1IntEdge (x : Fin 8) : Matrix (Fin 18) (Fin 18) ℤ :=
  finSerreIntEdge 7 9 18 rfl (Nat.succ_pos 8) exampleG1Src g1CoLookup x

private abbrev g1IntVert (x : Fin 8) : Matrix (Fin 7) (Fin 7) ℤ :=
  finSerreIntVert 7 9 18 rfl (Nat.succ_pos 8) exampleG1Src g1CoLookup x

private def g1TermE (x : Fin 8) : ℤ :=
  maskPopSign 8 3 x * matTracePow9List (toListMat (g1IntEdge x))

private def g1TermV (x : Fin 8) : ℤ :=
  maskPopSign 8 3 x * matTracePow9List (toListMat (g1IntVert x))

private theorem g1_sumE_0 : g1TermE 0 + g1TermE 1 = 48 := by decide
private theorem g1_sumE_1 : g1TermE 2 + g1TermE 3 = -24 := by decide
private theorem g1_sumE_2 : g1TermE 4 + g1TermE 5 = -24 := by decide
private theorem g1_sumE_3 : g1TermE 6 + g1TermE 7 = 48 := by decide

private theorem g1_trace_sums_eval :
    (∑ γ : edgeSubmodChain exampleG1 (coTreeEdges exampleG1 exampleG1Tree),
        (-1 : ℂ) ^ (sigmaZModTwo exampleG1 γ.1).val *
          ((twistedEdgeAdjZModTwo exampleG1 γ.1) ^ 9).trace) = (48 : ℂ) ∧
    (∑ γ : edgeSubmodChain exampleG1 (coTreeEdges exampleG1 exampleG1Tree),
        (-1 : ℂ) ^ (sigmaZModTwo exampleG1 γ.1).val *
          ((twistedVertexAdjZModTwo exampleG1 γ.1) ^ 9).trace) = (26256 : ℂ) := by
  let chainEq := coTreeBitChain hExampleG1Orientation exampleG1Tree g1CoEquiv g1BitEquiv
  have hpt := zmodTwo_coTree_trace_pointwise 7 9 18 rfl (Nat.succ_pos 8) exampleG1Src
    exampleG1Orientation hExampleG1Orientation mem_exampleG1Orientation_iff exampleG1Tree
    g1CoEquiv g1CoLookup (by intro i j; fin_cases i <;> fin_cases j <;> decide) g1BitEquiv
    (fun _ _ => rfl) (by decide) 9
  have hE_int : (∑ x : Fin 8, g1TermE x) = 48 := by
    have hs : (∑ x : Fin 8, g1TermE x) = (g1TermE 0 + g1TermE 1) + (g1TermE 2 + g1TermE 3) +
        (g1TermE 4 + g1TermE 5) + (g1TermE 6 + g1TermE 7) := by
      simp only [Fin.sum_univ_eight]; ring
    rw [hs, g1_sumE_0, g1_sumE_1, g1_sumE_2, g1_sumE_3]; norm_num
  have hV_int : (∑ x : Fin 8, g1TermV x) = 26256 := by rw [Fin.sum_univ_eight]; decide
  refine ⟨?_, ?_⟩
  · rw [← Equiv.sum_comp chainEq]; dsimp only [chainEq]
    simp_rw [fun x => (hpt x).1, fun x => (hpt x).2.1, trace_pow9_eq_matTracePow9List,
      ← Int.cast_mul, ← Int.cast_sum]
    exact_mod_cast hE_int
  · rw [← Equiv.sum_comp chainEq]; dsimp only [chainEq]
    simp_rw [fun x => (hpt x).1, fun x => (hpt x).2.2, trace_pow9_eq_matTracePow9List,
      ← Int.cast_mul, ← Int.cast_sum]
    exact_mod_cast hV_int

/-- In Example `E:non-eulerian`, `N_2(ρ_T⁻¹(𝟙_T), 9) = 6` (line 580). -/
theorem circuitCountFull_exampleG1_coTree :
    circuitCountFull exampleG1 2
      (((rhoT exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2)).symm
        (allOnesT exampleG1 exampleG1Orientation exampleG1Tree)).1) 9 = 6 := by
  have htr := (nonEulerian_ec_and_trace_coTree exampleG1 not_nonempty_eulerianCircuit_exampleG1
    (by simp) hExampleG1Orientation exampleG1Tree).2.2.2.2.2.1
  rw [card_exampleG1_edge, genus_exampleG1, g1_trace_sums_eval.1] at htr
  exact Nat.cast_injective (R := ℂ) (by rw [htr]; norm_num)

/-- In Example `E:non-eulerian`, `N~_2(ρ_T⁻¹(𝟙_T), 9) = 3282` (line 580). -/
theorem closedWalkCountFull_exampleG1_coTree :
    closedWalkCountFull exampleG1 2
      (((rhoT exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2)).symm
        (allOnesT exampleG1 exampleG1Orientation exampleG1Tree)).1) 9 = 3282 := by
  have htr := (nonEulerian_ec_and_trace_coTree exampleG1 not_nonempty_eulerianCircuit_exampleG1
    (by simp) hExampleG1Orientation exampleG1Tree).2.2.2.2.2.2
  rw [card_exampleG1_edge, genus_exampleG1, g1_trace_sums_eval.2] at htr
  exact Nat.cast_injective (R := ℂ) (by rw [htr]; norm_num)

/-- Restricted co-tree counts `N_{2, E^c(T)}(𝟙_T, 9) = 6` and `N~_{2, E^c(T)}(𝟙_T, 9) = 3282`. -/
theorem coTree_counts_exampleG1 :
    circuitCount exampleG1 2 hExampleG1Orientation (exampleG1Orientation \ exampleG1Tree.darts)
      (allOnesOTChain exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2)) 9 = 6 ∧
    closedWalkCount exampleG1 2 hExampleG1Orientation (exampleG1Orientation \ exampleG1Tree.darts)
      (allOnesOTChain exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2)) 9 = 3282 := by
  let αT := ((rhoT exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2)).symm
    (allOnesT exampleG1 exampleG1Orientation exampleG1Tree)).1
  have hmem : αT ∈ Homology₁ exampleG1 (ZMod 2) :=
    ((rhoT exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2)).symm _).2
  have hallT : allOnesT exampleG1 exampleG1Orientation exampleG1Tree =
      allOnesOT exampleG1 exampleG1Orientation exampleG1Tree (ZMod 2) :=
    funext fun e => (allOnesT_def _ _ _ e).trans (allOnesOT_def _ _ _ _ e).symm
  have hres : chainRestrict exampleG1 hExampleG1Orientation (ZMod 2)
      (exampleG1Orientation \ exampleG1Tree.darts) αT =
      allOnesOTChain exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2) := by
    dsimp [αT]; rw [hallT, chainRestrict_rhoT_symm_allOnesOT]
  rw [← hres, circuitCount_coTree_eq exampleG1 2 hExampleG1Orientation exampleG1Tree hmem 9,
    closedWalkCount_coTree_eq exampleG1 2 hExampleG1Orientation exampleG1Tree hmem 9]
  exact ⟨circuitCountFull_exampleG1_coTree, closedWalkCountFull_exampleG1_coTree⟩

private theorem g1OuterCircuit_step : ∀ j : Fin 8,
    exampleG1Src ⟨((![(6 : Fin 18), 8, 7, 6, 8, 7, 6, 8, 7] ⟨j.1, by omega⟩).1 + 9) % 18,
      Nat.mod_lt _ (by decide)⟩ =
    exampleG1Src (![(6 : Fin 18), 8, 7, 6, 8, 7, 6, 8, 7] ⟨j.1 + 1, by omega⟩) := by decide

private theorem g1OuterCircuit_no_backtrack : ∀ j : Fin 8,
    ((![(6 : Fin 18), 8, 7, 6, 8, 7, 6, 8, 7] ⟨j.1 + 1, by omega⟩) : Fin 18) ≠
      ⟨((![(6 : Fin 18), 8, 7, 6, 8, 7, 6, 8, 7] ⟨j.1, by omega⟩).1 + 9) % 18,
        Nat.mod_lt _ (by decide)⟩ := by decide

/-- Explicit length-9 circuit `e₆ e₈ e₇ e₆ e₈ e₇ e₆ e₈ e₇` on `exampleG1` (line 580). -/
def exampleG1OuterCircuit : Circuit exampleG1 9 where
  base := (4 : Fin 7)
  darts := (![6, 8, 7, 6, 8, 7, 6, 8, 7] : Fin 9 → Fin 18)
  src_zero _ := rfl; tgt_last _ := by rw [exampleG1.tgt_def]; rfl
  step i hi := by rw [exampleG1.tgt_def]; exact g1OuterCircuit_step ⟨i, by omega⟩
  pos_length := by decide
  no_backtrack i hi := g1OuterCircuit_no_backtrack ⟨i, by omega⟩; no_tail := fun h => by cases h

/-- In Figure 1(a), `tgt e₆ = v₅ ≠ v₆ = src e₇` (prose transposition of `e₇, e₈` on line 580). -/
theorem not_step_typo_backtrack_exampleG1 :
    exampleG1.tgt (show exampleG1.E from (6 : Fin 18)) ≠
      exampleG1.src (show exampleG1.E from (7 : Fin 18)) := by
  rw [exampleG1.tgt_def]; decide

private theorem g1BacktrackWalk_step : ∀ j : Fin 8,
    exampleG1Src ⟨((![(6 : Fin 18), 15, 6, 8, 17, 8, 7, 16, 7] ⟨j.1, by omega⟩).1 + 9) % 18,
      Nat.mod_lt _ (by decide)⟩ =
    exampleG1Src (![(6 : Fin 18), 15, 6, 8, 17, 8, 7, 16, 7] ⟨j.1 + 1, by omega⟩) := by decide

/-- Explicit backtracked closed walk `e₆ e₆⁻¹ e₆ e₈ e₈⁻¹ e₈ e₇ e₇⁻¹ e₇` on `exampleG1`. -/
def exampleG1BacktrackWalk : ClosedWalk exampleG1 9 where
  base := (4 : Fin 7)
  darts := (![6, 15, 6, 8, 17, 8, 7, 16, 7] : Fin 9 → Fin 18)
  src_zero _ := rfl; tgt_last _ := by rw [exampleG1.tgt_def]; rfl
  step i hi := by rw [exampleG1.tgt_def]; exact g1BacktrackWalk_step ⟨i, by omega⟩

/-- `exampleG1BacktrackWalk` is not a circuit because step `0 → 1` backtracks (`e₆⁻¹ = rev e₆`). -/
theorem not_isCircuit_exampleG1BacktrackWalk :
    ¬ ∃ c : Circuit exampleG1 9, c.toClosedWalk = exampleG1BacktrackWalk := by
  rintro ⟨c, hc⟩; have hnb := c.no_backtrack 0 (by decide)
  rw [congrArg ClosedWalk.darts hc] at hnb; exact hnb rfl

/-- `exampleG1OuterCircuit`, its reverse, and `exampleG1BacktrackWalk` all have mod-2
abelianization `ρ_T⁻¹(𝟙_T) = 𝟙_T` (line 580). -/
theorem walkAb_exampleG1_explicit_walks :
    let αT := ((rhoT exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2)).symm
      (allOnesT exampleG1 exampleG1Orientation exampleG1Tree)).1
    modCast exampleG1 2 (walkAb exampleG1 exampleG1OuterCircuit.toList) = αT ∧
    modCast exampleG1 2 (walkAb exampleG1 exampleG1OuterCircuit.reverse.toList) = αT ∧
    modCast exampleG1 2 (walkAb exampleG1 exampleG1BacktrackWalk.toList) = αT := by
  intro αT
  have hcheck : ∀ w : ClosedWalk exampleG1 9,
      (∀ i : Fin 9, (∑ j : Fin 9,
        if w.darts j = (⟨i.1, by omega⟩ : Fin 18) ∨
            w.darts j = (⟨i.1 + 9, by omega⟩ : Fin 18) then (1 : ZMod 2) else 0) =
        if 6 ≤ i.1 then 1 else 0) →
      modCast exampleG1 2 (walkAb exampleG1 w.toList) = αT := fun w hw => by
    dsimp only [αT]; rw [rhoT_symm_allOnesT_exampleG1]
    apply (chain₁ZModTwoEquivEdge exampleG1).injective; ext q
    obtain ⟨e, rfl⟩ := (orientationEdgeEquiv exampleG1 hExampleG1Orientation).surjective q
    let i : Fin 9 := exampleG1OrientationEquivFin9 e
    have he_val : e.1 = (⟨i.1, by omega⟩ : Fin 18) := rfl
    have hr : exampleG1.rev (show exampleG1.E from (⟨i.1, by omega⟩ : Fin 18)) =
        (⟨i.1 + 9, by omega⟩ : Fin 18) :=
      Fin.ext (by dsimp [exampleG1]; rw [Nat.mod_eq_of_lt (by omega)])
    have hL : chain₁ZModTwoEquivEdge exampleG1 (modCast exampleG1 2 (walkAb exampleG1 w.toList))
        (orientationEdgeEquiv exampleG1 hExampleG1Orientation e) = if 6 ≤ i.1 then 1 else 0 := by
      rw [orientationEdgeEquiv_apply, walkAb_toList, map_sum, map_sum, Finset.sum_apply]
      simp only [modCast_dartChain, chain₁ZModTwoEquivEdge_dartChain, Pi.single_apply, he_val]
      have hiff : ∀ x : Fin 9, (exampleG1.edge (⟨i.1, by omega⟩ : Fin 18) =
          exampleG1.edge (w.darts x)) ↔ (w.darts x = (⟨i.1, by omega⟩ : Fin 18) ∨
          w.darts x = (⟨i.1 + 9, by omega⟩ : Fin 18)) := fun x => by
        rw [eq_comm, exampleG1.edge_eq_iff, hr]
      simp_rw [hiff]; exact hw i
    have hR : chain₁ZModTwoEquivEdge exampleG1
        (allOnesOTChain exampleG1 hExampleG1Orientation exampleG1Tree (ZMod 2))
        (orientationEdgeEquiv exampleG1 hExampleG1Orientation e) = if 6 ≤ i.1 then 1 else 0 := by
      rw [orientationEdgeEquiv_apply,
        chain₁ZModTwoEquivEdge_edge_eq_chainEquivFun exampleG1 hExampleG1Orientation,
        allOnesOTChain_def]
      by_cases h6 : 6 ≤ i.1
      · have hmem : e.1 ∈ exampleG1Orientation \ exampleG1Tree.darts := ⟨e.2, by
          rw [mem_exampleG1Tree_darts_iff, he_val]; dsimp; rw [Nat.mod_eq_of_lt i.2]; omega⟩
        rw [chainEquivFun_chainRestrict_of_mem exampleG1 hExampleG1Orientation (ZMod 2) _ hmem,
          chainEquivFun_allOnesO, ite_eq_left_iff.mpr fun h => absurd h6 h]
      · have hnot : e.1 ∉ exampleG1Orientation \ exampleG1Tree.darts := fun h => by
          have hm := mt (mem_exampleG1Tree_darts_iff e.1).mpr h.2
          rw [he_val] at hm; dsimp at hm; rw [Nat.mod_eq_of_lt i.2] at hm; exact h6 (by omega)
        rw [chainEquivFun_chainRestrict_of_notMem exampleG1 hExampleG1Orientation (ZMod 2) _ hnot,
          ite_eq_right_iff.mpr fun h => absurd h h6]
    exact hL.trans hR.symm
  have h1 := hcheck exampleG1OuterCircuit.toClosedWalk (by decide)
  refine ⟨h1, ?_, hcheck exampleG1BacktrackWalk (by decide)⟩
  rw [Circuit.reverse_toClosedWalk, walkAb_reverse, map_neg, h1, neg_chain₁_zmodTwo]

/-- Taking `F = E(G₁)` in Theorem `T:counting0` yields `N_{2, E(G₁)}(𝟙, 9) = 0` (line 582). -/
theorem circuitCount_exampleG1_allOnes :
    circuitCount exampleG1 2 hExampleG1Orientation exampleG1Orientation (allOnes exampleG1) 9 =
      0 := by
  have h := (nonEulerian_ec_and_trace_coTree exampleG1 not_nonempty_eulerianCircuit_exampleG1
    (by simp) hExampleG1Orientation exampleG1Tree).2.1
  rw [card_exampleG1_edge] at h
  rwa [circuitCount_full_eq]

/-- Taking `F = E(G₁)` in Theorem `T:counting0` yields `N~_{2, E(G₁)}(𝟙, 9) = 0` (line 582). -/
theorem closedWalkCount_exampleG1_allOnes :
    closedWalkCount exampleG1 2 hExampleG1Orientation exampleG1Orientation (allOnes exampleG1) 9 =
      0 := by
  have h := (nonEulerian_ec_and_trace_coTree exampleG1 not_nonempty_eulerianCircuit_exampleG1
    (by simp) hExampleG1Orientation exampleG1Tree).2.2.1
  rw [card_exampleG1_edge] at h
  rwa [closedWalkCount_full_eq]

end Papers.arxiv_2502_02915
