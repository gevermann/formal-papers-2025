module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "A tight example for
   approximation ratio 5 for covering small cuts by the primal-dual method", arXiv:2512.08350,
   https://arxiv.org/abs/2512.08350. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08350.SmallCutsCover

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Base Gadget Instance and Lemmas 1–2 (`l:cores`, `l:feasible`)

This module formalizes the 7-node base **Small Cuts Cover** instance `(G, c, L)` of Fig. 1(a)
(`main.tex:162–293`) for integers `q ≥ 1` and `k ≥ 2q + 1` (Eq. (1)), and proves
Lemma 1 and Lemma 2.

## Main definitions

- `Papers.arxiv_2512_08350.GadgetVertex`, `Papers.arxiv_2512_08350.GadgetEdge`,
  `Papers.arxiv_2512_08350.gadgetEnds`: the 7-node multigraph of Fig. 1(a).
- `Papers.arxiv_2512_08350.gadgetA`, `Papers.arxiv_2512_08350.gadgetX`,
  `Papers.arxiv_2512_08350.gadgetY`, `Papers.arxiv_2512_08350.gadgetC`: the cuts `A, X, Y, C`.
- `Papers.arxiv_2512_08350.GadgetLink`, `Papers.arxiv_2512_08350.gadgetLinkEnds`,
  `Papers.arxiv_2512_08350.gadgetLinkCost`, `Papers.arxiv_2512_08350.gadgetRedLinks`,
  `Papers.arxiv_2512_08350.gadgetBlueLinks`: the red and blue links and their costs.

## Main results

- `Papers.arxiv_2512_08350.lemma_cores` (`\label{l:cores}`, `main.tex:218–220`):
  `𝒞 = {{r}, {t}, C}` and `ℱ^r \ ℱ^r_C = {{t}, A, X, Y}`.
- `Papers.arxiv_2512_08350.lemma_feasible` (`\label{l:feasible}`, `main.tex:262–267`):
  each of `L_red = {tx, ay, yr}` and `L_blue = {tb, rz}` is an inclusion-minimal feasible cover.
-/

public section

namespace Papers.arxiv_2512_08350

open Finset Cslib.Multigraph Cslib.WeightedCut

/-- The 7 vertices `{r, b, z, t, a, x, y}` of the base gadget (Fig. 1(a)). -/
inductive GadgetVertex where
  | r
  | b
  | z
  | t
  | a
  | x
  | y
  deriving DecidableEq, Repr

/-- Explicit equivalence `GadgetVertex ≃ Fin 7`. -/
def gadgetVertexEquiv : GadgetVertex ≃ Fin 7 where
  toFun
    | .r => 0
    | .b => 1
    | .z => 2
    | .t => 3
    | .a => 4
    | .x => 5
    | .y => 6
  invFun
    | ⟨0, _⟩ => .r
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .z
    | ⟨3, _⟩ => .t
    | ⟨4, _⟩ => .a
    | ⟨5, _⟩ => .x
    | ⟨6, _⟩ => .y
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeGadgetVertex : Fintype GadgetVertex :=
  Fintype.ofEquiv (Fin 7) gadgetVertexEquiv.symm

/-- The base gadget has 7 vertices. -/
theorem card_gadgetVertex : Fintype.card GadgetVertex = 7 := by
  rw [Fintype.card_congr gadgetVertexEquiv, Fintype.card_fin]

/-- The 8 parallel-edge bundles of the base gadget multigraph (Fig. 1(a)). -/
inductive GadgetEdgeKind where
  | ta
  | tx
  | ax
  | ar
  | xy
  | yz
  | zb
  | br
  deriving DecidableEq, Repr

/-- Explicit equivalence `GadgetEdgeKind ≃ Fin 8`. -/
def gadgetEdgeKindEquiv : GadgetEdgeKind ≃ Fin 8 where
  toFun
    | .ta => 0
    | .tx => 1
    | .ax => 2
    | .ar => 3
    | .xy => 4
    | .yz => 5
    | .zb => 6
    | .br => 7
  invFun
    | ⟨0, _⟩ => .ta
    | ⟨1, _⟩ => .tx
    | ⟨2, _⟩ => .ax
    | ⟨3, _⟩ => .ar
    | ⟨4, _⟩ => .xy
    | ⟨5, _⟩ => .yz
    | ⟨6, _⟩ => .zb
    | ⟨7, _⟩ => .br
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeGadgetEdgeKind : Fintype GadgetEdgeKind :=
  Fintype.ofEquiv (Fin 8) gadgetEdgeKindEquiv.symm

/-- Edge multiplicities of the base gadget multigraph for parameters `q` and `k`. -/
def gadgetMult (q k : ℕ) : GadgetEdgeKind → ℕ
  | .ta => k - q
  | .tx => q - 1
  | .ax => 1
  | .ar => q - 1
  | .xy => k - q
  | .yz => k - q
  | .zb => k - q - 1
  | .br => k - q

/-- Endpoints of each parallel-edge bundle in the base gadget. -/
def gadgetKindEnds : GadgetEdgeKind → Sym2 GadgetVertex
  | .ta => s(.t, .a)
  | .tx => s(.t, .x)
  | .ax => s(.a, .x)
  | .ar => s(.a, .r)
  | .xy => s(.x, .y)
  | .yz => s(.y, .z)
  | .zb => s(.z, .b)
  | .br => s(.b, .r)

/-- Edge index type of the base gadget multigraph. -/
abbrev GadgetEdge (q k : ℕ) := Σ e : GadgetEdgeKind, Fin (gadgetMult q k e)

/-- Endpoint map of the base gadget multigraph `G`. -/
def gadgetEnds (q k : ℕ) (e : GadgetEdge q k) : Sym2 GadgetVertex :=
  gadgetKindEnds e.1

/-- The base gadget multigraph is loopless. -/
theorem gadgetEnds_not_isDiag (q k : ℕ) (e : GadgetEdge q k) : ¬ (gadgetEnds q k e).IsDiag := by
  rcases e with ⟨kind, _⟩
  cases kind <;> simp [gadgetEnds, gadgetKindEnds]

/-- Exact cut-size formula `d(S)` for any vertex subset `S` of the base gadget. -/
theorem card_edgeCut_gadgetEnds (q k : ℕ) (S : Finset GadgetVertex) :
    #(edgeCut (gadgetEnds q k) S) =
      (if GadgetVertex.t ∈ S ↔ GadgetVertex.a ∉ S then k - q else 0) +
      (if GadgetVertex.t ∈ S ↔ GadgetVertex.x ∉ S then q - 1 else 0) +
      (if GadgetVertex.a ∈ S ↔ GadgetVertex.x ∉ S then 1 else 0) +
      (if GadgetVertex.a ∈ S ↔ GadgetVertex.r ∉ S then q - 1 else 0) +
      (if GadgetVertex.x ∈ S ↔ GadgetVertex.y ∉ S then k - q else 0) +
      (if GadgetVertex.y ∈ S ↔ GadgetVertex.z ∉ S then k - q else 0) +
      (if GadgetVertex.z ∈ S ↔ GadgetVertex.b ∉ S then k - q - 1 else 0) +
      (if GadgetVertex.b ∈ S ↔ GadgetVertex.r ∉ S then k - q else 0) := by
  change #(edgeCut (fun e : GadgetEdge q k ↦ gadgetKindEnds e.1) S) = _
  rw [card_edgeCut_sigma]
  rw [Fintype.sum_equiv gadgetEdgeKindEquiv _
    (fun i ↦ if (∃ u ∈ S, ∃ v ∈ Sᶜ, gadgetKindEnds (gadgetEdgeKindEquiv.symm i) = s(u, v))
      then gadgetMult q k (gadgetEdgeKindEquiv.symm i) else 0)
    (fun e ↦ by simp)]
  simp only [Fin.sum_univ_eight]
  simp only [gadgetEdgeKindEquiv, Equiv.coe_fn_symm_mk, gadgetKindEnds, gadgetMult,
    exists_crosses_mk_iff]

/-- The cut `A = {t, a}` of the base gadget (`main.tex:200`). -/
def gadgetA : Finset GadgetVertex := {.t, .a}

/-- The cut `X = A ∪ {x} = {t, a, x}` of the base gadget (`main.tex:201`). -/
def gadgetX : Finset GadgetVertex := {.t, .a, .x}

/-- The cut `Y = X ∪ {y} = {t, a, x, y}` of the base gadget (`main.tex:202`). -/
def gadgetY : Finset GadgetVertex := {.t, .a, .x, .y}

/-- The core `C = {x, y, z}` of the base gadget (`main.tex:205`). -/
def gadgetC : Finset GadgetVertex := {.x, .y, .z}

private theorem gadget_isNonTrivialCut_of_mem_notMem {S : Finset GadgetVertex}
    {u v : GadgetVertex} (hu : u ∈ S) (hv : v ∉ S) : IsNonTrivialCut S :=
  ⟨⟨u, hu⟩, fun huniv ↦ hv (huniv ▸ Finset.mem_univ v)⟩

/-- Exact cut degree `d({r}) = k - 1` (`main.tex:197`). -/
theorem card_edgeCut_gadget_r {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    #(edgeCut (gadgetEnds q k) {.r}) = k - 1 := by
  rw [card_edgeCut_gadgetEnds]; simp; omega

/-- Exact cut degree `d({t}) = k - 1` (`main.tex:197`). -/
theorem card_edgeCut_gadget_t {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    #(edgeCut (gadgetEnds q k) {.t}) = k - 1 := by
  rw [card_edgeCut_gadgetEnds]; simp; omega

/-- Exact cut degree `d(A) = 2q - 1` (`main.tex:200`). -/
theorem card_edgeCut_gadgetA {q k : ℕ} (hq : 1 ≤ q) :
    #(edgeCut (gadgetEnds q k) gadgetA) = 2 * q - 1 := by
  rw [card_edgeCut_gadgetEnds]; simp [gadgetA]; omega

/-- Exact cut degree `d(X) = k - 1` (`main.tex:201`). -/
theorem card_edgeCut_gadgetX {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    #(edgeCut (gadgetEnds q k) gadgetX) = k - 1 := by
  rw [card_edgeCut_gadgetEnds]; simp [gadgetX]; omega

/-- Exact cut degree `d(Y) = k - 1` (`main.tex:202`). -/
theorem card_edgeCut_gadgetY {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    #(edgeCut (gadgetEnds q k) gadgetY) = k - 1 := by
  rw [card_edgeCut_gadgetEnds]; simp [gadgetY]; omega

/-- Exact cut degree `d(C) = k - 1` (`main.tex:205`). -/
theorem card_edgeCut_gadgetC {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    #(edgeCut (gadgetEnds q k) gadgetC) = k - 1 := by
  rw [card_edgeCut_gadgetEnds]; simp [gadgetC]; omega

/-- Every nonempty proper subset of `C = {x, y, z}` has cut size `≥ k` (`main.tex:225–232`). -/
private theorem gadget_sub_C_ge {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k)
    {S : Finset GadgetVertex} (hS : S.Nonempty) (hsub : S ⊆ gadgetC) (hne : S ≠ gadgetC) :
    k ≤ #(edgeCut (gadgetEnds q k) S) := by
  have hr : GadgetVertex.r ∉ S := fun h ↦ by have := hsub h; simp [gadgetC] at this
  have hb : GadgetVertex.b ∉ S := fun h ↦ by have := hsub h; simp [gadgetC] at this
  have ht : GadgetVertex.t ∉ S := fun h ↦ by have := hsub h; simp [gadgetC] at this
  have ha : GadgetVertex.a ∉ S := fun h ↦ by have := hsub h; simp [gadgetC] at this
  have hall : ¬ (GadgetVertex.x ∈ S ∧ GadgetVertex.y ∈ S ∧ GadgetVertex.z ∈ S) := by
    rintro ⟨hx, hy, hz⟩
    apply hne
    ext v
    refine ⟨fun hv ↦ hsub hv, fun hv ↦ ?_⟩
    simp only [gadgetC, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hex : GadgetVertex.x ∈ S ∨ GadgetVertex.y ∈ S ∨ GadgetVertex.z ∈ S := by
    rcases hS with ⟨v, hv⟩
    have hvC := hsub hv
    simp only [gadgetC, mem_insert, mem_singleton] at hvC
    rcases hvC with rfl | rfl | rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  rw [card_edgeCut_gadgetEnds]
  by_cases hx : GadgetVertex.x ∈ S <;> by_cases hy : GadgetVertex.y ∈ S <;>
    by_cases hz : GadgetVertex.z ∈ S <;> simp_all <;> omega

/-- First part of Lemma 1: `𝒞 = {{r}, {t}, C}`. -/
theorem gadget_cores_eq {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    cores (smallCuts (gadgetEnds q k) k) = {{.r}, {.t}, gadgetC} := by
  have hr_small : ({.r} : Finset GadgetVertex) ∈ smallCuts (gadgetEnds q k) k := by
    rw [mem_smallCuts, card_edgeCut_gadget_r hq hk]
    exact ⟨gadget_isNonTrivialCut_of_mem_notMem (u := .r) (by simp) (v := .t) (by simp), by omega⟩
  have ht_small : ({.t} : Finset GadgetVertex) ∈ smallCuts (gadgetEnds q k) k := by
    rw [mem_smallCuts, card_edgeCut_gadget_t hq hk]
    exact ⟨gadget_isNonTrivialCut_of_mem_notMem (u := .t) (by simp) (v := .r) (by simp), by omega⟩
  have hC_small : gadgetC ∈ smallCuts (gadgetEnds q k) k := by
    rw [mem_smallCuts, card_edgeCut_gadgetC hq hk]
    exact ⟨gadget_isNonTrivialCut_of_mem_notMem (u := .x) (by simp [gadgetC])
      (v := .r) (by simp [gadgetC]), by omega⟩
  have hr_core : ({.r} : Finset GadgetVertex) ∈ cores (smallCuts (gadgetEnds q k) k) := by
    rw [mem_cores, isCore_iff]
    refine ⟨hr_small, fun T hT hsub ↦ ?_⟩
    rcases (mem_smallCuts.mp hT).1.1 with ⟨v, hv⟩
    have hvr : v = .r := by simpa using hsub hv
    exact Subset.antisymm hsub (by simp [← hvr, hv])
  have ht_core : ({.t} : Finset GadgetVertex) ∈ cores (smallCuts (gadgetEnds q k) k) := by
    rw [mem_cores, isCore_iff]
    refine ⟨ht_small, fun T hT hsub ↦ ?_⟩
    rcases (mem_smallCuts.mp hT).1.1 with ⟨v, hv⟩
    have hvt : v = .t := by simpa using hsub hv
    exact Subset.antisymm hsub (by simp [← hvt, hv])
  have hC_core : gadgetC ∈ cores (smallCuts (gadgetEnds q k) k) := by
    rw [mem_cores, isCore_iff]
    refine ⟨hC_small, fun T hT hsub ↦ ?_⟩
    by_contra hne
    have hge := gadget_sub_C_ge hq hk (mem_smallCuts.mp hT).1.1 hsub hne
    have hlt := (mem_smallCuts.mp hT).2
    omega
  ext S
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hS
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne_r, hne_t, hne_C⟩
    have hdisj_r := disjoint_of_mem_cores_smallCuts hS hr_core hne_r
    have hdisj_t := disjoint_of_mem_cores_smallCuts hS ht_core hne_t
    have hdisj_C := disjoint_of_mem_cores_smallCuts hS hC_core hne_C
    have hr : GadgetVertex.r ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj_r h (by simp)
    have ht : GadgetVertex.t ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj_t h (by simp)
    have hx : GadgetVertex.x ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj_C h (by simp [gadgetC])
    have hy : GadgetVertex.y ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj_C h (by simp [gadgetC])
    have hz : GadgetVertex.z ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj_C h (by simp [gadgetC])
    have hS_small : S ∈ smallCuts (gadgetEnds q k) k := (isCore_iff.mp (mem_cores.mp hS)).1
    have hne : S.Nonempty := (mem_smallCuts.mp hS_small).1.1
    have hlt : #(edgeCut (gadgetEnds q k) S) < k := (mem_smallCuts.mp hS_small).2
    have hab : GadgetVertex.a ∈ S ∨ GadgetVertex.b ∈ S := by
      rcases hne with ⟨v, hv⟩
      cases v <;> simp_all
    rw [card_edgeCut_gadgetEnds] at hlt
    by_cases ha : GadgetVertex.a ∈ S <;> by_cases hb : GadgetVertex.b ∈ S <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl) <;> assumption

/-- Second part of Lemma 1: `ℱ^r \ ℱ^r_C = {{t}, A, X, Y}`. -/
theorem gadget_smallCutsNoR_sdiff_eq {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    cutsWithout (smallCuts (gadgetEnds q k) k) .r \
      cutsContainingWithout (smallCuts (gadgetEnds q k) k) gadgetC .r =
      {{.t}, gadgetA, gadgetX, gadgetY} := by
  ext S
  simp only [mem_sdiff, mem_cutsWithout, mem_cutsContainingWithout, mem_smallCuts,
    mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨⟨hS_nt, hS_lt⟩, hr⟩, hnotC⟩
    have hS_mem : S ∈ smallCuts (gadgetEnds q k) k := mem_smallCuts.mpr ⟨hS_nt, hS_lt⟩
    have hnotCsub : ¬ gadgetC ⊆ S := fun hsub ↦ hnotC ⟨⟨hS_nt, hS_lt⟩, hr, hsub⟩
    -- Since `S` contains a core distinct from `{r}` and `C`, we must have `t ∈ S`.
    obtain ⟨K, hKcore, hKS⟩ := exists_core_subset hS_mem
    rw [gadget_cores_eq hq hk] at hKcore
    simp only [mem_insert, mem_singleton] at hKcore
    have ht : GadgetVertex.t ∈ S := by
      rcases hKcore with rfl | rfl | rfl
      · exact absurd (hKS (by simp)) hr
      · exact hKS (by simp)
      · exact absurd hKS hnotCsub
    have hnot_xyz : ¬ (GadgetVertex.x ∈ S ∧ GadgetVertex.y ∈ S ∧ GadgetVertex.z ∈ S) := by
      rintro ⟨hx, hy, hz⟩
      apply hnotCsub
      intro v hv
      simp only [gadgetC, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    rw [card_edgeCut_gadgetEnds] at hS_lt
    by_cases ha : GadgetVertex.a ∈ S
    · by_cases hb : GadgetVertex.b ∈ S
      · by_cases hx : GadgetVertex.x ∈ S <;> by_cases hy : GadgetVertex.y ∈ S <;>
          by_cases hz : GadgetVertex.z ∈ S
        · exact absurd ⟨hx, hy, hz⟩ hnot_xyz
        · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
        · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
        · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
        · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
        · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
        · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
        · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · by_cases hz : GadgetVertex.z ∈ S
        · by_cases hx : GadgetVertex.x ∈ S <;> by_cases hy : GadgetVertex.y ∈ S
          · exact absurd ⟨hx, hy, hz⟩ hnot_xyz
          · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
          · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
          · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
        · by_cases hx : GadgetVertex.x ∈ S <;> by_cases hy : GadgetVertex.y ∈ S
          · right; right; right
            ext v; cases v <;> simp [gadgetY, hr, ht, ha, hb, hz, hy, hx]
          · right; right; left
            ext v; cases v <;> simp [gadgetX, hr, ht, ha, hb, hz, hy, hx]
          · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
          · right; left
            ext v; cases v <;> simp [gadgetA, hr, ht, ha, hb, hz, hy, hx]
    · by_cases hb : GadgetVertex.b ∈ S <;> by_cases hz : GadgetVertex.z ∈ S <;>
        by_cases hx : GadgetVertex.x ∈ S <;> by_cases hy : GadgetVertex.y ∈ S
      · exact absurd ⟨hx, hy, hz⟩ hnot_xyz
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · exact absurd ⟨hx, hy, hz⟩ hnot_xyz
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · simp [hr, ht, ha, hb, hx, hy, hz] at hS_lt; omega
      · left
        ext v; cases v <;> simp [hr, ht, ha, hb, hz, hy, hx]
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨⟨⟨gadget_isNonTrivialCut_of_mem_notMem (u := .t) (by simp) (v := .r) (by simp), ?_⟩,
        by simp⟩, ?_⟩
      · rw [card_edgeCut_gadget_t hq hk]; omega
      · rintro ⟨_, _, hsub⟩
        have : GadgetVertex.z ∈ ({.t} : Finset GadgetVertex) := hsub (by simp [gadgetC])
        simp at this
    · refine ⟨⟨⟨gadget_isNonTrivialCut_of_mem_notMem (u := .t) (by simp [gadgetA])
          (v := .r) (by simp [gadgetA]), ?_⟩, by simp [gadgetA]⟩, ?_⟩
      · rw [card_edgeCut_gadgetA hq]; omega
      · rintro ⟨_, _, hsub⟩
        have : GadgetVertex.z ∈ gadgetA := hsub (by simp [gadgetC])
        simp [gadgetA] at this
    · refine ⟨⟨⟨gadget_isNonTrivialCut_of_mem_notMem (u := .t) (by simp [gadgetX])
          (v := .r) (by simp [gadgetX]), ?_⟩, by simp [gadgetX]⟩, ?_⟩
      · rw [card_edgeCut_gadgetX hq hk]; omega
      · rintro ⟨_, _, hsub⟩
        have : GadgetVertex.z ∈ gadgetX := hsub (by simp [gadgetC])
        simp [gadgetX] at this
    · refine ⟨⟨⟨gadget_isNonTrivialCut_of_mem_notMem (u := .t) (by simp [gadgetY])
          (v := .r) (by simp [gadgetY]), ?_⟩, by simp [gadgetY]⟩, ?_⟩
      · rw [card_edgeCut_gadgetY hq hk]; omega
      · rintro ⟨_, _, hsub⟩
        have : GadgetVertex.z ∈ gadgetY := hsub (by simp [gadgetC])
        simp [gadgetY] at this

/-- **Lemma 1** (`\label{l:cores}`, `main.tex:218–220`):
The family of `ℱ`-cores of the base gadget is `𝒞 = {{r}, {t}, C}` and
`ℱ^r \ ℱ^r_C = {{t}, A, X, Y}`. -/
theorem lemma_cores {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    cores (smallCuts (gadgetEnds q k) k) = {{.r}, {.t}, gadgetC} ∧
      cutsWithout (smallCuts (gadgetEnds q k) k) .r \
        cutsContainingWithout (smallCuts (gadgetEnds q k) k) gadgetC .r =
        {{.t}, gadgetA, gadgetX, gadgetY} :=
  ⟨gadget_cores_eq hq hk, gadget_smallCutsNoR_sdiff_eq hq hk⟩

/-- The 5 links `L = L_red ∪ L_blue` of the base gadget (`main.tex:170–171`). -/
inductive GadgetLink where
  | tx
  | ay
  | yr
  | tb
  | rz
  deriving DecidableEq, Repr

/-- Explicit equivalence `GadgetLink ≃ Fin 5`. -/
def gadgetLinkEquiv : GadgetLink ≃ Fin 5 where
  toFun
    | .tx => 0
    | .ay => 1
    | .yr => 2
    | .tb => 3
    | .rz => 4
  invFun
    | ⟨0, _⟩ => .tx
    | ⟨1, _⟩ => .ay
    | ⟨2, _⟩ => .yr
    | ⟨3, _⟩ => .tb
    | ⟨4, _⟩ => .rz
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeGadgetLink : Fintype GadgetLink :=
  Fintype.ofEquiv (Fin 5) gadgetLinkEquiv.symm

/-- Endpoints of each link in the base gadget (`main.tex:170–171`). -/
def gadgetLinkEnds : GadgetLink → Sym2 GadgetVertex
  | .tx => s(.t, .x)
  | .ay => s(.a, .y)
  | .yr => s(.y, .r)
  | .tb => s(.t, .b)
  | .rz => s(.r, .z)

/-- Costs of the links in the base gadget (`main.tex:173–174`):
`c(ay) = c(tb) = 1` and `c(tx) = c(yr) = c(rz) = 2`. -/
def gadgetLinkCost : GadgetLink → ℝ
  | .tx => 2
  | .ay => 1
  | .yr => 2
  | .tb => 1
  | .rz => 2

/-- The red link set `L_red = {tx, ay, yr}` (`main.tex:170`). -/
def gadgetRedLinks : Finset GadgetLink := {.tx, .ay, .yr}

/-- The blue link set `L_blue = {tb, rz}` (`main.tex:171`). -/
def gadgetBlueLinks : Finset GadgetLink := {.tb, .rz}

/-- Cost of `L_red` in the base gadget is `5` (`main.tex:296`). -/
theorem linkCost_gadgetRedLinks : linkCost gadgetLinkCost gadgetRedLinks = 5 := by
  rw [gadgetRedLinks, linkCost_insert (by simp), linkCost_insert (by simp), linkCost_singleton]
  norm_num [gadgetLinkCost]

/-- Cost of `L_blue` in the base gadget is `3` (`main.tex:298`). -/
theorem linkCost_gadgetBlueLinks : linkCost gadgetLinkCost gadgetBlueLinks = 3 := by
  rw [gadgetBlueLinks, linkCost_insert (by simp), linkCost_singleton]
  norm_num [gadgetLinkCost]

/-- `L_red = {tx, ay, yr}` is an inclusion-minimal feasible cover of the base gadget's small
cuts. -/
theorem gadget_red_isMinimalCover {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    IsMinimalCover gadgetLinkEnds (smallCuts (gadgetEnds q k) k) gadgetRedLinks := by
  have hcov : CoversFamily gadgetLinkEnds (smallCuts (gadgetEnds q k) k) gadgetRedLinks := by
    rw [coversFamily_iff_cutsWithout (compl_mem_smallCuts_iff (gadgetEnds q k) k) .r,
      coversFamily_iff]
    intro S hS
    rw [coversCut_iff]
    by_cases hC : gadgetC ⊆ S
    · refine ⟨.yr, by simp [gadgetRedLinks], mem_edgeCut.mpr ?_⟩
      exact ⟨.y, hC (by simp [gadgetC]), .r, mem_compl.mpr (mem_cutsWithout.mp hS).2, rfl⟩
    · have hmem : S ∈ cutsWithout (smallCuts (gadgetEnds q k) k) .r \
          cutsContainingWithout (smallCuts (gadgetEnds q k) k) gadgetC .r := by
        rw [mem_sdiff, mem_cutsContainingWithout]
        exact ⟨hS, fun ⟨_, _, h⟩ ↦ hC h⟩
      rw [gadget_smallCutsNoR_sdiff_eq hq hk] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨.tx, by simp [gadgetRedLinks], mem_edgeCut.mpr ⟨.t, by simp, .x, by simp, rfl⟩⟩
      · exact ⟨.tx, by simp [gadgetRedLinks],
          mem_edgeCut.mpr ⟨.t, by simp [gadgetA], .x, by simp [gadgetA], rfl⟩⟩
      · exact ⟨.ay, by simp [gadgetRedLinks],
          mem_edgeCut.mpr ⟨.a, by simp [gadgetX], .y, by simp [gadgetX], rfl⟩⟩
      · exact ⟨.yr, by simp [gadgetRedLinks],
          mem_edgeCut.mpr ⟨.y, by simp [gadgetY], .r, by simp [gadgetY], rfl⟩⟩
  rw [isMinimalCover_iff]
  refine ⟨hcov, fun e he hcov' ↦ ?_⟩
  rw [coversFamily_iff] at hcov'
  simp only [gadgetRedLinks, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · have ht_mem : ({.t} : Finset GadgetVertex) ∈ smallCuts (gadgetEnds q k) k := by
      rw [mem_smallCuts, card_edgeCut_gadget_t hq hk]
      exact ⟨gadget_isNonTrivialCut_of_mem_notMem (u := .t) (by simp) (v := .r) (by simp), by omega⟩
    rcases coversCut_iff.mp (hcov' {.t} ht_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase] at hl
    simp only [gadgetRedLinks, mem_insert, mem_singleton] at hl
    rcases hl with ⟨hne, rfl | rfl | rfl⟩
    · exact hne rfl
    · rw [mem_edgeCut, gadgetLinkEnds, exists_crosses_mk_iff] at hcut; simp at hcut
    · rw [mem_edgeCut, gadgetLinkEnds, exists_crosses_mk_iff] at hcut; simp at hcut
  · have hX_mem : gadgetX ∈ smallCuts (gadgetEnds q k) k := by
      rw [mem_smallCuts, card_edgeCut_gadgetX hq hk]
      exact ⟨gadget_isNonTrivialCut_of_mem_notMem (u := .t) (by simp [gadgetX])
        (v := .r) (by simp [gadgetX]), by omega⟩
    rcases coversCut_iff.mp (hcov' gadgetX hX_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase] at hl
    simp only [gadgetRedLinks, mem_insert, mem_singleton] at hl
    rcases hl with ⟨hne, rfl | rfl | rfl⟩
    · rw [mem_edgeCut, gadgetLinkEnds, exists_crosses_mk_iff] at hcut; simp [gadgetX] at hcut
    · exact hne rfl
    · rw [mem_edgeCut, gadgetLinkEnds, exists_crosses_mk_iff] at hcut; simp [gadgetX] at hcut
  · have hY_mem : gadgetY ∈ smallCuts (gadgetEnds q k) k := by
      rw [mem_smallCuts, card_edgeCut_gadgetY hq hk]
      exact ⟨gadget_isNonTrivialCut_of_mem_notMem (u := .t) (by simp [gadgetY])
        (v := .r) (by simp [gadgetY]), by omega⟩
    rcases coversCut_iff.mp (hcov' gadgetY hY_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase] at hl
    simp only [gadgetRedLinks, mem_insert, mem_singleton] at hl
    rcases hl with ⟨hne, rfl | rfl | rfl⟩
    · rw [mem_edgeCut, gadgetLinkEnds, exists_crosses_mk_iff] at hcut; simp [gadgetY] at hcut
    · rw [mem_edgeCut, gadgetLinkEnds, exists_crosses_mk_iff] at hcut; simp [gadgetY] at hcut
    · exact hne rfl

/-- `L_blue = {tb, rz}` is an inclusion-minimal feasible cover of the base gadget's small cuts. -/
theorem gadget_blue_isMinimalCover {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    IsMinimalCover gadgetLinkEnds (smallCuts (gadgetEnds q k) k) gadgetBlueLinks := by
  have hcov : CoversFamily gadgetLinkEnds (smallCuts (gadgetEnds q k) k) gadgetBlueLinks := by
    rw [coversFamily_iff_cutsWithout (compl_mem_smallCuts_iff (gadgetEnds q k) k) .r,
      coversFamily_iff]
    intro S hS
    rw [coversCut_iff]
    by_cases hC : gadgetC ⊆ S
    · refine ⟨.rz, by simp [gadgetBlueLinks], mem_edgeCut.mpr ?_⟩
      exact ⟨.z, hC (by simp [gadgetC]), .r, mem_compl.mpr (mem_cutsWithout.mp hS).2,
        by simp [gadgetLinkEnds, Sym2.eq_swap]⟩
    · have hmem : S ∈ cutsWithout (smallCuts (gadgetEnds q k) k) .r \
          cutsContainingWithout (smallCuts (gadgetEnds q k) k) gadgetC .r := by
        rw [mem_sdiff, mem_cutsContainingWithout]
        exact ⟨hS, fun ⟨_, _, h⟩ ↦ hC h⟩
      rw [gadget_smallCutsNoR_sdiff_eq hq hk] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨.tb, by simp [gadgetBlueLinks], mem_edgeCut.mpr ⟨.t, by simp, .b, by simp, rfl⟩⟩
      · exact ⟨.tb, by simp [gadgetBlueLinks],
          mem_edgeCut.mpr ⟨.t, by simp [gadgetA], .b, by simp [gadgetA], rfl⟩⟩
      · exact ⟨.tb, by simp [gadgetBlueLinks],
          mem_edgeCut.mpr ⟨.t, by simp [gadgetX], .b, by simp [gadgetX], rfl⟩⟩
      · exact ⟨.tb, by simp [gadgetBlueLinks],
          mem_edgeCut.mpr ⟨.t, by simp [gadgetY], .b, by simp [gadgetY], rfl⟩⟩
  rw [isMinimalCover_iff]
  refine ⟨hcov, fun e he hcov' ↦ ?_⟩
  rw [coversFamily_iff] at hcov'
  simp only [gadgetBlueLinks, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · have ht_mem : ({.t} : Finset GadgetVertex) ∈ smallCuts (gadgetEnds q k) k := by
      rw [mem_smallCuts, card_edgeCut_gadget_t hq hk]
      exact ⟨gadget_isNonTrivialCut_of_mem_notMem (u := .t) (by simp) (v := .r) (by simp), by omega⟩
    rcases coversCut_iff.mp (hcov' {.t} ht_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase] at hl
    simp only [gadgetBlueLinks, mem_insert, mem_singleton] at hl
    rcases hl with ⟨hne, rfl | rfl⟩
    · exact hne rfl
    · rw [mem_edgeCut, gadgetLinkEnds, exists_crosses_mk_iff] at hcut; simp at hcut
  · have hr_mem : ({.r} : Finset GadgetVertex)ᶜ ∈ smallCuts (gadgetEnds q k) k := by
      rw [compl_mem_smallCuts_iff, mem_smallCuts, card_edgeCut_gadget_r hq hk]
      exact ⟨gadget_isNonTrivialCut_of_mem_notMem (u := .r) (by simp) (v := .t) (by simp), by omega⟩
    rcases coversCut_iff.mp (hcov' ({.r} : Finset GadgetVertex)ᶜ hr_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase] at hl
    simp only [gadgetBlueLinks, mem_insert, mem_singleton] at hl
    rcases hl with ⟨hne, rfl | rfl⟩
    · rw [mem_edgeCut, gadgetLinkEnds, exists_crosses_mk_iff] at hcut; simp at hcut
    · exact hne rfl

/-- **Lemma 2** (`\label{l:feasible}`, `main.tex:262–267`):
Each one of the link sets `L_red = {tx, ay, yr}` and `L_blue = {tb, rz}` is an inclusion-minimal
feasible solution for the base gadget instance. -/
theorem lemma_feasible {q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q + 1 ≤ k) :
    IsMinimalCover gadgetLinkEnds (smallCuts (gadgetEnds q k) k) gadgetRedLinks ∧
      IsMinimalCover gadgetLinkEnds (smallCuts (gadgetEnds q k) k) gadgetBlueLinks :=
  ⟨gadget_red_isMinimalCover hq hk, gadget_blue_isMinimalCover hq hk⟩

end Papers.arxiv_2512_08350
