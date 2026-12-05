module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Dvarishkis, Josephine Reynes, Lucas
   J. Rusnak, "Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer
   matrices", arXiv:2506.12271, https://arxiv.org/abs/2506.12271. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12271.Examples
public import Papers.arxiv_2506_12271.Equivalence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# `(v₂, v₂)`-Reduced Contributors, Spanning Trees, and Tail-Equivalence Classes of $G_1$

This module formalizes the $G_1$ contributor enumerations, spanning-tree duality examples, and
tail-equivalence class examples from `arXiv:2506.12271` (`OHMonic.tex`) under standard Lean
axioms:

1. **`(v₂, v₂)`-reduced contributors (`Fig3v2v2.pdf`, `Fig10ExtendedmonomialPairsA.pdf`)**:
   exact enumeration of all `12` edge-monic `(v₂, v₂)`-reduced contributors of $G_1$ (`8`
   spanning-tree backstep contributors with `csgn = -1`, `2` triangle-backstep contributors with
   `csgn = -1`, and `2` canceling triangle 3-cycles with `csgn = 1`), yielding total cofactor
   sum `-8` (`g1_v2_reduced_csgn_sum`).
2. **Spanning-tree duals, arborescences, and `extExtMonomial` flow (`fig:flowofcont`)**:
   dual edge complements matching all eight `-4 x_{e_i e_i} x_{e_j e_j}` terms in `eq:4`
   (`g1V2Tree_properties`), `{1}`-rooted spanning arborescences (`g1V2TreeArborescence`), and
   the leftmost flow diagram (`g1_flow_diagram_example`).
3. **Tail-equivalence classes of $G_1$ (`Fig4TECEx1.pdf`, `fig:tec2`)**:
   explicit unreduced and $v_2$-backstep-filtered cardinalities `(2, 1)`, `(2, 1)`, and `(4, 2)`
   for the three ovals in Figure `fig:tec2` (`g1Fig4Rep_properties`).

## Main declarations

- `g1V2Spec`, `g1_v2_reduced_csgn_sum`, `g1V2Tree`, `g1V2Tree_properties`,
  `g1V2TreeArborescence`, `g1_flow_diagram_example`.
- `g1Fig4Rep`, `g1Fig4Rep_properties`.

## Source correspondence

Corresponds to `OHMonic.tex` (`arXiv:2506.12271`):
- Section 1.2 (`OHMonic.tex` lines 244–253): `fig:v2v2l` (`Fig3v2v2.pdf`).
- Section 2.1 (`OHMonic.tex` lines 289–302): `fig:tec2` (`Fig4TECEx1.pdf`).
- Sections 3.1–3.3 (`OHMonic.tex` lines 505–513, 595–624): `fig:duals1`
  (`Fig10ExtendedmonomialPairsA.pdf`), `fig:flowofcont`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_12271

open scoped Finset

/-! ### `(v₂, v₂)`-Reduced Contributors of $G_1$ and Dual Pairs (`fig:v2v2l`, `fig:duals1`) -/

/-- Diagonal minor specification removing `v₂` (`1 : Fin 4`) from `g1Graph`. -/
@[expose] def g1V2Spec : MinorSpec (Fin 4) := MinorSpec.diag {1}

private theorem g1V2_notMem_0 : (0 : Fin 4) ∉ g1V2Spec.rowSet := by simp [g1V2Spec]
private theorem g1V2_notMem_2 : (2 : Fin 4) ∉ g1V2Spec.rowSet := by simp [g1V2Spec]
private theorem g1V2_notMem_3 : (3 : Fin 4) ∉ g1V2Spec.rowSet := by simp [g1V2Spec]

private theorem g1V2_cases_active (v : {v : Fin 4 // v ∉ g1V2Spec.rowSet}) :
    v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 3 := by
  rcases v with ⟨x, hx⟩
  simp only [g1V2Spec, MinorSpec.diag_rowSet, Finset.mem_singleton] at hx
  fin_cases x <;> simp_all

private def mkG1V2Reduced (m0 m2 m3 : g1Graph.P1Map)
    (ht0 : m0.tailVertex = 0) (ht2 : m2.tailVertex = 2) (ht3 : m3.tailVertex = 3)
    (hh0 : m0.headVertex ≠ 1) (hh2 : m2.headVertex ≠ 1) (hh3 : m3.headVertex ≠ 1)
    (hd02 : m0.headVertex ≠ m2.headVertex) (hd03 : m0.headVertex ≠ m3.headVertex)
    (hd23 : m2.headVertex ≠ m3.headVertex) : ReducedContributor g1Graph g1V2Spec where
  step v := match v.1.1 with | 0 => m0 | 2 => m2 | _ => m3
  tail_port v := by
    rcases v with ⟨⟨x, hlt⟩, hx⟩
    simp only [g1V2Spec, MinorSpec.diag_rowSet, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_one] at hx
    match x with
    | 0 => exact ht0
    | 1 => exact absurd rfl hx
    | 2 => exact ht2
    | 3 => exact ht3
    | n + 4 => omega
  head_notMem v := by
    rcases v with ⟨⟨x, hlt⟩, hx⟩
    simp only [g1V2Spec, MinorSpec.diag_rowSet, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_one] at hx
    simp only [g1V2Spec, MinorSpec.diag_colSet, Finset.mem_singleton]
    match x with
    | 0 => exact hh0
    | 1 => exact absurd rfl hx
    | 2 => exact hh2
    | 3 => exact hh3
    | n + 4 => omega
  bijective_head := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ ?_, rfl⟩
    have hv := congrArg Subtype.val h
    rcases a with ⟨⟨xa, ha_lt⟩, ha⟩; rcases b with ⟨⟨xb, hb_lt⟩, hb⟩
    simp only [g1V2Spec, MinorSpec.diag_rowSet, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_one] at ha hb
    match xa, xb with
    | 1, _ => exact absurd rfl ha
    | _, 1 => exact absurd rfl hb
    | n + 4, _ => omega
    | _, n + 4 => omega
    | 0, 0 | 2, 2 | 3, 3 => rfl
    | 0, 2 => exact absurd hv hd02
    | 0, 3 => exact absurd hv hd03
    | 2, 0 => exact absurd hv.symm hd02
    | 2, 3 => exact absurd hv hd23
    | 3, 0 => exact absurd hv.symm hd03
    | 3, 2 => exact absurd hv.symm hd23

private theorem mkG1V2Reduced_isEdgeMonic (m0 m2 m3 : g1Graph.P1Map)
    (ht0 : m0.tailVertex = 0) (ht2 : m2.tailVertex = 2) (ht3 : m3.tailVertex = 3)
    (hh0 : m0.headVertex ≠ 1) (hh2 : m2.headVertex ≠ 1) (hh3 : m3.headVertex ≠ 1)
    (hd02 : m0.headVertex ≠ m2.headVertex) (hd03 : m0.headVertex ≠ m3.headVertex)
    (hd23 : m2.headVertex ≠ m3.headVertex)
    (he02 : m0.edge ≠ m2.edge) (he03 : m0.edge ≠ m3.edge) (he23 : m2.edge ≠ m3.edge) :
    (mkG1V2Reduced m0 m2 m3 ht0 ht2 ht3 hh0 hh2 hh3 hd02 hd03 hd23).IsEdgeMonic := by
  rw [ReducedContributor.isEdgeMonic_iff]
  intro a b h
  rcases a with ⟨⟨xa, ha_lt⟩, ha⟩; rcases b with ⟨⟨xb, hb_lt⟩, hb⟩
  simp only [g1V2Spec, MinorSpec.diag_rowSet, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_one] at ha hb
  dsimp only [mkG1V2Reduced] at h
  match xa, xb with
  | 1, _ => exact absurd rfl ha
  | _, 1 => exact absurd rfl hb
  | n + 4, _ => omega
  | _, n + 4 => omega
  | 0, 0 | 2, 2 | 3, 3 => rfl
  | 0, 2 => exact absurd h he02
  | 0, 3 => exact absurd h he03
  | 2, 0 => exact absurd h.symm he02
  | 2, 3 => exact absurd h he23
  | 3, 0 => exact absurd h.symm he03
  | 3, 2 => exact absurd h.symm he23

/-- Explicit list of the `12` edge-monic `(v₂, v₂)`-reduced contributors of `g1Graph`. -/
def g1V2EdgeMonicList (k : Fin 12) :
    {c : ReducedContributor g1Graph g1V2Spec // c.IsEdgeMonic} :=
  let mk (m0 m2 m3 : g1Graph.P1Map)
      (ht0 : m0.tailVertex = 0) (ht2 : m2.tailVertex = 2) (ht3 : m3.tailVertex = 3)
      (hh0 : m0.headVertex ≠ 1) (hh2 : m2.headVertex ≠ 1) (hh3 : m3.headVertex ≠ 1)
      (hd02 : m0.headVertex ≠ m2.headVertex) (hd03 : m0.headVertex ≠ m3.headVertex)
      (hd23 : m2.headVertex ≠ m3.headVertex)
      (he02 : m0.edge ≠ m2.edge) (he03 : m0.edge ≠ m3.edge) (he23 : m2.edge ≠ m3.edge) :
      {c : ReducedContributor g1Graph g1V2Spec // c.IsEdgeMonic} :=
    ⟨mkG1V2Reduced m0 m2 m3 ht0 ht2 ht3 hh0 hh2 hh3 hd02 hd03 hd23,
      mkG1V2Reduced_isEdgeMonic m0 m2 m3 ht0 ht2 ht3 hh0 hh2 hh3 hd02 hd03 hd23 he02 he03 he23⟩
  match k with
  | 0 => mk ⟨6, 6, rfl⟩ ⟨3, 3, rfl⟩ ⟨4, 4, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 1 => mk ⟨0, 0, rfl⟩ ⟨3, 3, rfl⟩ ⟨4, 4, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 2 => mk ⟨8, 8, rfl⟩ ⟨3, 3, rfl⟩ ⟨4, 4, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 3 => mk ⟨0, 0, rfl⟩ ⟨9, 9, rfl⟩ ⟨4, 4, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 4 => mk ⟨0, 0, rfl⟩ ⟨3, 3, rfl⟩ ⟨7, 7, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 5 => mk ⟨8, 8, rfl⟩ ⟨3, 3, rfl⟩ ⟨7, 7, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 6 => mk ⟨0, 0, rfl⟩ ⟨5, 5, rfl⟩ ⟨7, 7, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 7 => mk ⟨0, 0, rfl⟩ ⟨9, 9, rfl⟩ ⟨7, 7, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 8 => mk ⟨8, 8, rfl⟩ ⟨5, 5, rfl⟩ ⟨7, 7, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 9 => mk ⟨6, 6, rfl⟩ ⟨9, 9, rfl⟩ ⟨4, 4, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 10 => mk ⟨8, 9, rfl⟩ ⟨5, 4, rfl⟩ ⟨7, 6, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | 11 => mk ⟨6, 7, rfl⟩ ⟨9, 8, rfl⟩ ⟨4, 5, rfl⟩
      rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

private theorem g1_p1_elim {m : g1Graph.P1Map} {v : Fin 4}
    (ht : m.tailVertex = v) (hh : m.headVertex ≠ 1) (P : Fin 10 → Fin 10 → Prop)
    (hP : ∀ t h : Fin 10, g1Graph.attach t = g1Graph.attach h →
      g1Graph.port t = v → g1Graph.port h ≠ 1 → P t h) :
    P m.tailInc m.headInc := by
  rw [SignedIncidenceHypergraph.P1Map.tailVertex_def] at ht
  rw [SignedIncidenceHypergraph.P1Map.headVertex_def] at hh
  exact hP m.tailInc m.headInc m.attach_eq ht hh

private theorem g1_p1_at_0 {m : g1Graph.P1Map} (ht : m.tailVertex = 0) (hh : m.headVertex ≠ 1) :
    (m.tailInc = 0 ∧ m.headInc = 0) ∨ (m.tailInc = 6 ∧ m.headInc = 6) ∨
      (m.tailInc = 6 ∧ m.headInc = 7) ∨ (m.tailInc = 8 ∧ m.headInc = 8) ∨
      (m.tailInc = 8 ∧ m.headInc = 9) :=
  g1_p1_elim ht hh (fun t h ↦ (t = 0 ∧ h = 0) ∨ (t = 6 ∧ h = 6) ∨
    (t = 6 ∧ h = 7) ∨ (t = 8 ∧ h = 8) ∨ (t = 8 ∧ h = 9)) (by decide)

private theorem g1_p1_at_2 {m : g1Graph.P1Map} (ht : m.tailVertex = 2) (hh : m.headVertex ≠ 1) :
    (m.tailInc = 3 ∧ m.headInc = 3) ∨ (m.tailInc = 5 ∧ m.headInc = 5) ∨
      (m.tailInc = 5 ∧ m.headInc = 4) ∨ (m.tailInc = 9 ∧ m.headInc = 9) ∨
      (m.tailInc = 9 ∧ m.headInc = 8) :=
  g1_p1_elim ht hh (fun t h ↦ (t = 3 ∧ h = 3) ∨ (t = 5 ∧ h = 5) ∨
    (t = 5 ∧ h = 4) ∨ (t = 9 ∧ h = 9) ∨ (t = 9 ∧ h = 8)) (by decide)

private theorem g1_p1_at_3 {m : g1Graph.P1Map} (ht : m.tailVertex = 3) (hh : m.headVertex ≠ 1) :
    (m.tailInc = 4 ∧ m.headInc = 4) ∨ (m.tailInc = 4 ∧ m.headInc = 5) ∨
      (m.tailInc = 7 ∧ m.headInc = 7) ∨ (m.tailInc = 7 ∧ m.headInc = 6) :=
  g1_p1_elim ht hh (fun t h ↦ (t = 4 ∧ h = 4) ∨ (t = 4 ∧ h = 5) ∨
    (t = 7 ∧ h = 7) ∨ (t = 7 ∧ h = 6)) (by decide)

private def g1V2Classify (c : {c : ReducedContributor g1Graph g1V2Spec // c.IsEdgeMonic}) :
    Fin 12 :=
  let v0 : {v : Fin 4 // v ∉ g1V2Spec.rowSet} := ⟨0, g1V2_notMem_0⟩
  let v2 : {v : Fin 4 // v ∉ g1V2Spec.rowSet} := ⟨2, g1V2_notMem_2⟩
  let v3 : {v : Fin 4 // v ∉ g1V2Spec.rowSet} := ⟨3, g1V2_notMem_3⟩
  let t0 := (c.1.step v0).tailInc
  let h0 := (c.1.step v0).headInc
  let t2 := (c.1.step v2).tailInc
  let t3 := (c.1.step v3).tailInc
  if h0 = 7 then 11
  else if h0 = 9 then 10
  else if t0 = 6 then if t2 = 3 then 0 else 9
  else if t0 = 8 then if t2 = 3 then (if t3 = 4 then 2 else 5) else 8
  else if t2 = 3 then if t3 = 4 then 1 else 4
  else if t2 = 5 then 6
  else if t3 = 4 then 3 else 7

private theorem g1V2_inj_head {c : ReducedContributor g1Graph g1V2Spec}
    {u v : {v : Fin 4 // v ∉ g1V2Spec.rowSet}} (hne : u ≠ v) :
    (c.step u).headVertex ≠ (c.step v).headVertex := fun h ↦
  hne (c.headEquiv.injective (Subtype.ext h))

private theorem g1V2_ne_edge {c : {c : ReducedContributor g1Graph g1V2Spec // c.IsEdgeMonic}}
    {u v : {v : Fin 4 // v ∉ g1V2Spec.rowSet}} (hne : u ≠ v) :
    (c.1.step u).edge ≠ (c.1.step v).edge := fun h ↦ hne (c.2 h)

private theorem g1V2_step_ext {c₁ c₂ : ReducedContributor g1Graph g1V2Spec}
    (h0 : (c₁.step ⟨0, g1V2_notMem_0⟩).tailInc = (c₂.step ⟨0, g1V2_notMem_0⟩).tailInc ∧
      (c₁.step ⟨0, g1V2_notMem_0⟩).headInc = (c₂.step ⟨0, g1V2_notMem_0⟩).headInc)
    (h2 : (c₁.step ⟨2, g1V2_notMem_2⟩).tailInc = (c₂.step ⟨2, g1V2_notMem_2⟩).tailInc ∧
      (c₁.step ⟨2, g1V2_notMem_2⟩).headInc = (c₂.step ⟨2, g1V2_notMem_2⟩).headInc)
    (h3 : (c₁.step ⟨3, g1V2_notMem_3⟩).tailInc = (c₂.step ⟨3, g1V2_notMem_3⟩).tailInc ∧
      (c₁.step ⟨3, g1V2_notMem_3⟩).headInc = (c₂.step ⟨3, g1V2_notMem_3⟩).headInc) :
    c₁ = c₂ := by
  apply ReducedContributor.ext; funext v; apply SignedIncidenceHypergraph.P1Map.ext
  · rcases g1V2_cases_active v with hx | hx | hx
    · have : v = ⟨0, g1V2_notMem_0⟩ := Subtype.ext hx; subst this; exact h0.1
    · have : v = ⟨2, g1V2_notMem_2⟩ := Subtype.ext hx; subst this; exact h2.1
    · have : v = ⟨3, g1V2_notMem_3⟩ := Subtype.ext hx; subst this; exact h3.1
  · rcases g1V2_cases_active v with hx | hx | hx
    · have : v = ⟨0, g1V2_notMem_0⟩ := Subtype.ext hx; subst this; exact h0.2
    · have : v = ⟨2, g1V2_notMem_2⟩ := Subtype.ext hx; subst this; exact h2.2
    · have : v = ⟨3, g1V2_notMem_3⟩ := Subtype.ext hx; subst this; exact h3.2

private noncomputable def g1V2EdgeMonicEquiv :
    Fin 12 ≃ {c : ReducedContributor g1Graph g1V2Spec // c.IsEdgeMonic} where
  toFun := g1V2EdgeMonicList
  invFun := g1V2Classify
  left_inv k := by fin_cases k <;> rfl
  right_inv c := by
    let v0 : {v : Fin 4 // v ∉ g1V2Spec.rowSet} := ⟨0, g1V2_notMem_0⟩
    let v2 : {v : Fin 4 // v ∉ g1V2Spec.rowSet} := ⟨2, g1V2_notMem_2⟩
    let v3 : {v : Fin 4 // v ∉ g1V2Spec.rowSet} := ⟨3, g1V2_notMem_3⟩
    have hn02 : v0 ≠ v2 := by decide
    have hn03 : v0 ≠ v3 := by decide
    have hn23 : v2 ≠ v3 := by decide
    have ha0 := g1_p1_at_0 (c.1.tail_port v0) (by simpa [g1V2Spec] using c.1.head_notMem v0)
    have ha2 := g1_p1_at_2 (c.1.tail_port v2) (by simpa [g1V2Spec] using c.1.head_notMem v2)
    have ha3 := g1_p1_at_3 (c.1.tail_port v3) (by simpa [g1V2Spec] using c.1.head_notMem v3)
    have hd02 := g1V2_inj_head (c := c.1) hn02
    have hd03 := g1V2_inj_head (c := c.1) hn03
    have hd23 := g1V2_inj_head (c := c.1) hn23
    have he02 := g1V2_ne_edge (c := c) hn02
    have he03 := g1V2_ne_edge (c := c) hn03
    have he23 := g1V2_ne_edge (c := c) hn23
    rw [SignedIncidenceHypergraph.P1Map.edge_def,
      SignedIncidenceHypergraph.P1Map.edge_def] at he02 he03 he23
    rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
      SignedIncidenceHypergraph.P1Map.headVertex_def] at hd02 hd03 hd23
    rcases ha0 with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩ <;>
      rcases ha2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;>
      rcases ha3 with ⟨ht3, hh3⟩ | ⟨ht3, hh3⟩ | ⟨ht3, hh3⟩ | ⟨ht3, hh3⟩ <;>
      try {
        simp only [ht0, hh0, ht2, hh2, ht3, hh3] at hd02 hd03 hd23 he02 he03 he23
        exfalso; first
        | exact hd02 (by decide) | exact hd03 (by decide) | exact hd23 (by decide)
        | exact he02 (by decide) | exact he03 (by decide) | exact he23 (by decide)
      }
    all_goals
      dsimp only [g1V2Classify]
      dsimp only [v0, v2, v3] at ht0 hh0 ht2 hh2 ht3 hh3
      simp only [ht0, hh0, ht2, ht3]
      repeat (first | rw [ite_true] | rw [ite_eq_right (by decide)])
      exact Subtype.ext (g1V2_step_ext ⟨ht0.symm, hh0.symm⟩ ⟨ht2.symm, hh2.symm⟩
        ⟨ht3.symm, hh3.symm⟩)

private theorem g1V2_csgn_at (k : Fin 12) :
    (g1V2EdgeMonicList k).1.csgn = match k with | 10 | 11 => 1 | _ => -1 := by
  have hperm : ∀ (k : Fin 12), (g1V2EdgeMonicList k).1.unreducedPerm = match k with
      | 10 => Equiv.swap 0 2 * Equiv.swap 2 3
      | 11 => Equiv.swap 0 3 * Equiv.swap 3 2
      | _ => 1 := fun k ↦ by
    ext v; fin_cases k <;> fin_cases v <;> decide
  fin_cases k
  all_goals
    rw [ReducedContributor.csgn_eq_perm_sign_mul_prod, hperm]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton
      (⟨0, g1V2_notMem_0⟩ : {v : Fin 4 // v ∉ g1V2Spec.rowSet}) _
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hrest :
        (Finset.univ \ {⟨0, g1V2_notMem_0⟩} : Finset {v : Fin 4 // v ∉ g1V2Spec.rowSet}) =
          {⟨2, g1V2_notMem_2⟩, ⟨3, g1V2_notMem_3⟩} := by
      ext ⟨⟨x, hlt⟩, hx⟩
      match x with
      | 0 | 2 | 3 => simp
      | 1 => exact absurd (by decide : (1 : Fin 4) ∈ g1V2Spec.rowSet) hx
      | n + 4 => omega
    rw [hrest, Finset.prod_pair (by decide)]
    dsimp only [g1V2EdgeMonicList, mkG1V2Reduced, SignedIncidenceHypergraph.P1Map.stepSign_def]
    decide

/-- Total `(v₂, v₂)`-cofactor sum on `g1Graph`: summing `csgn` over all edge-monic
`(v₂, v₂)`-reduced contributors (and hence over all reduced contributors) equals `-8`. -/
theorem g1_v2_reduced_csgn_sum :
    (∑ c : ReducedContributor g1Graph g1V2Spec with c.IsEdgeMonic, c.csgn) = -8 ∧
      (∑ c : ReducedContributor g1Graph g1V2Spec, c.csgn) = -8 := by
  have hem : (∑ c : ReducedContributor g1Graph g1V2Spec with c.IsEdgeMonic, c.csgn) = -8 := by
    have heqv : (∑ c : ReducedContributor g1Graph g1V2Spec with c.IsEdgeMonic, c.csgn) =
        ∑ k : Fin 12, (g1V2EdgeMonicList k).1.csgn := by
      refine (Finset.sum_bij (fun k _ ↦ (g1V2EdgeMonicList k).1)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (g1V2EdgeMonicList k).2⟩)
        (fun _ _ _ _ h ↦ g1V2EdgeMonicEquiv.injective (Subtype.ext h))
        (fun c hc ↦ ?_) (fun _ _ ↦ rfl)).symm
      obtain ⟨k, hk⟩ := g1V2EdgeMonicEquiv.surjective ⟨c, (Finset.mem_filter.mp hc).2⟩
      exact ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩
    rw [heqv]
    simp_rw [g1V2_csgn_at]
    decide
  exact ⟨hem, (sum_csgn_edgeMonic_eq_sum_csgn g1Graph g1V2Spec).symm.trans hem⟩

/-- The `8` spanning-tree `(v₂, v₂)`-reduced contributors of $G_1$ as `DiagReducedContributor`s
(indexed `0..7` matching `g1V2EdgeMonicList 0..7`). -/
@[expose] def g1V2Tree (i : Fin 8) : DiagReducedContributor g1Graph where
  vertexCompl := {1}
  toReduced := (g1V2EdgeMonicList ⟨i.1, by omega⟩).1
  isEdgeMonic := (g1V2EdgeMonicList ⟨i.1, by omega⟩).2

/-- Each of the `8` spanning-tree contributors `g1V2Tree i` has a singleton tail-equivalence class
(unpacking to a `{1}`-rooted spanning arborescence), `csgn = -1`, `dual.csgn = -1`, and edge
complement matching the `8` terms of `-4` coefficient in `g1_dual_diagCharPoly_eq`. -/
theorem g1V2Tree_properties (i : Fin 8) :
    (g1V2Tree i).vertexCompl = {1} ∧ (g1V2Tree i).csgn = -1 ∧ (g1V2Tree i).dual.csgn = -1 ∧
      Subsingleton {c' : ReducedContributor g1Graph g1V2Spec //
        c'.TailEquiv (g1V2Tree i).toReduced} ∧
      (g1V2Tree i).dual.vertexCompl = match i with
        | 0 => {0, 4} | 1 => {3, 4} | 2 => {0, 3} | 3 => {1, 3}
        | 4 => {2, 4} | 5 => {0, 2} | 6 => {1, 4} | 7 => {1, 2} := by
  have hcsgn : (g1V2Tree i).csgn = -1 := by
    rw [DiagReducedContributor.csgn_def]
    change (g1V2EdgeMonicList ⟨i.1, by omega⟩).1.csgn = -1
    rw [g1V2_csgn_at]
    fin_cases i <;> rfl
  have hsub : Subsingleton {c' : ReducedContributor g1Graph g1V2Spec //
      c'.TailEquiv (g1V2Tree i).toReduced} := ⟨fun a b ↦ by
    have htail_a : a.1.TailEquiv (g1V2Tree i).toReduced := a.2
    have htail_b : b.1.TailEquiv (g1V2Tree i).toReduced := b.2
    have hma : a.1.IsEdgeMonic := ReducedContributor.isEdgeMonic_of_tailEquiv
      (ReducedContributor.tailEquiv_symm htail_a) (g1V2Tree i).isEdgeMonic
    have hmb : b.1.IsEdgeMonic := ReducedContributor.isEdgeMonic_of_tailEquiv
      (ReducedContributor.tailEquiv_symm htail_b) (g1V2Tree i).isEdgeMonic
    obtain ⟨ka, hka⟩ := g1V2EdgeMonicEquiv.surjective ⟨a.1, hma⟩
    obtain ⟨kb, hkb⟩ := g1V2EdgeMonicEquiv.surjective ⟨b.1, hmb⟩
    have hea : ∀ (x : Fin 12),
        (g1V2EdgeMonicList x).1.TailEquiv (g1V2Tree i).toReduced → x.1 = i.1 := fun x hx ↦ by
      have ht0 := hx ⟨0, g1V2_notMem_0⟩
      have ht2 := hx ⟨2, g1V2_notMem_2⟩
      have ht3 := hx ⟨3, g1V2_notMem_3⟩
      dsimp only [g1V2Tree, g1V2EdgeMonicList, mkG1V2Reduced] at ht0 ht2 ht3
      fin_cases i <;> fin_cases x <;> first
        | rfl | exact absurd ht0 (by decide) | exact absurd ht2 (by decide)
        | exact absurd ht3 (by decide)
    have hka' : (g1V2EdgeMonicList ka).1 = a.1 := congrArg Subtype.val hka
    have hkb' : (g1V2EdgeMonicList kb).1 = b.1 := congrArg Subtype.val hkb
    have hka_eq : ka.1 = i.1 :=
      hea ka (fun v ↦ (congrArg (fun x ↦ (x.step v).tailInc) hka').trans (htail_a v))
    have hkb_eq : kb.1 = i.1 :=
      hea kb (fun v ↦ (congrArg (fun x ↦ (x.step v).tailInc) hkb').trans (htail_b v))
    have hkab : ka = kb := Fin.ext (hka_eq.trans hkb_eq.symm)
    exact Subtype.ext (hka'.symm.trans
      ((congrArg (fun k ↦ (g1V2EdgeMonicList k).1) hkab).trans hkb'))⟩
  refine ⟨rfl, hcsgn, (DiagReducedContributor.csgn_dual _).trans hcsgn, hsub, ?_⟩
  rw [DiagReducedContributor.dual_vertexCompl, DiagReducedContributor.edgeCompl_def]
  ext e
  rw [ReducedContributor.mem_edgeCompl]
  clear hcsgn hsub
  have hedge : ∀ (j : Fin 8) (f : Fin 5),
      (((g1V2Tree j).toReduced.step ⟨0, g1V2_notMem_0⟩).edge ≠ f ∧
        ((g1V2Tree j).toReduced.step ⟨2, g1V2_notMem_2⟩).edge ≠ f ∧
        ((g1V2Tree j).toReduced.step ⟨3, g1V2_notMem_3⟩).edge ≠ f) ↔
      f ∈ (match j with
        | 0 => ({0, 4} : Finset (Fin 5)) | 1 => {3, 4} | 2 => {0, 3} | 3 => {1, 3}
        | 4 => {2, 4} | 5 => {0, 2} | 6 => {1, 4} | 7 => {1, 2}) := by
    intro j f
    fin_cases j <;> fin_cases f <;> decide
  rw [← hedge i e]
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, fun ⟨h0, h2, h3⟩ ⟨⟨x, _⟩, hx⟩ ↦ ?_⟩
  match x with
  | 0 => exact h0
  | 1 =>
    exact False.elim
      (hx (by simp only [g1V2Tree, MinorSpec.diag_rowSet, Finset.mem_singleton]; rfl))
  | 2 => exact h2
  | 3 => exact h3
  | n + 4 => omega

/-- Every `g1V2Tree i` maps cleanly under `singletonTailDiagEquivUnpackedForest` to a
`{1}`-rooted spanning arborescence of `g1Graph`. -/
noncomputable def g1V2TreeArborescence (i : Fin 8) :
    UnpackedForest g1Graph g1Graph_isBidirected {1} :=
  singletonTailDiagEquivUnpackedForest g1Graph_isBidirected {1}
    ⟨(g1V2Tree i).toReduced, (g1V2Tree_properties i).2.2.2.1⟩

/-- Concrete extended-monomial and `extExtMonomial` flow on the leftmost dual pair `g1V2Tree 0`
(active edges `{e₂, e₃, e₄}`, unused `v₂` and `{e₁, e₅}`). -/
theorem g1_flow_diagram_example :
    let c := g1V2Tree 0
    c.extendedMonomial = -(MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0) *
      MvPolynomial.X (Sum.inr 4)) ∧
    c.extExtMonomial = -(MvPolynomial.X none ^ 3 * MvPolynomial.X (some (Sum.inl 1)) *
      MvPolynomial.X (some (Sum.inr 0)) * MvPolynomial.X (some (Sum.inr 4))) ∧
    (c.extExtMonomial.eval₂Hom MvPolynomial.C
      (fun o : Option (Fin 4 ⊕ Fin 5) ↦ match o with
        | none => MvPolynomial.X none
        | some (Sum.inl v) => MvPolynomial.X (some v)
        | some (Sum.inr _) => MvPolynomial.X none) =
      -(MvPolynomial.X none ^ 5 * MvPolynomial.X (some (1 : Fin 4)))) ∧
    (c.extExtMonomial.eval₂Hom MvPolynomial.C
      (fun o : Option (Fin 4 ⊕ Fin 5) ↦ match o with
        | none => MvPolynomial.X none
        | some (Sum.inl _) => MvPolynomial.X none
        | some (Sum.inr e) => MvPolynomial.X (some e)) =
      -(MvPolynomial.X none ^ 4 * MvPolynomial.X (some (0 : Fin 5)) *
        MvPolynomial.X (some (4 : Fin 5)))) := by
  dsimp only
  have hp := g1V2Tree_properties 0
  have hec : (g1V2Tree 0).edgeCompl = {0, 4} := by
    simpa [DiagReducedContributor.dual_vertexCompl] using hp.2.2.2.2
  have hext : (g1V2Tree 0).extendedMonomial =
      -(MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0) *
        MvPolynomial.X (Sum.inr 4)) := by
    rw [DiagReducedContributor.extendedMonomial_def, hp.2.1, hp.1, hec, Finset.prod_singleton,
      Finset.prod_pair (by decide : (0 : Fin 5) ≠ 4), map_neg, map_one]
    ring
  have hee : (g1V2Tree 0).extExtMonomial = -(MvPolynomial.X none ^ 3 *
      MvPolynomial.X (some (Sum.inl 1)) * MvPolynomial.X (some (Sum.inr 0)) *
      MvPolynomial.X (some (Sum.inr 4))) := by
    rw [DiagReducedContributor.extExtMonomial_def, DiagReducedContributor.totalDegree_diagMonomial,
      hp.1, Finset.card_singleton, hext, map_neg, map_mul, map_mul, MvPolynomial.rename_X,
      MvPolynomial.rename_X, MvPolynomial.rename_X]
    norm_num; ring
  refine ⟨hext, hee, ?_, ?_⟩ <;>
    · rw [hee]; simp only [map_neg, map_mul, map_pow, MvPolynomial.eval₂Hom_X']; ring

/-! ### Three Tail-Equivalence Classes of $G_1$ from `Fig4TECEx1.pdf` (`fig:tec2`) -/

/-- The all-backsteps identity representatives for the three tail-equivalence classes of $G_1$
depicted in `Fig4TECEx1.pdf` (`fig:tec2`): left oval (`0`, edges `e₁, e₂, e₅, e₄`), middle oval
(`1`, edges `e₁, e₂, e₃, e₄`), and right oval (`2`, non-edge-monic on `e₁, e₁, e₃, e₃`). -/
@[expose] def g1Fig4Rep (k : Fin 3) : Contributor g1Graph where
  step v := match k, v with
    | 0, 0 => ⟨0, 0, rfl⟩ | 0, 1 => ⟨2, 2, rfl⟩ | 0, 2 => ⟨9, 9, rfl⟩ | 0, 3 => ⟨7, 7, rfl⟩
    | 1, 0 => ⟨0, 0, rfl⟩ | 1, 1 => ⟨2, 2, rfl⟩ | 1, 2 => ⟨5, 5, rfl⟩ | 1, 3 => ⟨7, 7, rfl⟩
    | 2, 0 => ⟨0, 0, rfl⟩ | 2, 1 => ⟨1, 1, rfl⟩ | 2, 2 => ⟨5, 5, rfl⟩ | 2, 3 => ⟨4, 4, rfl⟩
  tail_port v := by fin_cases k <;> fin_cases v <;> rfl
  bijective_head :=
    ⟨fun a b h ↦ by fin_cases k <;> fin_cases a <;> fin_cases b <;> first
        | rfl | exact absurd h (by decide),
     fun w ↦ by fin_cases k <;> fin_cases w <;> first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩⟩

private theorem g1_headInc_of_attach {m : g1Graph.P1Map} {a b : Fin 10}
    (hopt : ∀ i : Fin 10, g1Graph.attach i = g1Graph.attach m.tailInc → i = a ∨ i = b) :
    m.headInc = a ∨ m.headInc = b :=
  hopt m.headInc m.attach_eq.symm

private def g1Fig4C0Cycle : Contributor g1Graph where
  step v := match v with
    | 0 => ⟨0, 1, rfl⟩ | 1 => ⟨2, 3, rfl⟩ | 2 => ⟨9, 8, rfl⟩ | 3 => ⟨7, 7, rfl⟩
  tail_port v := by fin_cases v <;> rfl
  bijective_head :=
    ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide),
     fun w ↦ by fin_cases w <;> first
       | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩⟩

private noncomputable def g1Fig4_e0 : TailClass (g1Fig4Rep 0) ≃ Bool where
  toFun c := decide ((c.1.step 0).headInc = 1)
  invFun b := if b then ⟨g1Fig4C0Cycle, fun v ↦ by fin_cases v <;> rfl⟩
    else ⟨g1Fig4Rep 0, fun _ ↦ rfl⟩
  left_inv := fun ⟨c, hc⟩ ↦ by
    have ht0 : (c.step 0).tailInc = 0 := hc 0
    have ht1 : (c.step 1).tailInc = 2 := hc 1
    have ht2 : (c.step 2).tailInc = 9 := hc 2
    have ht3 : (c.step 3).tailInc = 7 := hc 3
    have ho0 : (c.step 0).headInc = 0 ∨ (c.step 0).headInc = 1 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht0] at hi; revert hi; fin_cases i <;> decide
    have ho1 : (c.step 1).headInc = 2 ∨ (c.step 1).headInc = 3 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht1] at hi; revert hi; fin_cases i <;> decide
    have ho2 : (c.step 2).headInc = 9 ∨ (c.step 2).headInc = 8 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht2] at hi; revert hi; fin_cases i <;> decide
    have ho3 : (c.step 3).headInc = 7 ∨ (c.step 3).headInc = 6 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht3] at hi; revert hi; fin_cases i <;> decide
    have hinj : ∀ a b : Fin 4, a ≠ b → (c.step a).headVertex ≠ (c.step b).headVertex :=
      fun a b hne h ↦ hne (c.bijective_head.1 h)
    rcases ho0 with h0 | h0 <;> rcases ho1 with h1 | h1 <;>
      rcases ho2 with h2 | h2 <;> rcases ho3 with h3 | h3
    all_goals try exact False.elim (hinj 0 1 (by decide)
      (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
        SignedIncidenceHypergraph.P1Map.headVertex_def, h0, h1]; rfl))
    all_goals try exact False.elim (hinj 0 2 (by decide)
      (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
        SignedIncidenceHypergraph.P1Map.headVertex_def, h0, h2]; rfl))
    all_goals try exact False.elim (hinj 0 3 (by decide)
      (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
        SignedIncidenceHypergraph.P1Map.headVertex_def, h0, h3]; rfl))
    all_goals try exact False.elim (hinj 1 2 (by decide)
      (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
        SignedIncidenceHypergraph.P1Map.headVertex_def, h1, h2]; rfl))
    all_goals try exact False.elim (hinj 2 3 (by decide)
      (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
        SignedIncidenceHypergraph.P1Map.headVertex_def, h2, h3]; rfl))
    · apply Subtype.ext; apply Contributor.ext; funext v
      apply SignedIncidenceHypergraph.P1Map.ext <;> fin_cases v <;>
        simp [h0, h1, h2, h3, ht0, ht1, ht2, ht3, g1Fig4Rep]
    · apply Subtype.ext; apply Contributor.ext; funext v
      apply SignedIncidenceHypergraph.P1Map.ext <;> fin_cases v <;>
        simp [h0, h1, h2, h3, ht0, ht1, ht2, ht3, g1Fig4C0Cycle]
  right_inv := fun b ↦ by cases b <;> rfl

private def g1Fig4C1Cycle : Contributor g1Graph where
  step v := match v with
    | 0 => ⟨0, 1, rfl⟩ | 1 => ⟨2, 3, rfl⟩ | 2 => ⟨5, 4, rfl⟩ | 3 => ⟨7, 6, rfl⟩
  tail_port v := by fin_cases v <;> rfl
  bijective_head :=
    ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide),
     fun w ↦ by fin_cases w <;> first
       | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩⟩

private noncomputable def g1Fig4_e1 : TailClass (g1Fig4Rep 1) ≃ Bool where
  toFun c := decide ((c.1.step 0).headInc = 1)
  invFun b := if b then ⟨g1Fig4C1Cycle, fun v ↦ by fin_cases v <;> rfl⟩
    else ⟨g1Fig4Rep 1, fun _ ↦ rfl⟩
  left_inv := fun ⟨c, hc⟩ ↦ by
    have ht0 : (c.step 0).tailInc = 0 := hc 0
    have ht1 : (c.step 1).tailInc = 2 := hc 1
    have ht2 : (c.step 2).tailInc = 5 := hc 2
    have ht3 : (c.step 3).tailInc = 7 := hc 3
    have ho0 : (c.step 0).headInc = 0 ∨ (c.step 0).headInc = 1 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht0] at hi; revert hi; fin_cases i <;> decide
    have ho1 : (c.step 1).headInc = 2 ∨ (c.step 1).headInc = 3 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht1] at hi; revert hi; fin_cases i <;> decide
    have ho2 : (c.step 2).headInc = 5 ∨ (c.step 2).headInc = 4 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht2] at hi; revert hi; fin_cases i <;> decide
    have ho3 : (c.step 3).headInc = 7 ∨ (c.step 3).headInc = 6 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht3] at hi; revert hi; fin_cases i <;> decide
    have hinj : ∀ a b : Fin 4, a ≠ b → (c.step a).headVertex ≠ (c.step b).headVertex :=
      fun a b hne h ↦ hne (c.bijective_head.1 h)
    rcases ho0 with h0 | h0 <;> rcases ho1 with h1 | h1 <;>
      rcases ho2 with h2 | h2 <;> rcases ho3 with h3 | h3
    all_goals try exact False.elim (hinj 0 1 (by decide)
      (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
        SignedIncidenceHypergraph.P1Map.headVertex_def, h0, h1]; rfl))
    all_goals try exact False.elim (hinj 0 3 (by decide)
      (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
        SignedIncidenceHypergraph.P1Map.headVertex_def, h0, h3]; rfl))
    all_goals try exact False.elim (hinj 1 2 (by decide)
      (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
        SignedIncidenceHypergraph.P1Map.headVertex_def, h1, h2]; rfl))
    all_goals try exact False.elim (hinj 2 3 (by decide)
      (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
        SignedIncidenceHypergraph.P1Map.headVertex_def, h2, h3]; rfl))
    · apply Subtype.ext; apply Contributor.ext; funext v
      apply SignedIncidenceHypergraph.P1Map.ext <;> fin_cases v <;>
        simp [h0, h1, h2, h3, ht0, ht1, ht2, ht3, g1Fig4Rep]
    · apply Subtype.ext; apply Contributor.ext; funext v
      apply SignedIncidenceHypergraph.P1Map.ext <;> fin_cases v <;>
        simp [h0, h1, h2, h3, ht0, ht1, ht2, ht3, g1Fig4C1Cycle]
  right_inv := fun b ↦ by cases b <;> rfl

private def g1Fig4C2Make (b01 b23 : Bool) : Contributor g1Graph where
  step v := match v with
    | 0 => if b01 then ⟨0, 1, rfl⟩ else ⟨0, 0, rfl⟩
    | 1 => if b01 then ⟨1, 0, rfl⟩ else ⟨1, 1, rfl⟩
    | 2 => if b23 then ⟨5, 4, rfl⟩ else ⟨5, 5, rfl⟩
    | 3 => if b23 then ⟨4, 5, rfl⟩ else ⟨4, 4, rfl⟩
  tail_port v := by cases b01 <;> cases b23 <;> fin_cases v <;> rfl
  bijective_head := by
    cases b01 <;> cases b23 <;> exact
      ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide),
       fun w ↦ by fin_cases w <;> first
         | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩⟩

private noncomputable def g1Fig4_e2 : TailClass (g1Fig4Rep 2) ≃ Bool × Bool where
  toFun c := (decide ((c.1.step 0).headInc = 1), decide ((c.1.step 2).headInc = 4))
  invFun p := ⟨g1Fig4C2Make p.1 p.2, fun v ↦ by
    cases p.1 <;> cases p.2 <;> fin_cases v <;> rfl⟩
  left_inv := fun ⟨c, hc⟩ ↦ by
    have ht0 : (c.step 0).tailInc = 0 := hc 0
    have ht1 : (c.step 1).tailInc = 1 := hc 1
    have ht2 : (c.step 2).tailInc = 5 := hc 2
    have ht3 : (c.step 3).tailInc = 4 := hc 3
    have ho0 : (c.step 0).headInc = 0 ∨ (c.step 0).headInc = 1 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht0] at hi; revert hi; fin_cases i <;> decide
    have ho1 : (c.step 1).headInc = 1 ∨ (c.step 1).headInc = 0 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht1] at hi; revert hi; fin_cases i <;> decide
    have ho2 : (c.step 2).headInc = 5 ∨ (c.step 2).headInc = 4 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht2] at hi; revert hi; fin_cases i <;> decide
    have ho3 : (c.step 3).headInc = 4 ∨ (c.step 3).headInc = 5 :=
      g1_headInc_of_attach fun i hi ↦ by rw [ht3] at hi; revert hi; fin_cases i <;> decide
    have hinj : ∀ a b : Fin 4, a ≠ b → (c.step a).headVertex ≠ (c.step b).headVertex :=
      fun a b hne h ↦ hne (c.bijective_head.1 h)
    have h01 : ((c.step 0).headInc = 0 ∧ (c.step 1).headInc = 1) ∨
        ((c.step 0).headInc = 1 ∧ (c.step 1).headInc = 0) := by
      rcases ho0 with h0 | h0 <;> rcases ho1 with h1 | h1
      · exact Or.inl ⟨h0, h1⟩
      · exact absurd (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
          SignedIncidenceHypergraph.P1Map.headVertex_def, h0, h1]) (hinj 0 1 (by decide))
      · exact absurd (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
          SignedIncidenceHypergraph.P1Map.headVertex_def, h0, h1]) (hinj 0 1 (by decide))
      · exact Or.inr ⟨h0, h1⟩
    have h23 : ((c.step 2).headInc = 5 ∧ (c.step 3).headInc = 4) ∨
        ((c.step 2).headInc = 4 ∧ (c.step 3).headInc = 5) := by
      rcases ho2 with h2 | h2 <;> rcases ho3 with h3 | h3
      · exact Or.inl ⟨h2, h3⟩
      · exact absurd (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
          SignedIncidenceHypergraph.P1Map.headVertex_def, h2, h3]) (hinj 2 3 (by decide))
      · exact absurd (by rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
          SignedIncidenceHypergraph.P1Map.headVertex_def, h2, h3]) (hinj 2 3 (by decide))
      · exact Or.inr ⟨h2, h3⟩
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
    · apply Subtype.ext; apply Contributor.ext; funext v
      apply SignedIncidenceHypergraph.P1Map.ext <;> fin_cases v <;>
        simp [h0, h1, h2, h3, ht0, ht1, ht2, ht3, g1Fig4C2Make]
  right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl

/-- Exact cardinalities for the three ovals of `Fig4TECEx1.pdf` (`fig:tec2`): unreduced
tail-equivalence class sizes are `2, 2, 4` (`0` and `1` are edge-monic, `2` is not), while
filtering by `v₂ → v₂` (`(c.step 1).IsBackstep`) yields reduced sizes `1, 1, 2` with the size-`2`
non-edge-monic reduced pair summing to `0`. -/
theorem g1Fig4Rep_properties :
    (g1Fig4Rep 0).IsEdgeMonic ∧ (g1Fig4Rep 1).IsEdgeMonic ∧ ¬ (g1Fig4Rep 2).IsEdgeMonic ∧
      Fintype.card (TailClass (g1Fig4Rep 0)) = 2 ∧
      Fintype.card (TailClass (g1Fig4Rep 1)) = 2 ∧
      Fintype.card (TailClass (g1Fig4Rep 2)) = 4 ∧
      Fintype.card {c : TailClass (g1Fig4Rep 0) // (c.1.step 1).IsBackstep} = 1 ∧
      Fintype.card {c : TailClass (g1Fig4Rep 1) // (c.1.step 1).IsBackstep} = 1 ∧
      Fintype.card {c : TailClass (g1Fig4Rep 2) // (c.1.step 1).IsBackstep} = 2 ∧
      (∑ c : {c : TailClass (g1Fig4Rep 2) // (c.1.step 1).IsBackstep}, c.1.1.csgn) = 0 := by
  have hm0 : (g1Fig4Rep 0).IsEdgeMonic := by
    rw [Contributor.isEdgeMonic_iff]
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  have hm1 : (g1Fig4Rep 1).IsEdgeMonic := by
    rw [Contributor.isEdgeMonic_iff]
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  have hm2 : ¬ (g1Fig4Rep 2).IsEdgeMonic := fun h ↦ by
    rw [Contributor.isEdgeMonic_iff] at h
    exact absurd (@h 0 1 rfl) (by decide)
  have hcard0 : Fintype.card (TailClass (g1Fig4Rep 0)) = 2 := by
    rw [Fintype.card_congr g1Fig4_e0, Fintype.card_bool]
  have hcard1 : Fintype.card (TailClass (g1Fig4Rep 1)) = 2 := by
    rw [Fintype.card_congr g1Fig4_e1, Fintype.card_bool]
  have hcard2 : Fintype.card (TailClass (g1Fig4Rep 2)) = 4 := by
    rw [Fintype.card_congr g1Fig4_e2, Fintype.card_prod, Fintype.card_bool]
  let f0Red : {c : TailClass (g1Fig4Rep 0) // (c.1.step 1).IsBackstep} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨⟨g1Fig4Rep 0, fun _ ↦ rfl⟩, rfl⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| g1Fig4_e0.injective <| by
        rcases hb : g1Fig4_e0 c with _ | _
        · rfl
        · exfalso
          have hce : c.1 = g1Fig4C0Cycle :=
            congrArg Subtype.val ((g1Fig4_e0.symm_apply_apply c).symm.trans
              (congrArg g1Fig4_e0.symm hb))
          have hbs : (g1Fig4C0Cycle.step 1).IsBackstep := hce ▸ hc
          exact absurd hbs (by decide)
      right_inv := fun _ ↦ rfl }
  let f1Red : {c : TailClass (g1Fig4Rep 1) // (c.1.step 1).IsBackstep} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨⟨g1Fig4Rep 1, fun _ ↦ rfl⟩, rfl⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| g1Fig4_e1.injective <| by
        rcases hb : g1Fig4_e1 c with _ | _
        · rfl
        · exfalso
          have hce : c.1 = g1Fig4C1Cycle :=
            congrArg Subtype.val ((g1Fig4_e1.symm_apply_apply c).symm.trans
              (congrArg g1Fig4_e1.symm hb))
          have hbs : (g1Fig4C1Cycle.step 1).IsBackstep := hce ▸ hc
          exact absurd hbs (by decide)
      right_inv := fun _ ↦ rfl }
  let f2Red : {c : TailClass (g1Fig4Rep 2) // (c.1.step 1).IsBackstep} ≃ Bool :=
    { toFun := fun c ↦ decide ((c.1.1.step 2).headInc = 4)
      invFun := fun b ↦ ⟨⟨g1Fig4C2Make false b, fun v ↦ by
          cases b <;> fin_cases v <;> rfl⟩, by cases b <;> rfl⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| g1Fig4_e2.injective <| by
        rcases hb : g1Fig4_e2 c with ⟨b01, b23⟩
        have hce : c.1 = g1Fig4C2Make b01 b23 :=
          congrArg Subtype.val ((g1Fig4_e2.symm_apply_apply c).symm.trans
            (congrArg g1Fig4_e2.symm hb))
        have hbs : ((g1Fig4C2Make b01 b23).step 1).IsBackstep := hce ▸ hc
        cases b01
        · have h23 : decide ((c.1.step 2).headInc = 4) = b23 := congrArg Prod.snd hb
          dsimp only; rw [h23]; cases b23 <;> rfl
        · exfalso; clear hb hce hc; cases b23 <;> exact absurd hbs (by decide)
      right_inv := fun b ↦ by cases b <;> rfl }
  have hred0 : Fintype.card {c : TailClass (g1Fig4Rep 0) // (c.1.step 1).IsBackstep} = 1 := by
    rw [Fintype.card_congr f0Red, Fintype.card_unit]
  have hred1 : Fintype.card {c : TailClass (g1Fig4Rep 1) // (c.1.step 1).IsBackstep} = 1 := by
    rw [Fintype.card_congr f1Red, Fintype.card_unit]
  have hred2 : Fintype.card {c : TailClass (g1Fig4Rep 2) // (c.1.step 1).IsBackstep} = 2 := by
    rw [Fintype.card_congr f2Red, Fintype.card_bool]
  have hcsgn2 :
      (∑ c : {c : TailClass (g1Fig4Rep 2) // (c.1.step 1).IsBackstep}, c.1.1.csgn) = 0 := by
    have hfalse : (g1Fig4C2Make false false).csgn = 1 := by
      have hp : (g1Fig4C2Make false false).perm = 1 := by ext v; fin_cases v <;> decide
      rw [Contributor.csgn_eq_perm_sign_mul_prod, hp, Equiv.Perm.sign_one, Fin.prod_univ_four]
      decide
    have htrue : (g1Fig4C2Make false true).csgn = -1 := by
      have hp : (g1Fig4C2Make false true).perm = Equiv.swap 2 3 := by
        ext v; fin_cases v <;> decide
      rw [Contributor.csgn_eq_perm_sign_mul_prod, hp, Equiv.Perm.sign_swap (by decide),
        Fin.prod_univ_four]
      decide
    rw [Fintype.sum_equiv f2Red _ (fun b ↦ (g1Fig4C2Make false b).csgn)
      (fun c ↦ congrArg (fun x ↦ x.1.1.csgn) (f2Red.left_inv c).symm)]
    rw [Fintype.sum_bool, htrue, hfalse]
    norm_num
  exact ⟨hm0, hm1, hm2, hcard0, hcard1, hcard2, hred0, hred1, hred2, hcsgn2⟩

end Papers.arxiv_2506_12271
