module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05779.RetriangulationGluing

/-!
# Treewidth Bound for the Retriangulation $\mathcal{T}^\ast$

This module formalizes Lemma 10, Claim 11 (`\label{claim:valid_tree_dec_retri}`
/ `\label{claim:decomp}`), Claim 12, and Appendix B Cases (a)–(g)
(`missingproof.tex`) of Kristóf Huszár and Clément Maria, *On Sparse Representations of
3-Manifolds* (`arXiv:2512.05779v2`), directly on the combinatorial retriangulation face-pairing
`Triangulation3D.retriFaceGluing`, under standard Lean axioms.

## Overview

1. **Retriangulation dual graph (`Triangulation3D.retriDualGraph`)**: simple face-pairing graph
   on `T.RetriTet` defined directly from `T.retriFaceGluing`.
2. **Tetrahedron support sets (`Triangulation3D.retriTetSupport`)**: assigns to each retriangulation
   tetrahedron $\tau \in \mathcal{T}^\ast(3)$ a nonempty connected set of original tetrahedra in
   $\Gamma(\mathcal{T})$ according to rules (1)–(3) of the proof of Lemma 10 (`retriangulate.tex`),
   and expands each bag $B_\nu$ to `T.expandRetriBags B ν`.
3. **Appendix B edge coverage (`missingproof.tex`, Cases (a)–(g))**: proves that for every
   retriangulation face gluing `T.retriFaceGluing (τ, f)` (and every edge of `T.retriDualGraph`),
   the supports of the two incident tetrahedra share a vertex or span an edge of `T.dualGraph`.
4. **Claim 11, Claim 12, and Lemma 10**: constructs a valid tree decomposition
   `(Tree, T.expandRetriBags B)` of `T.retriDualGraph`, proves that each original tetrahedron lies
   in the support of at most $36 = 6 \times 2 \times 3$ retriangulation tetrahedra (`retriTetsOf`),
   and deduces $\mathrm{tw}(\Gamma(\mathcal{T}^\ast)) \le 36\,\mathrm{tw}(\mathcal{T}) + 35 <
   36\,(\mathrm{tw}(\mathcal{T}) + 1)$.
5. **Theorem 6 (`retriangulate.tex:14`) $\mathrm{tw} = 0$ discrepancy witness**: proves that on the
   one-tetrahedron triangulation `oneTetTriangulation` ($\mathrm{tw} = 0$), the retriangulation dual
   graph has $\mathrm{tw} \ge 1 > 36 \cdot 0$.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-! ### 1. Dual Graph of the Retriangulation -/

/-- Simple dual graph (face-pairing graph) on `T.RetriTet` induced by `T.retriFaceGluing`. -/
@[expose] noncomputable def retriDualGraph : SimpleGraph T.RetriTet where
  Adj τ₁ τ₂ := τ₁ ≠ τ₂ ∧ ∃ f : Fin 4, (T.retriFaceGluing (τ₁, f)).1 = τ₂
  symm := ⟨fun τ₁ τ₂ ⟨hne, f, hf⟩ ↦
    ⟨hne.symm, (T.retriFaceGluing (τ₁, f)).2, by
      have hinv := T.retriFaceGluing_involutive (τ₁, f)
      rw [show T.retriFaceGluing (τ₁, f) = (τ₂, (T.retriFaceGluing (τ₁, f)).2) from
        Prod.ext hf rfl] at hinv
      exact congrArg Prod.fst hinv⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem retriDualGraph_adj_iff {τ₁ τ₂ : T.RetriTet} :
    T.retriDualGraph.Adj τ₁ τ₂ ↔
      τ₁ ≠ τ₂ ∧ ∃ f : Fin 4, (T.retriFaceGluing (τ₁, f)).1 = τ₂ :=
  Iff.rfl

noncomputable instance instDecidableRelRetriDualGraphAdj :
    DecidableRel T.retriDualGraph.Adj :=
  Classical.decRel _

private lemma eq_or_dualGraph_adj_symm {σ₁ σ₂ : Tet}
    (h : σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂) :
    σ₂ = σ₁ ∨ T.dualGraph.Adj σ₂ σ₁ :=
  h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)

/-! ### 2. Support Sets in the Original Dual Graph and Bag Expansion -/

/-- Adjacent steps along a cyclic edge link are equal or adjacent in `T.dualGraph`. -/
lemma edgeCycleStep_adj_or_eq (e : T.Edge) (i : Fin (T.valence e)) :
    (T.edgeCycleStep e i).1 = (T.edgeCycleStep e (spineNextFin i)).1 ∨
      T.dualGraph.Adj (T.edgeCycleStep e i).1 (T.edgeCycleStep e (spineNextFin i)).1 :=
  T.eq_or_dualGraph_adj_edgeCycleStep e i (spineNextFin i) (val_spineNextFin i)

/-- Predecessor and current steps along a cyclic edge link are equal or adjacent in
`T.dualGraph`. -/
lemma edgeCycleStep_prev_adj_or_eq (e : T.Edge) (i : Fin (T.valence e)) :
    (T.edgeCycleStep e (spinePrevFin i)).1 = (T.edgeCycleStep e i).1 ∨
      T.dualGraph.Adj (T.edgeCycleStep e (spinePrevFin i)).1 (T.edgeCycleStep e i).1 := by
  simpa [spineNextFin_spinePrevFin] using T.edgeCycleStep_adj_or_eq e (spinePrevFin i)

/-- Original tetrahedra of `T` whose tree-decomposition bags receive `τ : T.RetriTet`. -/
noncomputable def retriTetSupport (τ : T.RetriTet) : Set Tet :=
  match τ.tri with
  | .bdryTri i => {(T.edgeCycleStep τ.edge i).1}
  | .transTri l =>
      {(T.edgeCycleStep τ.edge
        (spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l)).1}
  | .wheelTri l =>
      {σ : Tet | ∃ i : Fin (T.valence τ.edge),
        spineSectorOf (nine_lt_of_spineRingCount_pos l.pos) i = l ∧
          (T.edgeCycleStep τ.edge i).1 = σ}

@[simp] lemma retriTetSupport_bdryTri (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e)) :
    T.retriTetSupport ⟨e, side, .bdryTri i⟩ = {(T.edgeCycleStep e i).1} := by
  unfold retriTetSupport; rfl

@[simp] lemma retriTetSupport_transTri (e : T.Edge) (side : Fin 2)
    (l : Fin (spineRingCount (T.valence e))) :
    T.retriTetSupport ⟨e, side, .transTri l⟩ =
      {(T.edgeCycleStep e (spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l)).1} := by
  unfold retriTetSupport; rfl

@[simp] lemma retriTetSupport_wheelTri (e : T.Edge) (side : Fin 2)
    (l : Fin (spineRingCount (T.valence e))) :
    T.retriTetSupport ⟨e, side, .wheelTri l⟩ =
      {σ : Tet | ∃ i : Fin (T.valence e),
        spineSectorOf (nine_lt_of_spineRingCount_pos l.pos) i = l ∧
          (T.edgeCycleStep e i).1 = σ} := by
  unfold retriTetSupport; rfl

lemma retriTetSupport_side_eq (e : T.Edge) (side₁ side₂ : Fin 2)
    (t : SpineFaceTri (T.valence e)) :
    T.retriTetSupport ⟨e, side₁, t⟩ = T.retriTetSupport ⟨e, side₂, t⟩ := by
  cases t <;> simp

/-- Every retriangulation tetrahedron has a nonempty support in `Tet`. -/
theorem retriTetSupport_nonempty (τ : T.RetriTet) : (T.retriTetSupport τ).Nonempty := by
  rcases τ with ⟨e, side, t⟩
  cases t with
  | bdryTri i =>
    rw [T.retriTetSupport_bdryTri]
    exact Set.singleton_nonempty _
  | transTri l =>
    rw [T.retriTetSupport_transTri]
    exact Set.singleton_nonempty _
  | wheelTri l =>
    rw [T.retriTetSupport_wheelTri]
    let hk := nine_lt_of_spineRingCount_pos l.pos
    exact ⟨(T.edgeCycleStep e (spinePrevFin (spineTransBdryIdx hk l))).1,
      spinePrevFin (spineTransBdryIdx hk l), spineSectorOf_prev_spineTransBdryIdx hk l, rfl⟩

private lemma wheelTri_sector_mem_support (e : T.Edge) (side : Fin 2)
    (l : Fin (spineRingCount (T.valence e))) {q : ℕ}
    (hq : q < spineSectorLen (nine_lt_of_spineRingCount_pos l.pos) l) :
    (T.edgeCycleStep e ⟨l.1 * Nat.sqrt (T.valence e) + q,
      add_lt_of_lt_spineSectorLen (nine_lt_of_spineRingCount_pos l.pos) l hq⟩).1 ∈
      T.retriTetSupport ⟨e, side, .wheelTri l⟩ := by
  let hk := nine_lt_of_spineRingCount_pos l.pos
  rw [T.retriTetSupport_wheelTri]
  refine ⟨⟨l.1 * Nat.sqrt (T.valence e) + q, add_lt_of_lt_spineSectorLen hk l hq⟩, ?_, rfl⟩
  exact (spineSectorOf_eq_iff hk _ l).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq _⟩

private lemma wheelTri_sector_reachable (e : T.Edge) (side : Fin 2)
    (l : Fin (spineRingCount (T.valence e))) :
    let hk := nine_lt_of_spineRingCount_pos l.pos
    let h0 : 0 < spineSectorLen hk l := Nat.lt_of_lt_of_le Nat.zero_lt_one
      (spineSectorLen_pos_and_le hk l).1
    let v₀ : T.retriTetSupport ⟨e, side, .wheelTri l⟩ :=
      ⟨(T.edgeCycleStep e ⟨l.1 * Nat.sqrt (T.valence e) + 0,
        add_lt_of_lt_spineSectorLen hk l h0⟩).1,
        T.wheelTri_sector_mem_support e side l h0⟩
    ∀ (q : ℕ) (hq : q < spineSectorLen hk l),
      (T.dualGraph.induce (T.retriTetSupport ⟨e, side, .wheelTri l⟩)).Reachable v₀
        ⟨(T.edgeCycleStep e ⟨l.1 * Nat.sqrt (T.valence e) + q,
          add_lt_of_lt_spineSectorLen hk l hq⟩).1,
          T.wheelTri_sector_mem_support e side l hq⟩ := by
  intro hk h0 v₀ q
  induction q with
  | zero =>
    intro hq
    exact SimpleGraph.Reachable.refl _
  | succ q ih =>
    intro hq
    have hq_lt : q < spineSectorLen hk l := Nat.lt_of_succ_lt hq
    have hstep := ih hq_lt
    let i_q : Fin (T.valence e) :=
      ⟨l.1 * Nat.sqrt (T.valence e) + q, add_lt_of_lt_spineSectorLen hk l hq_lt⟩
    let i_s : Fin (T.valence e) :=
      ⟨l.1 * Nat.sqrt (T.valence e) + (q + 1), add_lt_of_lt_spineSectorLen hk l hq⟩
    have hnext : spineNextFin i_q = i_s := (spineNextFin_sector_of_lt hk l hq).1
    have hadj := T.edgeCycleStep_adj_or_eq e i_q
    rw [hnext] at hadj
    rcases hadj with heq | hadj
    · have hsub : (⟨(T.edgeCycleStep e i_q).1,
          T.wheelTri_sector_mem_support e side l hq_lt⟩ :
            T.retriTetSupport ⟨e, side, .wheelTri l⟩) =
          ⟨(T.edgeCycleStep e i_s).1, T.wheelTri_sector_mem_support e side l hq⟩ :=
        Subtype.ext heq
      exact hsub ▸ hstep
    · exact hstep.trans (SimpleGraph.Adj.reachable hadj)

/-- The subgraph of `T.dualGraph` induced on `T.retriTetSupport τ` is preconnected. -/
theorem preconnected_induce_retriTetSupport (τ : T.RetriTet) :
    (T.dualGraph.induce (T.retriTetSupport τ)).Preconnected := by
  rcases τ with ⟨e, side, t⟩
  cases t with
  | bdryTri i =>
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [T.retriTetSupport_bdryTri, Set.mem_singleton_iff] at hx hy
    have hxy : (⟨x, hx⟩ : T.retriTetSupport ⟨e, side, .bdryTri i⟩) = ⟨y, hy⟩ :=
      Subtype.ext (hx.trans hy.symm)
    rw [hxy]
  | transTri l =>
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [T.retriTetSupport_transTri, Set.mem_singleton_iff] at hx hy
    have hxy : (⟨x, hx⟩ : T.retriTetSupport ⟨e, side, .transTri l⟩) = ⟨y, hy⟩ :=
      Subtype.ext (hx.trans hy.symm)
    rw [hxy]
  | wheelTri l =>
    let hk := nine_lt_of_spineRingCount_pos l.pos
    let h0 : 0 < spineSectorLen hk l := Nat.lt_of_lt_of_le Nat.zero_lt_one
      (spineSectorLen_pos_and_le hk l).1
    let v₀ : T.retriTetSupport ⟨e, side, .wheelTri l⟩ :=
      ⟨(T.edgeCycleStep e ⟨l.1 * Nat.sqrt (T.valence e) + 0,
        add_lt_of_lt_spineSectorLen hk l h0⟩).1,
        T.wheelTri_sector_mem_support e side l h0⟩
    have hreach : ∀ x : T.retriTetSupport ⟨e, side, .wheelTri l⟩,
        (T.dualGraph.induce (T.retriTetSupport ⟨e, side, .wheelTri l⟩)).Reachable v₀ x := by
      rintro ⟨σ, hx⟩
      have hx' := hx
      rw [T.retriTetSupport_wheelTri] at hx'
      rcases hx' with ⟨i, hi, rfl⟩
      rcases (spineSectorOf_eq_iff hk i l).mp hi with ⟨hlo, hhi⟩
      have hq : i.1 - l.1 * Nat.sqrt (T.valence e) < spineSectorLen hk l := by omega
      have hi_eq : (⟨l.1 * Nat.sqrt (T.valence e) + (i.1 - l.1 * Nat.sqrt (T.valence e)),
          add_lt_of_lt_spineSectorLen hk l hq⟩ : Fin (T.valence e)) = i :=
        Fin.ext (Nat.add_sub_of_le hlo)
      have hsub : (⟨(T.edgeCycleStep e ⟨l.1 * Nat.sqrt (T.valence e) +
            (i.1 - l.1 * Nat.sqrt (T.valence e)),
            add_lt_of_lt_spineSectorLen hk l hq⟩).1,
            T.wheelTri_sector_mem_support e side l hq⟩ :
            T.retriTetSupport ⟨e, side, .wheelTri l⟩) = ⟨(T.edgeCycleStep e i).1, hx⟩ :=
        Subtype.ext (congrArg (fun j ↦ (T.edgeCycleStep e j).1) hi_eq)
      exact hsub ▸ T.wheelTri_sector_reachable e side l (i.1 - l.1 * Nat.sqrt (T.valence e)) hq
    intro x y
    exact (hreach x).symm.trans (hreach y)

/-- Expanded tree-decomposition bags on `T.RetriTet` pulled back along `T.retriTetSupport`. -/
noncomputable def expandRetriBags {I : Type*} (B : I → Set Tet) (ν : I) : Set T.RetriTet :=
  {τ : T.RetriTet | ∃ σ ∈ B ν, σ ∈ T.retriTetSupport τ}

lemma expandRetriBags_def {I : Type*} (B : I → Set Tet) (ν : I) :
    T.expandRetriBags B ν = {τ : T.RetriTet | ∃ σ ∈ B ν, σ ∈ T.retriTetSupport τ} := by
  unfold expandRetriBags; rfl

@[simp, grind =] lemma mem_expandRetriBags_iff {I : Type*} {B : I → Set Tet} {ν : I}
    {τ : T.RetriTet} :
    τ ∈ T.expandRetriBags B ν ↔ ∃ σ ∈ B ν, σ ∈ T.retriTetSupport τ := by
  rw [expandRetriBags_def]; rfl

/-! ### 3. Edge Coverage Case Analysis (Appendix B, Cases (a)–(g)) -/

/-- Face `0` pairs opposite sides of the same spine 2-face triangle, preserving the support set
identically. -/
theorem exists_support_eq_of_retriFaceGluing_zero (τ : T.RetriTet) :
    ∃ σ₁ ∈ T.retriTetSupport τ, ∃ σ₂ ∈ T.retriTetSupport (T.retriFaceGluing (τ, 0)).1,
      σ₁ = σ₂ := by
  rcases T.retriTetSupport_nonempty τ with ⟨σ, hσ⟩
  refine ⟨σ, hσ, σ, ?_, rfl⟩
  rw [T.retriFaceGluing_zero]
  exact (T.retriTetSupport_side_eq τ.edge τ.side (1 - τ.side) τ.tri).subset hσ

/-- Boundary face `Fin.succ c` (with `sideTriVert side c = 0`) pairs boundary triangles along a
shared original face or tetrahedron via `retriBdryPartner`. -/
theorem exists_support_eq_or_adj_of_retriFaceGluing_bdry (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) {c : Fin 3} (hc : sideTriVert side c = 0) :
    ∃ σ₁ ∈ T.retriTetSupport ⟨e, side, .bdryTri i⟩,
      ∃ σ₂ ∈ T.retriTetSupport (T.retriFaceGluing (⟨e, side, .bdryTri i⟩, Fin.succ c)).1,
        σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂ := by
  rw [T.retriFaceGluing_succ_bdry e side i hc]
  rcases T.retriBdryPartner_isBdry e side i with ⟨e', side', i', heq⟩
  rw [heq, T.retriTetSupport_bdryTri, T.retriTetSupport_bdryTri]
  exact ⟨(T.edgeCycleStep e i).1, Set.mem_singleton _, (T.edgeCycleStep e' i').1,
    Set.mem_singleton _, T.eq_or_dualGraph_adj_of_retriBdryPartner e side i heq⟩

private lemma exists_support_eq_or_adj_of_interior_bdryTri (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) {s : Fin 3} (hb : ¬ IsBdrySide (.bdryTri i) s) :
    ∃ σ₁ ∈ T.retriTetSupport ⟨e, side, .bdryTri i⟩,
      ∃ σ₂ ∈ T.retriTetSupport
        ⟨e, side, (interiorSidePartner ⟨(.bdryTri i, s), hb⟩).1.1⟩,
        σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂ := by
  rcases fin3_cases_eq s with rfl | rfl | rfl
  · exact absurd ((isBdrySide_bdryTri_iff i 0).mpr rfl) hb
  · by_cases hk : T.valence e ≤ 9
    · -- Low-valence Case (b): `bdryTri i` paired with `bdryTri (spineNextFin i)`.
      have hq := interiorSidePartner_val_bdryTri_one_of_le_nine hk i hb
      rw [congrArg Prod.fst hq, T.retriTetSupport_bdryTri, T.retriTetSupport_bdryTri]
      exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, T.edgeCycleStep_adj_or_eq e i⟩
    · have hk' : 9 < T.valence e := Nat.lt_of_not_ge hk
      have hq := interiorSidePartner_val_bdryTri_one_of_gt_nine hk' i hb
      by_cases htr : spineNextFin i = spineTransBdryIdx hk' (spineSectorOf hk' i)
      · -- Case (c): `bdryTri i` paired with `transTri (spineSectorOf hk' i)`.
        have hq' : (interiorSidePartner ⟨(.bdryTri i, 1), hb⟩).1.1 =
            .transTri (spineSectorOf hk' i) := by
          rw [hq, ite_eq_left_iff.mpr fun h ↦ absurd htr h]
        rw [hq', T.retriTetSupport_bdryTri, T.retriTetSupport_transTri]
        refine ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, ?_⟩
        simpa [htr] using T.edgeCycleStep_adj_or_eq e i
      · -- Case (b): `bdryTri i` paired with `bdryTri (spineNextFin i)`.
        have hq' : (interiorSidePartner ⟨(.bdryTri i, 1), hb⟩).1.1 =
            .bdryTri (spineNextFin i) := by
          rw [hq, ite_eq_right_iff.mpr fun h ↦ absurd h htr]
        rw [hq', T.retriTetSupport_bdryTri, T.retriTetSupport_bdryTri]
        exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, T.edgeCycleStep_adj_or_eq e i⟩
  · by_cases hk : T.valence e ≤ 9
    · -- Low-valence Case (b): `bdryTri i` paired with `bdryTri (spinePrevFin i)`.
      have hq := interiorSidePartner_val_bdryTri_two_of_le_nine hk i hb
      rw [congrArg Prod.fst hq, T.retriTetSupport_bdryTri, T.retriTetSupport_bdryTri]
      exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _,
        T.eq_or_dualGraph_adj_symm (T.edgeCycleStep_prev_adj_or_eq e i)⟩
    · have hk' : 9 < T.valence e := Nat.lt_of_not_ge hk
      have hq := interiorSidePartner_val_bdryTri_two_of_gt_nine hk' i hb
      by_cases htr : i = spineTransBdryIdx hk' (spineSectorOf hk' (spinePrevFin i))
      · -- Case (d): `bdryTri i` paired with `transTri (spineSectorOf hk' (spinePrevFin i))`.
        have hq' : (interiorSidePartner ⟨(.bdryTri i, 2), hb⟩).1.1 =
            .transTri (spineSectorOf hk' (spinePrevFin i)) := by
          rw [hq, ite_eq_left_iff.mpr fun h ↦ absurd htr h]
        rw [hq', T.retriTetSupport_bdryTri, T.retriTetSupport_transTri]
        exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _,
          Or.inl (congrArg (fun j ↦ (T.edgeCycleStep e j).1) htr)⟩
      · -- Case (b): `bdryTri i` paired with `bdryTri (spinePrevFin i)`.
        have hq' : (interiorSidePartner ⟨(.bdryTri i, 2), hb⟩).1.1 =
            .bdryTri (spinePrevFin i) := by
          rw [hq, ite_eq_right_iff.mpr fun h ↦ absurd h htr]
        rw [hq', T.retriTetSupport_bdryTri, T.retriTetSupport_bdryTri]
        exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _,
          T.eq_or_dualGraph_adj_symm (T.edgeCycleStep_prev_adj_or_eq e i)⟩

private lemma exists_support_eq_or_adj_of_interior_transTri (e : T.Edge) (side : Fin 2)
    (l : Fin (spineRingCount (T.valence e))) {s : Fin 3} (hb : ¬ IsBdrySide (.transTri l) s) :
    ∃ σ₁ ∈ T.retriTetSupport ⟨e, side, .transTri l⟩,
      ∃ σ₂ ∈ T.retriTetSupport
        ⟨e, side, (interiorSidePartner ⟨(.transTri l, s), hb⟩).1.1⟩,
        σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂ := by
  let hk := nine_lt_of_spineRingCount_pos l.pos
  let j := spineTransBdryIdx hk l
  rcases fin3_cases_eq s with rfl | rfl | rfl
  · -- Case (d): `transTri l` paired with `bdryTri j`.
    have hq : (interiorSidePartner ⟨(.transTri l, 0), hb⟩).1.1 = .bdryTri j :=
      congrArg Prod.fst (interiorSidePartner_val_transTri_zero l hb)
    rw [hq, T.retriTetSupport_transTri, T.retriTetSupport_bdryTri]
    exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, Or.inl rfl⟩
  · -- Case (e): `transTri l` paired with `wheelTri l`.
    have hq : (interiorSidePartner ⟨(.transTri l, 1), hb⟩).1.1 = .wheelTri l :=
      congrArg Prod.fst (interiorSidePartner_val_transTri_one l hb)
    rw [hq, T.retriTetSupport_transTri, T.retriTetSupport_wheelTri]
    exact ⟨(T.edgeCycleStep e j).1, Set.mem_singleton _,
      (T.edgeCycleStep e (spinePrevFin j)).1,
      ⟨spinePrevFin j, spineSectorOf_prev_spineTransBdryIdx hk l, rfl⟩,
      T.eq_or_dualGraph_adj_symm (T.edgeCycleStep_prev_adj_or_eq e j)⟩
  · -- Case (c): `transTri l` paired with `bdryTri (spinePrevFin j)`.
    have hq : (interiorSidePartner ⟨(.transTri l, 2), hb⟩).1.1 = .bdryTri (spinePrevFin j) :=
      congrArg Prod.fst (interiorSidePartner_val_transTri_two l hb)
    rw [hq, T.retriTetSupport_transTri, T.retriTetSupport_bdryTri]
    exact ⟨_, Set.mem_singleton _, _, Set.mem_singleton _,
      T.eq_or_dualGraph_adj_symm (T.edgeCycleStep_prev_adj_or_eq e j)⟩

private lemma exists_support_eq_or_adj_of_interior_wheelTri (e : T.Edge) (side : Fin 2)
    (l : Fin (spineRingCount (T.valence e))) {s : Fin 3} (hb : ¬ IsBdrySide (.wheelTri l) s) :
    ∃ σ₁ ∈ T.retriTetSupport ⟨e, side, .wheelTri l⟩,
      ∃ σ₂ ∈ T.retriTetSupport
        ⟨e, side, (interiorSidePartner ⟨(.wheelTri l, s), hb⟩).1.1⟩,
        σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂ := by
  let hk := nine_lt_of_spineRingCount_pos l.pos
  let j := spineTransBdryIdx hk l
  rcases fin3_cases_eq s with rfl | rfl | rfl
  · -- Case (e): `wheelTri l` paired with `transTri l`.
    have hq : (interiorSidePartner ⟨(.wheelTri l, 0), hb⟩).1.1 = .transTri l :=
      congrArg Prod.fst (interiorSidePartner_val_wheelTri_zero l hb)
    rw [hq, T.retriTetSupport_wheelTri, T.retriTetSupport_transTri]
    exact ⟨(T.edgeCycleStep e (spinePrevFin j)).1,
      ⟨spinePrevFin j, spineSectorOf_prev_spineTransBdryIdx hk l, rfl⟩,
      (T.edgeCycleStep e j).1, Set.mem_singleton _, T.edgeCycleStep_prev_adj_or_eq e j⟩
  · -- Case (f): `wheelTri l` paired with `wheelTri (spineNextFin l)`.
    have hq : (interiorSidePartner ⟨(.wheelTri l, 1), hb⟩).1.1 = .wheelTri (spineNextFin l) :=
      congrArg Prod.fst (interiorSidePartner_val_wheelTri_one l hb)
    rw [hq, T.retriTetSupport_wheelTri, T.retriTetSupport_wheelTri]
    exact ⟨(T.edgeCycleStep e (spinePrevFin j)).1,
      ⟨spinePrevFin j, spineSectorOf_prev_spineTransBdryIdx hk l, rfl⟩,
      (T.edgeCycleStep e j).1, ⟨j, spineSectorOf_spineTransBdryIdx hk l, rfl⟩,
      T.edgeCycleStep_prev_adj_or_eq e j⟩
  · -- Case (f): `wheelTri l` paired with `wheelTri (spinePrevFin l)`.
    have hq : (interiorSidePartner ⟨(.wheelTri l, 2), hb⟩).1.1 = .wheelTri (spinePrevFin l) :=
      congrArg Prod.fst (interiorSidePartner_val_wheelTri_two l hb)
    let j' := spineTransBdryIdx hk (spinePrevFin l)
    have hj'_mem : spineSectorOf hk j' = l := by
      rw [spineSectorOf_spineTransBdryIdx hk (spinePrevFin l), spineNextFin_spinePrevFin]
    rw [hq, T.retriTetSupport_wheelTri, T.retriTetSupport_wheelTri]
    exact ⟨(T.edgeCycleStep e j').1, ⟨j', hj'_mem, rfl⟩,
      (T.edgeCycleStep e (spinePrevFin j')).1,
      ⟨spinePrevFin j', spineSectorOf_prev_spineTransBdryIdx hk (spinePrevFin l), rfl⟩,
      T.eq_or_dualGraph_adj_symm (T.edgeCycleStep_prev_adj_or_eq e j')⟩

/-- Interior face gluing inside a single spine 2-face pairs tetrahedra whose supports share a
vertex or span an edge of `T.dualGraph`. -/
theorem exists_support_eq_or_adj_of_interiorSidePartner (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) {s : Fin 3} (hb : ¬ IsBdrySide t s) :
    ∃ σ₁ ∈ T.retriTetSupport ⟨e, side, t⟩,
      ∃ σ₂ ∈ T.retriTetSupport ⟨e, side, (interiorSidePartner ⟨(t, s), hb⟩).1.1⟩,
        σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂ := by
  cases t with
  | bdryTri i => exact T.exists_support_eq_or_adj_of_interior_bdryTri e side i hb
  | transTri l => exact T.exists_support_eq_or_adj_of_interior_transTri e side l hb
  | wheelTri l => exact T.exists_support_eq_or_adj_of_interior_wheelTri e side l hb

/-- Every face gluing `T.retriFaceGluing (τ, f)` pairs tetrahedra whose supports share a vertex or
span an edge of `T.dualGraph`. -/
theorem exists_support_eq_or_adj_of_retriFaceGluing (τ : T.RetriTet) (f : Fin 4) :
    ∃ σ₁ ∈ T.retriTetSupport τ,
      ∃ σ₂ ∈ T.retriTetSupport (T.retriFaceGluing (τ, f)).1,
        σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂ := by
  rcases τ with ⟨e, side, t⟩
  cases f using Fin.cases with
  | zero =>
    rcases T.exists_support_eq_of_retriFaceGluing_zero ⟨e, side, t⟩ with ⟨σ₁, h₁, σ₂, h₂, heq⟩
    exact ⟨σ₁, h₁, σ₂, h₂, Or.inl heq⟩
  | succ c =>
    by_cases hb : IsBdrySide t (sideTriVert side c)
    · rcases (isBdrySide_def t _).mp hb with ⟨i, rfl, hc⟩
      exact T.exists_support_eq_or_adj_of_retriFaceGluing_bdry e side i hc
    · rw [T.retriFaceGluing_succ_interior e side t hb]
      exact T.exists_support_eq_or_adj_of_interiorSidePartner e side t hb

/-- Any two adjacent tetrahedra in `T.retriDualGraph` have equal or adjacent support vertices
in `T.dualGraph`. -/
theorem exists_support_eq_or_adj_of_retriDualGraph_adj {τ₁ τ₂ : T.RetriTet}
    (hadj : T.retriDualGraph.Adj τ₁ τ₂) :
    ∃ σ₁ ∈ T.retriTetSupport τ₁, ∃ σ₂ ∈ T.retriTetSupport τ₂,
      σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂ := by
  rcases hadj with ⟨_, f, rfl⟩
  exact T.exists_support_eq_or_adj_of_retriFaceGluing τ₁ f

/-- Every edge of `T.retriDualGraph` is covered by some expanded bag `T.expandRetriBags B ν`. -/
theorem retriDualGraph_exists_bag {I : Type*} {Tree : SimpleGraph I} {B : I → Set Tet}
    (hTD : T.dualGraph.IsTreeDecomposition Tree B) {τ₁ τ₂ : T.RetriTet}
    (hadj : T.retriDualGraph.Adj τ₁ τ₂) :
    ∃ ν : I, τ₁ ∈ T.expandRetriBags B ν ∧ τ₂ ∈ T.expandRetriBags B ν := by
  rcases T.exists_support_eq_or_adj_of_retriDualGraph_adj hadj with
    ⟨σ₁, hσ₁, σ₂, hσ₂, rfl | hadj'⟩
  · rcases hTD.exists_mem_of_vertex σ₁ with ⟨ν, hν⟩
    exact ⟨ν, ⟨σ₁, hν, hσ₁⟩, ⟨σ₁, hν, hσ₂⟩⟩
  · rcases hTD.exists_bag_of_adj hadj' with ⟨ν, hν₁, hν₂⟩
    exact ⟨ν, ⟨σ₁, hν₁, hσ₁⟩, ⟨σ₂, hν₂, hσ₂⟩⟩

/-! ### 4. Valid Tree Decomposition of the Retriangulation (Claim 11) -/

/-- Expanding a tree decomposition of `T.dualGraph` along `T.retriTetSupport` produces a valid
tree decomposition of `T.retriDualGraph`. -/
theorem isTreeDecomposition_retriDualGraph {I : Type*} {Tree : SimpleGraph I} {B : I → Set Tet}
    (hTD : T.dualGraph.IsTreeDecomposition Tree B) :
    T.retriDualGraph.IsTreeDecomposition Tree (T.expandRetriBags B) := by
  rw [SimpleGraph.isTreeDecomposition_iff]
  refine ⟨hTD.isTree, ?_, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun τ ↦ ?_
    rcases T.retriTetSupport_nonempty τ with ⟨σ, hσ⟩
    rcases hTD.exists_mem_of_vertex σ with ⟨ν, hν⟩
    exact Set.mem_iUnion.mpr ⟨ν, σ, hν, hσ⟩
  · intro τ₁ τ₂ hadj
    exact T.retriDualGraph_exists_bag hTD hadj
  · intro τ
    have hfib : {ν : I | τ ∈ T.expandRetriBags B ν} =
        SimpleGraph.bagFiber B (T.retriTetSupport τ) := by
      ext ν
      simp [SimpleGraph.mem_bagFiber_iff, Set.Nonempty]
    rw [hfib]
    exact hTD.preconnected_bagFiber (T.preconnected_induce_retriTetSupport τ)

/-! ### 5. Bag-Size Bound (Claim 12) and Treewidth Bound (Lemma 10) -/

/-- Finite set of retriangulation tetrahedra whose support contains `σ : Tet`. -/
noncomputable def retriTetsOf (σ : Tet) : Finset T.RetriTet := by
  classical exact Finset.univ.filter (fun τ ↦ σ ∈ T.retriTetSupport τ)

@[simp, grind =] lemma mem_retriTetsOf_iff {σ : Tet} {τ : T.RetriTet} :
    τ ∈ T.retriTetsOf σ ↔ σ ∈ T.retriTetSupport τ := by
  unfold retriTetsOf
  classical simp

/-- Each original tetrahedron belongs to the support of at most `36` retriangulation tetrahedra
(`6` incident model edges $\times$ `2` sides $\times$ `3` triangle kinds). -/
theorem card_retriTetsOf_le (σ : Tet) : (T.retriTetsOf σ).card ≤ 36 := by
  classical
  have hslot : ∀ τ : T.RetriTet, τ ∈ T.retriTetsOf σ →
      ∃ (kind : Fin 3) (i : Fin (T.valence τ.edge)),
        (T.edgeCycleStep τ.edge i).1 = σ ∧
        ((kind = 0 ∧ τ.tri = .bdryTri i) ∨
         (kind = 1 ∧ ∃ l : Fin (spineRingCount (T.valence τ.edge)),
            τ.tri = .transTri l ∧
              spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l = i) ∨
         (kind = 2 ∧ ∃ l : Fin (spineRingCount (T.valence τ.edge)),
            τ.tri = .wheelTri l ∧
              spineSectorOf (nine_lt_of_spineRingCount_pos l.pos) i = l)) := by
    rintro ⟨e, side, t⟩ hτ
    rw [T.mem_retriTetsOf_iff] at hτ
    cases t with
    | bdryTri i =>
      rw [T.retriTetSupport_bdryTri, Set.mem_singleton_iff] at hτ
      exact ⟨0, i, hτ.symm, Or.inl ⟨rfl, rfl⟩⟩
    | transTri l =>
      rw [T.retriTetSupport_transTri, Set.mem_singleton_iff] at hτ
      exact ⟨1, spineTransBdryIdx (nine_lt_of_spineRingCount_pos l.pos) l, hτ.symm,
        Or.inr (Or.inl ⟨rfl, l, rfl, rfl⟩)⟩
    | wheelTri l =>
      rw [T.retriTetSupport_wheelTri] at hτ
      rcases hτ with ⟨i, hi, hσ⟩
      exact ⟨2, i, hσ, Or.inr (Or.inr ⟨rfl, l, rfl, hi⟩)⟩
  let f : {τ : T.RetriTet // τ ∈ T.retriTetsOf σ} → Fin 3 × Fin 2 × ModelEdge := fun x ↦
    let h := hslot x.1 x.2
    let kind := h.choose
    let i := h.choose_spec.choose
    (kind, x.1.side, (T.edgeCycleStep x.1.edge i).2.toModelEdge)
  have hf : Function.Injective f := by
    rintro ⟨⟨e₁, s₁, t₁⟩, hx₁⟩ ⟨⟨e₂, s₂, t₂⟩, hx₂⟩ hEq
    dsimp only [f] at hEq
    set h₁ := hslot ⟨e₁, s₁, t₁⟩ hx₁
    set h₂ := hslot ⟨e₂, s₂, t₂⟩ hx₂
    set k₁ := h₁.choose
    set k₂ := h₂.choose
    set i₁ := h₁.choose_spec.choose
    set i₂ := h₂.choose_spec.choose
    have hk_eq : k₁ = k₂ := congrArg Prod.fst hEq
    have hs_eq : s₁ = s₂ := congrArg (fun p ↦ p.2.1) hEq
    have hm_eq : (T.edgeCycleStep e₁ i₁).2.toModelEdge = (T.edgeCycleStep e₂ i₂).2.toModelEdge :=
      congrArg (fun p ↦ p.2.2) hEq
    have hslot_eq : (⟨e₁, i₁⟩ : Σ e : T.Edge, Fin (T.valence e)) = ⟨e₂, i₂⟩ := by
      rw [← T.edgeSlotOf_eq_of_step h₁.choose_spec.choose_spec.1 rfl, hm_eq,
        T.edgeSlotOf_eq_of_step h₂.choose_spec.choose_spec.1 rfl]
    have he_eq : e₁ = e₂ := congrArg Sigma.fst hslot_eq
    subst he_eq
    subst hs_eq
    have hi_eq : i₁ = i₂ := eq_of_heq (Sigma.mk.inj_iff.mp hslot_eq).2
    have ht_eq : t₁ = t₂ := by
      rcases h₁.choose_spec.choose_spec.2 with
        ⟨hk1, ht1⟩ | ⟨hk1, l₁, ht1, hl₁⟩ | ⟨hk1, l₁, ht1, hl₁⟩ <;>
      rcases h₂.choose_spec.choose_spec.2 with
        ⟨hk2, ht2⟩ | ⟨hk2, l₂, ht2, hl₂⟩ | ⟨hk2, l₂, ht2, hl₂⟩
      · exact (ht1.trans (congrArg SpineFaceTri.bdryTri hi_eq)).trans ht2.symm
      · exact absurd (hk1.symm.trans (hk_eq.trans hk2)) (by decide)
      · exact absurd (hk1.symm.trans (hk_eq.trans hk2)) (by decide)
      · exact absurd (hk1.symm.trans (hk_eq.trans hk2)) (by decide)
      · have hl : l₁ = l₂ :=
          spineTransBdryIdx_injective (nine_lt_of_spineRingCount_pos l₁.pos)
            (hl₁.trans (hi_eq.trans hl₂.symm))
        exact (ht1.trans (congrArg SpineFaceTri.transTri hl)).trans ht2.symm
      · exact absurd (hk1.symm.trans (hk_eq.trans hk2)) (by decide)
      · exact absurd (hk1.symm.trans (hk_eq.trans hk2)) (by decide)
      · exact absurd (hk1.symm.trans (hk_eq.trans hk2)) (by decide)
      · have hl : l₁ = l₂ := hl₁.symm.trans ((congrArg (spineSectorOf _) hi_eq).trans hl₂)
        exact (ht1.trans (congrArg SpineFaceTri.wheelTri hl)).trans ht2.symm
    exact Subtype.ext (congrArg (RetriTet.mk e₁ s₁) ht_eq)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, card_modelEdge] at hcard
  exact hcard

/-- Expanding a width-`k` tree decomposition of `T.dualGraph` yields a tree decomposition of
`T.retriDualGraph` of width at most `36 * (k + 1) - 1`. -/
theorem isTreeDecompositionOfWidthLe_retriDualGraph {I : Type*} {Tree : SimpleGraph I}
    {B : I → Set Tet} {k : ℕ} (h : T.dualGraph.IsTreeDecompositionOfWidthLe Tree B k) :
    T.retriDualGraph.IsTreeDecompositionOfWidthLe Tree (T.expandRetriBags B)
      (36 * (k + 1) - 1) := by
  rw [SimpleGraph.isTreeDecompositionOfWidthLe_iff] at h ⊢
  refine ⟨T.isTreeDecomposition_retriDualGraph h.1, fun ν ↦ ⟨Set.toFinite _, ?_⟩⟩
  rcases h.2 ν with ⟨hfin, hcard⟩
  let s : Finset Tet := hfin.toFinset
  have hbag : T.expandRetriBags B ν = ((s.biUnion T.retriTetsOf : Finset T.RetriTet) : Set _) := by
    ext τ
    simp only [mem_expandRetriBags_iff, Finset.mem_coe, Finset.mem_biUnion,
      Set.Finite.mem_toFinset, mem_retriTetsOf_iff, s]
  rw [hbag, Set.ncard_coe_finset]
  have hs_card : s.card ≤ k + 1 := by
    simpa [s, Set.ncard_eq_toFinset_card (B ν) hfin] using hcard
  calc (s.biUnion T.retriTetsOf).card
      ≤ ∑ σ ∈ s, (T.retriTetsOf σ).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ ∈ s, 36 := Finset.sum_le_sum fun σ _ ↦ T.card_retriTetsOf_le σ
    _ = s.card * 36 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (k + 1) * 36 := Nat.mul_le_mul_right 36 hs_card
    _ = 36 * (k + 1) - 1 + 1 := by omega

/-- Treewidth upper bound for the retriangulation dual graph:
$\mathrm{tw}(\Gamma(\mathcal{T}^\ast)) \le 36\,\mathrm{tw}(\mathcal{T}) + 35$. -/
theorem treewidth_retriDualGraph_le :
    T.retriDualGraph.treewidth ≤ 36 * T.treewidth + 35 := by
  have htw : T.dualGraph.HasTreewidthLe T.treewidth := T.dualGraph.hasTreewidthLe_treewidth
  rcases SimpleGraph.hasTreewidthLe_iff.mp htw with ⟨n, Tree, B, hTD⟩
  have hretri := T.isTreeDecompositionOfWidthLe_retriDualGraph hTD
  have hle : T.retriDualGraph.HasTreewidthLe (36 * (T.treewidth + 1) - 1) :=
    SimpleGraph.hasTreewidthLe_iff.mpr ⟨n, Tree, T.expandRetriBags B, hretri⟩
  exact (SimpleGraph.treewidth_le_iff.mpr hle).trans (by omega)

/-- Strict treewidth upper bound for the retriangulation dual graph:
$\mathrm{tw}(\Gamma(\mathcal{T}^\ast)) < 36\,(\mathrm{tw}(\mathcal{T}) + 1)$. -/
theorem treewidth_retriDualGraph_lt :
    T.retriDualGraph.treewidth < 36 * (T.treewidth + 1) := by
  have hle := T.treewidth_retriDualGraph_le
  omega

/-- Every nonempty triangulation has a retriangulation dual graph of treewidth at least `1`,
because opposite sides of any boundary spine triangle are distinct and adjacent across face `0`. -/
theorem retriDualGraph_treewidth_pos [Nonempty Tet] : 1 ≤ T.retriDualGraph.treewidth := by
  let σ₀ : Tet := Classical.arbitrary Tet
  let e₀ : T.Edge := T.edgeQuot (σ₀, (⟨0, 1, by decide⟩ : DirectedModelEdge).toModelEdge)
  let i₀ : Fin (T.valence e₀) := ⟨0, T.valence_pos e₀⟩
  let τ₀ : T.RetriTet := ⟨e₀, 0, .bdryTri i₀⟩
  let τ₁ : T.RetriTet := ⟨e₀, 1, .bdryTri i₀⟩
  have hne : τ₀ ≠ τ₁ := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg RetriTet.side h)
  have hadj : T.retriDualGraph.Adj τ₀ τ₁ := by
    refine ⟨hne, 0, ?_⟩
    rw [T.retriFaceGluing_zero]
    rfl
  have hnbot : T.retriDualGraph ≠ ⊥ := by
    intro hbot
    rw [hbot] at hadj
    exact hadj
  have htw_ne : T.retriDualGraph.treewidth ≠ 0 :=
    mt SimpleGraph.treewidth_eq_zero_iff.mp hnbot
  omega

end Triangulation3D

/-! ### 6. Concrete $\mathrm{tw} = 0$ Discrepancy Witness for Theorem 6 -/

/-- On `oneTetTriangulation`, the retriangulation dual graph has treewidth at least `1`. -/
theorem oneTetTriangulation_retriDualGraph_treewidth_pos :
    1 ≤ oneTetTriangulation.retriDualGraph.treewidth :=
  oneTetTriangulation.retriDualGraph_treewidth_pos

/-- Counterexample showing that the multiplicative bound $\mathrm{tw}(\mathcal{T}^\ast) \le
36\,\mathrm{tw}(\mathcal{T})$ fails at $\mathrm{tw} = 0$ on `oneTetTriangulation`, whereas the
sharp bound $\mathrm{tw}(\mathcal{T}^\ast) < 36\,(\mathrm{tw}(\mathcal{T}) + 1)$ holds. -/
theorem not_oneTetTriangulation_retriDualGraph_treewidth_le_36_mul :
    ¬ (oneTetTriangulation.retriDualGraph.treewidth ≤ 36 * oneTetTriangulation.treewidth) := by
  have hpos := oneTetTriangulation_retriDualGraph_treewidth_pos
  rw [oneTetTriangulation_treewidth]
  omega

end Papers.arxiv_2512_05779
