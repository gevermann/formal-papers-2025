module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SourcesBase
public import Papers.arxiv_2504_04639.GridCoords1D
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Coordinate Finders for the Grid `Γ` and Super-Grid `Γ^+`

This module provides `rawRelVerts`, `rawRelEdges`, and `gridCoordsPoly` (built on
`GridCoords1D.solve1DUnary`), computing small homomorphisms into the 2D grid `Γ` in polynomial
time.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section GridCoordFinders

/-! ### Grid Coordinate Finder `gridCoordsPoly` -/

/-- Extract the list of edges (capped by `I.size`) for a binary relation symbol. -/
def rawRelEdges {sig : RelSig} (R : sig.Sym) (I : FinRelStruct sig) : List (ℕ × ℕ) :=
  ((finRelStructToRaw I).2.getD (FinEnum.equiv R).val []).map fun t =>
    (min I.size (t.getD 0 0), min I.size (t.getD 1 0))

/-- Extract the list of vertices (capped by `I.size`) for a unary relation symbol. -/
def rawRelVerts {sig : RelSig} (R : sig.Sym) (I : FinRelStruct sig) : List ℕ :=
  ((finRelStructToRaw I).2.getD (FinEnum.equiv R).val []).map fun t => min I.size (t.getD 0 0)

/-- Extracting unary relation vertices in unary encoding runs in polynomial time. -/
theorem computableInPolyTime_rawRelVerts {sig : RelSig} (R : sig.Sym) :
    ComputableInPolyTime (rawRelVerts R) (encFinRelStruct sig) (encList encUnary) := by
  change ComputableInPolyTime (fun I : FinRelStruct sig =>
    ((finRelStructToRaw I).2.getD (FinEnum.equiv R).val []).map fun t => min I.size (t.getD 0 0))
    (encFinRelStruct sig) (encList encUnary)
  have hraw : ComputableInPolyTime (finRelStructToRaw (sig := sig))
      (encFinRelStruct sig) (encPair encUnary (encList (encList (encList encNat)))) :=
    ComputableInPolyTime.of_eq fun I => (encFinRelStruct_apply sig I).symm
  have hrel : ComputableInPolyTime
      (fun I : FinRelStruct sig => (finRelStructToRaw I).2.getD (FinEnum.equiv R).val [])
      (encFinRelStruct sig) (encList (encList encNat)) :=
    (ComputableInPolyTime.listGetD []).comp
      (((ComputableInPolyTime.snd _ _).comp hraw).prod (ComputableInPolyTime.const _))
  have hN : ComputableInPolyTime (fun I : FinRelStruct sig => I.size)
      (encFinRelStruct sig) encUnary :=
    ((ComputableInPolyTime.fst _ _).comp hraw).of_enc_eq fun I =>
      congrArg encUnary (finRelStructToRaw_fst I).symm
  refine ComputableInPolyTime.mapWithInput hrel ?_
  have h0 : ComputableInPolyTime (fun p : FinRelStruct sig × List ℕ => p.2.getD 0 0)
      (encPair (encFinRelStruct sig) (encList encNat)) encNat :=
    (ComputableInPolyTime.listGetD 0).comp
      ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const 0))
  exact ComputableInPolyTime.binary_min_unary' (hN.comp (ComputableInPolyTime.fst _ _)) h0

/-- Extracting binary relation edges in unary encoding runs in polynomial time. -/
theorem computableInPolyTime_rawRelEdges {sig : RelSig} (R : sig.Sym) :
    ComputableInPolyTime (rawRelEdges R) (encFinRelStruct sig)
      (encList (encPair encUnary encUnary)) := by
  change ComputableInPolyTime (fun I : FinRelStruct sig =>
    ((finRelStructToRaw I).2.getD (FinEnum.equiv R).val []).map fun t =>
      (min I.size (t.getD 0 0), min I.size (t.getD 1 0)))
    (encFinRelStruct sig) (encList (encPair encUnary encUnary))
  have hraw : ComputableInPolyTime (finRelStructToRaw (sig := sig))
      (encFinRelStruct sig) (encPair encUnary (encList (encList (encList encNat)))) :=
    ComputableInPolyTime.of_eq fun I => (encFinRelStruct_apply sig I).symm
  have hrel : ComputableInPolyTime
      (fun I : FinRelStruct sig => (finRelStructToRaw I).2.getD (FinEnum.equiv R).val [])
      (encFinRelStruct sig) (encList (encList encNat)) :=
    (ComputableInPolyTime.listGetD []).comp
      (((ComputableInPolyTime.snd _ _).comp hraw).prod (ComputableInPolyTime.const _))
  have hN : ComputableInPolyTime (fun I : FinRelStruct sig => I.size)
      (encFinRelStruct sig) encUnary :=
    ((ComputableInPolyTime.fst _ _).comp hraw).of_enc_eq fun I =>
      congrArg encUnary (finRelStructToRaw_fst I).symm
  refine ComputableInPolyTime.mapWithInput hrel ?_
  have h0 : ComputableInPolyTime (fun p : FinRelStruct sig × List ℕ => p.2.getD 0 0)
      (encPair (encFinRelStruct sig) (encList encNat)) encNat :=
    (ComputableInPolyTime.listGetD 0).comp
      ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const 0))
  have h1 : ComputableInPolyTime (fun p : FinRelStruct sig × List ℕ => p.2.getD 1 0)
      (encPair (encFinRelStruct sig) (encList encNat)) encNat :=
    (ComputableInPolyTime.listGetD 0).comp
      ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const 1))
  exact (ComputableInPolyTime.binary_min_unary' (hN.comp (ComputableInPolyTime.fst _ _)) h0).prod
    (ComputableInPolyTime.binary_min_unary' (hN.comp (ComputableInPolyTime.fst _ _)) h1)

/-- Characterization of `rawRelVerts R I` for a unary relation symbol `R`. -/
theorem mem_rawRelVerts_iff {sig : RelSig} (R : sig.Sym) (har : (sig.ar R : ℕ) = 1)
    (I : FinRelStruct sig) (v : ℕ) :
    v ∈ rawRelVerts R I ↔ ∃ t ∈ I.rels R, (t ⟨0, by omega⟩).val = v := by
  have htbl : (finRelStructToRaw I).2.getD (FinEnum.equiv R).val [] =
      (I.rels R).map fun t => (List.finRange (sig.ar R)).map fun j => (t j).val := by
    rw [finRelStructToRaw_snd, List.getD_eq_getElem _ _ (by simp [(FinEnum.equiv R).isLt]),
      List.getElem_map]
    have hR : FinEnum.equiv.symm ((List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv R).val]'(by
        simp [(FinEnum.equiv R).isLt])) = R := by
      simp [List.getElem_finRange]
    rw [hR]
  simp only [rawRelVerts, htbl, List.mem_map]
  constructor
  · rintro ⟨l, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    have h0 : 0 < ((List.finRange (sig.ar R)).map fun j => (t j).val).length := by simp [har]
    rw [List.getD_eq_getElem _ _ h0]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact (Nat.min_eq_right (le_of_lt (t _).isLt)).symm
  · rintro ⟨t, ht, rfl⟩
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    have h0 : 0 < ((List.finRange (sig.ar R)).map fun j => (t j).val).length := by simp [har]
    rw [List.getD_eq_getElem _ _ h0]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact Nat.min_eq_right (le_of_lt (t _).isLt)

/-- Characterization of `rawRelEdges R I` for a binary relation symbol `R`. -/
theorem mem_rawRelEdges_iff {sig : RelSig} (R : sig.Sym) (har : (sig.ar R : ℕ) = 2)
    (I : FinRelStruct sig) (e : ℕ × ℕ) :
    e ∈ rawRelEdges R I ↔
      ∃ t ∈ I.rels R, (t ⟨0, by omega⟩).val = e.1 ∧ (t ⟨1, by omega⟩).val = e.2 := by
  have htbl : (finRelStructToRaw I).2.getD (FinEnum.equiv R).val [] =
      (I.rels R).map fun t => (List.finRange (sig.ar R)).map fun j => (t j).val := by
    rw [finRelStructToRaw_snd, List.getD_eq_getElem _ _ (by simp [(FinEnum.equiv R).isLt]),
      List.getElem_map]
    have hR : FinEnum.equiv.symm ((List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv R).val]'(by
        simp [(FinEnum.equiv R).isLt])) = R := by
      simp [List.getElem_finRange]
    rw [hR]
  simp only [rawRelEdges, htbl, List.mem_map]
  constructor
  · rintro ⟨l, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_, ?_⟩
    · have h0 : 0 < ((List.finRange (sig.ar R)).map fun j => (t j).val).length := by simp [har]
      rw [List.getD_eq_getElem _ _ h0]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      exact (Nat.min_eq_right (le_of_lt (t _).isLt)).symm
    · have h1 : 1 < ((List.finRange (sig.ar R)).map fun j => (t j).val).length := by simp [har]
      rw [List.getD_eq_getElem _ _ h1]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      exact (Nat.min_eq_right (le_of_lt (t _).isLt)).symm
  · rintro ⟨t, ht, h0, h1⟩
    refine ⟨_, ⟨t, ht, rfl⟩, Prod.ext ?_ ?_⟩
    · have hlt0 : 0 < ((List.finRange (sig.ar R)).map fun j => (t j).val).length := by simp [har]
      rw [List.getD_eq_getElem _ _ hlt0]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      rw [Nat.min_eq_right (le_of_lt (t _).isLt)]; exact h0
    · have hlt1 : 1 < ((List.finRange (sig.ar R)).map fun j => (t j).val).length := by simp [har]
      rw [List.getD_eq_getElem _ _ hlt1]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      rw [Nat.min_eq_right (le_of_lt (t _).isLt)]; exact h1

/-- Polynomial-time 2D grid coordinate finder returning unary coordinates `(x_v, y_v)` for every
vertex `v < I.size`. -/
def gridCoordsPoly (I : FinRelStruct gridSig) : List (ℕ × ℕ) :=
  let ox := solve1DUnary
    (I.size, rawRelVerts GridSym.O I, rawRelEdges GridSym.E2 I, rawRelEdges GridSym.E1 I)
  let oy := solve1DUnary
    (I.size, rawRelVerts GridSym.O I, rawRelEdges GridSym.E1 I, rawRelEdges GridSym.E2 I)
  (List.range I.size).map fun v => (ox.getD v 1, oy.getD v 1)

/-- `gridCoordsPoly` runs in polynomial time with unary coordinate output. -/
theorem computableInPolyTime_gridCoordsPoly :
    ComputableInPolyTime gridCoordsPoly (encFinRelStruct gridSig)
      (encList (encPair encUnary encUnary)) := by
  unfold gridCoordsPoly
  have hraw : ComputableInPolyTime (finRelStructToRaw (sig := gridSig))
      (encFinRelStruct gridSig) (encPair encUnary (encList (encList (encList encNat)))) :=
    ComputableInPolyTime.of_eq fun I => (encFinRelStruct_apply gridSig I).symm
  have hN : ComputableInPolyTime (fun I : FinRelStruct gridSig => I.size)
      (encFinRelStruct gridSig) encUnary :=
    ((ComputableInPolyTime.fst _ _).comp hraw).of_enc_eq fun I =>
      congrArg encUnary (finRelStructToRaw_fst I).symm
  have hO := computableInPolyTime_rawRelVerts (sig := gridSig) GridSym.O
  have hE1 := computableInPolyTime_rawRelEdges (sig := gridSig) GridSym.E1
  have hE2 := computableInPolyTime_rawRelEdges (sig := gridSig) GridSym.E2
  have hox : ComputableInPolyTime
      (fun I : FinRelStruct gridSig =>
        solve1DUnary (I.size, rawRelVerts GridSym.O I, rawRelEdges GridSym.E2 I,
          rawRelEdges GridSym.E1 I))
      (encFinRelStruct gridSig) (encList encUnary) :=
    computableInPolyTime_solve1DUnary.comp (hN.prod (hO.prod (hE2.prod hE1)))
  have hoy : ComputableInPolyTime
      (fun I : FinRelStruct gridSig =>
        solve1DUnary (I.size, rawRelVerts GridSym.O I, rawRelEdges GridSym.E1 I,
          rawRelEdges GridSym.E2 I))
      (encFinRelStruct gridSig) (encList encUnary) :=
    computableInPolyTime_solve1DUnary.comp (hN.prod (hO.prod (hE1.prod hE2)))
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
  have hoxP := hox.comp (ComputableInPolyTime.fst (encFinRelStruct gridSig) encUnary)
  have hoyP := hoy.comp (ComputableInPolyTime.fst (encFinRelStruct gridSig) encUnary)
  have hvP := ComputableInPolyTime.snd (encFinRelStruct gridSig) encUnary
  exact (ComputableInPolyTime.listGetDWithInput hoxP hvP 1).prod
    (ComputableInPolyTime.listGetDWithInput hoyP hvP 1)

private theorem gridHomOf1D (I : FinRelStruct gridSig) (ox oy : List ℕ)
    (hoxLen : ox.length = I.size) (hoyLen : oy.length = I.size)
    (hoxPos : ∀ v < I.size, 1 ≤ ox.getD v 0) (hoyPos : ∀ v < I.size, 1 ≤ oy.getD v 0)
    (hOx : ∀ u ∈ rawRelVerts GridSym.O I, ox.getD u 0 = 1)
    (hOy : ∀ u ∈ rawRelVerts GridSym.O I, oy.getD u 0 = 1)
    (hE1x : ∀ e ∈ rawRelEdges GridSym.E1 I, ox.getD e.2 0 = ox.getD e.1 0 + 1)
    (hE1y : ∀ e ∈ rawRelEdges GridSym.E1 I, oy.getD e.2 0 = oy.getD e.1 0)
    (hE2x : ∀ e ∈ rawRelEdges GridSym.E2 I, ox.getD e.2 0 = ox.getD e.1 0)
    (hE2y : ∀ e ∈ rawRelEdges GridSym.E2 I, oy.getD e.2 0 = oy.getD e.1 0 + 1) :
    ∃ F : RelHom I.toRelStruct gridStruct,
      ∀ v : Fin I.size, (F.toFun v).fst.val = ox.getD v.val 0 ∧
        (F.toFun v).snd.val = oy.getD v.val 0 := by
  have _ := hoxLen; have _ := hoyLen
  refine ⟨⟨fun v => ⟨⟨ox.getD v.val 0, hoxPos v.val v.isLt⟩,
      ⟨oy.getD v.val 0, hoyPos v.val v.isLt⟩⟩, ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
  intro R t ht
  cases R with
  | O =>
    have hu : (t 0).val ∈ rawRelVerts GridSym.O I :=
      (mem_rawRelVerts_iff GridSym.O rfl I _).mpr ⟨t, ht, rfl⟩
    exact congrArg₂ GridPt.mk (PNat.eq (hOx _ hu)) (PNat.eq (hOy _ hu))
  | E1 =>
    have he : ((t 0).val, (t 1).val) ∈ rawRelEdges GridSym.E1 I :=
      (mem_rawRelEdges_iff GridSym.E1 rfl I _).mpr ⟨t, ht, rfl, rfl⟩
    exact congrArg₂ GridPt.mk (PNat.eq (hE1x _ he)) (PNat.eq (hE1y _ he))
  | E2 =>
    have he : ((t 0).val, (t 1).val) ∈ rawRelEdges GridSym.E2 I :=
      (mem_rawRelEdges_iff GridSym.E2 rfl I _).mpr ⟨t, ht, rfl, rfl⟩
    exact congrArg₂ GridPt.mk (PNat.eq (hE2x _ he)) (PNat.eq (hE2y _ he))

/-- Whenever `I → Γ`, `gridCoordsPoly I` yields a valid homomorphism `I → Γ` with all coordinates
in `{1, ..., 2 * I.size + 1}`. -/
theorem gridCoordsPoly_spec (I : FinRelStruct gridSig) (h : HasHom I.toRelStruct gridStruct) :
    let res := gridCoordsPoly I
    res.length = I.size ∧
    (∀ v < I.size, 1 ≤ (res.getD v (1, 1)).1 ∧ (res.getD v (1, 1)).1 ≤ 2 * I.size + 1 ∧
      1 ≤ (res.getD v (1, 1)).2 ∧ (res.getD v (1, 1)).2 ≤ 2 * I.size + 1) ∧
    (∃ F : RelHom I.toRelStruct gridStruct,
      ∀ v : Fin I.size, (F.toFun v).fst.val = (res.getD v.val (1, 1)).1 ∧
        (F.toFun v).snd.val = (res.getD v.val (1, 1)).2) := by
  obtain ⟨H⟩ := h
  have hOlt : ∀ u ∈ rawRelVerts GridSym.O I, u < I.size := by
    intro u hu; obtain ⟨t, _, rfl⟩ := (mem_rawRelVerts_iff GridSym.O rfl I u).mp hu
    exact (t _).isLt
  have hE1lt : ∀ e ∈ rawRelEdges GridSym.E1 I, e.1 < I.size ∧ e.2 < I.size := by
    intro e he; obtain ⟨t, _, h1, h2⟩ := (mem_rawRelEdges_iff GridSym.E1 rfl I e).mp he
    rw [← h1, ← h2]; exact ⟨(t _).isLt, (t _).isLt⟩
  have hE2lt : ∀ e ∈ rawRelEdges GridSym.E2 I, e.1 < I.size ∧ e.2 < I.size := by
    intro e he; obtain ⟨t, _, h1, h2⟩ := (mem_rawRelEdges_iff GridSym.E2 rfl I e).mp he
    rw [← h1, ← h2]; exact ⟨(t _).isLt, (t _).isLt⟩
  let Hx (v : ℕ) : ℕ+ := if hv : v < I.size then (H.toFun ⟨v, hv⟩).fst else 1
  let Hy (v : ℕ) : ℕ+ := if hv : v < I.size then (H.toFun ⟨v, hv⟩).snd else 1
  have hsx := solve1DUnary_spec
    (I.size, rawRelVerts GridSym.O I, rawRelEdges GridSym.E2 I, rawRelEdges GridSym.E1 I)
    hOlt hE2lt hE1lt Hx
    (fun u hu => by
      obtain ⟨t, ht, rfl⟩ := (mem_rawRelVerts_iff GridSym.O rfl I u).mp hu
      have hm : H.toFun (t 0) = ⟨1, 1⟩ := H.map_rel GridSym.O t ht
      simp only [Hx, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 0)).fst.val = 1
      rw [hm]; rfl)
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff GridSym.E2 rfl I e).mp he
      have hm : H.toFun (t 1) = ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd + 1⟩ :=
        H.map_rel GridSym.E2 t ht
      simp only [Hx, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).fst.val = (H.toFun (t 0)).fst.val
      rw [hm])
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff GridSym.E1 rfl I e).mp he
      have hm : H.toFun (t 1) = ⟨(H.toFun (t 0)).fst + 1, (H.toFun (t 0)).snd⟩ :=
        H.map_rel GridSym.E1 t ht
      simp only [Hx, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).fst.val = (H.toFun (t 0)).fst.val + 1
      rw [hm]; rfl)
  have hsy := solve1DUnary_spec
    (I.size, rawRelVerts GridSym.O I, rawRelEdges GridSym.E1 I, rawRelEdges GridSym.E2 I)
    hOlt hE1lt hE2lt Hy
    (fun u hu => by
      obtain ⟨t, ht, rfl⟩ := (mem_rawRelVerts_iff GridSym.O rfl I u).mp hu
      have hm : H.toFun (t 0) = ⟨1, 1⟩ := H.map_rel GridSym.O t ht
      simp only [Hy, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 0)).snd.val = 1
      rw [hm]; rfl)
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff GridSym.E1 rfl I e).mp he
      have hm : H.toFun (t 1) = ⟨(H.toFun (t 0)).fst + 1, (H.toFun (t 0)).snd⟩ :=
        H.map_rel GridSym.E1 t ht
      simp only [Hy, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).snd.val = (H.toFun (t 0)).snd.val
      rw [hm])
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff GridSym.E2 rfl I e).mp he
      have hm : H.toFun (t 1) = ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd + 1⟩ :=
        H.map_rel GridSym.E2 t ht
      simp only [Hy, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).snd.val = (H.toFun (t 0)).snd.val + 1
      rw [hm]; rfl)
  have hget : ∀ v < I.size, (gridCoordsPoly I).getD v (1, 1) =
      ((solve1DUnary (I.size, rawRelVerts GridSym.O I, rawRelEdges GridSym.E2 I,
        rawRelEdges GridSym.E1 I)).getD v 0,
       (solve1DUnary (I.size, rawRelVerts GridSym.O I, rawRelEdges GridSym.E1 I,
        rawRelEdges GridSym.E2 I)).getD v 0) := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simp [gridCoordsPoly, hv])]
    simp only [gridCoordsPoly, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by rw [hsx.1]; exact hv),
      List.getD_eq_getElem _ _ (by rw [hsy.1]; exact hv),
      List.getD_eq_getElem _ _ (by rw [hsx.1]; exact hv),
      List.getD_eq_getElem _ _ (by rw [hsy.1]; exact hv)]
  obtain ⟨F, hF⟩ := gridHomOf1D I _ _ hsx.1 hsy.1
    (fun v hv => (hsx.2.1 v hv).1) (fun v hv => (hsy.2.1 v hv).1)
    hsx.2.2.1 hsy.2.2.1 hsx.2.2.2.2 hsy.2.2.2.1 hsx.2.2.2.1 hsy.2.2.2.2
  refine ⟨by simp [gridCoordsPoly], fun v hv => by
      rw [hget v hv]
      exact ⟨(hsx.2.1 v hv).1, (hsx.2.1 v hv).2, (hsy.2.1 v hv).1, (hsy.2.1 v hv).2⟩,
    ⟨F, fun v => by rw [hget v.val v.isLt]; exact hF v⟩⟩

end GridCoordFinders
end Papers.arxiv_2504_04639
