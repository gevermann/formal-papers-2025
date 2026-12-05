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
public import Papers.arxiv_2504_04639.GridCoords
public import Papers.arxiv_2504_04639.SuperGridCoords1DSpec
public import Papers.arxiv_2504_04639.PatternBuilder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time 3D Super-Grid Coordinate Finder (`superGridCoordsPoly`)

This module combines `GridCoords.rawRelVerts`/`rawRelEdges` with `SuperGridCoords1D.solve1DBinary`
to build `superGridCoordsPoly`, a polynomial-time algorithm computing binary coordinates
`(x_v, y_v, z_v)` bounded by `6 * (I.size + 1) * 2 ^ (3 * I.size + 2)` defining a valid
homomorphism `I → Γ^+` whenever `HasHom I.toRelStruct superGridStruct` holds.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section SuperGridCoordFinders

/-- Polynomial-time 3D super-grid coordinate finder returning binary triples `(x_v, (y_v, z_v))`
for every vertex `v < I.size`. -/
def superGridCoordsPoly (I : FinRelStruct superGridSig) : List (ℕ × (ℕ × ℕ)) :=
  let o := rawRelVerts SuperGridSym.O I
  let e1 := rawRelEdges SuperGridSym.E1 I
  let e2 := rawRelEdges SuperGridSym.E2 I
  let e3 := rawRelEdges SuperGridSym.E3 I
  let b1 := rawRelEdges SuperGridSym.Ebb1 I
  let b2 := rawRelEdges SuperGridSym.Ebb2 I
  let b3 := rawRelEdges SuperGridSym.Ebb3 I
  let ox := solve1DBinary (I.size, o, e2 ++ e3 ++ b2 ++ b3, e1, b1)
  let oy := solve1DBinary (I.size, o, e1 ++ e3 ++ b1 ++ b3, e2, b2)
  let oz := solve1DBinary (I.size, o, e1 ++ e2 ++ b1 ++ b2, e3, b3)
  (List.range I.size).map fun v => (ox.getD v 1, (oy.getD v 1, oz.getD v 1))

/-- `superGridCoordsPoly` runs in polynomial time with binary coordinate output. -/
theorem computableInPolyTime_superGridCoordsPoly :
    ComputableInPolyTime superGridCoordsPoly (encFinRelStruct superGridSig)
      (encList (encPair encNat (encPair encNat encNat))) := by
  unfold superGridCoordsPoly
  have hraw : ComputableInPolyTime (finRelStructToRaw (sig := superGridSig))
      (encFinRelStruct superGridSig) (encPair encUnary (encList (encList (encList encNat)))) :=
    ComputableInPolyTime.of_eq fun I => (encFinRelStruct_apply superGridSig I).symm
  have hN : ComputableInPolyTime (fun I : FinRelStruct superGridSig => I.size)
      (encFinRelStruct superGridSig) encUnary :=
    ((ComputableInPolyTime.fst _ _).comp hraw).of_enc_eq fun I =>
      congrArg encUnary (finRelStructToRaw_fst I).symm
  have hO := computableInPolyTime_rawRelVerts (sig := superGridSig) SuperGridSym.O
  have hE1 := computableInPolyTime_rawRelEdges (sig := superGridSig) SuperGridSym.E1
  have hE2 := computableInPolyTime_rawRelEdges (sig := superGridSig) SuperGridSym.E2
  have hE3 := computableInPolyTime_rawRelEdges (sig := superGridSig) SuperGridSym.E3
  have hB1 := computableInPolyTime_rawRelEdges (sig := superGridSig) SuperGridSym.Ebb1
  have hB2 := computableInPolyTime_rawRelEdges (sig := superGridSig) SuperGridSym.Ebb2
  have hB3 := computableInPolyTime_rawRelEdges (sig := superGridSig) SuperGridSym.Ebb3
  let encE := encList (encPair encUnary encUnary)
  have app4 : ∀ {f1 f2 f3 f4 : FinRelStruct superGridSig → List (ℕ × ℕ)},
      ComputableInPolyTime f1 (encFinRelStruct superGridSig) encE →
      ComputableInPolyTime f2 (encFinRelStruct superGridSig) encE →
      ComputableInPolyTime f3 (encFinRelStruct superGridSig) encE →
      ComputableInPolyTime f4 (encFinRelStruct superGridSig) encE →
      ComputableInPolyTime (fun I => f1 I ++ f2 I ++ f3 I ++ f4 I)
        (encFinRelStruct superGridSig) encE := fun h1 h2 h3 h4 =>
    (ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp
      (((ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp
        (((ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp
          (h1.prod h2)).prod h3)).prod h4)
  have hox : ComputableInPolyTime
      (fun I : FinRelStruct superGridSig =>
        solve1DBinary (I.size, rawRelVerts SuperGridSym.O I,
          rawRelEdges SuperGridSym.E2 I ++ rawRelEdges SuperGridSym.E3 I ++
            rawRelEdges SuperGridSym.Ebb2 I ++ rawRelEdges SuperGridSym.Ebb3 I,
          rawRelEdges SuperGridSym.E1 I, rawRelEdges SuperGridSym.Ebb1 I))
      (encFinRelStruct superGridSig) (encList encNat) :=
    computableInPolyTime_solve1DBinary.comp
      (hN.prod (hO.prod ((app4 hE2 hE3 hB2 hB3).prod (hE1.prod hB1))))
  have hoy : ComputableInPolyTime
      (fun I : FinRelStruct superGridSig =>
        solve1DBinary (I.size, rawRelVerts SuperGridSym.O I,
          rawRelEdges SuperGridSym.E1 I ++ rawRelEdges SuperGridSym.E3 I ++
            rawRelEdges SuperGridSym.Ebb1 I ++ rawRelEdges SuperGridSym.Ebb3 I,
          rawRelEdges SuperGridSym.E2 I, rawRelEdges SuperGridSym.Ebb2 I))
      (encFinRelStruct superGridSig) (encList encNat) :=
    computableInPolyTime_solve1DBinary.comp
      (hN.prod (hO.prod ((app4 hE1 hE3 hB1 hB3).prod (hE2.prod hB2))))
  have hoz : ComputableInPolyTime
      (fun I : FinRelStruct superGridSig =>
        solve1DBinary (I.size, rawRelVerts SuperGridSym.O I,
          rawRelEdges SuperGridSym.E1 I ++ rawRelEdges SuperGridSym.E2 I ++
            rawRelEdges SuperGridSym.Ebb1 I ++ rawRelEdges SuperGridSym.Ebb2 I,
          rawRelEdges SuperGridSym.E3 I, rawRelEdges SuperGridSym.Ebb3 I))
      (encFinRelStruct superGridSig) (encList encNat) :=
    computableInPolyTime_solve1DBinary.comp
      (hN.prod (hO.prod ((app4 hE1 hE2 hB1 hB2).prod (hE3.prod hB3))))
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
  have hoxP := hox.comp (ComputableInPolyTime.fst (encFinRelStruct superGridSig) encUnary)
  have hoyP := hoy.comp (ComputableInPolyTime.fst (encFinRelStruct superGridSig) encUnary)
  have hozP := hoz.comp (ComputableInPolyTime.fst (encFinRelStruct superGridSig) encUnary)
  have hvP := ComputableInPolyTime.snd (encFinRelStruct superGridSig) encUnary
  exact (ComputableInPolyTime.listGetDWithInput hoxP hvP 1).prod
    ((ComputableInPolyTime.listGetDWithInput hoyP hvP 1).prod
      (ComputableInPolyTime.listGetDWithInput hozP hvP 1))

private theorem superGridPt_eq_of_val {p q : SuperGridPt}
    (h1 : p.fst.val = q.fst.val) (h2 : p.snd.val = q.snd.val) (h3 : p.thd.val = q.thd.val) :
    p = q :=
  SuperGridPt.ext (PNat.eq h1) (PNat.eq h2) (PNat.eq h3)

private theorem superGridHomOf1D (I : FinRelStruct superGridSig) (ox oy oz : List ℕ)
    (hoxPos : ∀ v < I.size, 1 ≤ ox.getD v 0)
    (hoyPos : ∀ v < I.size, 1 ≤ oy.getD v 0)
    (hozPos : ∀ v < I.size, 1 ≤ oz.getD v 0)
    (hOx : ∀ t ∈ I.rels SuperGridSym.O, ox.getD (t 0).val 0 = 1)
    (hOy : ∀ t ∈ I.rels SuperGridSym.O, oy.getD (t 0).val 0 = 1)
    (hOz : ∀ t ∈ I.rels SuperGridSym.O, oz.getD (t 0).val 0 = 1)
    (hE1x : ∀ t ∈ I.rels SuperGridSym.E1, ox.getD (t 1).val 0 = ox.getD (t 0).val 0 + 1)
    (hE1y : ∀ t ∈ I.rels SuperGridSym.E1, oy.getD (t 1).val 0 = oy.getD (t 0).val 0)
    (hE1z : ∀ t ∈ I.rels SuperGridSym.E1, oz.getD (t 1).val 0 = oz.getD (t 0).val 0)
    (hE2x : ∀ t ∈ I.rels SuperGridSym.E2, ox.getD (t 1).val 0 = ox.getD (t 0).val 0)
    (hE2y : ∀ t ∈ I.rels SuperGridSym.E2, oy.getD (t 1).val 0 = oy.getD (t 0).val 0 + 1)
    (hE2z : ∀ t ∈ I.rels SuperGridSym.E2, oz.getD (t 1).val 0 = oz.getD (t 0).val 0)
    (hE3x : ∀ t ∈ I.rels SuperGridSym.E3, ox.getD (t 1).val 0 = ox.getD (t 0).val 0)
    (hE3y : ∀ t ∈ I.rels SuperGridSym.E3, oy.getD (t 1).val 0 = oy.getD (t 0).val 0)
    (hE3z : ∀ t ∈ I.rels SuperGridSym.E3, oz.getD (t 1).val 0 = oz.getD (t 0).val 0 + 1)
    (hB1x : ∀ t ∈ I.rels SuperGridSym.Ebb1, ox.getD (t 1).val 0 = 2 * ox.getD (t 0).val 0)
    (hB1y : ∀ t ∈ I.rels SuperGridSym.Ebb1, oy.getD (t 1).val 0 = oy.getD (t 0).val 0)
    (hB1z : ∀ t ∈ I.rels SuperGridSym.Ebb1, oz.getD (t 1).val 0 = oz.getD (t 0).val 0)
    (hB2x : ∀ t ∈ I.rels SuperGridSym.Ebb2, ox.getD (t 1).val 0 = ox.getD (t 0).val 0)
    (hB2y : ∀ t ∈ I.rels SuperGridSym.Ebb2, oy.getD (t 1).val 0 = 2 * oy.getD (t 0).val 0)
    (hB2z : ∀ t ∈ I.rels SuperGridSym.Ebb2, oz.getD (t 1).val 0 = oz.getD (t 0).val 0)
    (hB3x : ∀ t ∈ I.rels SuperGridSym.Ebb3, ox.getD (t 1).val 0 = ox.getD (t 0).val 0)
    (hB3y : ∀ t ∈ I.rels SuperGridSym.Ebb3, oy.getD (t 1).val 0 = oy.getD (t 0).val 0)
    (hB3z : ∀ t ∈ I.rels SuperGridSym.Ebb3, oz.getD (t 1).val 0 = 2 * oz.getD (t 0).val 0) :
    ∃ F : RelHom I.toRelStruct superGridStruct,
      ∀ v : Fin I.size, (F.toFun v).fst.val = ox.getD v.val 0 ∧
        (F.toFun v).snd.val = oy.getD v.val 0 ∧ (F.toFun v).thd.val = oz.getD v.val 0 := by
  let f : Fin I.size → SuperGridPt := fun v =>
    ⟨⟨ox.getD v.val 0, hoxPos v.val v.isLt⟩,
     ⟨oy.getD v.val 0, hoyPos v.val v.isLt⟩,
     ⟨oz.getD v.val 0, hozPos v.val v.isLt⟩⟩
  refine ⟨⟨f, ?_⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  intro R t ht
  cases R with
  | O =>
    change f (t 0) = ⟨1, 1, 1⟩
    exact superGridPt_eq_of_val (hOx t ht) (hOy t ht) (hOz t ht)
  | E1 =>
    change f (t 1) = ⟨(f (t 0)).fst + 1, (f (t 0)).snd, (f (t 0)).thd⟩
    exact superGridPt_eq_of_val (hE1x t ht) (hE1y t ht) (hE1z t ht)
  | E2 =>
    change f (t 1) = ⟨(f (t 0)).fst, (f (t 0)).snd + 1, (f (t 0)).thd⟩
    exact superGridPt_eq_of_val (hE2x t ht) (hE2y t ht) (hE2z t ht)
  | E3 =>
    change f (t 1) = ⟨(f (t 0)).fst, (f (t 0)).snd, (f (t 0)).thd + 1⟩
    exact superGridPt_eq_of_val (hE3x t ht) (hE3y t ht) (hE3z t ht)
  | Ebb1 =>
    change f (t 1) = ⟨2 * (f (t 0)).fst, (f (t 0)).snd, (f (t 0)).thd⟩
    exact superGridPt_eq_of_val (hB1x t ht) (hB1y t ht) (hB1z t ht)
  | Ebb2 =>
    change f (t 1) = ⟨(f (t 0)).fst, 2 * (f (t 0)).snd, (f (t 0)).thd⟩
    exact superGridPt_eq_of_val (hB2x t ht) (hB2y t ht) (hB2z t ht)
  | Ebb3 =>
    change f (t 1) = ⟨(f (t 0)).fst, (f (t 0)).snd, 2 * (f (t 0)).thd⟩
    exact superGridPt_eq_of_val (hB3x t ht) (hB3y t ht) (hB3z t ht)

/-- Whenever `I → Γ^+`, `superGridCoordsPoly I` produces a valid homomorphism `I → Γ^+` with all
coordinates in `{1, ..., 6 * (I.size + 1) * 2 ^ (3 * I.size + 2)}`. -/
theorem superGridCoordsPoly_spec (I : FinRelStruct superGridSig)
    (h : HasHom I.toRelStruct superGridStruct) :
    let res := superGridCoordsPoly I
    let M := 6 * (I.size + 1) * 2 ^ (3 * I.size + 2)
    res.length = I.size ∧
    (∀ v < I.size,
      1 ≤ (res.getD v (1, (1, 1))).1 ∧ (res.getD v (1, (1, 1))).1 ≤ M ∧
      1 ≤ (res.getD v (1, (1, 1))).2.1 ∧ (res.getD v (1, (1, 1))).2.1 ≤ M ∧
      1 ≤ (res.getD v (1, (1, 1))).2.2 ∧ (res.getD v (1, (1, 1))).2.2 ≤ M) ∧
    (∃ F : RelHom I.toRelStruct superGridStruct,
      ∀ v : Fin I.size,
        (F.toFun v).fst.val = (res.getD v.val (1, (1, 1))).1 ∧
        (F.toFun v).snd.val = (res.getD v.val (1, (1, 1))).2.1 ∧
        (F.toFun v).thd.val = (res.getD v.val (1, (1, 1))).2.2) := by
  obtain ⟨H⟩ := h
  have hOlt : ∀ u ∈ rawRelVerts SuperGridSym.O I, u < I.size := by
    intro u hu; obtain ⟨t, _, rfl⟩ := (mem_rawRelVerts_iff SuperGridSym.O rfl I u).mp hu
    exact (t _).isLt
  have hElt : ∀ R : SuperGridSym, (superGridSig.ar R : ℕ) = 2 →
      ∀ e ∈ rawRelEdges R I, e.1 < I.size ∧ e.2 < I.size := by
    intro R har e he; obtain ⟨t, _, h1, h2⟩ := (mem_rawRelEdges_iff R har I e).mp he
    rw [← h1, ← h2]; exact ⟨(t _).isLt, (t _).isLt⟩
  have hE1lt := hElt SuperGridSym.E1 rfl
  have hE2lt := hElt SuperGridSym.E2 rfl
  have hE3lt := hElt SuperGridSym.E3 rfl
  have hB1lt := hElt SuperGridSym.Ebb1 rfl
  have hB2lt := hElt SuperGridSym.Ebb2 rfl
  have hB3lt := hElt SuperGridSym.Ebb3 rfl
  let Hx (v : ℕ) : ℕ+ := if hv : v < I.size then (H.toFun ⟨v, hv⟩).fst else 1
  let Hy (v : ℕ) : ℕ+ := if hv : v < I.size then (H.toFun ⟨v, hv⟩).snd else 1
  let Hz (v : ℕ) : ℕ+ := if hv : v < I.size then (H.toFun ⟨v, hv⟩).thd else 1
  have hApp4Lt : ∀ {l1 l2 l3 l4 : List (ℕ × ℕ)},
      (∀ e ∈ l1, e.1 < I.size ∧ e.2 < I.size) → (∀ e ∈ l2, e.1 < I.size ∧ e.2 < I.size) →
      (∀ e ∈ l3, e.1 < I.size ∧ e.2 < I.size) → (∀ e ∈ l4, e.1 < I.size ∧ e.2 < I.size) →
      ∀ e ∈ l1 ++ l2 ++ l3 ++ l4, e.1 < I.size ∧ e.2 < I.size := by
    intro l1 l2 l3 l4 h1 h2 h3 h4 e he
    simp only [List.mem_append] at he
    rcases he with ((ha | hb) | hc) | hd
    · exact h1 e ha
    · exact h2 e hb
    · exact h3 e hc
    · exact h4 e hd
  have hsx := solve1DBinary_spec
    (I.size, rawRelVerts SuperGridSym.O I,
      rawRelEdges SuperGridSym.E2 I ++ rawRelEdges SuperGridSym.E3 I ++
        rawRelEdges SuperGridSym.Ebb2 I ++ rawRelEdges SuperGridSym.Ebb3 I,
      rawRelEdges SuperGridSym.E1 I, rawRelEdges SuperGridSym.Ebb1 I)
    hOlt (hApp4Lt hE2lt hE3lt hB2lt hB3lt) hE1lt hB1lt Hx
    (fun u hu => by
      obtain ⟨t, ht, rfl⟩ := (mem_rawRelVerts_iff SuperGridSym.O rfl I u).mp hu
      have hm : H.toFun (t 0) = ⟨1, 1, 1⟩ := H.map_rel SuperGridSym.O t ht
      simp only [Hx, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 0)).fst.val = 1; rw [hm]; rfl)
    (fun e he => by
      simp only [List.mem_append] at he
      rcases he with ((h | h) | h) | h
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.E2 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd + 1, (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.E2 t ht
        simp only [Hx, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).fst.val = (H.toFun (t 0)).fst.val; rw [hm]
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.E3 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd, (H.toFun (t 0)).thd + 1⟩ :=
          H.map_rel SuperGridSym.E3 t ht
        simp only [Hx, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).fst.val = (H.toFun (t 0)).fst.val; rw [hm]
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.Ebb2 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst, 2 * (H.toFun (t 0)).snd, (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.Ebb2 t ht
        simp only [Hx, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).fst.val = (H.toFun (t 0)).fst.val; rw [hm]
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.Ebb3 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd, 2 * (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.Ebb3 t ht
        simp only [Hx, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).fst.val = (H.toFun (t 0)).fst.val; rw [hm])
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.E1 rfl I e).mp he
      have hm : H.toFun (t 1) =
        ⟨(H.toFun (t 0)).fst + 1, (H.toFun (t 0)).snd, (H.toFun (t 0)).thd⟩ :=
        H.map_rel SuperGridSym.E1 t ht
      simp only [Hx, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).fst.val = (H.toFun (t 0)).fst.val + 1
      rw [hm]; exact PNat.add_coe _ _)
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.Ebb1 rfl I e).mp he
      have hm : H.toFun (t 1) =
        ⟨2 * (H.toFun (t 0)).fst, (H.toFun (t 0)).snd, (H.toFun (t 0)).thd⟩ :=
        H.map_rel SuperGridSym.Ebb1 t ht
      simp only [Hx, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).fst.val = 2 * (H.toFun (t 0)).fst.val
      rw [hm]; exact PNat.mul_coe 2 _)
  have hsy := solve1DBinary_spec
    (I.size, rawRelVerts SuperGridSym.O I,
      rawRelEdges SuperGridSym.E1 I ++ rawRelEdges SuperGridSym.E3 I ++
        rawRelEdges SuperGridSym.Ebb1 I ++ rawRelEdges SuperGridSym.Ebb3 I,
      rawRelEdges SuperGridSym.E2 I, rawRelEdges SuperGridSym.Ebb2 I)
    hOlt (hApp4Lt hE1lt hE3lt hB1lt hB3lt) hE2lt hB2lt Hy
    (fun u hu => by
      obtain ⟨t, ht, rfl⟩ := (mem_rawRelVerts_iff SuperGridSym.O rfl I u).mp hu
      have hm : H.toFun (t 0) = ⟨1, 1, 1⟩ := H.map_rel SuperGridSym.O t ht
      simp only [Hy, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 0)).snd.val = 1; rw [hm]; rfl)
    (fun e he => by
      simp only [List.mem_append] at he
      rcases he with ((h | h) | h) | h
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.E1 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst + 1, (H.toFun (t 0)).snd, (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.E1 t ht
        simp only [Hy, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).snd.val = (H.toFun (t 0)).snd.val; rw [hm]
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.E3 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd, (H.toFun (t 0)).thd + 1⟩ :=
          H.map_rel SuperGridSym.E3 t ht
        simp only [Hy, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).snd.val = (H.toFun (t 0)).snd.val; rw [hm]
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.Ebb1 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨2 * (H.toFun (t 0)).fst, (H.toFun (t 0)).snd, (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.Ebb1 t ht
        simp only [Hy, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).snd.val = (H.toFun (t 0)).snd.val; rw [hm]
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.Ebb3 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd, 2 * (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.Ebb3 t ht
        simp only [Hy, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).snd.val = (H.toFun (t 0)).snd.val; rw [hm])
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.E2 rfl I e).mp he
      have hm : H.toFun (t 1) =
        ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd + 1, (H.toFun (t 0)).thd⟩ :=
        H.map_rel SuperGridSym.E2 t ht
      simp only [Hy, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).snd.val = (H.toFun (t 0)).snd.val + 1
      rw [hm]; exact PNat.add_coe _ _)
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.Ebb2 rfl I e).mp he
      have hm : H.toFun (t 1) =
        ⟨(H.toFun (t 0)).fst, 2 * (H.toFun (t 0)).snd, (H.toFun (t 0)).thd⟩ :=
        H.map_rel SuperGridSym.Ebb2 t ht
      simp only [Hy, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).snd.val = 2 * (H.toFun (t 0)).snd.val
      rw [hm]; exact PNat.mul_coe 2 _)
  have hsz := solve1DBinary_spec
    (I.size, rawRelVerts SuperGridSym.O I,
      rawRelEdges SuperGridSym.E1 I ++ rawRelEdges SuperGridSym.E2 I ++
        rawRelEdges SuperGridSym.Ebb1 I ++ rawRelEdges SuperGridSym.Ebb2 I,
      rawRelEdges SuperGridSym.E3 I, rawRelEdges SuperGridSym.Ebb3 I)
    hOlt (hApp4Lt hE1lt hE2lt hB1lt hB2lt) hE3lt hB3lt Hz
    (fun u hu => by
      obtain ⟨t, ht, rfl⟩ := (mem_rawRelVerts_iff SuperGridSym.O rfl I u).mp hu
      have hm : H.toFun (t 0) = ⟨1, 1, 1⟩ := H.map_rel SuperGridSym.O t ht
      simp only [Hz, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 0)).thd.val = 1; rw [hm]; rfl)
    (fun e he => by
      simp only [List.mem_append] at he
      rcases he with ((h | h) | h) | h
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.E1 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst + 1, (H.toFun (t 0)).snd, (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.E1 t ht
        simp only [Hz, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).thd.val = (H.toFun (t 0)).thd.val; rw [hm]
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.E2 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd + 1, (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.E2 t ht
        simp only [Hz, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).thd.val = (H.toFun (t 0)).thd.val; rw [hm]
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.Ebb1 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨2 * (H.toFun (t 0)).fst, (H.toFun (t 0)).snd, (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.Ebb1 t ht
        simp only [Hz, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).thd.val = (H.toFun (t 0)).thd.val; rw [hm]
      · obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.Ebb2 rfl I e).mp h
        have hm : H.toFun (t 1) =
          ⟨(H.toFun (t 0)).fst, 2 * (H.toFun (t 0)).snd, (H.toFun (t 0)).thd⟩ :=
          H.map_rel SuperGridSym.Ebb2 t ht
        simp only [Hz, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
        change (H.toFun (t 1)).thd.val = (H.toFun (t 0)).thd.val; rw [hm])
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.E3 rfl I e).mp he
      have hm : H.toFun (t 1) =
        ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd, (H.toFun (t 0)).thd + 1⟩ :=
        H.map_rel SuperGridSym.E3 t ht
      simp only [Hz, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).thd.val = (H.toFun (t 0)).thd.val + 1
      rw [hm]; exact PNat.add_coe _ _)
    (fun e he => by
      obtain ⟨t, ht, h1, h2⟩ := (mem_rawRelEdges_iff SuperGridSym.Ebb3 rfl I e).mp he
      have hm : H.toFun (t 1) =
        ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd, 2 * (H.toFun (t 0)).thd⟩ :=
        H.map_rel SuperGridSym.Ebb3 t ht
      simp only [Hz, ← h1, ← h2, (t _).isLt, ↓reduceDIte, Fin.eta]
      change (H.toFun (t 1)).thd.val = 2 * (H.toFun (t 0)).thd.val
      rw [hm]; exact PNat.mul_coe 2 _)
  set ox := solve1DBinary (I.size, rawRelVerts SuperGridSym.O I,
    rawRelEdges SuperGridSym.E2 I ++ rawRelEdges SuperGridSym.E3 I ++
      rawRelEdges SuperGridSym.Ebb2 I ++ rawRelEdges SuperGridSym.Ebb3 I,
    rawRelEdges SuperGridSym.E1 I, rawRelEdges SuperGridSym.Ebb1 I)
  set oy := solve1DBinary (I.size, rawRelVerts SuperGridSym.O I,
    rawRelEdges SuperGridSym.E1 I ++ rawRelEdges SuperGridSym.E3 I ++
      rawRelEdges SuperGridSym.Ebb1 I ++ rawRelEdges SuperGridSym.Ebb3 I,
    rawRelEdges SuperGridSym.E2 I, rawRelEdges SuperGridSym.Ebb2 I)
  set oz := solve1DBinary (I.size, rawRelVerts SuperGridSym.O I,
    rawRelEdges SuperGridSym.E1 I ++ rawRelEdges SuperGridSym.E2 I ++
      rawRelEdges SuperGridSym.Ebb1 I ++ rawRelEdges SuperGridSym.Ebb2 I,
    rawRelEdges SuperGridSym.E3 I, rawRelEdges SuperGridSym.Ebb3 I)
  have hget : ∀ v < I.size, (superGridCoordsPoly I).getD v (1, (1, 1)) =
      (ox.getD v 0, (oy.getD v 0, oz.getD v 0)) := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simp [superGridCoordsPoly, hv])]
    simp only [superGridCoordsPoly, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by rw [hsx.1]; exact hv),
      List.getD_eq_getElem _ _ (by rw [hsy.1]; exact hv),
      List.getD_eq_getElem _ _ (by rw [hsz.1]; exact hv),
      List.getD_eq_getElem _ _ (by rw [hsx.1]; exact hv),
      List.getD_eq_getElem _ _ (by rw [hsy.1]; exact hv),
      List.getD_eq_getElem _ _ (by rw [hsz.1]; exact hv)]
  have memO : ∀ t ∈ I.rels SuperGridSym.O, (t 0).val ∈ rawRelVerts SuperGridSym.O I :=
    fun t ht => (mem_rawRelVerts_iff SuperGridSym.O rfl I _).mpr ⟨t, ht, rfl⟩
  have memE : ∀ (R : SuperGridSym) (hR : (superGridSig.ar R : ℕ) = 2)
      (t : Fin (superGridSig.ar R) → Fin I.size), t ∈ I.rels R →
      ((t ⟨0, by omega⟩).val, (t ⟨1, by omega⟩).val) ∈ rawRelEdges R I :=
    fun R hR t ht => (mem_rawRelEdges_iff R hR I _).mpr ⟨t, ht, rfl, rfl⟩
  obtain ⟨F, hF⟩ := superGridHomOf1D I ox oy oz
    (fun v hv => (hsx.2.1 v hv).1) (fun v hv => (hsy.2.1 v hv).1) (fun v hv => (hsz.2.1 v hv).1)
    (fun t ht => hsx.2.2.1 _ (memO t ht)) (fun t ht => hsy.2.2.1 _ (memO t ht))
    (fun t ht => hsz.2.2.1 _ (memO t ht))
    (fun t ht => hsx.2.2.2.2.1 _ (memE .E1 rfl t ht))
    (fun t ht => hsy.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (memE .E1 rfl t ht)))))
    (fun t ht => hsz.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (memE .E1 rfl t ht)))))
    (fun t ht => hsx.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (memE .E2 rfl t ht)))))
    (fun t ht => hsy.2.2.2.2.1 _ (memE .E2 rfl t ht))
    (fun t ht => hsz.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (memE .E2 rfl t ht)))))
    (fun t ht => hsx.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (memE .E3 rfl t ht)))))
    (fun t ht => hsy.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (memE .E3 rfl t ht)))))
    (fun t ht => hsz.2.2.2.2.1 _ (memE .E3 rfl t ht))
    (fun t ht => hsx.2.2.2.2.2 _ (memE .Ebb1 rfl t ht))
    (fun t ht => hsy.2.2.2.1 _ (List.mem_append_left _
      (List.mem_append_right _ (memE .Ebb1 rfl t ht))))
    (fun t ht => hsz.2.2.2.1 _ (List.mem_append_left _
      (List.mem_append_right _ (memE .Ebb1 rfl t ht))))
    (fun t ht => hsx.2.2.2.1 _ (List.mem_append_left _
      (List.mem_append_right _ (memE .Ebb2 rfl t ht))))
    (fun t ht => hsy.2.2.2.2.2 _ (memE .Ebb2 rfl t ht))
    (fun t ht => hsz.2.2.2.1 _ (List.mem_append_right _ (memE .Ebb2 rfl t ht)))
    (fun t ht => hsx.2.2.2.1 _ (List.mem_append_right _ (memE .Ebb3 rfl t ht)))
    (fun t ht => hsy.2.2.2.1 _ (List.mem_append_right _ (memE .Ebb3 rfl t ht)))
    (fun t ht => hsz.2.2.2.2.2 _ (memE .Ebb3 rfl t ht))
  refine ⟨by simp [superGridCoordsPoly], fun v hv => ?_, ⟨F, fun v => ?_⟩⟩
  · rw [hget v hv]
    exact ⟨(hsx.2.1 v hv).1, (hsx.2.1 v hv).2, (hsy.2.1 v hv).1, (hsy.2.1 v hv).2,
      (hsz.2.1 v hv).1, (hsz.2.1 v hv).2⟩
  · rw [hget v.val v.isLt]; exact hF v

end SuperGridCoordFinders

/-! ### Reusable Binary Super-Grid Climb Infrastructure (Sections 6.2–6.4) -/

section SuperGridClimb

/-- Single climb step on `(x, (y, z))`: tags `0, 1, 2` add `1` to coordinates `0, 1, 2`;
tags `3, 4, 5` double coordinates `0, 1, 2`. -/
@[expose] def superGridClimbStep (c : ℕ × (ℕ × ℕ)) (tag : ℕ) : ℕ × (ℕ × ℕ) :=
  match tag with
  | 0 => (c.1 + 1, c.2)
  | 1 => (c.1, (c.2.1 + 1, c.2.2))
  | 2 => (c.1, (c.2.1, c.2.2 + 1))
  | 3 => (2 * c.1, c.2)
  | 4 => (c.1, (2 * c.2.1, c.2.2))
  | 5 => (c.1, (c.2.1, 2 * c.2.2))
  | _ => (c.1 + 1, c.2)

@[simp] theorem superGridClimbStep_0 (c : ℕ × (ℕ × ℕ)) :
    superGridClimbStep c 0 = (c.1 + 1, c.2) := rfl
@[simp] theorem superGridClimbStep_1 (c : ℕ × (ℕ × ℕ)) :
    superGridClimbStep c 1 = (c.1, (c.2.1 + 1, c.2.2)) := rfl
@[simp] theorem superGridClimbStep_2 (c : ℕ × (ℕ × ℕ)) :
    superGridClimbStep c 2 = (c.1, (c.2.1, c.2.2 + 1)) := rfl
@[simp] theorem superGridClimbStep_3 (c : ℕ × (ℕ × ℕ)) :
    superGridClimbStep c 3 = (2 * c.1, c.2) := rfl
@[simp] theorem superGridClimbStep_4 (c : ℕ × (ℕ × ℕ)) :
    superGridClimbStep c 4 = (c.1, (2 * c.2.1, c.2.2)) := rfl
@[simp] theorem superGridClimbStep_5 (c : ℕ × (ℕ × ℕ)) :
    superGridClimbStep c 5 = (c.1, (c.2.1, 2 * c.2.2)) := rfl
@[simp] theorem superGridClimbStep_add6 (c : ℕ × (ℕ × ℕ)) (k : ℕ) :
    superGridClimbStep c (k + 6) = (c.1 + 1, c.2) := rfl

/-- Binary climb tag list from `(1, 1, 1)` to `(p.1, p.2.1, p.2.2)`. -/
@[expose] def superGridClimbTags (p : ℕ × (ℕ × ℕ)) : List ℕ :=
  (binSteps p.1).map (fun b => if b then 0 else 3) ++
  (binSteps p.2.1).map (fun b => if b then 1 else 4) ++
  (binSteps p.2.2).map (fun b => if b then 2 else 5)

/-- Intermediate 3D coordinate after the first `s` climb tags of `superGridClimbTags p`. -/
@[expose] def superGridClimbNode (p : ℕ × (ℕ × ℕ)) (s : ℕ) : ℕ × (ℕ × ℕ) :=
  ((superGridClimbTags p).take s).foldl superGridClimbStep (1, (1, 1))

/-- At step `0`, `superGridClimbNode` is the origin `(1, (1, 1))`. -/
theorem superGridClimbNode_zero (p : ℕ × (ℕ × ℕ)) :
    superGridClimbNode p 0 = (1, (1, 1)) := rfl

/-- Step recurrence for `superGridClimbNode`. -/
theorem superGridClimbNode_succ (p : ℕ × (ℕ × ℕ)) {s : ℕ}
    (hs : s < (superGridClimbTags p).length) :
    superGridClimbNode p (s + 1) =
      superGridClimbStep (superGridClimbNode p s) ((superGridClimbTags p).getD s 0) := by
  unfold superGridClimbNode
  rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hs]

private theorem foldl_climb_axis0 (bs : List Bool) (a b c : ℕ) :
    (bs.map (fun x => if x then 0 else 3)).foldl superGridClimbStep (a, (b, c)) =
      (binStepsEval a bs, (b, c)) := by
  induction bs generalizing a with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [List.map_cons, List.foldl_cons, Bool.false_eq_true, ↓reduceIte,
      superGridClimbStep, binStepsEval_cons] <;> exact ih _

private theorem foldl_climb_axis1 (bs : List Bool) (a b c : ℕ) :
    (bs.map (fun x => if x then 1 else 4)).foldl superGridClimbStep (a, (b, c)) =
      (a, (binStepsEval b bs, c)) := by
  induction bs generalizing b with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [List.map_cons, List.foldl_cons, Bool.false_eq_true, ↓reduceIte,
      superGridClimbStep, binStepsEval_cons] <;> exact ih _

private theorem foldl_climb_axis2 (bs : List Bool) (a b c : ℕ) :
    (bs.map (fun x => if x then 2 else 5)).foldl superGridClimbStep (a, (b, c)) =
      (a, (b, binStepsEval c bs)) := by
  induction bs generalizing c with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [List.map_cons, List.foldl_cons, Bool.false_eq_true, ↓reduceIte,
      superGridClimbStep, binStepsEval_cons] <;> exact ih _

/-- After all tags in `superGridClimbTags p`, `superGridClimbNode` reaches `p` whenever every
coordinate is `≥ 1`. -/
theorem superGridClimbNode_end {p : ℕ × (ℕ × ℕ)} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2.1)
    (h3 : 1 ≤ p.2.2) :
    superGridClimbNode p (superGridClimbTags p).length = p := by
  unfold superGridClimbNode
  rw [List.take_length]
  dsimp only [superGridClimbTags]
  rw [List.foldl_append, List.foldl_append, foldl_climb_axis0, foldl_climb_axis1,
    foldl_climb_axis2, binStepsEval_binSteps h1, binStepsEval_binSteps h2,
    binStepsEval_binSteps h3]

/-- Every tag in `superGridClimbTags p` lies in `{0, ..., 5}`. -/
theorem superGridClimbTags_lt (p : ℕ × (ℕ × ℕ)) {s : ℕ}
    (hs : s < (superGridClimbTags p).length) :
    (superGridClimbTags p).getD s 0 < 6 := by
  rw [List.getD_eq_getElem _ _ hs]
  have hlt : ∀ x ∈ superGridClimbTags p, x < 6 := by
    intro x hx
    simp only [superGridClimbTags, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨b, _, rfl⟩ | ⟨b, _, rfl⟩) | ⟨b, _, rfl⟩ <;> cases b <;> decide
  exact hlt _ (List.getElem_mem hs)

/-- Coordinate monotonicity: every intermediate node along `superGridClimbTags p` lies
componentwise between `(1, 1, 1)` and `p`. -/
theorem superGridClimbNode_bounds {p : ℕ × (ℕ × ℕ)} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2.1)
    (h3 : 1 ≤ p.2.2) {s : ℕ} (_hs : s ≤ (superGridClimbTags p).length) :
    let c := superGridClimbNode p s
    1 ≤ c.1 ∧ c.1 ≤ p.1 ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ p.2.1 ∧ 1 ≤ c.2.2 ∧ c.2.2 ≤ p.2.2 := by
  have hstepMono : ∀ (c : ℕ × (ℕ × ℕ)) (t : ℕ),
      c.1 ≤ (superGridClimbStep c t).1 ∧ c.2.1 ≤ (superGridClimbStep c t).2.1 ∧
      c.2.2 ≤ (superGridClimbStep c t).2.2 := by
    intro c t
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 =>
      simp only [superGridClimbStep]; exact ⟨by omega, by omega, by omega⟩
  have hfoldMono : ∀ (l : List ℕ) (c : ℕ × (ℕ × ℕ)),
      c.1 ≤ (l.foldl superGridClimbStep c).1 ∧ c.2.1 ≤ (l.foldl superGridClimbStep c).2.1 ∧
      c.2.2 ≤ (l.foldl superGridClimbStep c).2.2 := by
    intro l
    induction l with
    | nil => intro c; exact ⟨le_rfl, le_rfl, le_rfl⟩
    | cons t rest ih =>
      intro c
      simp only [List.foldl_cons]
      have h1' := hstepMono c t
      have h2' := ih (superGridClimbStep c t)
      exact ⟨le_trans h1'.1 h2'.1, le_trans h1'.2.1 h2'.2.1, le_trans h1'.2.2 h2'.2.2⟩
  have hLow := hfoldMono ((superGridClimbTags p).take s) (1, (1, 1))
  have hSplit : (superGridClimbTags p).take s ++ (superGridClimbTags p).drop s =
      superGridClimbTags p := List.take_append_drop s (superGridClimbTags p)
  have hEnd : (superGridClimbTags p).foldl superGridClimbStep (1, (1, 1)) = p := by
    have := superGridClimbNode_end h1 h2 h3
    unfold superGridClimbNode at this
    rwa [List.take_length] at this
  have hHi := hfoldMono ((superGridClimbTags p).drop s) (superGridClimbNode p s)
  have hEq : ((superGridClimbTags p).drop s).foldl superGridClimbStep (superGridClimbNode p s) =
      p := by
    unfold superGridClimbNode
    rw [← List.foldl_append, hSplit, hEnd]
  rw [hEq] at hHi
  exact ⟨hLow.1, hHi.1, hLow.2.1, hHi.2.1, hLow.2.2, hHi.2.2⟩

/-- Computing per-vertex super-grid binary climb tags runs in polynomial time. -/
theorem computableInPolyTime_superGridClimbTags :
    ComputableInPolyTime
      (fun J : FinRelStruct superGridSig => (superGridCoordsPoly J).map superGridClimbTags)
      (encFinRelStruct superGridSig) (encList (encList encUnary)) := by
  refine ComputableInPolyTime.mapWithInput computableInPolyTime_superGridCoordsPoly ?_
  let encQ := encPair (encFinRelStruct superGridSig) (encPair encNat (encPair encNat encNat))
  have hAxis : ∀ (proj : FinRelStruct superGridSig × (ℕ × (ℕ × ℕ)) → ℕ)
      (hproj : ComputableInPolyTime proj encQ encNat) (kT kF : ℕ),
      ComputableInPolyTime
        (fun q => (binSteps (proj q)).map fun b => if b then kT else kF)
        encQ (encList encUnary) := fun proj hproj kT kF =>
    ComputableInPolyTime.mapWithInput (computableInPolyTime_binSteps.comp hproj)
      (ComputableInPolyTime.ite' (ComputableInPolyTime.snd encQ encBool)
        (ComputableInPolyTime.const kT) (ComputableInPolyTime.const kF))
  have hp := ComputableInPolyTime.snd (encFinRelStruct superGridSig)
    (encPair encNat (encPair encNat encNat))
  have hx := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hp
  have hy := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hp)
  have hz := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hp)
  have h1 := hAxis _ hx 0 3
  have h2 := hAxis _ hy 1 4
  have h3 := hAxis _ hz 2 5
  exact (ComputableInPolyTime.listAppend encUnary).comp
    (((ComputableInPolyTime.listAppend encUnary).comp (h1.prod h2)).prod h3)

end SuperGridClimb

end Papers.arxiv_2504_04639
