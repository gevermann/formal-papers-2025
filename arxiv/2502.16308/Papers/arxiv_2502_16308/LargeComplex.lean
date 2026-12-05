module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Barré, Mikaël Pichot, "On the
   classification of CW complexes with prescribed links", arXiv:2502.16308,
   https://arxiv.org/abs/2502.16308v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16308.MoebiusKantorGraph

import Mathlib.Tactic.FinCases

/-!
# The $24$-Vertex, $192$-Face Möbius–Kantor Complex

This module constructs and verifies the $24$-vertex, $192$-face Möbius–Kantor complex from §4
(`"On the construction of large examples"`) of `arXiv:2502.16308v1` in Lean with standard axioms:

1. **Exact presentation and geometric structure**:
   The $24$-vertex, $192$-edge, $192$-face triangular complex `largeMKComplex` on vertex type
   `Fin 3 × ZMod 8`, geometric edge type `ZMod 8 × Fin 3 × ZMod 8`, and face type
   `Fin 3 × ZMod 8 × ZMod 8`, together with an explicit encoding to the paper's decimal edge
   labels `0, 1, ..., 727` (`largeEdgeCode`, `largePaperFaceList`) matching all $192$ triples
   `[[0,20,10], ..., [717,705,127]]` verbatim.
2. **Vertex-link and CW invariants**:
   Explicit closed-form `TauCeti.SerreGraph.Iso` at every one of the $24$ vertices to
   `moebiusKantorCyclicGraph`, proving `IsMoebiusKantorComplex largeMKComplex`; exact cardinalities
   ($24$ vertices, $192$ geometric edges, $384$ darts, $192$ faces, Euler characteristic $24$);
   positive orientation of all $192$ faces via forward darts (`HasAllSidesInOrientation` and
   `AdmitsPositiveOrientation`); `IsPathConnected`; transitive $\mathbb{Z}/8\mathbb{Z} \times
   \mathbb{Z}/8\mathbb{Z}$ cellular symmetry preserving each vertex layer; and the topological CW
   realization `largeMKComplex.Realization` (`TauCeti.PolygonalComplex.Realization`).

## Main declarations

- `largeMKComplex`, `largeEdgeCode`, `largePaperFaceList`, `largePaperFaceList_eq_complexFaces`.
- `largeVertexLinkIso`, `isMoebiusKantorComplex_largeMKComplex`, `card_vertex_largeMKComplex`,
  `card_geomEdge_largeMKComplex`, `card_face_largeMKComplex`, `eulerChar_largeMKComplex`,
  `hasAllSidesInOrientation_largeMKComplex`, `admitsPositiveOrientation_largeMKComplex`,
  `isPathConnected_largeMKComplex`, `largeShiftIso`, `largeGeometricRealization`.

## Source correspondence

Corresponds to §4 (`"On the construction of large examples"`, p. 16) of `arXiv:2502.16308v1`,
including the full $192$-face presentation list `[[0,20,10], ..., [717,705,127]]`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_16308

section LargeComplex

/-- Source vertex in `Fin 3 × ZMod 8` of the forward dart `(k, t, j) : ZMod 8 × Fin 3 × ZMod 8`
in the $24$-vertex complex of §4 (`k` block, `t` edge type, `j` cyclic index). -/
@[expose] def largeSrc (e : ZMod 8 × Fin 3 × ZMod 8) : Fin 3 × ZMod 8 :=
  match e.2.1 with
  | 0 => (0, e.1)
  | 1 => (2, e.2.2)
  | 2 => (1, e.2.2 - e.1)

/-- Target vertex in `Fin 3 × ZMod 8` of the forward dart `(k, t, j)`. -/
@[expose] def largeTgt (e : ZMod 8 × Fin 3 × ZMod 8) : Fin 3 × ZMod 8 :=
  match e.2.1 with
  | 0 => (1, e.2.2 - e.1)
  | 1 => (0, e.1)
  | 2 => (2, e.2.2)

/-- The $3$ sides of face `(kind, k, j) : Fin 3 × ZMod 8 × ZMod 8` in `largeMKComplex`. -/
@[expose] def largeFaceSide (f : Fin 3 × ZMod 8 × ZMod 8) (i : Fin 3) : ZMod 8 × Fin 3 × ZMod 8 :=
  let (kind, k, j) := f
  match kind, i with
  | 0, 0 => (k, 0, j)
  | 0, 1 => (k, 2, j)
  | 0, 2 => (k, 1, j)
  | 1, 0 => (k, 0, j + 1)
  | 1, 1 => (k - 1, 2, j)
  | 1, 2 => (k, 1, j)
  | 2, 0 => (k, 1, j)
  | 2, 1 => (k, 0, j + 6)
  | 2, 2 => (k + 2, 2, j)

/-- The $24$-vertex, $192$-edge, $192$-face Möbius–Kantor complex of §4 realized as a
`TauCeti.PolygonalComplex`. -/
@[expose] def largeMKComplex : TauCeti.PolygonalComplex.{0, 0, 0} where
  graph :=
    { V := Fin 3 × ZMod 8
      E := (ZMod 8 × Fin 3 × ZMod 8) × Bool
      src d := if d.2 then largeSrc d.1 else largeTgt d.1
      rev d := (d.1, !d.2)
      rev_rev d := by rcases d with ⟨e, _ | _⟩ <;> rfl
      rev_ne d h := by rcases d with ⟨e, _ | _⟩ <;> simp at h }
  Face := Fin 3 × ZMod 8 × ZMod 8
  sides _ := 3
  sides_pos _ := by decide
  side f i := (largeFaceSide f i, true)
  tgt_side f i := by
    rw [TauCeti.SerreGraph.tgt_def]
    have h0 : finRotate 3 0 = 1 := rfl
    have h1 : finRotate 3 1 = 2 := rfl
    have h2 : finRotate 3 2 = 0 := rfl
    have h6 : (6 : ZMod 8) = -2 := by decide
    rcases f with ⟨kind, k, j⟩
    fin_cases kind <;> fin_cases i <;>
      simp [h0, h1, h2, h6, largeFaceSide, largeSrc, largeTgt] <;> ring

/-- Number of vertices of `largeMKComplex` ($24$). -/
theorem card_vertex_largeMKComplex : Nat.card largeMKComplex.graph.V = 24 := by
  change Nat.card (Fin 3 × ZMod 8) = 24
  rw [Nat.card_prod, Nat.card_fin, Nat.card_zmod]

/-- Number of oriented darts of `largeMKComplex` ($384$). -/
theorem card_dart_largeMKComplex : Nat.card largeMKComplex.graph.E = 384 := by
  change Nat.card ((ZMod 8 × Fin 3 × ZMod 8) × Bool) = 384
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Number of geometric edges of `largeMKComplex` ($192$). -/
theorem card_geomEdge_largeMKComplex : Nat.card largeMKComplex.graph.GeomEdge = 192 := by
  have h := card_dart_largeMKComplex
  rw [TauCeti.SerreGraph.natCard_dart_eq_two_mul_geomEdge] at h
  omega

/-- Number of triangular faces of `largeMKComplex` ($192$). -/
theorem card_face_largeMKComplex : Nat.card largeMKComplex.Face = 192 := by
  change Nat.card (Fin 3 × ZMod 8 × ZMod 8) = 192
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_zmod]

/-- Euler characteristic of `largeMKComplex` ($24 - 192 + 192 = 24$). -/
theorem eulerChar_largeMKComplex : largeMKComplex.eulerChar = 24 := by
  rw [TauCeti.PolygonalComplex.eulerChar_def, card_vertex_largeMKComplex,
    card_geomEdge_largeMKComplex, card_face_largeMKComplex]
  norm_num

/-- Every face of `largeMKComplex` is a triangle ($3$ sides). -/
theorem isTriangleComplex_largeMKComplex : IsTriangleComplex largeMKComplex :=
  fun _ ↦ rfl

/-- All $192$ faces of `largeMKComplex` are positively oriented in the forward dart orientation. -/
theorem hasAllSidesInOrientation_largeMKComplex : HasAllSidesInOrientation largeMKComplex := by
  refine ⟨{d | d.2 = true}, ?_, fun c ↦ by rw [TauCeti.PolygonalComplex.outgoing_def]; rfl⟩
  rw [TauCeti.SerreGraph.isOrientation_iff]
  rintro ⟨e, _ | _⟩
  · change (false = true) ↔ ¬ (true = true)
    decide
  · change (true = true) ↔ ¬ (false = true)
    decide

/-- `largeMKComplex` admits a positive orientation. -/
theorem admitsPositiveOrientation_largeMKComplex : AdmitsPositiveOrientation largeMKComplex :=
  hasAllSidesInOrientation_largeMKComplex.admitsPositiveOrientation

/-- Paper decimal edge label `100 * k + 10 * t + j` (`0..727`) for `(k, t, j)`. -/
@[expose] def largeEdgeCode (e : ZMod 8 × Fin 3 × ZMod 8) : ℕ :=
  100 * e.1.val + 10 * e.2.1.1 + e.2.2.val

/-- The $192$ face triples in the exact order listed in §4 of `arXiv:2502.16308v1`. -/
@[expose] def largePaperFaceList : List (ℕ × ℕ × ℕ) :=
  (List.finRange 8).flatMap (fun k : Fin 8 ↦
    let kz : ZMod 8 := k.1
    (List.finRange 8).flatMap (fun j : Fin 8 ↦
      let jz : ZMod 8 := j.1
      [ (largeEdgeCode (kz, 0, jz), largeEdgeCode (kz, 2, jz), largeEdgeCode (kz, 1, jz)),
        (largeEdgeCode (kz, 0, jz + 1), largeEdgeCode (kz - 1, 2, jz),
          largeEdgeCode (kz, 1, jz)) ])) ++
  (List.finRange 8).flatMap (fun k : Fin 8 ↦
    let kz : ZMod 8 := k.1
    (List.finRange 8).map (fun j : Fin 8 ↦
      let jz : ZMod 8 := j.1
      (largeEdgeCode (kz, 1, jz), largeEdgeCode (kz, 0, jz + 6),
        largeEdgeCode (kz + 2, 2, jz))))

/-- `largePaperFaceList` has length $192$. -/
theorem largePaperFaceList_length : largePaperFaceList.length = 192 := by
  simp [largePaperFaceList, List.length_flatMap]

/-- The first four triples of `largePaperFaceList` match `[[0,20,10], [1,720,10], [1,21,11],
[2,721,11]]`. -/
theorem largePaperFaceList_head :
    largePaperFaceList.take 4 = [(0, 20, 10), (1, 720, 10), (1, 21, 11), (2, 721, 11)] := by
  decide

/-- The last four triples of `largePaperFaceList` match `[[714,702,124], [715,703,125],
[716,704,126], [717,705,127]]`. -/
theorem largePaperFaceList_tail :
    largePaperFaceList.drop 188 =
      [(714, 702, 124), (715, 703, 125), (716, 704, 126), (717, 705, 127)] := by
  decide

/-- Every triple in `largePaperFaceList` corresponds to a face of `largeMKComplex` via
`largeEdgeCode`. -/
theorem largePaperFaceList_eq_complexFaces :
    largePaperFaceList =
      ((List.finRange 8).flatMap (fun k : Fin 8 ↦
        let kz : ZMod 8 := k.1
        (List.finRange 8).flatMap (fun j : Fin 8 ↦
          let jz : ZMod 8 := j.1
          [ (largeEdgeCode (largeMKComplex.side (0, kz, jz) (0 : Fin 3)).1,
             largeEdgeCode (largeMKComplex.side (0, kz, jz) (1 : Fin 3)).1,
             largeEdgeCode (largeMKComplex.side (0, kz, jz) (2 : Fin 3)).1),
            (largeEdgeCode (largeMKComplex.side (1, kz, jz) (0 : Fin 3)).1,
             largeEdgeCode (largeMKComplex.side (1, kz, jz) (1 : Fin 3)).1,
             largeEdgeCode (largeMKComplex.side (1, kz, jz) (2 : Fin 3)).1) ])) ++
      (List.finRange 8).flatMap (fun k : Fin 8 ↦
        let kz : ZMod 8 := k.1
        (List.finRange 8).map (fun j : Fin 8 ↦
          let jz : ZMod 8 := j.1
          (largeEdgeCode (largeMKComplex.side (2, kz, jz) (0 : Fin 3)).1,
           largeEdgeCode (largeMKComplex.side (2, kz, jz) (1 : Fin 3)).1,
           largeEdgeCode (largeMKComplex.side (2, kz, jz) (2 : Fin 3)).1)))) := rfl

private def shiftV (a b : ZMod 8) : Fin 3 × ZMod 8 ≃ Fin 3 × ZMod 8 where
  toFun v :=
    match v.1 with
    | 0 => (0, v.2 + a)
    | 1 => (1, v.2 + b - a)
    | 2 => (2, v.2 + b)
  invFun v :=
    match v.1 with
    | 0 => (0, v.2 - a)
    | 1 => (1, v.2 - b + a)
    | 2 => (2, v.2 - b)
  left_inv := fun ⟨l, _⟩ ↦ by fin_cases l <;> exact Prod.ext rfl (by ring)
  right_inv := fun ⟨l, _⟩ ↦ by fin_cases l <;> exact Prod.ext rfl (by ring)

private def shiftE (a b : ZMod 8) :
    (ZMod 8 × Fin 3 × ZMod 8) × Bool ≃ (ZMod 8 × Fin 3 × ZMod 8) × Bool where
  toFun := fun ⟨⟨k, t, j⟩, dir⟩ ↦ ⟨⟨k + a, t, j + b⟩, dir⟩
  invFun := fun ⟨⟨k, t, j⟩, dir⟩ ↦ ⟨⟨k - a, t, j - b⟩, dir⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Prod.ext (Prod.ext (by ring) (Prod.ext rfl (by ring))) rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Prod.ext (Prod.ext (by ring) (Prod.ext rfl (by ring))) rfl

private def shiftF (a b : ZMod 8) :
    Fin 3 × ZMod 8 × ZMod 8 ≃ Fin 3 × ZMod 8 × ZMod 8 where
  toFun := fun ⟨kind, k, j⟩ ↦ ⟨kind, k + a, j + b⟩
  invFun := fun ⟨kind, k, j⟩ ↦ ⟨kind, k - a, j - b⟩
  left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by ring) (by ring))
  right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by ring) (by ring))

/-- Explicit $(\mathbb{Z}/8\mathbb{Z}) \times (\mathbb{Z}/8\mathbb{Z})$ symmetry automorphism of
`largeMKComplex` shifting `(k, j) ↦ (k + a, j + b)`. -/
def largeShiftIso (a b : ZMod 8) :
    PolygonalComplexIso largeMKComplex largeMKComplex where
  graphIso :=
    { equivV := shiftV a b
      equivE := shiftE a b
      map_src := fun ⟨⟨k, t, j⟩, dir⟩ ↦ by
        cases dir <;> fin_cases t
        · exact Prod.ext rfl (by change (j + b) - (k + a) = (j - k) + b - a; ring)
        · exact Prod.ext rfl rfl
        · exact Prod.ext rfl rfl
        · exact Prod.ext rfl rfl
        · exact Prod.ext rfl rfl
        · exact Prod.ext rfl (by change (j + b) - (k + a) = (j - k) + b - a; ring)
      map_rev := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  equivF := shiftF a b
  orient _ := true
  equivSide _ := Equiv.refl (Fin 3)
  equivSide_step _ _ := rfl
  map_side := fun ⟨kind, k, j⟩ (i : Fin 3) ↦ by
    change (largeFaceSide (kind, k + a, j + b) i, true) =
      ((let s := largeFaceSide (kind, k, j) i; (s.1 + a, s.2.1, s.2.2 + b)), true)
    fin_cases kind <;> fin_cases i <;> simp [largeFaceSide] <;> ring

/-- Explicit closed-form vertex map `Fin 16 → largeMKComplex.graph.E` sending `u : Fin 16` to the
$u$-th link vertex (germ) at `v : Fin 3 × ZMod 8`. -/
def largeLinkDartAt (v : Fin 3 × ZMod 8) (u : Fin 16) : (ZMod 8 × Fin 3 × ZMod 8) × Bool :=
  let r : ZMod 8 := (u.1 / 2 : ℕ)
  let dir : Bool := (u.1 % 2 = 0)
  match v.1 with
  | 0 => if dir then ((v.2, 0, r), true) else ((v.2, 1, r), false)
  | 1 => if dir then ((-r, 2, v.2 - r), true) else ((-r, 0, v.2 - r), false)
  | 2 => if dir then ((r, 1, v.2), true) else ((r, 2, v.2), false)

private lemma largeLinkDartAt_src (v : Fin 3 × ZMod 8) (u : Fin 16) :
    largeMKComplex.graph.src (largeLinkDartAt v u) = v := by
  change (if (largeLinkDartAt v u).2 then largeSrc (largeLinkDartAt v u).1
    else largeTgt (largeLinkDartAt v u).1) = v
  revert v u
  decide

private lemma largeLinkDartAt_inj :
    ∀ (v : Fin 3 × ZMod 8), Function.Injective (largeLinkDartAt v) := by
  decide

private lemma card_germs_at (v : Fin 3 × ZMod 8) :
    Nat.card {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = v} = 16 := by
  classical
  let _ : Fintype largeMKComplex.graph.E := inferInstanceAs
    (Fintype ((ZMod 8 × Fin 3 × ZMod 8) × Bool))
  let _ : ∀ w, Fintype {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = w} :=
    fun _ ↦ Subtype.fintype _
  have hsum : ∑ w : Fin 3 × ZMod 8,
      Fintype.card {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = w} =
      Fintype.card largeMKComplex.graph.E := by
    let eqv : (Σ w : Fin 3 × ZMod 8,
          {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = w}) ≃
        largeMKComplex.graph.E :=
      { toFun := fun ⟨_, e⟩ ↦ e.1
        invFun := fun e ↦ ⟨largeMKComplex.graph.src e, ⟨e, rfl⟩⟩
        left_inv := fun ⟨w, ⟨e, he⟩⟩ ↦ by subst he; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr eqv]
  have hge : ∀ w : Fin 3 × ZMod 8,
      16 ≤ Fintype.card {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = w} := by
    intro w
    have hcard := Fintype.card_le_of_injective
      (fun u : Fin 16 ↦ (⟨largeLinkDartAt w u, largeLinkDartAt_src w u⟩ :
        {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = w}))
      (fun _ _ h ↦ largeLinkDartAt_inj w (congrArg Subtype.val h))
    simpa [Fintype.card_fin] using hcard
  have h24 : Fintype.card (Fin 3 × ZMod 8) = 24 := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have h384 : Fintype.card largeMKComplex.graph.E = 384 := by
    change Fintype.card ((ZMod 8 × Fin 3 × ZMod 8) × Bool) = 384
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin,
      Fintype.card_bool]
  rw [h384] at hsum
  rw [Nat.card_eq_fintype_card]
  by_contra hne
  have hgt : 16 < Fintype.card {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = v} :=
    lt_of_le_of_ne (hge v) (Ne.symm hne)
  have htot : 24 * 16 < ∑ w : Fin 3 × ZMod 8,
      Fintype.card {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = w} := by
    have hsum' := Finset.sum_lt_sum (fun w _ ↦ hge w) ⟨v, Finset.mem_univ v, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, h24] at hsum'
    exact hsum'
  omega

/-- Closed-form edge bijection `(layer, kind, r, revFlag) ↔ moebiusKantorCyclicGraph.Dart`
matching the $24$ corners of `largeMKComplex` at any vertex `(l, m)` to the $48$ darts of
`moebiusKantorCyclicGraph`. -/
private def largeCornerAt (l : Fin 3) (m : ZMod 8) (kind : Fin 3) (r : ZMod 8) :
    largeMKComplex.Corner :=
  match l with
  | 0 =>
      match kind with
      | 0 => ⟨(0, m, r), (0 : Fin 3)⟩
      | 1 => ⟨(1, m, r - 1), (0 : Fin 3)⟩
      | 2 => ⟨(2, m, r - 6), (1 : Fin 3)⟩
  | 1 =>
      match kind with
      | 0 => ⟨(0, -r, m - r), (1 : Fin 3)⟩
      | 1 => ⟨(1, -r, m - r - 1), (1 : Fin 3)⟩
      | 2 => ⟨(2, -r, m - r + 2), (2 : Fin 3)⟩
  | 2 =>
      match kind with
      | 0 => ⟨(0, r, m), (2 : Fin 3)⟩
      | 1 => ⟨(1, r, m), (2 : Fin 3)⟩
      | 2 => ⟨(2, r, m), (0 : Fin 3)⟩

private lemma largeCornerAt_vertex (l : Fin 3) (m : ZMod 8) (kind : Fin 3) (r : ZMod 8) :
    largeMKComplex.cornerVertex (largeCornerAt l m kind r) = (l, m) := by
  rw [(TauCeti.PolygonalComplex.src_outgoing _ _).symm, TauCeti.PolygonalComplex.outgoing_def]
  change largeSrc (largeFaceSide (largeCornerAt l m kind r).1 (largeCornerAt l m kind r).2) =
    (l, m)
  revert l m kind r
  decide

private lemma largeCornerAt_inj (l : Fin 3) (m : ZMod 8) :
    Function.Injective (fun p : Fin 3 × ZMod 8 ↦ largeCornerAt l m p.1 p.2) := by
  rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ h
  fin_cases l <;> fin_cases k₁ <;> fin_cases k₂ <;>
    (dsimp only [largeCornerAt] at h
     have hf := congrArg Sigma.fst h
     have hf1 := congrArg (fun x : Fin 3 × ZMod 8 × ZMod 8 ↦ x.1) hf
     have hf2 := congrArg (fun x : Fin 3 × ZMod 8 × ZMod 8 ↦ x.2.1) hf
     have hf3 := congrArg (fun x : Fin 3 × ZMod 8 × ZMod 8 ↦ x.2.2) hf
     dsimp only at hf1 hf2 hf3)
  · exact Prod.ext rfl hf3
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact Prod.ext rfl (by linear_combination hf3)
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact Prod.ext rfl (by linear_combination hf3)
  · exact Prod.ext rfl (by linear_combination -hf2)
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact Prod.ext rfl (by linear_combination -hf2)
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact Prod.ext rfl (by linear_combination -hf2)
  · exact Prod.ext rfl hf2
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact Prod.ext rfl hf2
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact absurd hf1 (by decide)
  · exact Prod.ext rfl hf2

private lemma card_corners_at (v : Fin 3 × ZMod 8) :
    Nat.card {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = v} = 24 := by
  classical
  let eqC : largeMKComplex.Corner ≃ (Fin 3 × ZMod 8 × ZMod 8) × Fin 3 :=
    { toFun := fun c ↦ (c.1, c.2)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype largeMKComplex.Corner := Fintype.ofEquiv _ eqC.symm
  let _ : ∀ w, Fintype {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = w} :=
    fun _ ↦ Subtype.fintype _
  have hsum : ∑ w : Fin 3 × ZMod 8,
      Fintype.card {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = w} =
      Fintype.card largeMKComplex.Corner := by
    let eqv : (Σ w : Fin 3 × ZMod 8,
          {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = w}) ≃
        largeMKComplex.Corner :=
      { toFun := fun ⟨_, c⟩ ↦ c.1
        invFun := fun c ↦ ⟨largeMKComplex.cornerVertex c, ⟨c, rfl⟩⟩
        left_inv := fun ⟨w, ⟨c, hc⟩⟩ ↦ by subst hc; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_sigma, Fintype.card_congr eqv]
  have hge : ∀ w : Fin 3 × ZMod 8,
      24 ≤ Fintype.card {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = w} := by
    intro w
    have hcard := Fintype.card_le_of_injective
      (fun p : Fin 3 × ZMod 8 ↦ (⟨largeCornerAt w.1 w.2 p.1 p.2,
        largeCornerAt_vertex w.1 w.2 p.1 p.2⟩ :
        {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = w}))
      (fun _ _ h ↦ largeCornerAt_inj w.1 w.2 (congrArg Subtype.val h))
    simpa [Fintype.card_prod, Fintype.card_fin, ZMod.card] using hcard
  have h24 : Fintype.card (Fin 3 × ZMod 8) = 24 := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have h576 : Fintype.card largeMKComplex.Corner = 24 * 24 := by
    rw [Fintype.card_congr eqC, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, ZMod.card]
  rw [h576] at hsum
  rw [Nat.card_eq_fintype_card]
  by_contra hne
  have hgt : 24 < Fintype.card {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = v} :=
    lt_of_le_of_ne (hge v) (Ne.symm hne)
  have htot : 24 * 24 < ∑ w : Fin 3 × ZMod 8,
      Fintype.card {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = w} := by
    have hsum' := Finset.sum_lt_sum (fun w _ ↦ hge w) ⟨v, Finset.mem_univ v, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, h24] at hsum'
    exact hsum'
  omega

/-- Closed-form MK vertex index `Fin 16` corresponding to a germ at `v = (l, m)` for `largeCornerAt`
ends. -/
private def mkIdxEven (r : ZMod 8) : Fin 16 := ⟨2 * r.val, by have := r.val_lt; omega⟩
private def mkIdxOdd (r : ZMod 8) : Fin 16 := ⟨2 * r.val + 1, by have := r.val_lt; omega⟩

private lemma mk_adj_even_odd (r : ZMod 8) :
    moebiusKantorCyclicGraph.Adj (mkIdxEven r) (mkIdxOdd r) := by
  fin_cases r <;> decide

private lemma mk_adj_even_odd_sub1 (r : ZMod 8) :
    moebiusKantorCyclicGraph.Adj (mkIdxEven r) (mkIdxOdd (r - 1)) := by
  fin_cases r <;> decide

private lemma mk_adj_even_odd_add2 (r : ZMod 8) :
    moebiusKantorCyclicGraph.Adj (mkIdxEven r) (mkIdxOdd (r + 2)) := by
  fin_cases r <;> decide

private lemma mk_adj_odd_even_add1 (r : ZMod 8) :
    moebiusKantorCyclicGraph.Adj (mkIdxOdd r) (mkIdxEven (r + 1)) := by
  fin_cases r <;> decide

private lemma mk_adj_odd_even_sub2 (r : ZMod 8) :
    moebiusKantorCyclicGraph.Adj (mkIdxOdd r) (mkIdxEven (r - 2)) := by
  fin_cases r <;> decide

private def outIdx (l kind : Fin 3) (r : ZMod 8) : Fin 16 :=
  match l, kind with
  | 0, 0 => mkIdxEven r
  | 0, 1 => mkIdxEven r
  | 0, 2 => mkIdxEven r
  | 1, 0 => mkIdxEven r
  | 1, 1 => mkIdxEven (r + 1)
  | 1, 2 => mkIdxEven (r - 2)
  | 2, 0 => mkIdxEven r
  | 2, 1 => mkIdxEven r
  | 2, 2 => mkIdxEven r

private def inRevIdx (l kind : Fin 3) (r : ZMod 8) : Fin 16 :=
  match l, kind with
  | 0, 0 => mkIdxOdd r
  | 0, 1 => mkIdxOdd (r - 1)
  | 0, 2 => mkIdxOdd (r + 2)
  | 1, 0 => mkIdxOdd r
  | 1, 1 => mkIdxOdd r
  | 1, 2 => mkIdxOdd r
  | 2, 0 => mkIdxOdd r
  | 2, 1 => mkIdxOdd (r - 1)
  | 2, 2 => mkIdxOdd (r + 2)

private lemma hadj_idx (l kind : Fin 3) (r : ZMod 8) :
    moebiusKantorCyclicGraph.Adj (outIdx l kind r) (inRevIdx l kind r) := by
  fin_cases l <;> fin_cases kind
  · exact mk_adj_even_odd r
  · exact mk_adj_even_odd_sub1 r
  · exact mk_adj_even_odd_add2 r
  · exact mk_adj_even_odd r
  · exact (mk_adj_odd_even_add1 r).symm
  · exact (mk_adj_odd_even_sub2 r).symm
  · exact mk_adj_even_odd r
  · exact mk_adj_even_odd_sub1 r
  · exact mk_adj_even_odd_add2 r

private def dartOfPair (l : Fin 3) (q : (Fin 3 × ZMod 8) × Bool) :
    moebiusKantorCyclicGraph.Dart :=
  if q.2 then ⟨(outIdx l q.1.1 q.1.2, inRevIdx l q.1.1 q.1.2), hadj_idx l q.1.1 q.1.2⟩
  else ⟨(inRevIdx l q.1.1 q.1.2, outIdx l q.1.1 q.1.2), (hadj_idx l q.1.1 q.1.2).symm⟩

private lemma dartOfPair_toProd_inj :
    ∀ (l : Fin 3) (p q : (Fin 3 × ZMod 8) × Bool),
      (dartOfPair l p).toProd = (dartOfPair l q).toProd → p = q := by
  decide

private lemma dartOfPair_inj (l : Fin 3) : Function.Injective (dartOfPair l) :=
  fun p q h ↦ dartOfPair_toProd_inj l p q (congrArg SimpleGraph.Dart.toProd h)

private lemma card_dart_moebiusKantorCyclicGraph :
    Fintype.card moebiusKantorCyclicGraph.Dart = 48 := by
  decide

private lemma outgoing_largeCornerAt_eq (l : Fin 3) (m : ZMod 8) (kind : Fin 3) (r : ZMod 8) :
    largeMKComplex.outgoing (largeCornerAt l m kind r) =
      largeLinkDartAt (l, m) (outIdx l kind r) := by
  rw [TauCeti.PolygonalComplex.outgoing_def]
  change ((largeFaceSide (largeCornerAt l m kind r).1 (largeCornerAt l m kind r).2, true) :
      (ZMod 8 × Fin 3 × ZMod 8) × Bool) =
    largeLinkDartAt (l, m) (outIdx l kind r)
  revert l m kind r
  decide

private lemma rev_incoming_largeCornerAt_eq (l : Fin 3) (m : ZMod 8) (kind : Fin 3)
    (r : ZMod 8) :
    largeMKComplex.graph.rev (largeMKComplex.incoming (largeCornerAt l m kind r)) =
      largeLinkDartAt (l, m) (inRevIdx l kind r) := by
  rw [TauCeti.PolygonalComplex.incoming_def]
  change ((largeFaceSide (largeCornerAt l m kind r).1
      ((finRotate 3).symm (largeCornerAt l m kind r).2), false) :
      (ZMod 8 × Fin 3 × ZMod 8) × Bool) =
    largeLinkDartAt (l, m) (inRevIdx l kind r)
  revert l m kind r
  decide

/-- Explicit `TauCeti.SerreGraph.Iso` between the link of `(l, m) : Fin 3 × ZMod 8` in
`largeMKComplex` and `moebiusKantorCyclicGraph.toSerreGraph`. -/
noncomputable def largeVertexLinkIso (v : Fin 3 × ZMod 8) :
    TauCeti.SerreGraph.Iso (largeMKComplex.vertexLink v)
      moebiusKantorCyclicGraph.toSerreGraph := by
  classical
  rcases v with ⟨l, m⟩
  let _ : Fintype largeMKComplex.graph.E := inferInstanceAs
    (Fintype ((ZMod 8 × Fin 3 × ZMod 8) × Bool))
  let _ : Fintype {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = (l, m)} :=
    Subtype.fintype _
  let eqV_inv : Fin 16 ≃ {e : largeMKComplex.graph.E // largeMKComplex.graph.src e = (l, m)} :=
    Equiv.ofBijective (fun u ↦ ⟨largeLinkDartAt (l, m) u, largeLinkDartAt_src (l, m) u⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ largeLinkDartAt_inj (l, m) (congrArg Subtype.val h),
          by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_germs_at (l, m)]⟩)
  let eqV : (largeMKComplex.vertexLink (l, m)).V ≃ Fin 16 := eqV_inv.symm
  have heqV : ∀ u : Fin 16,
      eqV ⟨largeLinkDartAt (l, m) u, largeLinkDartAt_src (l, m) u⟩ = u :=
    fun u ↦ eqV_inv.symm_apply_apply u
  let eqC : largeMKComplex.Corner ≃ (Fin 3 × ZMod 8 × ZMod 8) × Fin 3 :=
    { toFun := fun c ↦ (c.1, c.2)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype largeMKComplex.Corner := Fintype.ofEquiv _ eqC.symm
  let _ : Fintype {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = (l, m)} :=
    Subtype.fintype _
  let eqCorner : Fin 3 × ZMod 8 ≃
      {c : largeMKComplex.Corner // largeMKComplex.cornerVertex c = (l, m)} :=
    Equiv.ofBijective
      (fun p ↦ ⟨largeCornerAt l m p.1 p.2, largeCornerAt_vertex l m p.1 p.2⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ largeCornerAt_inj l m (congrArg Subtype.val h),
          by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card,
            ← Nat.card_eq_fintype_card, card_corners_at (l, m)]⟩)
  have hout : ∀ kind r,
      eqV ⟨largeMKComplex.outgoing (largeCornerAt l m kind r),
        (TauCeti.PolygonalComplex.src_outgoing _ _).symm ▸
          (largeCornerAt_vertex l m kind r)⟩ = outIdx l kind r := by
    intro kind r
    rw [← heqV (outIdx l kind r)]
    exact congrArg eqV (Subtype.ext (outgoing_largeCornerAt_eq l m kind r))
  have hin : ∀ kind r,
      eqV ⟨largeMKComplex.graph.rev (largeMKComplex.incoming (largeCornerAt l m kind r)), by
        have ht := largeMKComplex.tgt_incoming (largeCornerAt l m kind r)
        rw [TauCeti.SerreGraph.tgt_def] at ht
        exact ht.trans (largeCornerAt_vertex l m kind r)⟩ =
        inRevIdx l kind r := by
    intro kind r
    rw [← heqV (inRevIdx l kind r)]
    exact congrArg eqV (Subtype.ext (rev_incoming_largeCornerAt_eq l m kind r))
  have hdart_bij : Function.Bijective (dartOfPair l) :=
    (Fintype.bijective_iff_injective_and_card (dartOfPair l)).mpr
      ⟨dartOfPair_inj l, by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card,
          Fintype.card_bool, card_dart_moebiusKantorCyclicGraph]⟩
  let eqPair : (largeMKComplex.vertexLink (l, m)).E ≃ (Fin 3 × ZMod 8) × Bool :=
    Equiv.prodCongr eqCorner.symm (Equiv.refl Bool)
  let eqDart : (largeMKComplex.vertexLink (l, m)).E ≃ moebiusKantorCyclicGraph.Dart :=
    eqPair.trans (Equiv.ofBijective (dartOfPair l) hdart_bij)
  have heqDart : ∀ kind r b,
      eqDart (eqCorner (kind, r), b) = dartOfPair l ((kind, r), b) :=
    fun kind r b ↦ congrArg (Equiv.ofBijective (dartOfPair l) hdart_bij)
      (Prod.ext (eqCorner.symm_apply_apply (kind, r)) rfl)
  refine
    { equivV := eqV
      equivE := eqDart
      map_src := fun d ↦ ?_
      map_rev := fun d ↦ ?_ }
  · rcases d with ⟨c, b⟩
    obtain ⟨⟨kind, r⟩, rfl⟩ := eqCorner.surjective c
    cases b
    · exact (congrArg (fun d : moebiusKantorCyclicGraph.Dart ↦ d.fst)
          (heqDart kind r false)).trans
        ((hin kind r).symm.trans (congrArg eqV
          (Subtype.ext (largeMKComplex.vertexLink_src_false (eqCorner (kind, r))).symm)))
    · exact (congrArg (fun d : moebiusKantorCyclicGraph.Dart ↦ d.fst)
          (heqDart kind r true)).trans
        ((hout kind r).symm.trans (congrArg eqV
          (Subtype.ext (largeMKComplex.vertexLink_src_true (eqCorner (kind, r))).symm)))
  · rcases d with ⟨c, b⟩
    obtain ⟨⟨kind, r⟩, rfl⟩ := eqCorner.surjective c
    have hsymm : dartOfPair l ((kind, r), !b) = (dartOfPair l ((kind, r), b)).symm := by
      cases b <;> exact SimpleGraph.Dart.ext _ _ rfl
    exact (congrArg eqDart (largeMKComplex.vertexLink_rev (eqCorner (kind, r), b))).trans
      ((heqDart kind r (!b)).trans
        (hsymm.trans (congrArg SimpleGraph.Dart.symm (heqDart kind r b).symm)))

/-- **Main Theorem (§4)**: `largeMKComplex` is a Möbius–Kantor complex (every one of its $24$
vertex links is isomorphic to the Möbius–Kantor graph). -/
theorem isMoebiusKantorComplex_largeMKComplex : IsMoebiusKantorComplex largeMKComplex :=
  (isMoebiusKantorComplex_iff_cyclic largeMKComplex).mpr
    ⟨isTriangleComplex_largeMKComplex, ⟨(0, 0)⟩, fun v ↦ ⟨largeVertexLinkIso v⟩⟩

/-- `largeMKComplex` is path-connected. -/
theorem isPathConnected_largeMKComplex : largeMKComplex.IsPathConnected := by
  refine ⟨⟨(0, 0)⟩, fun u v ↦ ?_⟩
  have h0 : ∀ w : Fin 3 × ZMod 8, Nonempty (largeMKComplex.graph.Path (0, 0) w) := by
    rintro ⟨l, x⟩
    fin_cases l
    · let d₁ : largeMKComplex.graph.E := ((0, 0, 0), true)
      let d₂ : largeMKComplex.graph.E := ((x, 0, x), false)
      have hp₁ : @Quiver.Hom largeMKComplex.graph.V largeMKComplex.graph.toQuiver
          (0, 0) (1, 0) :=
        ⟨d₁, rfl, by rw [TauCeti.SerreGraph.tgt_def]; simp [d₁, largeMKComplex, largeTgt]⟩
      have hp₂ : @Quiver.Hom largeMKComplex.graph.V largeMKComplex.graph.toQuiver
          (1, 0) (0, x) :=
        ⟨d₂, by simp [d₂, largeMKComplex, largeTgt],
          by rw [TauCeti.SerreGraph.tgt_def]; simp [d₂, largeMKComplex, largeSrc]⟩
      exact ⟨(Quiver.Hom.toPath hp₁).comp (Quiver.Hom.toPath hp₂)⟩
    · let d₁ : largeMKComplex.graph.E := ((0, 0, x), true)
      have hp₁ : @Quiver.Hom largeMKComplex.graph.V largeMKComplex.graph.toQuiver
          (0, 0) (1, x) :=
        ⟨d₁, rfl, by rw [TauCeti.SerreGraph.tgt_def]; simp [d₁, largeMKComplex, largeTgt]⟩
      exact ⟨Quiver.Hom.toPath hp₁⟩
    · let d₁ : largeMKComplex.graph.E := ((0, 1, x), false)
      have hp₁ : @Quiver.Hom largeMKComplex.graph.V largeMKComplex.graph.toQuiver
          (0, 0) (2, x) :=
        ⟨d₁, rfl, by rw [TauCeti.SerreGraph.tgt_def]; simp [d₁, largeMKComplex, largeSrc]⟩
      exact ⟨Quiver.Hom.toPath hp₁⟩
  obtain ⟨pu⟩ := h0 u
  obtain ⟨pv⟩ := h0 v
  exact ⟨pu.reverse.comp pv⟩

/-- Topological $2$-dimensional CW realization of `largeMKComplex`. -/
noncomputable abbrev largeGeometricRealization : Type :=
  largeMKComplex.Realization

end LargeComplex

end Papers.arxiv_2502_16308
